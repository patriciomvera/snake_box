import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s27522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264961099116549947444) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 7969885229540465754124) (lf 129207314800843) (lf 129207314800843)) (lf 2007253)) (node (node (lf 80999653353768227677749252) (lf 8855274924974350483510) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 1103472078054785036) (lf 1433767) (lf 1433767)) (node (lf 48384216547348) (lf 891820490707484740) (lf 48384216547348) (lf 48384216547348)) (lf 3293467)) (node (node (lf 46732801122309) (lf 8634085135074296856634) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322663) (lf 1103503965503078436) (lf 135802505322663) (lf 135802505322663)) (lf 17248821471) (lf 123154362990688)) (node (node (lf 102265051635858) (lf 126451891093576) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161584323) (lf 138004682096720) (lf 14161584323) (lf 14161584323)) (lf 15906726117) (lf 864776898415689756))) (node (node (node (lf 1335431) (lf 981883680853655604) (lf 1335431) (lf 1335431)) (node (lf 1450151) (lf 1080983765390327898) (lf 1450151) (lf 1450151)) (node (lf 130305886871749) (lf 891813891356016662) (lf 130305886871749) (lf 130305886871749)) (lf 2056379)) (node (node (lf 253963) (lf 8265060179407863906358) (lf 253963) (lf 253963)) (node (lf 132504104607919) (lf 1130494775867523092) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 8781532989073698357310) (lf 53332287332377) (lf 53332287332377)) (lf 3244351)) (node (node (lf 117110136283269) (lf 8412670166292385923136) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 1130525563401519142) (lf 12953526425) (lf 12953526425)) (lf 15504007331) (lf 8412535036313332006936)) (node (node (lf 2080595991) (lf 981896877006602316) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 828759097586614280) (lf 117111747289283) (lf 117111747289283)) (lf 7449960495) (lf 8634085118581622439964))) (node (node (node (lf 10000343173) (lf 8486457135990288580660) (lf 10000343173) (lf 10000343173)) (node (lf 12550774947) (lf 1103463281693196296) (lf 12550774947) (lf 12550774947)) (node (lf 7449731147) (lf 7231979450987862016036) (lf 7449731147) (lf 7449731147)) (lf 3162371)) (node (node (lf 3288473609) (lf 1026920778652483638) (lf 3288473609) (lf 3288473609)) (node (lf 3959840803) (lf 1103472078725873686) (lf 3959840803) (lf 3959840803)) (node (lf 52232909905995) (lf 972886377069412422) (lf 52232909905995) (lf 52232909905995)) (lf 3318163)) (node (node (lf 100065692762246) (lf 954875276826345544) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228341807) (lf 134703329247300) (lf 4228341807) (lf 4228341807)) (lf 61029808365607) (lf 8855392002071987912728)) (node (node (lf 105563586494608) (lf 131955623329876) (lf 105563586494608) (lf 105563586494608)) (node (lf 12027736546106405347334) (lf 8781505937789120135176) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7584202800) (lf 837764096744439852))) (node (node (node (lf 1237127) (lf 8634085131775761973300) (lf 1237127) (lf 1237127)) (node (lf 26391299260428) (lf 1103490769484300296) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901283135817486237712) (lf 101166881570864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244301)) (node (node (lf 14161191059) (lf 8855355991966666555450) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1130507970409906202) (lf 101716973740181) (lf 101716973740181)) (lf 6510338139) (lf 1080962875676033076)) (node (node (lf 12416393353) (lf 15033172040) (lf 12416393353) (lf 12416393353)) (node (lf 532528) (lf 1130534361105285182) (lf 532528) (lf 532528)) (lf 9076870067985174806694) (lf 8412490002516081475612)) (node (node (lf 11611185315) (lf 8855491114249139077204) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 7231790286609372577804) (lf 48933703852041) (lf 48933703852041)) (lf 2056437) (lf 11543707692)))) (node (node (node (node (lf 155659) (lf 8264979113515059462196) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 16107110512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173398221003) (lf 855785094202769428) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 8121147447)) (node (node (lf 95118293082253) (lf 8043645207327418089526) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1103478675124649996) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 108863999836230) (lf 119311307530437) (lf 119311307530437)) (lf 3227941)) (node (node (lf 99516339626131) (lf 8855473085556978401338) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1103478676869480486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6913040483) (lf 1080992562489983082)) (node (node (lf 119859250946194) (lf 116561923440716) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235342531) (lf 7969624018563054534664) (lf 15235342531) (lf 15235342531)) (lf 16175177933) (lf 918820093944234012))) (node (node (node (lf 1597603) (lf 1053941275965325364) (lf 1597603) (lf 1597603)) (node (lf 1450149) (lf 1035951067651424352) (lf 1450149) (lf 1450149)) (node (lf 129756131049668) (lf 999900282413105174) (lf 129756131049668) (lf 129756131049668)) (lf 2105581)) (node (node (lf 81605370723245044590002182) (lf 8265096208204882935862) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 138001058529300) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 7969903271426765963326) (lf 66526963769417) (lf 66526963769417)) (lf 3211591)) (node (node (lf 7822230218758660702340) (lf 131954281152576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34088820293658) (lf 138001058758704) (lf 34088820293658) (lf 34088820293658)) (lf 1876069) (lf 7822284261949826400280)) (node (node (lf 6375596055) (lf 8634103159368411021388) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 855785093397463048) (lf 117111747289221) (lf 117111747289221)) (lf 132507192090799) (lf 8855473069064303984668))) (node (node (node (lf 11074117765) (lf 119858847760436) (lf 11074117765) (lf 11074117765)) (node (lf 15772016803) (lf 1130488177992351752) (lf 15772016803) (lf 15772016803)) (node (lf 13893198023) (lf 972867685371740196) (lf 13893198023) (lf 13893198023)) (lf 3252619)) (node (node (lf 1187981) (lf 864793387868880954) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 138001058545686) (lf 12148170899) (lf 12148170899)) (lf 51683154083866) (lf 3187075)) (node (node (lf 48929945346057) (lf 1035940071326974024) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 16443179088) (lf 106115691405487) (lf 106115691405487)) (lf 15504007367) (lf 125354526933016)) (node (node (lf 123158188458128) (lf 8855419056655101018196) (lf 123158188458128) (lf 123158188458128)) (node (lf 126457193447558) (lf 891787498379329544) (lf 126457193447558) (lf 126457193447558)) (lf 16175194289) (lf 11543314476))) (node (node (node (lf 9739988966106397196292) (lf 8855464075059188760628) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906218125) (lf 134699301863432) (lf 15906218125) (lf 15906218125)) (node (lf 5704933443) (lf 7231979457584931782704) (lf 5704933443) (lf 5704933443)) (lf 3211535)) (node (node (lf 12013756563) (lf 8634031091878768312378) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 137999044706330) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123160269373646) (lf 12886007872)) (node (node (lf 1269787) (lf 983112) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 1130534361507938372) (lf 12953575601) (lf 12953575601)) (lf 1974501) (lf 8855247889082935050268)) (node (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 7969660049559096819724) (lf 58829979607107) (lf 58829979607107)) (lf 2056439) (lf 8634085127377715462188)))) (node (node (node (node (lf 548883) (lf 837768494790950964) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 8634103167064992415834) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 972878684514615316) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943)) (node (node (lf 112710479093893) (lf 864791192066850870) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 1130514566540247052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109380) (lf 999910180299456586) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260711)) (node (node (lf 99516339658901) (lf 1080966173204283450) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 1103489671985922086) (lf 12416639157) (lf 12416639157)) (lf 7181459523) (lf 8264916047727113371672)) (node (node (lf 1946370060) (lf 8855392030659290234956) (lf 1946370060) (lf 1946370060)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 125354795368476))) (node (node (node (lf 1409359877) (lf 8265060178308352278580) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 1035953266674679908) (lf 12416589961) (lf 12416589961)) (node (lf 129756131000460) (lf 891795194960723990) (lf 129756131000460) (lf 129756131000460)) (lf 7919747166)) (node (node (lf 1433735) (lf 123157516910646) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 1130512368053829652) (lf 16174686353) (lf 16174686353)) (node (lf 123709622493337) (lf 8191327250706466537534) (lf 123709622493337) (lf 123709622493337)) (lf 3162443)) (node (node (lf 84022336846697872777953286) (lf 981890279936835648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1130512369932877872) (lf 105015911276699) (lf 105015911276699)) (lf 55531914428452) (lf 83570937364504)) (node (node (lf 15100780697) (lf 8855491109851092566092) (lf 15100780697) (lf 15100780697)) (node (lf 954875284410613892) (lf 972878683709308936) (lf 954875284410613892) (lf 954875284410613892)) (lf 1080995317913796782) (lf 8412526040109193527340))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (node (lf 128654538801314) (lf 1130494775062216712) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040714439) (lf 7231979452087373643814) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 1450129) (lf 8855301948771138011194) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 134700241387542) (lf 12550824099) (lf 12550824099)) (lf 122610245001371) (lf 954848891969896476)) (node (node (lf 12416393367) (lf 981901273039798344) (lf 12416393367) (lf 12416393367)) (node (lf 105565935583414) (lf 138003608961118) (lf 105565935583414) (lf 105565935583414)) (lf 16577781959) (lf 10201530392)) (node (node (lf 1368227) (lf 8855446078252865290324) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1071931485487497224) (lf 48933166964805) (lf 48933166964805)) (lf 974947) (lf 8412634126500250615852))) (node (node (node (lf 10268844169) (lf 1053941276905127988) (lf 10268844169) (lf 10268844169)) (node (lf 4228259887) (lf 1103503963624030216) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7969885249331675054128) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 29138736029715) (lf 128655343566906) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 1130494776941264932) (lf 1499191) (lf 1499191)) (lf 14967062734) (lf 1053958870097805396)) (node (node (lf 50031738740763) (lf 1026943867054456904) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559281) (lf 1103500669249847366) (lf 17248559281) (lf 17248559281)) (lf 60480320979018) (lf 100066027552796)) (node (node (lf 12148056197) (lf 125359358771296) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 882806691430170636) (lf 113813212455107) (lf 113813212455107)) (lf 2056419) (lf 1035922480349102124)))) (node (node (node (node (lf 1204357) (lf 864790092555223092) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 8855473103149164445786) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099844) (lf 909808493958610964) (lf 43985633099844) (lf 43985633099844)) (lf 8121139288)) (node (node (lf 918820095555379332) (lf 1026920777310076982) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702701) (lf 1130534357749841932) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070629994644) (lf 1071975470918910040) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211569)) (node (node (lf 117110136316053) (lf 1026926274868215872) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 1130514568285077542) (lf 12416639129) (lf 12416639129)) (lf 15369789635) (lf 810731503863889944)) (node (node (lf 10537361549) (lf 128656551526476) (lf 10537361549) (lf 10537361549)) (node (lf 55530505183301) (lf 7231871349203642138632) (lf 55530505183301) (lf 55530505183301)) (lf 7584211051) (lf 8412697168098940895260))) (node (node (node (lf 2483134469) (lf 116560312827956) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 1080990362460094566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 7969849208440028119066) (lf 6376005711) (lf 6376005711)) (lf 17248952545)) (node (node (lf 1187857) (lf 981884782378696758) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1103503964429336596) (lf 3691421747) (lf 3691421747)) (node (lf 14564360344) (lf 7969903274725300846660) (lf 14564360344) (lf 14564360344)) (lf 3178833)) (node (node (lf 819738705199775878) (lf 1026926276210622528) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356244535) (lf 1130525564072607792) (lf 35738356244535) (lf 35738356244535)) (lf 15906676901) (lf 116558433779736)) (node (node (lf 12953264273) (lf 123159530176596) (lf 12953264273) (lf 12953264273)) (node (lf 1026937276964839556) (lf 7305766411889671651336) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1076488969238724782) (lf 8264961094718503436332))) (node (node (node (lf 188423) (lf 8634058110177997701172) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 138001058430984) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 7969876236634862157862) (lf 62127843418185) (lf 62127843418185)) (lf 3293449)) (node (node (lf 1812127763) (lf 102262635036730) (lf 1812127763) (lf 1812127763)) (node (lf 3557179428) (lf 1130493676758532122) (lf 3557179428) (lf 3557179428)) (lf 1126021967331803290) (lf 12080701492)) (node (node (lf 10268876937) (lf 1053958868151468104) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 1130514569895690302) (lf 1581121) (lf 1581121)) (lf 127008828350631) (lf 8855446045267516456984)) (node (node (lf 29140078338083) (lf 1026937271326900308) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 6124985642184786214924) (lf 48933166964745) (lf 48933166964745)) (lf 811059) (lf 8634031084182186917932))) (node (node (node (lf 614411) (lf 102266795671606) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1103463281961631756) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 909831590682116158) (lf 48933972369429) (lf 48933972369429)) (lf 3162395)) (node (node (lf 46731190542357) (lf 8486484160886587736122) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 1130512369127571492) (lf 105015777091735) (lf 105015777091735)) (lf 6510329936) (lf 983051)) (node (node (lf 102814874558611) (lf 123153356161096) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 1130525565817438282) (lf 5033730115) (lf 5033730115)) (lf 16040943819) (lf 8412553052910864777244)) (node (node (lf 125906229502117) (lf 128658162139236) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206375243971) (lf 972878683977744396) (lf 129206375243971) (lf 129206375243971)) (lf 1859763) (lf 819754093060210740))))) (node (node (node (node (node (lf 155653) (lf 8633895980591412068404) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 15436021862) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 972854491232206860) (lf 129207314768067) (lf 129207314768067)) (lf 2007221)) (node (node (lf 81000833945388945089052676) (lf 837769594302578742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564847) (lf 1130493675819008012) (lf 1564847) (lf 1564847)) (node (lf 396363501956268052) (lf 909834889216999492) (lf 396363501956268052) (lf 396363501956268052)) (lf 3326235)) (node (node (lf 86321931657363) (lf 8855464078357723643962) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 1130525563267301412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17248821465) (lf 123153356161035)) (node (node (lf 119857237680274) (lf 1080992560946430024) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 1130534363252768862) (lf 15235326147) (lf 15235326147)) (lf 15906726093) (lf 1026906483658915868))) (node (node (node (lf 1597575) (lf 1008905279020531764) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 8634103170363527299168) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 909828289865531414) (lf 112713566560397) (lf 112713566560397)) (lf 2105595)) (node (node (lf 385035) (lf 918834387595395126) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 1103478675661520916) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 891817185193279550) (lf 66526426865737) (lf 66526426865737)) (lf 3309887)) (node (node (lf 6641530511650192507012) (lf 8634031095177303195712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845495992472) (lf 1103512761730449446) (lf 864792845495992472) (lf 864792845495992472)) (lf 15772442819) (lf 819738703118647320)) (node (node (lf 4228112411) (lf 8634085144969901506636) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 7231916385199915925512) (lf 125907840311491) (lf 125907840311491)) (lf 110620845065368920025317422) (lf 1008892086491807772))) (node (node (node (lf 11074084997) (lf 8634031088580233429044) (lf 11074084997) (lf 11074084997)) (node (lf 15772000419) (lf 1130484879457419272) (lf 15772000419) (lf 15772000419)) (node (lf 6375989319) (lf 7969849213937586257956) (lf 6375989319) (lf 6375989319)) (lf 3187075)) (node (node (lf 5435957257) (lf 1035927977907241014) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 1130493676490096662) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1071965570347958342) (lf 52232909840411) (lf 52232909840411)) (lf 3285391)) (node (node (lf 1253401) (lf 13690830920) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 134703463465030) (lf 4228341791) (lf 4228341791)) (lf 65428391780391) (lf 954846691940007960)) (node (node (lf 123155772539024) (lf 14228062292) (lf 123155772539024) (lf 123155772539024)) (node (lf 12027736546106338197510) (lf 7305793433487435923464) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7583957040) (lf 8633941012189639344172))) (node (node (node (lf 1368199) (lf 8855446060660679245876) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 1130512367248523272) (lf 11879686309) (lf 11879686309)) (node (lf 101553901350691461298487312) (lf 972878686393663536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293453)) (node (node (lf 10403111059) (lf 918836586618650682) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1130511268944838682) (lf 99517816152213) (lf 99517816152213)) (lf 6510338127) (lf 1053942375476805643)) (node (node (lf 14563877001) (lf 15301640264) (lf 14563877001) (lf 14563877001)) (node (lf 106115691389105) (lf 134703328395332) (lf 106115691389105) (lf 106115691389105)) (lf 16175128805) (lf 774704905868115996)) (node (node (lf 12148056227) (lf 1053958869091172436) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 7305577262904345001996) (lf 1663051) (lf 1663051)) (lf 2007267) (lf 8265123224305089069100)))) (node (node (node (node (lf 286731) (lf 8412553066105004310580) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 8412724223781565628506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173263995074) (lf 882806691967041556) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 974951)) (node (node (lf 112710479126669) (lf 8412580088802280210486) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 1130500272888872972) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 972886383511928902) (lf 119311307530389) (lf 119311307530389)) (lf 3162407)) (node (node (lf 117108525670547) (lf 1035930176930496570) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1130500274633703462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181475939) (lf 85772107743256)) (node (node (lf 1286173) (lf 8043735291414593568844) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 828743704423596040) (lf 14161633475) (lf 14161633475)) (lf 16175177901) (lf 8412670146501176623132))) (node (node (node (lf 873787397950718084) (lf 98964100153396) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416491657) (lf 1053965466160939104) (lf 12416491657) (lf 12416491657)) (node (lf 112713499443340) (lf 7969849206241004863510) (lf 112713499443340) (lf 112713499443340)) (lf 2007277)) (node (node (lf 1187975) (lf 8634031089679745056822) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 1103486372243030036) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287234073) (lf 972881979022901310) (lf 53332287234073) (lf 53332287234073)) (lf 3227975)) (node (node (lf 7822230220957683957892) (lf 12885884992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4161232922) (lf 1130507971886301232) (lf 4161232922) (lf 4161232922)) (lf 55531981545509) (lf 105563317338136)) (node (node (lf 6375858207) (lf 1026932873280389196) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 882806691161735176) (lf 125907840311429) (lf 125907840311429)) (lf 131407411994831) (lf 8855491083462813499420))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (node (lf 15772115119) (lf 1103472077786349576) (lf 15772115119) (lf 15772115119)) (node (lf 14966972619) (lf 909828290939273254) (lf 14966972619) (lf 14966972619)) (lf 3260675)) (node (node (lf 11879456909) (lf 8043645209526441345082) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 1130507970141470742) (lf 12550856883) (lf 12550856883)) (lf 51683154018330) (lf 3219847)) (node (node (lf 48929945329673) (lf 1080976068271767624) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 16845832272) (lf 106115691372719) (lf 106115691372719)) (lf 16577847527) (lf 126454038577176)) (node (node (lf 1335331) (lf 981901275053113428) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 7969885227341442498568) (lf 126457663250566) (lf 126457663250566)) (lf 16175177905) (lf 1008900880974020652))) (node (node (node (lf 79791760533807327459983364) (lf 1026919679140855860) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693858444) (lf 137997836746760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 7969849220534656024624) (lf 5704933395) (lf 5704933395)) (lf 3244303)) (node (node (lf 14161240211) (lf 8855392020763685584954) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1130525562596212762) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15034212570) (lf 1053947873035026443)) (node (node (lf 50029725442067) (lf 1008926169741606984) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248559295) (lf 1130514570432561222) (lf 17248559295) (lf 17248559295)) (lf 16108011748) (lf 810733702887145500)) (node (node (lf 12148121765) (lf 128657491050586) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 8191020978444014092300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023651) (lf 1008900882584829996)))) (node (node (node (node (lf 548899) (lf 7822284277342989189172) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 8855464095949909688410) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921869) (lf 999900282278887444) (lf 44535388921869) (lf 44535388921869)) (lf 16577773750)) (node (node (lf 112711552835717) (lf 954863182198407222) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 134699570298892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109332) (lf 118759604551760) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309863)) (node (node (lf 117108525703317) (lf 918839882200711232) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107974297) (lf 1130511269750145062) (lf 101717107974297) (lf 101717107974297)) (lf 7181459491) (lf 774702706844860440)) (node (node (lf 15944663597068) (lf 954875279242330188) (lf 15944663597068) (lf 15944663597068)) (node (lf 55530505150531) (lf 675614716265152520) (lf 55530505150531) (lf 55530505150531)) (lf 8855504637150434525356) (lf 128653330300956))) (node (node (node (lf 2483101701) (lf 8412634130898297126964) (lf 2483101701) (lf 2483101701)) (node (lf 1515697) (lf 1053967665184194660) (lf 1515697) (lf 1515697)) (node (lf 1695823) (lf 855785094605422618) (lf 1695823) (lf 1695823)) (lf 7919747134)) (node (node (lf 1695879) (lf 125356540198966) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 1130514567077117972) (lf 132504104607889) (lf 132504104607889)) (node (lf 15034163412) (lf 8781623061066245931070) (lf 15034163412) (lf 15034163412)) (lf 3195211)) (node (node (lf 10256524826167014998022) (lf 8412724209487914467392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325083) (lf 1130514568956166192) (lf 12819325083) (lf 12819325083)) (lf 6778552356) (lf 7822338305145354944536)) (node (node (lf 12953297041) (lf 1053954471044661324) (lf 12953297041) (lf 12953297041)) (node (lf 1026932878448541828) (lf 999900281473581064) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8855513644349823500462) (lf 8633886968994110799916))) (node (node (node (lf 7231862348606289805445) (lf 12080578612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128655344124076) (lf 1103478674856214536) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040845519) (lf 7969849215037097885734) (lf 16040845519) (lf 16040845519)) (lf 3178761)) (node (node (lf 1204243) (lf 864793391090106426) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 137998776270870) (lf 12550824083) (lf 12550824083)) (lf 120410684874907) (lf 1008892087498440732)) (node (node (lf 14563877015) (lf 1008922871206674504) (lf 14563877015) (lf 14563877015)) (node (lf 105565935583406) (lf 138004682702958) (lf 105565935583406) (lf 105565935583406)) (lf 15503777959) (lf 8634058094784834912280)) (node (node (lf 1466531) (lf 1008922872817385556) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 5534689831825006821388) (lf 40136939708425) (lf 40136939708425)) (lf 974931) (lf 918828890037256236))) (node (node (node (lf 684626317392527492) (lf 1080962874669400116) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449485359) (lf 1130525561388253192) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 972874282441506864) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 29139004465171) (lf 131953878499386) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680295) (lf 1103478676735262756) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 15435874315)) (node (node (lf 85231410240267290920763402) (lf 1035951066443415624) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 1130525565549002822) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7382851682) (lf 819740902141902876)) (node (node (lf 15369412773) (lf 128657893703776) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 891813890684928012) (lf 120410416455883) (lf 120410416455883)) (lf 2056403) (lf 8855491092258906521644)))) (node (node (node (node (lf 1335429) (lf 918833285130944564) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 1035947769116541018) (lf 1368229) (lf 1368229)) (node (lf 43985633099788) (lf 828747003898052630) (lf 43985633099788) (lf 43985633099788)) (lf 991320)) (node (node (lf 918828891648401540) (lf 100063611781174) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849709) (lf 1130488178797658132) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 7305793463174249873470) (lf 1777753) (lf 1777753)) (lf 3244337)) (node (node (lf 99516339626117) (lf 105561169920064) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 134701315129382) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 6863008534118911098904)) (node (node (lf 86322065875085) (lf 131955086458956) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 7305658325498614562824) (lf 55531042054213) (lf 55531042054213)) (lf 7584211047) (lf 8634058096983858167836))) (node (node (node (lf 4630618117) (lf 8043735278220454035508) (lf 4630618117) (lf 4630618117)) (node (lf 11745468579) (lf 1080992561483350122) (lf 11745468579) (lf 11745468579)) (node (lf 7449747535) (lf 972878685588357156) (lf 7449747535) (lf 7449747535)) (lf 17248952513)) (node (node (lf 1140957193) (lf 8412724203990356328502) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1103512760522489876) (lf 3959857203) (lf 3959857203)) (node (lf 15034163352) (lf 972885277557784644) (lf 15034163352) (lf 15034163352)) (lf 3211601)) (node (node (lf 83573018345606) (lf 1035933475465379904) (lf 83573018345606) (lf 83573018345606)) (node (lf 4362592315) (lf 1103512762401538096) (lf 4362592315) (lf 4362592315)) (lf 15369543845) (lf 8043735262827291246616)) (node (node (lf 15100747921) (lf 125358553464916) (lf 15100747921) (lf 15100747921)) (node (lf 1630279) (lf 855758701360300040) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 8633895976193365557292))) (node (node (node (lf 319495) (lf 8855419039062914973748) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1130507969201946632) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 891803991053746214) (lf 62128917192781) (lf 62128917192781)) (lf 3326217)) (node (node (lf 10134659219) (lf 8043699252721969889338) (lf 10134659219) (lf 10134659219)) (node (lf 3557179412) (lf 1130494776270176282) (lf 3557179412) (lf 3557179412)) (lf 1126020317460381850) (lf 1008905281637974068)) (node (node (lf 12416393365) (lf 1080980466318344264) (lf 12416393365) (lf 12416393365)) (node (lf 4362584112) (lf 138001460625470) (lf 4362584112) (lf 4362584112)) (lf 135805726941383) (lf 1026904285978066968)) (node (node (lf 55528894341157) (lf 8634112170965712289876) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 6493920523659648335884) (lf 48933703852101) (lf 48933703852101)) (lf 679987) (lf 954857687056285740))) (node (node (node (lf 1155085) (lf 8043618185729653817398) (lf 1155085) (lf 1155085)) (node (lf 1450159) (lf 1130484879725854732) (lf 1450159) (lf 1450159)) (node (lf 46734814781461) (lf 972881985465417790) (lf 46734814781461) (lf 46734814781461)) (lf 3195163)) (node (node (lf 29138736029701) (lf 8634058113476532584506) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505339063) (lf 1130514568150859812) (lf 135802505339063) (lf 135802505339063)) (lf 6510280784) (lf 119854821228551)) (node (node (lf 120407060603027) (lf 1035953265466703944) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 1130534361910591562) (lf 5033746499) (lf 5033746499)) (lf 15772442827) (lf 8633913981795782049820)) (node (node (lf 125905692565637) (lf 131956697071716) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 999900281742016524) (lf 129207314784459) (lf 129207314784459)) (lf 1728691) (lf 7527091336166825705524))))) (node (node (node (node (node (lf 286725) (lf 819754096281436212) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 131957099724906) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982156300482) (lf 828744804740546580) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023543)) (node (node (lf 81000834017446539126980612) (lf 864791188845625398) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958063) (lf 1103473177566429196) (lf 1958063) (lf 1958063)) (node (lf 46734747664404) (lf 107764488208452) (lf 46734747664404) (lf 46734747664404)) (lf 3178789)) (node (node (lf 99516071190675) (lf 1026922977675739194) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1103512761596231716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589668568) (lf 1080989263955099748)) (node (node (lf 119859250954395) (lf 128650914381896) (lf 119859250954395) (lf 119859250954395)) (node (lf 13624729795) (lf 5460866824533992112136) (lf 13624729795) (lf 13624729795)) (lf 15906726061) (lf 85769960620060))) (node (node (node (lf 1335443) (lf 1026919677798449204) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 8855464099248444571744) (lf 1515687) (lf 1515687)) (node (lf 130305886871693) (lf 101165136740374) (lf 130305886871693) (lf 130305886871693)) (lf 2056429)) (node (node (lf 385031) (lf 116560447045686) (lf 385031) (lf 385031)) (node (lf 11879686289) (lf 1130500273425743892) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 7969885257028256448574) (lf 48933972287513) (lf 48933972287513)) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 954868682172563520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 1130534359494672422) (lf 1531963) (lf 1531963)) (lf 15772442787) (lf 7084387477402337886232)) (node (node (lf 6375596059) (lf 1008918474770874444) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 792708306576998408) (lf 125908377182403) (lf 125908377182403)) (lf 132507192090855) (lf 1026906485001322524))) (node (node (node (lf 13221568645) (lf 8855392017465150701620) (lf 13221568645) (lf 13221568645)) (node (lf 15772115117) (lf 1103464381204840456) (lf 15772115117) (lf 15772115117)) (node (lf 7449731143) (lf 7969876235535350530084) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 5436219409) (lf 1053942376416755766) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1130494776001740822) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 999917870841004112) (lf 50033349713947) (lf 50033349713947)) (lf 3309935)) (node (node (lf 13745439023113) (lf 1008918473160097864) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 138001998348358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61029808136231) (lf 119856968712216)) (node (node (lf 123158188490904) (lf 8412697198885266473044) (lf 123158188490904) (lf 123158188490904)) (node (lf 113263053914246) (lf 882780299124572168) (lf 113263053914246) (lf 113263053914246)) (lf 16175194349) (lf 864785694508711980))) (node (node (node (lf 1630343) (lf 1008905280631341108) (lf 1630343) (lf 1630343)) (node (lf 11879686285) (lf 1103492968507588616) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 999900284157935664) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 12013723795) (lf 8265096210403906191418) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1130512368456482842) (lf 101716973625493) (lf 101716973625493)) (lf 6510338079) (lf 1053944576446644282)) (node (node (lf 14564139161) (lf 15704342600) (lf 14564139161) (lf 14564139161)) (node (lf 12953575609) (lf 1103500669115629636) (lf 12953575609) (lf 12953575609)) (lf 1892581) (lf 8412526031313100505116)) (node (node (lf 15369281699) (lf 1080980466855444564) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 7453151215494289850380) (lf 50032947060803) (lf 50032947060803)) (lf 2007251) (lf 8634058105779951190060)))) (node (node (node (node (lf 548875) (lf 8633913994989921583156) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 8634085152666482901082) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173398212802) (lf 891813891221798932) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 974903)) (node (node (lf 112711552868493) (lf 8633941017687197483062) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1130507969470382092) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 111063023091786) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 117110136283283) (lf 8855491099955487916090) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 138001058676774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6778806339) (lf 702645112806801432)) (node (node (lf 15944730714125) (lf 8486457149184428113996) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 828744803935240200) (lf 15235375299) (lf 15235375299)) (lf 15906676941) (lf 8634031075386093895708))) (node (node (node (lf 1089541) (lf 7822338320538517733428) (lf 1089541) (lf 1089541)) (node (lf 1515685) (lf 1080987063925211232) (lf 1515685) (lf 1515685)) (node (lf 129756131049612) (lf 7305793441184017317910) (lf 129756131049612) (lf 129756131049612)) (lf 140754267570412)) (node (node (lf 1433745) (lf 8855392018564662329398) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 1130507970007253012) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 999903577189777470) (lf 66526963769369) (lf 66526963769369)) (lf 3293511)) (node (node (lf 7822230220957885309060) (lf 8486484164185122619456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959832602) (lf 1103489672657010736) (lf 3959832602) (lf 3959832602)) (lf 6778798148) (lf 864774699392434200)) (node (node (lf 10537345169) (lf 8634112166567665778764) (lf 10537345169) (lf 10537345169)) (node (lf 125908377182341) (lf 891813890416492552) (lf 125908377182341) (lf 125908377182341)) (lf 131407411994799) (lf 1053928082765594652))) (node (node (node (lf 11074183301) (lf 125356405981236) (lf 11074183301) (lf 11074183301)) (node (lf 15772115107) (lf 1130493675550572552) (lf 15772115107) (lf 15772115107)) (node (lf 16040714443) (lf 972878685722574886) (lf 16040714443) (lf 16040714443)) (lf 3293443)) (node (node (lf 1187977) (lf 8412580091001303466042) (lf 1187977) (lf 1187977)) (node (lf 12282388643) (lf 1130512368188047382) (lf 12282388643) (lf 12282388643)) (lf 50033282596890) (lf 9060286475)) (node (node (lf 10268893333) (lf 112158239719496) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309487) (lf 134704671424600) (lf 105015911309487) (lf 105015911309487)) (lf 16040911047) (lf 128653061865496)) (node (node (lf 2617548835) (lf 8412724220483030745172) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8781541966586139164680) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17248952497) (lf 1026915279751938092))) (node (node (node (lf 9740205138888510980100) (lf 8855473082258443518004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1103500665089097736) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 882802289357127728) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 954865383637680186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1130534358689366042) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 123160269373646) (lf 1008922873824018516)) (node (node (lf 50031738724379) (lf 1080983764853276744) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526449) (lf 134703462613062) (lf 12953526449) (lf 12953526449)) (lf 1925227) (lf 6863008536317934354460)) (node (node (lf 11611185285) (lf 131956025983066) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 8781316788803793485836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023635) (lf 8634103141776224976940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633941016587685855284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1026940569861783642) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1071957876316946452) (lf 42336231399437) (lf 42336231399437)) (lf 8121139288)) (node (node (lf 112711552966797) (lf 12214403126) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491191824) (lf 137998105182220) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9002984002601856041108) (lf 122058139484240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326247)) (node (node (lf 99516071190661) (lf 954868679756546112) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526455) (lf 1103490771497566246) (lf 12953526455) (lf 12953526455)) (lf 15504023779) (lf 98966247473176)) (node (node (lf 1946320908) (lf 119860458373196) (lf 1946320908) (lf 1946320908)) (node (lf 55531042021443) (lf 7969732104954111623176) (lf 55531042021443) (lf 55531042021443)) (lf 1957999) (lf 131951865233436))) (node (node (node (lf 4630585349) (lf 8633995059783214399540) (lf 4630585349) (lf 4630585349)) (node (lf 1450121) (lf 1080989262948466788) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 972878684917268506) (lf 5436465227) (lf 5436465227)) (lf 7919616062)) (node (node (lf 1695919) (lf 12214796342) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 134700107169812) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123159866671256) (lf 891820483728162884) (lf 123159866671256) (lf 123159866671256)) (lf 3260747)) (node (node (lf 10256632915856606773254) (lf 8634085138372831739968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126004372998078618) (lf 134701986218032) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369789637) (lf 112160387203096)) (node (node (lf 15100780689) (lf 1080976068808933452) (lf 15100780689) (lf 15100780689)) (node (lf 1026937276495052932) (lf 1071957875511640072) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1080995317913600174) (lf 810742498980167724))) (node (node (node (lf 1105927) (lf 8265123228703135580212) (lf 1105927) (lf 1105927)) (node (lf 128655344107682) (lf 1130500272620437512) (lf 128655344107682) (lf 128655344107682)) (node (lf 1071978770998051014) (lf 7305793449980110340134) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3211529)) (node (node (lf 1543675923) (lf 1026922976333332538) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1130525562327777302) (lf 1482805) (lf 1482805)) (lf 1126021967331868874) (lf 1026906486007955484)) (node (node (lf 101715094462601) (lf 1026937269984591944) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935550638) (lf 1130511271360757822) (lf 105565935550638) (lf 105565935550638)) (lf 131407143526599) (lf 981868289704280088)) (node (node (lf 1859747) (lf 8634103163766457532500) (lf 1859747) (lf 1859747)) (node (lf 48933703852103) (lf 5682263784414951669772) (lf 48933703852103) (lf 48933703852103)) (lf 974899) (lf 116559775957036))) (node (node (node (lf 106507) (lf 837769591081353270) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1103512759717183496) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1071953475720052784) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 46732801122323) (lf 12483231802) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 1103489671851704356) (lf 34638307581975) (lf 34638307581975)) (lf 53332622901328) (lf 15704580202)) (node (node (lf 85232590831888008332066826) (lf 1053965465221333064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1130534361642156102) (lf 1597507) (lf 1597507)) (lf 7382851658) (lf 7084387479601361141788)) (node (node (lf 15369281669) (lf 131956428636256) (lf 15369281669) (lf 15369281669)) (node (lf 129206509478091) (lf 909828289194442764) (lf 129206509478091) (lf 129206509478091)) (lf 2056371) (lf 1053936878858616876)))) (node (node (node (node (lf 1597573) (lf 954862082686779444) (lf 1597573) (lf 1597573)) (node (lf 12416589991) (lf 8855491117547673960538) (lf 12416589991) (lf 12416589991)) (node (lf 42336164282380) (lf 828759098526138390) (lf 42336164282380) (lf 42336164282380)) (lf 2056427)) (node (node (lf 918828892453732493) (lf 112162400469046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953460911) (lf 1103472078591655956) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 882809985938522174) (lf 53332287332425) (lf 53332287332425)) (lf 3309873)) (node (node (lf 117108525670533) (lf 918839885153534016) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703129) (lf 137999850012710) (lf 106115288703129) (lf 106115288703129)) (lf 15772475619) (lf 7084369463003828371480)) (node (node (lf 10537312397) (lf 13691191372) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 747672310303211528) (lf 55531042086981) (lf 55531042086981)) (lf 7449960551) (lf 8855419025868775440412))) (node (node (node (lf 2483200005) (lf 8265096207105371308084) (lf 2483200005) (lf 2483200005)) (node (lf 12550791341) (lf 1103458883646619656) (lf 12550791341) (lf 12550791341)) (node (lf 5302214727) (lf 999900283352629284) (lf 5302214727) (lf 5302214727)) (lf 17248821441)) (node (node (lf 3288473613) (lf 8855446061760190873654) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1130534358286712852) (lf 3557187603) (lf 3557187603)) (node (lf 123159866671256) (lf 8191327254005001420868) (lf 123159866671256) (lf 123159866671256)) (lf 3244369)) (node (node (lf 819738705199775878) (lf 1053947873974894656) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362592311) (lf 1130534360165761072) (lf 4362592311) (lf 4362592311)) (lf 9003074083391570215076) (lf 8412670144302153367576)) (node (node (lf 15101075609) (lf 126458065109076) (lf 15101075609) (lf 15101075609)) (node (lf 12027628456416746422278) (lf 7969849198544423469064) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 62129856716849) (lf 819749698234925100))) (node (node (node (lf 581639) (lf 981883682867068980) (lf 581639) (lf 581639)) (node (lf 3221594148) (lf 1103489669972656136) (lf 3221594148) (lf 3221594148)) (node (lf 62128917192777) (lf 7969885243834116915238) (lf 62128917192777) (lf 62128917192777)) (lf 3178765)) (node (node (lf 10403094675) (lf 8486421110491804434490) (lf 10403094675) (lf 10403094675)) (node (lf 29140413874196) (lf 1130500273828397082) (lf 29140413874196) (lf 29140413874196)) (lf 9224371956382669815962) (lf 1026919680147488820)) (node (node (lf 14563877013) (lf 116556286296136) (lf 14563877013) (lf 14563877013)) (node (lf 532542) (lf 1130522266477199422) (lf 532542) (lf 532542)) (lf 135805726941351) (lf 1053925883742339096)) (node (node (lf 10773132750418740527108) (lf 8855473099850629562452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 828743704692031500) (lf 44535120437257) (lf 44535120437257)) (lf 64877763379250) (lf 123156845821996))) (node (node (node (lf 42334217707533) (lf 8412553067204515938358) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243183) (lf 1130485979237498892) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 999903583229689918) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 46732801155093) (lf 8855419042361449857082) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 134701180911652) (lf 101717107859607) (lf 101717107859607)) (lf 141302345490649) (lf 119854821228555)) (node (node (lf 120409073885339) (lf 1080989262411497544) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 134704670638160) (lf 13356277955) (lf 13356277955)) (lf 9224444023324234498250) (lf 8855274910680699322396)) (node (node (lf 125906229436549) (lf 15301804132) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 7969849200743446724620) (lf 120410416439491) (lf 120410416439491)) (lf 9224480056518695862450) (lf 7822239241346715402292))))) (node (node (node (node (node (lf 548869) (lf 7822257255745224917044) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 15704457322) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576194228418) (lf 828759098391920660) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 991351)) (node (node (lf 112709673787525) (lf 7527136373262611120182) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 1130494775330652172) (lf 12819226791) (lf 12819226791)) (node (lf 48384216432660) (lf 972885284000301124) (lf 48384216432660) (lf 48384216432660)) (lf 3195173)) (node (node (lf 117108257235091) (lf 8634112156672061128762) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 1130534359360454692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859683) (lf 1053968765702455398)) (node (node (lf 981886983818403986) (lf 131949449314376) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161600707) (lf 828739306377019400) (lf 14161600707) (lf 14161600707)) (lf 16175177957) (lf 8412634117704157593628))) (node (node (node (lf 1597587) (lf 1035926877187407924) (lf 1597587) (lf 1597587)) (node (lf 1368201) (lf 1026943868396666976) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 972878684648833046) (lf 130305886822541) (lf 130305886822541)) (lf 2105589)) (node (node (lf 647215) (lf 8043735279319965663286) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 134702523645972) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865689) (lf 8191246185913173721150) (lf 66526426865689) (lf 66526426865689)) (lf 3162439)) (node (node (lf 7822230220957885309074) (lf 128655746220096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4161232946) (lf 134702523875376) (lf 4161232946) (lf 4161232946)) (lf 8634112179769926238370) (lf 8633913979596758794264)) (node (node (lf 4228112407) (lf 8486529206778466173004) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 7969786148149640167432) (lf 125908377247941) (lf 125908377247941)) (lf 132507192090831) (lf 8634112140179386712092))) (node (node (node (lf 10000375941) (lf 954862085102796852) (lf 10000375941) (lf 10000375941)) (node (lf 12550791331) (lf 1130485978969063432) (lf 12550791331) (lf 12550791331)) (node (lf 7449862223) (lf 7969885242734605287460) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 9731940489) (lf 1080963974181027894) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 1130500273559961622) (lf 12148170915) (lf 12148170915)) (lf 51683154083914) (lf 3252619)) (node (node (lf 48929945346069) (lf 1026932871938015304) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405495) (lf 138002266783818) (lf 106115691405495) (lf 106115691405495)) (lf 16040911075) (lf 123155503644696)) (node (node (lf 123158188490896) (lf 8634058127770183745620) (lf 123158188490896) (lf 123158188490896)) (node (lf 1035941177349128326) (lf 7969876220142187741192) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17248952559) (lf 954857684640268332))) (node (node (node (lf 40133852209157) (lf 8634103146174271488052) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185293) (lf 1130514566271811592) (lf 11611185293) (lf 11611185293)) (node (lf 6107603027) (lf 1071957878195994672) (lf 6107603027) (lf 6107603027)) (lf 3162383)) (node (node (lf 14161207443) (lf 8412670162993851039802) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 1130514567479771162) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025195727) (lf 1053944574500093963)) (node (node (lf 7969822186296669536392) (lf 16107044936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744825) (lf 1130525565414785092) (lf 141300197744825) (lf 141300197744825)) (lf 1974503) (lf 8633886960198017777692)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 666609716033650700) (lf 58829979623499) (lf 58829979623499)) (lf 2007219) (lf 981879284820557868)))) (node (node (node (node (lf 286739) (lf 8855274923874838855732) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 1008926171352268890) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 101165002522644) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 95118293049477) (lf 8855301946572114755638) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 1130512367516958732) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 972888582535184458) (lf 119311307415701) (lf 119311307415701)) (lf 3227943)) (node (node (lf 86321931657349) (lf 1053944575440011322) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719541) (lf 1130507971215212582) (lf 106115288719541) (lf 106115288719541)) (lf 7181492323) (lf 94568200896536)) (node (node (lf 1946370068) (lf 8634031101774372962380) (lf 1946370068) (lf 1946370068)) (node (lf 8338874188302428700867) (lf 7231799291609604079624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676909) (lf 954848890963263516))) (node (node (node (lf 872488965) (lf 112162266251316) (lf 872488965) (lf 872488965)) (node (lf 1351817) (lf 8855473108646722584676) (lf 1351817) (lf 1351817)) (node (lf 1062962225558880396) (lf 882787995705966614) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7449862207)) (node (node (lf 1695889) (lf 954863184614424630) (lf 1695889) (lf 1695889)) (node (lf 16174817457) (lf 1103490770289606676) (lf 16174817457) (lf 16174817457)) (node (lf 66526426767385) (lf 1071961172301447230) (lf 66526426767385) (lf 66526426767385)) (lf 3342663)) (node (node (lf 30238650343447) (lf 8634058116775067467840) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325107) (lf 1103490772168654896) (lf 12819325107) (lf 12819325107)) (lf 6778798116) (lf 10201137176)) (node (node (lf 12953297049) (lf 1035940072535146572) (lf 12953297049) (lf 12953297049)) (node (lf 1026937276964839618) (lf 101164197216264) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1080995317913796814) (lf 1080949680529866780))) (node (node (node (lf 13221666949) (lf 128654940913716) (lf 13221666949) (lf 13221666949)) (node (lf 102266259734690) (lf 1103473177297993736) (lf 102266259734690) (lf 102266259734690)) (node (lf 14966972615) (lf 999900283486847014) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 11879456905) (lf 8633941019886220738618) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1130514567211335702) (lf 12282388627) (lf 12282388627)) (lf 122610245066907) (lf 810733703893778460)) (node (node (lf 10268893321) (lf 14227767368) (lf 10268893321) (lf 10268893321)) (node (lf 864796144299327662) (lf 138003206307928) (lf 864796144299327662) (lf 864796144299327662)) (lf 16040911015) (lf 131951596797976)) (node (node (lf 1351843) (lf 8634085149367948017748) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 972852292208951304) (lf 44535120453701) (lf 44535120453701)) (lf 1153054011731837104) (lf 94566053642284))) (node (node (node (lf 9740205143287027277830) (lf 1035926878395613236) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 1130522262853320712) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7969876242132420296752) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1103473179177041956) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15034212558) (lf 1026937272333533268)) (node (node (lf 50029859659795) (lf 119854821228616) (lf 50029859659795) (lf 50029859659795)) (node (lf 17248559289) (lf 138001997496390) (lf 17248559289) (lf 17248559289)) (lf 61030076801099) (lf 7084369465202851627036)) (node (node (lf 15369347237) (lf 14630715482) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 828759097855049740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023603) (lf 1026915281094344748)))) (node (node (node (node (lf 1106053) (lf 8855301945472603127860) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8634112174264247173210) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7969849205141493235732) (lf 44535388872717) (lf 44535388872717)) (lf 991350)) (node (node (lf 774704907479523460) (lf 1008906378532159542) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11216124835161333678096) (lf 1130525561656688652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098995421161226388) (lf 999917876880851032) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178801)) (node (node (lf 117108257235077) (lf 12885491776) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719513) (lf 1130512369261789222) (lf 106115288719513) (lf 106115288719513)) (lf 15772459235) (lf 8633886957998994522136)) (node (node (lf 10537361557) (lf 123158993305676) (lf 10537361557) (lf 10537361557)) (node (lf 46734412161093) (lf 828753600028393480) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929895) (lf 10469965852))) (node (node (node (lf 1409392645) (lf 918833288083767348) (lf 1409392645) (lf 1409392645)) (node (lf 1515657) (lf 1053968764695822438) (lf 1515657) (lf 1515657)) (node (lf 5436465223) (lf 999900282681540634) (lf 5436465223) (lf 5436465223)) (lf 7382745150)) (node (node (lf 113261375783046) (lf 8265123229802647207990) (lf 113261375783046) (lf 113261375783046)) (node (lf 1466419) (lf 1130522263658627092) (lf 1466419) (lf 1466419)) (node (lf 123159866671256) (lf 7969885260326791331908) (lf 123159866671256) (lf 123159866671256)) (lf 3342667)) (node (node (lf 100615582834835) (lf 1008911877701107776) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 138000521101360) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 918817894920978456)) (node (node (lf 15101075613) (lf 119860995244116) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172895966150788) (lf 7231979435594699227144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080995317645164718) (lf 100067101294636))) (node (node (node (lf 73735) (lf 8412697181293080428596) (lf 73735) (lf 73735)) (node (lf 128655344124066) (lf 134702523547656) (lf 128655344124066) (lf 128655344124066)) (node (lf 53331750395977) (lf 882796791798988838) (lf 53331750395977) (lf 53331750395977)) (lf 3227913)) (node (node (lf 1812111379) (lf 1053944574500208698) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 1130534358420930582) (lf 29140480991253) (lf 29140480991253)) (lf 1126021967331868826) (lf 1053928083772227612)) (node (node (lf 119309428007063) (lf 1035944469373550664) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015844192430) (lf 1130512370872401982) (lf 105015844192430) (lf 105015844192430)) (lf 131407143526567) (lf 8634085116382599184408)) (node (node (lf 1351717) (lf 8855464092651374805076) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 6051198665889813790732) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 8265096202707324796972))) (node (node (node (lf 221195) (lf 7527109351664846848054) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1130534357481406472) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8781623053369664536624) (lf 1744981) (lf 1744981)) (lf 3293463)) (node (node (lf 29139004497941) (lf 8412697184591615311930) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 1103490771363348516) (lf 105015777091751) (lf 105015777091751)) (lf 6510329944) (lf 1106040)) (node (node (lf 85232590957989897410068490) (lf 1080987063388209224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 138002265931850) (lf 4765294659) (lf 4765294659)) (lf 7181451338) (lf 8264979100320919928860)) (node (node (lf 99517413499013) (lf 15033368672) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 101164465651724) (lf 120410282221763) (lf 120410282221763)) (lf 1859795) (lf 1080958476622889004)))) (node (node (node (node (lf 1204359) (lf 12080185396) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 1053962167626055770) (lf 11879637129) (lf 11879637129)) (node (lf 43985633050636) (lf 855785094336987158) (lf 43985633050636) (lf 43985633050636)) (lf 2056411)) (node (node (lf 918828892453707908) (lf 8043699250522946633782) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686383) (lf 1103473178103300116) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 7969876249829001691198) (lf 66526963769429) (lf 66526963769429)) (lf 3326257)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 1130522264866586662) (lf 12416622745) (lf 12416622745)) (lf 15504007363) (lf 7822239225953552613400)) (node (node (lf 86321998758028) (lf 8634058123372137234508) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042021381) (lf 7969741112153366380552) (lf 55531042021381) (lf 55531042021381)) (lf 7449960527) (lf 8412724189696705167388))) (node (node (node (lf 9463472261) (lf 8412670159695316156468) (lf 9463472261) (lf 9463472261)) (node (lf 15772016813) (lf 1130480481410842632) (lf 15772016813) (lf 15772016813)) (node (lf 6375989323) (lf 1071957877390688292) (lf 6375989323) (lf 6375989323)) (lf 141303352131776)) (node (node (lf 5435957261) (lf 1008906380142968886) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1130488178931875862) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 8781623064364780814404) (lf 1794139) (lf 1794139)) (lf 3342673)) (node (node (lf 100065759912070) (lf 1080969471739166784) (lf 100065759912070) (lf 100065759912070)) (node (lf 4228341815) (lf 138001461477438) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 8634031073187070640152)) (node (node (lf 15101075601) (lf 128657088397396) (lf 15101075601) (lf 15101075601)) (node (lf 98531217785703672605851654) (lf 8191210127429340741640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584202832) (lf 8633913990591875072044))) (node (node (node (lf 1122439) (lf 8412724202890844700724) (lf 1122439) (lf 1122439)) (node (lf 3020193804) (lf 1130511267736879112) (lf 3020193804) (lf 3020193804)) (node (lf 101553310987325458780586000) (lf 972868784883367974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195149)) (node (node (lf 12013707411) (lf 8633995063081749282874) (lf 12013707411) (lf 12013707411)) (node (lf 3557064724) (lf 138001058578458) (lf 3557064724) (lf 3557064724)) (lf 1826911) (lf 1053941277911760948)) (node (node (lf 119309428007061) (lf 14630469704) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362584112) (lf 1130525565012131902) (lf 4362584112) (lf 4362584112)) (lf 135805189808295) (lf 1080947481506611224)) (node (node (lf 10773348923200854310916) (lf 1035944470581657684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 7010429357724455305228) (lf 48933166948361) (lf 48933166948361)) (lf 2023669) (lf 128654404042796))) (node (node (node (lf 42334217805837) (lf 8633913996089433210934) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 1130488178260787212) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547396) (lf 1071961177267748926) (lf 48384216547396) (lf 48384216547396)) (lf 3277083)) (node (node (lf 46732801187861) (lf 8412724206189379584058) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 1103500666968145956) (lf 105015642841255) (lf 105015642841255)) (lf 15101321433) (lf 123153356161031)) (node (node (lf 120409073868947) (lf 125352379449416) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 138003608223824) (lf 13624713411) (lf 13624713411)) (lf 16175177963) (lf 837755300651417628)) (node (node (lf 8412526040113556504708) (lf 128658296356966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509461699) (lf 7969876222341210996748) (lf 129206509461699) (lf 129206509461699)) (lf 2007269) (lf 8043600170231632674868))))))
set_option maxRecDepth 524288 in
private def p27522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35dc3e14ddd84660c223e1cddd0bea17a47088ae10f860a8c44682331c111f0e7088ae11bba17d42f4861d06760cfc3e187bb062a3822709c33f0f75223619f861d06762232708c2331abe37742fa85e90c3a0c1c70882a31c261eea708c5f50bd20c1c6ee861d1c222234709c33f167d38466ee833b167d37762fa85e90c3a18843df82a3119e35dc7028d5f04660c1c70942c1858235dc6ee42c19bba0b047088e049c2f0cf443f4e118bea17a430e86211abe08cc183887f1c2e38444674e178c3a1884372861f11f6189414e82af055a24340c28d8b016e06dc48084e116a2112c2168b4b08b6237a6eecddd1c2b09646ff4e1390fe384619e8b3e9bbb2b741608ddd15c2187431082590c3e384405680b51c262b6412d8a7f04aa0a1400d8aed012e18bc57584ed1c2a243414781b7119d385631186250b9d384e30e862104b2382a708c6210c3a383e12c82529c1b16ec2d84dff8c3a18846ff4e0b839e09526ffc255004a350a2f0c1cb04a90b062fa85e90c3a0cac19b832d05820afc15d8e0b1abe0cec70685e1043237fc186888c8bc3357c2f0861f0bea17a430e8621060e200c17480dd031138362fa85e90c3a38346ff8d17060e200a706c5e10bea187440a888d06220b9a705c2590c3e1874310825504a600a40e880b504da09ec142840d15b62b745768ae700b6081403c84410d261b043368ae9018a0d0c0544e0984420c12703c22d15bd38161198ade9c03187c3108e009c07187c310802f00622a345568e0181ba066c0c34dff862a0c6c4014dfd84fa36aa194c2bf067e0ca26a9c0c91aa537ee15d83289bf3119c2ee4cef99de29226fbc28d1b5537d62a685b89be718746f64df188a613b26f7c0c71b8537b62dc85670b6937ae15d82d89b1b0a0c310861d04a6095c12c81cb1b1937a61ac82969bcf1b1c3474de5828a04c26f1c0c1017a28fa32bc6c70cad374e02d8dd28c930164054866b0c9219cc09a4de1818a02a26efc37f0861377612c8d6a9bb702d42064dd98c42375e14183529bab0c641a84d0f8082343a6e9c03100d1374658c854516d5373e365865e9ab7356c1494dcd8c3e187456d8ae70a8a34645724d959b2a1a3a6e5c44f1b41372605480831b8f199c364865c9b8b02f412d82929b8700fc04b49078c4218742cc89068f53188430f8a19121205b43d44da980c236a46e0c03f0082067a321c02f0c9e01b410386530026190c35383be9b2711042228b6a8ca31abc05486510cdd193e34586930c86193c32986ad1b2536fe33580a89b7b02a4333866b0c86192432986ab1b27364c0364dbb8d8e1aaa6dcc26704a536de03082f9027d36d602d805d162d36ce1038db18396095a6d7c0c3166d36b61bd83c29b57360c6ab86210c3a17d42f4828304a6099c1a9835704ae0c5400d802101920c2411c8da9829e01ca6d3c02504ad369614182569b472ccc68c8b309b43187c2784d9f9a322dca6c1cd831ad53676034800302610a56062843b0529366e04082911b33197c36586989b2f19cc6cac6c70cd50a5605485bd0cda0a5434ec64f0d39364e00383be9b2303140608a6a9aaf0a1c6c74d53833a354a361c0690152355c329467f8d8619fa6c7c6210c3a074412b4d71850635c45a94d8d84de016c31080a91aba19ac1ac864906a21a3c17882049adb35b43454d8b833235ca6c4c6c90d15361e365867a9b071894310861d04d60a0c6c14d8584d6360e0e782569afb187c30e8d1908462dd45b48b8106ee0f3c6be8b831b03112c2784d7f8d921a9a6bec43700ba06946bdc0a90cd6192435583bc9af31b2c3344d778c4209f46bac36906a535ce310861f030935c6310836506a535be06d81388ce304c403486711adb1b243294d6b8c4218746b04d69816a13c26b3c64f0d25359628585709ac71a4c054864f0cd9357e310861f1abd358614182529abf038c0c44d5d8522356e0548d598d2e355e36486669aab187c30e80c505221a5c3218667015210d421b8d4e9aa7011c04b4d518c3e1874221843f1a9f2dd468c8b7a9a9b02b41ab4d4b891e04a26a4c49b0c29351e30586329a8b07cc68b4d438c42187c0c44d41889e13c269fc6070c6534f625486149a77022c2184d3982da063a69bc6070c6934ce3018d329a6b126c27b4d3385860ba2698c0b509dd34be30686349a5b1804162811905d10ace310833505a20942150c2b3054202da695c5c50c5934a6141824e9a4f0a041284d258b1a0e9c2144d238b060fec2144d218032009c1d84d1f866a34760e78d1b8506094268cc449070a103268bc60306360b9a68ac68b0d921a5a689c0af0385344603283c49a1f017c066815900e519d636186749a1b0f1c685c5490aa217f2684c2c505cd341e059802a9a0b019422483c49a07112c2064d0182ca12f267fc0cd029e070267ec453016d33ee21a846299f3138427c4cf7819a017c0b1807299eb034415a4cf38d4e1b2435c4cf184fe16da677ca67098629ca676c1c1038633ae31e862c99d301941be83c699cf07f40f4802a8c331824256861899cb0f9c2634ce3850a094a670c1d1049d337e2f985e519bb16443164cdb87ce133266cc6070c2d335e075818299ab27d424f89c099a7182430c4cd188de11c40154ccf851e170a666c2bf06720c9a665c1d10502085a664c28f04b9331e22c845d1349) (q (ReplayFast.packedGroup 6 0x39245aa47a782de33cc5b08b670c42393c3d38e1f04e609dc1a98b0b06c62c323d3c61f0c3a188412b80290816103c12982590bd234642f88561088e069403b80570c46189405486670d92197435c8e3d1bfa384404a85cf09c21e9c3d48463163a15145b747a78c3a16642cd890702da1e9a5b0cd7116c133ce67980b504da09ec71380c11b5d389e0b7861d0c3e2d9c68c840d06fe111c0d2807700ae02a433386c90ca618bc02b8b751c4e2da2679ce4f153633ca727c0c10176030c59b8e11152933ce0b783371c3e2d9c22381a500ee015c05486670d9219743178cf29c7b00bc0424dfd952a2a1c54783d71afb15146de4cf380ee187c30e862104a6095c12c8029039e102c583840f1afa00cc0428a9896cf130c5b38dfd098605bc6794b6782de130c5bd8447034a01dc7278b671c79393e06080bb166638445484dfd9bfa2d62726c5430a82177271ec0570c3a188454d82571632008401481cb04ee358c29f83c71ba133ce3178b7a96cf02cc0b784c316f6111c0d2807700ae18743108a9b04ae2c6401281cb039e09dc57d80a90066199c33586c90d8e194c3478069040a050c178813906ae38cc17a8b5882df187c30e8e3d02de34642268409081a2dcc207837506fe2d9c01a83d316fe01dc02b80c3086e33cc136828b16be068c7164cf3886e030c30e85b50b7216ec29f846119e6392a0b7c28502de37ca715c43500ae0dec7154e4b80ae38ae1eb83be82df38f45bc8b7f08a22dcc1bd83d71c5605bc5af4e4386c62d42320cd77167105be310835316fe030c03b80570c3a2a6c12b8b210396073c581803300da194c3648641002a05bc7214e2b9c7a11445b983d7086a030c03b81a300ae18743108a9b04ae2c840e782751c562c0a545c0c101762a2a724c3d31b7938f61428e3d0986069403b861d1c9216d471f861d0c422d645bb8353018610e454d825316320aa46c68b329c9301dc30e8621086611345ac8b7706a6030c54d8253163236341518b329c8f050c09d4e3d8986069403b8e3f0c3a18845bb84391536095c71b81cb1c79391601080b104ad390e5bf843500ee187431082531b1a0a8c59c4e41819202da71fc6210c3a0a1412b80290c3e11342064e3d80ae18745b58b7716321144061843904ea16e471dc53f1ac538e614280b69c6f015c30e862116ee2a6c14280c304ae0f5c58c81cf04ea2bec715c0a9006638aa71acb7b0c5e2de2337c66f015138ce56a84c3159d38c636386469a9f187c30e8d4e9c5f187c30e8b5716be34642618b589c5b02a4715c6670d92194c0364e29828a04ca713c03507a601b26dec0571b79389668c8b789b27364c5ba843d16f5388e33380a89ab3356414b4e218a9a2cc270fce1f04ee09e45874e1f964a09d45b04d9f9b3e2de2179c2f30bb9358e6b182069a2b082468a82969c3708cc5a84879867a21e2465c33d1c35222630f862111120cfc4654d9d80ae367270ec6570d350f161be83c480df015c0374e0189e613aa6cec03300d135466d48b068cef00bc0188a871c022a82338c54f0b71196602b86590d821a4c102800f000a19c232cc0570cb219dc6ce4447888e35426cacd950411386e30f8621067621ea70ccb2b05ea2b1a6bcc015015235e43224da9839e36a270bc06102751a8e0d180770d45384e35286ae9c231874310826504a5382613f85c90b691a8e1a281730d461b043404df79b8e02a26d8c669015136a630e862104c609526c7c6570cc12b2e13d82569537187431087c2919f1a94332488d8c0e34f23e1c1d10502095a375c467094e1202336c66d01511b965708d5f15950b066af8ade81f70aec16d40f185821f0c6fb80fb01e11b8e2b385b88d332cfc11b8a5a81f703ec595861f0c3a18840c481851b16009406e818b151a2ab403a80bd006e020432f86cb0d32095c136828505262d842de8b5a81f7357c31186250dd61b8c07d86e506e6362c3dfc22d04d51b8e2fa85e90dc51bae2fa85e9052a1b8e186820f1b1d0a561ac861d0c420a52078cdf70c3a188457086eb01e20d6414ac88d1c2d03c63e18df715c21bac0788add05820a041428adb15da016c3df82710c3a0cfc1a186e3052a2ba2372c61d0c421b92375c0f10f8637dc57082c10bea17a41078adb060a016c18a828515da2b74138861d0f7e0cec1a18ae90dd60a523dfcaed15ba188c312861d0c422ba42e785bd12191c9e15d832c81e3363c0788ada8dcf0c541b946e5911a233a07dc61d0c42384c3df40f18f8637dc311820101e20d641b9831506421f0c56e8df715c209c416080fb1b621a2c364869705220314574464d95da18bc57540fb81f637dc19f8ae081f737dc570861d0c421b9443f82f5157e369c09c40f195b6016c3e18add1bee2b8413882c10c3e189430e86211b5223ec3df86e7119e0cf443f8db115be1a4c18883190d822034393864d04ae00a40e581cf04d603240e0819d012a2a6c20588df01f603c457383e5002936a66fb8e0915b61f0c56e8ae1058217d42f4888d060a0c6470880b9018207046d48a489c2322341788271067638426d8c05b0c3a18846d84e1180b618743108e109b6336c41024e0995b62b842fa85e90c3a188455f830d05ea223443f4df78f8638246fb8adc9c230a4434d82570d8e072c34782049c1337f430e86211a87369c6a147c38582) (ReplayFast.packedGroup 6 0x1974359845f000e1874310854304a62a3412c84130109233e219801101ae01dc02b861f0c3a068c4678e1f015219a436586b311ba34646a88909150f18bc5bc83eb0a86104c54b49098022015c06b88cf086601dc0d18e1f0152237446f866b0d8e1a3c059837500260f2429f820691bf2c843178b2491bb2dcc3178b74919f068c21980b500ee1874310844d08a22dac58b82750152199c33486c90d96197435986a987820fac003854304a62a3c12c80848783104c2a18a8e802301dc02b843707ae00445788e1f0d522d7c0d280a90cd61b1c35583c08d5300445788e1f086e01dc02b861f0c3a068c05480d10d52103401187a984f602da354c66b0d8e1aac33486cb0d660eec21b80d700ee1aa47258d511ba215141f586af8826150c54346a986f638d21e0c3bb077a0f041ba837b02d637445bd401187ae10dc03b805700222d7c58781a50d522d8470f8545015219ac36386ab07811aa605a843701ae01dc30e844d16b20dec33885c91c5519c635486cb0d66117e1f5841305e7150c5464011886e0eec03b805703460bcc70f8455015219ac36386ab0cd21b2c33d86670d921ae432981a3015e0f5c21b80d700ee015c30f861d077a0dd40038011081601ac0ba840f0286062c22f84f303850bce22681a3016a0f5c21b807700ae187431082f3015209d471b837b0a86094c1de8a8704b21abc20988cf1c790bce02b866b0d8e1aac17983bc8b9314fc2e485b085e7068c03b837b1c6d035e1798b5501ad04ce0548d97026505be02b861d0c420a2c1a983570b6a16e41ac82f10b7614fc2a68e211a2a2c5a06bc16f0c3e035c27845418152199c33586c90d8e194c355806b000e0ef20b8c0a90cce19ac36486c70ca61aac33883bc82d7187c30e840c81af0bcc0b7844f01ae2d5c6d580b50c420bcc0b7844f0f52035e17980d716b636ac05a862105e6035c5ad835306c62d2a06bca9b02de114c311862502d6173c1798b610896113c21980b50be217a430e86210ac2094c12c80d702e21aec2a2854116151aee31089071211035e35d807700ae035c59985bd1ab51aee1398277161505ae54d82f302de114c5b0844b089e02d42f885e90ac205ac46e86bb0a860bcc6bb8a8c8d77189403d8413085a1aea46ec61d0c4237445ac8253120e0d4c15489088d77187431088df0b3a23720b5c16f086601dc0b8816d163e1aec2a182f302de114c5b0844b086605ac5434b1f85e605bc2298b61089610cc58c816b84ee05aa35dc02f0826020c32f86cb0d760f92589c44f16dd0bce1798af98176030c0608b37152b150c54a4af18c3a3822144c61d05111a2e0d180770d152a0e02b8671800e01b2144c2890ce11a162298b8087cb187c1eb8e0108bd0bce0b782f30c3e3602179c16f0f4e36cc54d8daf02de187c17983e51a822daa1f2c16f034601dc32084c507c9190630f8d41162d0f9613c80570152187c6b4861f0c3a1884129825704b2072c0e78d410cd61b1c34786670d921a1413c805715f200cc0ee8207040a0ae472642f384f201dc0d18057015219ac363868f0cce1b24329861d0c420eec06b8b191ba2081c10481cb000a0bc417a825700d22b3c05882f281af01dc02b80a90c3e0dec1f28d690cd21b2c32286670d921a14329807700ae1874310825304ae096400d80250396073c5788033002a01a40ee806d01ae050c16a83d907a62a8458f8d4b16250f9602b861f0c3a18842a284f1016a095c0e58d6282d701dc02b80a902de1874310827b1b52150c129825704b2072c0b58dcb16d619a436586450cce1b2432e807700ae2be4547803307c905ae03b8057015219a436586450cce1b2432e8a830066190458c8a8706f605aa320c0570c812a0e33486cb0c8a199c364865d00ee015c57d8a8306f600bc0b5c16b010136be0b787a71b5e36ce6e58d929b5f2a6c19b8e1f034601dc02b861f0152199c36486531b5e35045ba4daf9b5e0f5c5c04daf80ae187c30e862100da00bc01984f115322c1c05a8db89aa319ac363868f0cce1b243298a9b164a0cdc70f80570c3a18846a8827b039a367412b82050286008401282f105ea04e456b4d7185ea19626b5cd6b16d610d45b74d6b887a10dc5bb4cf384e209d45854b678c3a0a146fa490d80ae18743108b17050a36ca3d3c61f08a613c2345c0d905ea1922320c5451ac5150631186250c3a18842de85cf0b3a2432179c143027d05be0b787a71706187430f82f31a322dcc222807715362c8413b85450c8215045af81a30d1519063d386408d171a2c30e861f1a3236f45b9468b8c3a187c68c8b7307ae2dfa179c7a705e619060608e1b1671150e13d8e1085e71e9c5bc82f316be1e9c6d5862104fa390c1a9454180ae18743108a9b050635ac590825706ae0d4c12c827703960bc41ac82050d161b2434b82910c810bce54d87a7164205bc5c1844100ee068c02b8279015213145b38b3905e616f45bf42f384f202a433586c70d1e18743108d5b04b209540e58d63040a150c2a082f296cf19a436586450cce1b2432e87a700ee015c30e862104f638441298257152e09640e5802f07cb38f404083e502d705ac00a4b558182030c5ad8d77166d1ea65ab835306c62d123d3ca9b02de33cc5b08b67088e069403b861f0c3a1e9c05a826d050609ec2068e2f161e2cac1bf85450182))) (q (q (ReplayFast.packedGroup 6 0x2ba213cc221000609e432683e50682387c2f0464d816a372c32845e1816a187c30e8621088e1782321c05715ae2af41f48b248bc3030c21980b50006015c30f861d0c422b9468c8ae71b52150c129807915b229fc12c80a90066104c6e3808484f30d0413c85c98c4202d430e8d4287d30bd46f243c59b162a6213cc22100062bb413c83d7018610cc56d85450006015c2a1864314fd0dd6001864c8683000c30f862104fe2be41a08ae116b6062400f87a700061b94570861f0c42062406e8aad028a380c02b8433089a11445ac8b5706f619c21a0caf106ea2be4001861f0c4210cc226845307ca17241e28ae916ee357c0c4807915a6034c477834107d11726228827f0ca10fa619f8648878b2a6c226827f0bc209fc30f861d0c42111c001845307ca10cc57c827f0c3a2b6c13a85c907890dd657c827f0006187c310837515c22d6c0c4801f0f4e000c3728ae10c3e18840c480dd155a051470180f100ae10cc226845116b20fa45ab48898312007c3d3c0d1016d1ace0a2806886eb2a6c1ba43e987d219c61eb867100d519ee6bf86528c83000c30f861d0c42111c570437595e219ec13f8003089a114c22886410ca217841f2827506e919ee05d80c315290dd603c843304fe015c1ba46518006187c30e8621088e2b92320c0030c3e1874310844715b51786001861f0c3a188457384479b4e06221f2c1a703562b546af8aea878b015c03c86511c55000e57c80028513232c44440038512000a008c3190609000e00880030c3e18745c0844508822dbc68c8b768513004406bc4331c7e2d9c6b54011802236ac54d800316b619ec22380d7164a190447c40d78cf6000c2f0807700ae111c70f80a90cce1b2434b828901ae0f9435780b1016a14fc359861f0c3a18842ce859b078a23ea359c3cb16e91abe05486670d921a5c30e86210782358c17881cb1196095412c829087cb0a2430e862107c919ee00184470022035c33d46a984aa09646ad43e584ae0f94129467b8bd217c41dd85610c3e188c312861d163a173c5c0854511ba28622f0c1a316b5111e14480030c3a188458e8b5b04ea0a1412b825303460f960e58259119d0a260088b370007000c21b843b086a2a1c3d38d4e82df187c30e8da2800700446d58a9b11be187c223816f1c3e0a2400886230c4a173c06b807700ae1874310800316c22c3c2de86a90a7e356c6b182590bc1000e0b78e1f00ee015c05486670d921a5c14480110c4618942e780d70c3e188400185bd11fa0f1619d8296800705bc70f807700ae02a433386c90ca6035c35780110c4618942e7828907ca019446f8d4f164a000c03683dd078a2da2001c07700ae02a433486cb0d6619ec06b802d000e000c002802f07d605d44678a99081e062c12c809e91bf2a6c14480110c4618940b785cf0d5e035c1f2844f078e18740b782891c3e02d403b80570c42237c5b085bd142d237e06b86af02de004431186250b9e0f9422780b50c3a188412b82530396096446788de91f318bc59048cf80ee015c054866b0d8e1a3c06b8d5d040a0bc446543e58be217a45ba85610d510a26008816f0d5e2cac5988b3d0512368446742898022113c467416f8d5e1884486828b06ae05bc14482f707c905be00888f9125a05bc1378b67162d24b603b845308a22c5c5b981a51b19243654d86af125a187c50e84470d5e24b450e890d16ce2d5a486c07700ae1abc4968271015219ac363868f143a18741428b670b7214fc4864a1d80ee015c30e8621016a114c22883c7162e2d5c13a80a90cd61b1c347890d0a7e16c42dd8a179c1e356a496c01111f32cc42288b6691bb166450b46a98b7a1aa2467c62f16711abe1eb80d70c3e33644b746a98c3e187450e859d14311a9e29f8e0c8ce3194c36486a70779117e287857280232a6c008444789e20f1a1f2c45116890f1e0d181a516bd00466bb801087833654054401180222d6c30f83c1086613c430f861d078e111c5c184450882389446e43c788662bc21e0c3c10022368406b861f0be217a430e8621016a113c229868516262c742b08545142e23e419d8599125a28641548252878300441e08af1078d0f0600883c1078f2dfc3178b80878302d40d1801100ee015c226845116ee2c745b7827506eb02a433586c70d5636b430e85c8802300441ba84331b410dd61ba8b0f0022187c27880d700ee113c229844b16ae2d845ac854506f619c4715437586ea10cc21b843b086a2bc46a743758022187c27881a3002201dc02b844f08a6112c70f80a90cce1b2435c8375162e2c6435783e486eb01dc0d18057015219a436586b30cce1b2432e844b089e02d406b861d0c420dd41eb86a916d50dd603b81a300ae02a433486cb0d66199c364865308a6113c22580d706ea2dac1e08a8307d50dd603b81a300ae02a46be8d508023035c03b80570c3e187400888cf150e0f1c5af8b0f16ae06940328d1916b22bc470f80a90cd21b2c359837508bd2a1e30f861d087210d46cf43c7919e00445788e1f11ba237c30e861f1a3201dc0d1805701522a1c03280770346015c1bac375002638ec1e34a878cd21b2c35980d700ee2a1c6a84a8f80ae02a433386c90ca601b40028d6292130aac05b48cf8022035c03b80570c3e187405a8433119e2d7c5ab81a51a3211445ac8e1f0152199c33486c90d96) (ReplayFast.packedGroup 6 0x137c67981a300ee17d42f48175098a11042e48161060a0f141798295161a2d2c1f3805b018a16f41f486670d921ae467d846109e613dc27683d5089e2d12179c2f30c42234419f888e85e716f45a5416182de035c09d817500060bcc528805f019a0584039c1c11b8201ca179c077034605bc67980d70276188c31285cf02ea131422085c905e608dc02d8441000617d42f486211b2229ac05485bd0cd61b1c35585e1019217c41868a4705ea0cec44045f1800629ac02d84411b96054453181c906f615141df84ff07aa29ba2f0c00314d618943108a3f085a104c19d88e08b9317c4594437586760dd2262c64316a505d63118cf3034601dc1ac837302ea11042f882f3846e000c5288d9114d6016c05485bd1ab109e626285dc82eb0d6430f800314ee2cf45928b81019a08ac21a80c50c82178454c82591b8606dc2e484ec8277000c13c82f301ae05bc001813b0c5e29cc11b8b50827733cc0d18077000617d42f48a77164a2e0c02f805b09860f14144816104560bc41868b0719fe07340c582050d261b04340817501a604ea179c62302de0bcc1b94643800608dc53b4641960e02f412d85e08be3000c11b8a5485e7035c11b82f28bc32c9402d8d5c8b93016c30e8621016a1a1412982591aa9081e02d820687cb189430e86211b0a094a06bc00301ae09e65338237168d035e312816f0c3a0a14310825304ae073c13580c9004233cc0d1807701ae02dc22984511b6a0f942e4823704f20f122e4c621050a18741298259000629446778d910d5e1a9c6ad43e580060f9452a454382c22d1a223c05f00e50f961f28b3887d310d46f043e5898608dc1e2c5f50bd2188c182837305110dd630f861d0c4221fc43d83e710ed05be7028003058201dc0b786210c3a09ec12982590a8636a40d182350006299c0018a770882294402d83c485e7000c53b862f14e505be310861d04f6095c2a180030bea17a4312842d02de2b845738a4915b62ba453f83e508260c3455f82f5113905be578845108a618942a1842d0c3e05bc5ac8b5b05e62d7c20984c3132905be03b83750c3a09ec310825304b2095c2a18da91b6a35ac1f483e502de2c645678b77152209d417a80d9017e19220b7c16f0bd217d41868db500ee150c310861d04f6095c0e5825304b236a422380d90b92130c15182888b932dfc5b98b03152e0dec01c8413017e021400a8e310cc1111e312842d0c3e18847198ad314fa104c46d833f113d0fa600183c514cd0f9601280210bea17a4118830502810f160018a5114d6293451f82750072104c05f8df701090dd61ba8ae102de0f921bac16f078d0d0e3b6833d0ee90d0614e80b6853f0a7c05b42c1846a296a13cc4c316a105be2298af0800705bc6ab80031b5605ba001c16f000617d42f4862104fa0d4c1ab836305820c220b7c0030c3e1874310816f15c20624013827916b2103405a864084f305bc13c8a9b161d09e603c800302de1b94570861f0c42062406e8aad028a35cc0c582790bc2380c6e986550d96197c5ad8d8b151a104c041416f9536187c1a0800302de36041f2416f84f233cc30e861f068234641f180030c420d0c0b78ae5162e03046af818901ba19421a1c2790682187430f86210686062401385c908190d0e6798e3f07c6000c02b8aed15ba2b6c6e6844501820d0c0b5837f15c60f4c547864f0016081a1a1c44b06e90d0654d8343068209e4001861f1c3e0f146af83e9034e0f946a08acc87d309e41a083431c3e0f1430f8621031203742f08d5f0ce20d0470f827906860f146af85f50bd20c341f48441086a2e021f4cdff00f2187c310818901ba034c2f08d5f00ae02a4333866b0d921b1c32986730c860fa42238677158a1acc550444780f2015c054866b0d8e1a3c33386c90d2e197412c800301e20a4c6ae85971196358c10483e7000a073417a80851586099c53e43e980ae2b1c55283e916150f160018aed15ba2b9c5728adb00f211041e28dcb07c90f16060800301e2015c30e86210152199c33586c90d8e194c34b868f078a2afc17a83c1040a165c0e586a8878b0304001861d0c420f14012825504b20a4c2de8ae8878b01940018057078a36740348ad9005a00d40e7802b06fa2b8a1e2c0651c8d0d0e54d834104f2387c1a183c50b9219321e2c2790682387c1a1861f0c42062401286bb09e20d0470f82790686357c2f0861f0c42062406980dd0776364c02b85f1015219ac3638673088e0d0413c8e1f0686357c2f8861f0c42062406985e10776364c4448dff04b20f122f8c5e9077617c42b0807916f6374437943c5877617a42f8856100ae0f146ae8d5b0a8a241c19c83c091132ccc70c8ac700f2192235dc61d0c4202d412b4343877617a42f885611b26000c311862515da2b9c56d85451112173c1a186ba9113151403c800315ba030402b8d63039a381c56c4651959a1944558467196322b3c559865185ea051432c464d8006187c27883e48bc3362c5454447958a38a4550434186820a146f9434184f2187c30e8621016a111c001845307ca2be4228843300ae2b745738ae915ca09c403c83d706f635ea13cc27904f6190213cc2790c3e13c41a0827906ea09ec2f043c58c3e18840c480d31abe000c1f28ad7164a0bd432480bb0789178630f8621111109e613c80b50006187c30e8621088e)) (q (ReplayFast.packedGroup 6 0x2dd6304861696e70ae416d4b6f83b637aa5b5c49f14e52da62508b3e96cf03bc0cf4b5f81fe0b6a5adc19f16b303bc16d4b5787ce15da5aac0fd0901151e2a385fc96a3142c2974b4b88ce13846724b478c0618b25a2c4e109912cfe2338480831b304461a818d17f12cf6025809a967316746a34b3783a62cce0ea85fc966307340ee4b2b863a2ca608a82ee964b0ccc0c04421884218b2590cc8707ba324a58fcc0f07ba302a58ec45107952c660e7824e8087010c2234b1788ce1322589c50b0a612c3e147835a925b24b41de4b0d81922f9a585c04d02512c1e0d080d902e52bae01c8aea9607363c0404afb850602da099c05902652be6028802a95e3147c30885fc95db02bc05685b495d7104c12d80851b320a4a574c5bd052d2b3e2248ace869f0ccc141834e95cf0ccc6944ae580fe107a571c45319e12b8628485dc95bf14242974add82220ba256dc1eb05cd2b6608c831d05d104b606e8180824f04b400c812695af0a0c1aa4ad588da1242569c57f0c592b3e1c283cc959b187c31643b983b6097a1d7c3af003a0ee2564c42307712b1e0258423158b0dfc1d84ac38bf214f255fc46d09252af6236849686570cec1954ab383f20bb2558c2c505d92ab618e82ee954b02540be819e9543127c30a4a998c0e352254bc1f305dd2a5631c862c95230e9c29e4a8f89361412546c5990ae92a2e28b857c950f0cdc19a4a8387f6135253fc17d09ad132e27084ca94fb181c30a4a778c7618b2539c4810ba61852537c11d092d29ae28d85190055299e23684d492130a6c4844a63836a02da52fc11f05d9064e07f819294b707cc1734a598c0218b252ac1cf04a1294618d8668949b0a8c1b94a498a1615da523c4670999290e02d86ad1b76359c6df800b040d28fe0258098943b102450ccddf0819133e22784cf016d19ee1df867b00d9133e22788ef099e06d42744a178a3a15f2496c67b00d5243601f80988273038c09c490781c6060247cc591085d23be2678cd691c303a416281808b9306040c280eb09a9156e019806c8a4b14942e445558aaa156c2fe48df897e13c246ec389070e17f246dcd6d040d05d60ba8c7891a30dc431648cf85860b9a465c2f10279227e2c4862c911f049409680df05cd22262d380b6910f009c68848818d520ed235dc4530d7521fe22783cc90f70a2c67e4877889e0f2a3bac37d0edb113c68846e5882e020a365c2bb064d1b2605683528d8f05446db46c586fa3442360c02907651afe01281fe8d770a2c2db46b98cae01b235bc45119d10dde1bb83be8d67160c31646b1804a039417481fe8d5f0a2c05b46ab86fa0ed2354c383070217f2353c28b06a91a9615c82d88d4309bc349c0bd0072096c349469987321a5e22c84188d23036c70b430b88ce0e5c23f41358d2219d409a4303860617bc185469380ea366a347c05b1ac50f0602d83c08d170194686464f80ba193a344c2750d151a1e3108d1e8d0b10dc725406d80ae01b2034c05700d101ae02b806a82e701dc0b9420580b60812042c075010905de03b8176877f01741df408180ea02021f6c07907d90ef602e83bc878701741e1420b80b6082a104c05b041104d602c81348263016409843eb80f20faa041c07501051a0622d841887df01e41f746478d8e191a33cc6c70d1119de3648e228ce71b2435846718d4a1afa335c6c10d89191636586448c971b2c34340158c960052323c64700291916322801485d7180c17542ed8c060bb210bc063042d0cd631083348927180424944d78c3e135a26cc61f09b1136e30f84da89ab187c26a414180c2050229ec5ff0a7912663008498892b180424a44918c02124224bc601092d15f630e857c85d3180c17442ef8c060bba173c60305cd137630f84dc879301941e443cb80ca0f2a334c6031a11199e1c28d048cc7011467b465f80c6332a001c00314dd19560018a6a8ca3000c531464d8006297a321c00314a919060018a508c47000c52445f18006296a2f4c58d0c591786030814d1add1726291802a8a87036c09ec061027904fe030813e827301840a78138898b164421443e98a0618b21e6c06507990f1612d81dc86eb344c277436d83920bce05784ee843f1a3c36386a082eb312c17a8c2282df1a9435b41618cba1b2433c4073843e2d1c039821f167d01ce54d807302d217d42f48d5f043e0c1c078862302c20dcc6c5862502de10b40ba421f82c201cc6af8003043e299c5ac8b33159e088c1158cf300b22c6457d82f5039a081434986c10cc6362c6b98a9103160b0603a80bd04b600e4040421f846e000c52d80791ae6065c0c58d8b1abe000c52a8a471bc628fc521827100b2069c01b8e150102197c365866907d229aa0b0c00302c2087410f8a5882c301cc6af80030bea17a418682c11b1605a40788d5f02c208d414a416186da08c40b042898c3a1884565417582ea0a220b7c16f15910a560018a5882c30a24001862514a2299c52382f507ce10b40b0417587ce05820b7c2f5161905861ba888680e72a6c03940d7826e03b2039c07315be000c11b8a4880e701cc06b413b8c1a177206bc0030d3102a614285b880e701dc0b78003034633cc06b813b14ce2c645998b7b16ee016c21d80c50b7a02a433386c90d2e05842a180cd00be01ca0b0cde9166504ee06b816f0c46189430f813b0b9e) (ReplayFast.packedGroup 6 0x275a72dc49d093e25fa726c49d093e2612382ca49151a1c12422c845151a210a36bc6d708620fdc30f8e4d1cb618fc2e6c5cd1cbf14ec1354e5d9bd6243a72dc62711a239660f7826a9caf18144148d3d10e11de639387789cab1c9c4874e4d9bf60ed236bc24102fe10c41fb8e5508620fcc1fb8e4c8dab1b5452486d69cab0eac378c6f700551bbe3788a490ddd39361da801700a21b4436946e181fe063a367c6cf1b661b82721cb3704ae149c05885fd01d200aa6fdc019030136ce0568257004a0602095c0dd0255239624e849f12d1205607f84868dc30fcc36786e08efb1df43bd4339867237ea404c32d0eef393440a46ed867637ea370c6e10dbf09ec12b8021016d1b3e13283f307ee187c0bf82410c5a1b3c369802b0dbb10c402886d1854a09aa367cdb3086115ee2ff86dd14921b7a132c4d302d20fcc1fb861f07c601ec13382650846024c0468b250d9e1b8431386d10da6241c3bb853d0bf217ac2bd8281061a1bb4404832910011dde36d86ed8eee064c37647778e4e2392370c6e1038d1bb639387768dc32c9437046db90be292443046d3847a02da368c6db0da6064c37646cf964a099c03d84d302d2187c1f186cf0da2241c72185ff0a7a17e42f5857b05020c3472a8e570ad223aa72bc8e911560cfc6fd4e55900e0ca43fe4e4382d20f8c7218a491ca706443c548eb8e4e2a3447546e3850a1b8a721c1910f192c961418b25003e02da71cc72711d11bd641f8a4910851b460b4817f048200ac0c886d08d9f099c03d81690c3e0f8c36785ff0a7a18b471c86f51c8639462b4863e9c8718ec72181930ef91bd629e81d50a0e0f8c0bf802b0aee1bd271cc50702d20f8c2bb8e389c7b203419488028d9f01ec71e86ce9c971204724c5db05b51df63938a8d0ef9390e0c9877b8e4e1dea71ec16907c638f40c987270ef629243bc4e3d82d20f8c11e80b71c7a064c52486d49c7b064c36b4ded94fa24f22dac2850b691b861b9832103851b3e132807b09a605a430f83e30d9e00940bf8257050a1b846f68e3903222a343b44817951a205a71cc1910ecd37b671f8e391c9a0cb62bb85d90a160cb440546e18b9e3922367c26500f60f8c6f68e4b0c4e1b3c370802b166e18147218e3c8dc31b7c54686e08d9f189c0b483e30d9e00ac59b82410c0a38fc71c8e4d0c2a393e2bb850b10d53936195880c8d9f06443674e4b8b9e0f8c724ce431c8f29f471d4e43893e38ea6f6c2851bd938fe24e849f105538f630a8e3b90e62a344384e398c7629f440c44a1893e128438c44cf80ca133a358c0db0d612ba60628ae8810b00e40424d058b3234126afc1a51abd2cc60198b308dcb02fc3724e3784fa1e9a54bc31b152d2a2e2c08a8a9a2b044468a4ce18502338271ace211c52026a1e6c567079938ce204840708da38c61bf84969c5f10242038029071629fc12a4e2980360074713c251016a101a712c5450c9d13362eb84cc9c4705f426c4e21815a02bc1288029080d387e2298e389c37143c2bb4e1982fa380a496c2cb060915062a08001001a24b270ac0c10c9d38462fd83088cf70b1419a464f8cf6193a707c39d1625383630883c8935b2b7c297850b1359382613186869c0f277c1ce89ae80d300bc0344e05839a09d4102490d818e2432701c46d09ad38062fe86a91bff14840154dfd8c76173a693c54d1ad52c0e0d88e1683a30744693406981762c0c034457b966e17f42bd82569b37112c6cd4df78b06148c1fc857c8b6318e46db45af8b5e02d42d84df58c961a326f9c04b012d37a602284469bcb0ae42ee46bd8a8a1af2349c1990131134626881828cf30bc41a7466189620702040c25b039a09bc349808106b2198433c8de71662081416a82f10645020612d80809bc708b41764de1851e0d826efc5891529374e2fb849697270f3c5c94b9b97362e641e78b9c9ba3007c00b812b0962048a042c25b010937362c582509b970bc41e04dc78b360cf46a34c0d971630341eb8c0e9b870f5c6494dbd83b60b7a6dcc3e1191136de2c5862c9b6b379c1034db38046005c30085ff076936be2ff85e89b5b175416d46f799b21bda6b8c2751ae136a631d8d4a9b4f00bc3614da387a632126d0c6070c61367e1fd857c9b3713442764d978b22365604a84309af307346bc415f82be123c25e4d9388ce11fa6c7c1db0a6536366408bac8cf7004c002867a9b170e6c2434c8187ae0f7464042039b3a194c10186769b0b182c609c59b0c6104d609a820a97672ecc61481451825360619e8d2e9afb163c0fc8ac395860b9a6bcc26f0d1d193e32782069aef095c6b9c2cb066935be0e686bd84ee081a35cc6b90d7935b601f80c7088d125600e80230052334424a4d6b88a20f326b4c0af02a607226b1c0af015a16e26afc4c302ed356602c81a90cd9355e0648199012d35561c685fc829b053470b4d51875a013429e4d4f80fe06526a5c6210c59350e2ec82dc9a830e6c68fc50b0a5934561898d329a1b0e642964d098ba2185a682ccef19ff175c2b8447b8bae11ec2984cfd87f610ba67dc5090a5933de31483f5085933ce314843099e30b2408682ec99df13842634ccb867a0d7263cc1eb05dd236e46d806c9897076c12e4c23857e0cfc1934b8388b216fa5c0c37b1af12dfe22e85be96f70e742964b798b0e18b25bbc0fd05b5)))) (q (q (q (ReplayFast.packedGroup 6 0x23c23ccc01703262034078478387c615a442d8a490f321e0c473886d0f151e0e2b4885b07c629243cc88f70f061e9447fc4a314f923de1f18a4901fe38f423383e3126a23fc474c6390a0a126c2404799938a1e643b488f690b7203442d88e90f1a21b60b6872690b7203442d8cd90f59216e1f18e3d19b2243a406c8fb0f36271c3b4c0ff01f51d9e22682851c711336266857681e3005c0c987670ad20f8c078856510d903c63b485ff101a2164494816d0eee03c4675480b951a216a3b3c3e30dea1d9c524832d1016215c0b687648ecf203442c87671c7b05b45234e3984ae00a42064dfd9a1215da0c9c1931bdb336466f4dd1894625926bbc49f13e5337e1f18a09151a281a5b5c337067a35dc46247698ed22a343b34307860e2d1607181829643176c2404b1f81fe15dc28385d70bb20b7424281d7072214f24f4c5770ba21852401ccd3100522ee4f488ba95771b5c7308ab9926a287a557cd0510b92a965248577154a1e92555cdad0c2d2a962e88aa0943305a419a49e9951a292449a8a1293bb0a8c72c492990c2210c49a885892472c7c5c545e389c226da0c9c0170326178a434c2a70b9d2116254894e832711341f880b3054e09041f185cf0c72248c2188093005615a4169807b03260cd419b884514922772422c92913e5064e0b48845032621a438249dd93e227f469b84e113d124a65038d3709c227aa491c4231cbe09ac374c0510769178e1538017081a0dfc1c685e30a7a099c21845e3802e178c1338a188bc7090400b840d1252008c3bc823d07c609ac03d808d0dd22bec6bb8a9f0bc6277442045e39246178c4eb8792953f205c4274a2f89c2360249ac46719dd248e491893d126a127c6f646e98c4218e43168afb0dd1178e455833d0bc52776524879113af03fc0ca493389c234ba475c8eb124524a600b840d004e060a481cb21176123ae5248920832729247298193148e1e62434c193148e1e6a422c8450dea292442b880f10bd2116421885910c2203e2338b448ef308f415482a5081a008c1bf877908611dee31d82a9045a0dca3bcc2a9054a023405b46e98bce0cd2152c44d1bf9005e15280168db3073c0fd87068a832924546890286bf292448242a587ee0fcc04a835f054a067c26b84750a8209ac0e7804d0e0d150672280d10f510a961af83f307ee05ec04a854104d6391415287a88a83073c0f6870686bf02541f983f702fa090455284d701de03842fd8cdf066a0cdc1b585410db224cc135828d06bd15ee1c8848486bf0d7c3744541805638dc026826a85572924473401787c6005c26b85e50bda17dc23a82ab0a8215ec422877b0ef20fcc2da87c307ee0f8c6888561151a386c4ee477b87c6203c4eb89be8af70fdc30f83e314ee15ec3bd8acd108209944348706908329244dd477b8c3e29dc3bcc8e90e12248a2bdc3e3100e210c409833b0dea158c42088470b3a34fa2a0c01705561f0c26b84750bee17b42f2846507e60fdc1f1857b11d615042da877b101e2a343bc8929067623ca4fdc5991b411dee524877b151a386c517454187ee187c2a082650e0e073c29e84230b9b1734316454187c62b3431c8a490a8123ae1f188eb10a1249e0e7853c90a32a3442848eb87ee2b341f1881704ca1bc4434c1cf0a7a108c2e64817949221323bcc6cb11e515ee00b84d70bca0aac427857b0c3e1de46758926901f0fdc1328707039e14f4211877d854609aa3bdcd110ac11de64f98e61140d1c2619d86ca8e0f095c058802a8af723c419d857a8dbb03fc5b5457b8d9623c2155c4d708ea17dc2f284650c3e090431682ab0af618e436e470599b2278a36ec3f707c61b74377ccd9140d15ee120857a8dbb1b5413286f08dab292454689fa8bc70d74491457b87ee0f8c37b802b04ca15ec52489bb0a8327c44fe85410f2115ee4df89f3140e1e4c2a0c49f01fe1202195ca490aea166443442ab89ae090423a85f7109e0fdc1f18a490de22134132c3ab00bf07ec29e401787c605a413280170c7a18e4155832b00be23ac031877c86570f8c19542ab848205fc1f983f70dee1b720d5c487025703fc3c9406381fe15dc02ac5d905b5005e2bd80171bf604ac30f83e302d20fcc7328db3164a16d402a862c80bf336472a40558bfe017c524877900aa03fc475405f8ef6015407f8e3880ab2ae4555862f1575005e2bd83f307ee187c1f1862d00aa16d400b824102fe1b7200bc5ff002e1bbc09585e280ab203c30f862d048205fc2bd83f307ee141402a80ab011a0aac0154055893617fc19983e30da6070402a805f00c601946e886ef02861b5440a80ff15722aac54f8aaf14822ad40d582750886030c1e985408bc7018c2f185df00ca15842ff87050daa1c2438380ff0b362aea407c505037a12e22bdc16907e60f8c2bd8e3d1cca0cae3bb8817151a0cac4074e678b36351a732cdb30302009400f82570f520a142e74e3d87c6187c67585e707e615ec6d98b250bbe241c3e1830d0bfe05a41968e3c944b0aa46fe457b87e60fdc30f83e302fe0904316857b0dbb1b4c015808d0db927361d5843085570aac218805104d524ce0eb82de917729245468a248daf336451546cf949215dc4e6879f0bb22d7a19cca4911fe22ec19c893284cb099436b86ce9cc703fc16f486d951a386c4364e61893e29f24ebca49151a) (ReplayFast.packedGroup 6 0x29244b1481787c6205c6e88a7c906b00940138e268f671ecc4338835073a01fc20e483f907e142c686881c90b318e45478a7290a303fc36c46d58ad21b5241dc1d705b1204e31c8d4a901b11342e7480988ea05fc26b47ff87c629223bcc1d70a651b6672484848dab0f8c36a89bb149226fa36ac779002e1b541f186d914921ffc6e88a068fff29243ff80ff14e626cc1ce84868fff29f43d646d98ef2005c36a83e30db218e454787ff01fe1e423ffca7313f91b664fc87ff0db227f23ffc8090ffe27f2404caa50f3d1ffe07f8a728ef30f8c54f4707873a11fa375c62105962bc236dc3850892101a36cc49f13e629244f846d58c4205f426b85e508ea0e2c1208a771a96101c31c80af1a0e023c0cf810f03911b4e19e86348a83334c3ff44cd815a071a1afc28b0b9d0aae2268868847715842b54193832608ec01182ab04820254266835f1b2d1336668849109260dfc085802a86bf0dfc247802b02f2067a11dc2410326008c1558cd10c02188431683e304760e9c248849b19e6099c54885070aee133211dc6010c4218b41f1835f047618e436a423b86be09040c980230556334411d83e30da90d7e12081930c420d7c24d84cd8c36281a1afc02305563344300849109260dfc206802b015e041c6764339815e071a11dc19305561de411d824100460ce40e2815d02a6125c1bf802b05a603b219cc0230922124c1bf81c5020e00aa155c3a9012610c211dc2410326008c1558cd103261804310862d04760ce40c1850301ba124a19cc1c7030602bc013840c855700640c1423b82d2064c1f187790306037424b83a7084608ec266880c8477060c06e84970722180431088d104d6075c29989f8832711b41fb83f309ae064c72282ab012a05ec1958707039e08ec3d3826a86570ea453742ab88da135c0c983f71bf60aac1d3849701ba1c1c36c81d50a790aae195846d09ae064c155816907c60ce423684d70326060219cc0dd0926126c19c87270a810ce653e8e54865b0c54181432b855611b426b81931bf605a41fb861f07c61e0c195863d10120e9c248849709620cb2195cdfb07c60cac38380dd0926126c723432b8c0207540e78b3715221b6c1958e56865b037409142ab88da135c0c9890707e636cc5928dfb1c8a1f0c0b483f70c3e18041f18a770da6009406e82570f52125c14283a70846173c31c826b03ae08b42b383031c86181419682ab14920d7c19c42ab85563972369c61f0c0211b426b81931bf605a41fb83e30e0e07540e78b37152218143c18639065a1b4c52486eb19b2289a375ca4906bf0d7c69e86ea86bf1c9c1af46d39caa0aae15587270da50cb61f1832d109d1e0e3008acc8dd71c9c46a46d3911a2402155c72711ad064e1f983f70dee05fc12086d300560234078c3a90861005e00b83e301e2064c15586eb137e2a344e046eb812a202c0c4819f1026056c0ac81b1035e0f8c37587830c7e22ec2ff82950c59204e585812904d6006c565480b804a009c6ed82568f0733643c1890f0e1224f23c1c1b707c62ae4515477782d21c9a375c3e30f06202c428809510b206dc3bb81690dd5202e1f18e3a900f009c00e81288f070f8c494880b151a216a2e6ce4f10e10aae00b819301e202541f1878311e2239c40385cd0ad2204c155870911d5204e47b89c68b9b1e0c3b388130ac617344f188ed124a277c19d859d16c1204e1f189c513c5201e4038813107a20ec19d84e11a6e211a473c01701e202540c988f111ce23ec2b483e30c0e2abc50948fb8ad223ea2e6c5ff012a17346ca48fb87c6025447888e711f6292449a8a2691f70f8c4e485631c36286a478ca1d016a06c412b801b004a0624094819e91cf213c1f188e711e2398450648e78f06239c1f189351455239e47d8709125d1e0e04a82a9054a09ac2068027035e2c2c3b4c189033d064e078801707c61da43c18dfd032521b624f89f083271e0c1f18193151a386c2b28a3883271e0c0c9809507c620342bb85d9099a05a45ad47538ea6181c25386148f0733643c140b396aa1d72011c02301651e0e4f589e3047a09041f18783127a291c0b48b6b06b91e0e23383e3036e239a1b0c28d06c11da600b80f104820f8c3c1886d0ed21e64420860707c62abe49a8a490c2a126c4f88aa18c7214124e2ca4913b11e661f18e1b1492159c51847698f3209043c183e313921da452489c48ed3181c3b48a1387c629245508a0a93930f8c479ca49142921b600b80f1012a064c1f1886d11e6278c47bc60711ee273c31c88fd9a92141247bc4cb19de05a42ed8b5a91e7119c47986391b2e14141c8849b08fd23ce1f188f1926a27ca473ccef145521b63cc89c7143e181c55087691419216e49a886290af21cc55788648e2f183419e86328dd7067c07781b10dd61c5a3cec3911a3d1e66226840d06fe365a3cac1ad0251064e12083e303261e0c42883e310b2210c2338e3b1b2e0e4441484a308fd1e0e31085ff0c5a025453b86391b2a0e8c3c180b3816610323c1c3a30756103401580af02f2067c08181c883270f8c37a83e30326119c04a8a4702d2067c07784850722365a3b4c63910d1064e42c8a4910ad03c600b819307c603c43c187990ed21e7454687948f3b2a3443688f28ed30f8c546879d11fa1da44e4480d94922a345094799832603c43cc879310da)) (q (ReplayFast.packedGroup 6 0x138440b438d8f22064c412840b0b160dfc1c6838b002e0f8c29e81d7092e03bc6a185768f9b076c3e6482599b215a41f1856713fa23ac412419399b2064c42948e991720cf449848bb8f8a28bc3de486d91721a943f348678c2214842fe4193802e162466c886703260f8c4758567104921ae27089f690cf33642b489fc842b17dc2f6821481e30244078432b865600ac1bf84310336125a42fcd1b066921662c48da8909b3734316484188ae13d241fc5db0f9920ce2c486011025085610a85608fa3124424b849b01de1f4240bc5d719c91f3616e87cd0a611fb61c884968fa336b430a47918ad21ffc4fe80171c321f443f687908fa3005c23687d109ad1fb62368a990f3a12423e8c169031e03bc54c84928f9b0e4407784968f77075c5a847b39c3628a23b2c169150d005e00b87650e091ec616b82508f37162c51247658ad21d9400b8cd907c635942ce856713bd1d9600b8cd913b11d8666981db0f75018e23389ee802f018c00b858b0b121d4e204876108150aae1ce8d9284c7268c49a899e8167142c6f287b8802f018c131801705561d4c2338639120221c43d685050362126c0594753943e1e6c0d8875285af146c49342ab80c6005c1f18aba802f15a403182d704c6005c15586390a0a126c53e87b108ce1ecc0d887cd11d61d9407e875a8f9b1fbc3e7839b08fd1ece3b188eb0f491ec63f388eb14290aae16b863907c6141424d8a7d10d6159c4838d64802f0b5c03180170c720aac204479f8b3a1e1e305863085af15a416b46f5872e12746c944798426205a16bc78700c60f8c3cf847905ae292437a42d788ce181c3d8850b15560b5c53e47b190da29f223cc3e308f21f9c47586f488f3181c3d8850b155629f423c82d78bba11f416b8b128f633984505479f8f3e24d4524885e8f3f2154730885c8f0f018c00b83e319b21e1c5248a268f0f292450a8b4b1355098e2b482628ec302d4014825084c7098c0318761109e03fc1f18787143e119c55c88e914551e1e07f83e30f0e21646de878b8fca24d43f4478790b215d23b0c0630316005c2058027081202d42268a2504c6060c01480af19b2071c31c880d051a24f45b5835a8aeb284449a8a2287fb0e7424242638ad215d4131801707fa03fc03187610c72141424d876511d6251a3b2cb3f14291d8607f87611b7a251a3b0c3e30deb289c49a8a148d9f032404b457592520ff2131c0630812102c05a802904a2018c205837f071a102422683fd07c6289466c86cf101a0a34131853d149226ac49c8a150aea119c672862f06b51b3e1f18639163e29240c589ab142a2d2c36743fd87fa1bd4497884c8deb0f8c2b18e1b10dd0ff61f18a4907c621342b18a7d1c361bd2031c3fd00c616242c3858b03a61d843b2898f0f1a22ec3ec476599b21d8403183fd0b0e2764475858b0fb51d86031858907fa161c41f884287fb018c2c4858b07c6074c1fe87930b12161c2c587610f6603fc6de87de8ec326a443387870fd90ff603185870b1616240e983fd07c621021fec76507fa1d843c3c07f13ad1d963b083fd00c6162c2c481d30eca161c2c487870f111d961fe876100c616242c389bb1356181c3e647618ffe018c2c5858903a60ff42c387610fa21fbc07f86070f150ff63cf80630b1616240e983e3149216242c388330eca01fc2c4858710660f8c1fe479f80c6162c1f1858714921ec2031c56900c51b56157837280c71b540318839137e1f5466c88eb13b11e5640483f302fa135c2fb85fb0d0e0cd429e828307561e5412840638ad2018a3ccc61106111736251896080c7018c503879900c7018c2e683f30daa1e7c4808809138a39843d0479f80c6173436a879f120318e4480479f87e60f8c52488090f3e27160be88fd89ae17ec19a828304a2006c3cac02115f61b760458795033d018e36a88fd00c61b744e249c78c7624f24e2ca330fea26ee0ed8e62925b074449646dd81fe1b74539849b154227ca031c06311f9251e6a087ce80c70f8c031492981fe2aaa47ec8fd109d241e2ce886e853f0ac414f48fd920e23f4494892f9a8220aa494ce611096240654c850491fb21ac30388fd120124861098010920f18e41f18a49120321ac730885e91f7076c16c48f78c1e185a478c049013d23ae0ed8b50907f20fc41648e7857204ea352c1db0d49210652487908f0f1e1c0ed8dbd0c3611f45894835880e209e1c58d54904b386c3f847cd81fe185416f84a303b6251a3c5c61505b6128c2ed8485073a1f3237ac4a3104d0ff620e83971049074e41a8e291c6a0744717817d016a0ff468384d7033e0acc0e985ed025205340ad81af06120d522e6c6d50ad2173437a89bf07c6210431d88d714921e2a420c3e314921e2c4908e2f02fa02d41ae833705651bd62e686d50ad21bd447383e310811bd61f185690b9a1bd2473c7d9131e22ee45d89d491af05f46a585e509ad1e7e730879e90b70b2c1a38334902f184449645cd8daa15a471a81d10db60f8c2e6885b102e1eb44d98a3302fa067c1ce84d701de11942424817949215dc2ba87a50a0e143c2ca817d102e28c246ac1b10251216e2b4885b0c35205e2b085ed09ad173636a88170ad20f8c2e688d50fea26cc45d8a3291ab03fc1f18a490fde353c4d548bb83b621a603f825e902f15a440b80ff14e6216e25183e31ba2) (ReplayFast.packedGroup 6 0x215e2fc851b10bd21164f18b3913bd20e6507846713a520c624289d29047208c4158865093a211a411c823105f38fc41c48239046128c41e47959152128c44b40178b1a005c195879502fa13bc41783f309b611941c8812b0c3611fc4e1482f87e610a23cac58d0f2a388a095c12b11ca21144e1401780461bac1b780170a7617fc2c68023075618840d788d10366111c0e882388ea7008412380b68b9b1d4c095c9b90b9a27da011ce510dd5005e19584b3002e163401185190ad214f4417822d0256215c4cb8864825713ac4258863192d005e275832b002e20bc4e3812b0ea723944ea89c2825713ac00b882f1062009c2c685190a7a0074116832b0252271c259842907c61d4c09589e913921d3c682875493d313ac1f189e90255272607e8c109063163421880911061271e2758017105e1bac31f858d0046009c28c853d045a086c49489c913ed24a61a388419c2e0c0a011c58d0862024401182d7138d008e011842890631ec40588247138d20be4f586ea802f0cac2c6801708510cae41883ad074a0cac162811f05da07a4414c6f7138d0cae418832b08da38640be84db089624a2410c113035a2cf40cf432b865620c41d3884b103e218c417884110521c14410481f903e12a442949ed8a1e165c2b94831932a20c24cbc81f09561c52431c4e1109120c62b48863023e044c4cb832b1061215e4f6884a9063215c4fa883113db12b438a4863893227b425d483190aa20c443087d110c527b62b48997092e17ec4f6849909360cac29c82ed13eb186c42bc87110ba20dc1f3885693db17fc310862d13d706bc31f49978ad21bac31f81af13ce265c2c685f70bf62a44343819b0861279e25d849893af0b4419a49d5895a12a439749c9936226a24e3c2d1005627160bc885e93631d1c25789608d2f1a5c50742d185a20b4c01549a9916218524cdc19f01920722458c6091161265e25d849086570cac4cac46d1c3205f44b6c4db1287112c2774929874e20ce1bf84068e0b0f9c1c64697945a26944bc83e70d2d1b5e1f38d0486570cac1d386d70e0a20cc4a18929132a265c22d845712d9265e3ef89ec932b0e9c4ca492989c20e341f38929074e266a4a1c94313dd260e25584fa928713841c6879f07ce158c4d748338e0a0cac1d386d71366287c4c284e108ae13e2382c32b074e1b5c3828833125b29f4254895e90670e341f38a7d0952250a382c60710650cae3828cd90dae24b419589ed13d616644ca845b0b7d0cae1958d24925b158c50d8a1f1243143c2ce85728e0b336436b832b0e0a13846928921071a0f9c4da89298b3218c42e885729243281467c845b13651c1627085ff0c42161c2b18d250c5a1c141c6879f07ce26ba382c4e1146e271c3058d810c6a231419b82cb066a05a438284c891fb2864264470588ca176c382483b87ce386a3f2c61112411b5e4f389f30dae0cac69289f50fa2265a3efc5990b7d1f461f38a8c8f1b166c2df46d78dae336450746d78656349436b878d07ce1e8666c89a48f1b33642b187b286570cac22584ec86570b541954753865624bc095832b0aea0f8c1c68cd913951bae2ff858d1a9515d666c89d2865704ac1958e1907c60e2c1c6ccef0bae15da1c5ccd913dd0cae4838e1902560e3419583e30dd60ae41c585748e0b2d6424b438b857216341d3838b107614f2375ca8d11790cae1958752871717dc494432b874e1634011885b02f21ec405a8247081a0e2c195438d9c3217fc310863f071a18b415c858d0aeb0b6c20580ef071638c21c6c5ff0c420f8c31f862d0b1a102c1c5837f0fa21ecc37588be835716642b885d10c6504ae3ef838d025606ac382857513f2076c3c680ff0fca0b7424f8b208f1b39843d6478b83b633222bac7e90f4226ec511441b8572098e16e825f00f62d9a0d5c38d137e1e2c20d838b14fe04ac1f181ab0aea0e74131478b871a24b40be880907e623f20d5c12b07c61e2c1f18d8f0ae904ae4c1812b07220e343c689991c9a0e440d5499992b222344f1478d939e21443d0441b83a6102a095c983071a241c1f189f30256106c73087ad01fe1e323c9c3371ae51e360ca87df00fe266220dc9e10fb2263c3c6845b00fe106a095c38d130626fc2c6812b0f26065403d84308b830a3c2e0499f851e170e22d85c293070e34496892f83a616343ca492d871a27cc66c83e31572278a479c1db15bd1fce310802b05a23802340c45915c90e3666c86810fe60e441c647e58fea36f451947ab868e24b2340ccd9120e1f9470c83e314561fcc1c883a70f561a044cc47f38fca386423684d702d223cc24b47ab93621fcc3d5884d13051f964cf8391125e0f8c4d489c50fca363c50849c599de175c4fc87df03b614c24d4c3910fd2363c511499f920e27cc4cf849113d6126c27084f5140a11744b2499f87c627ac2328cee925f24bc1d3894786fe102a497c75313e627ac497849701de0f8c7248cee925f163401185f70a7a10c402481cf19a124a61d384970b1a008c2fc851b10be03741958182924f138431a490783261bba480c58b1a9523ce077818f0f25213622b8ae490671e4430a48258fea205e35288c48f2312a44b2438d9466363c3fa4193802e18043108791032618e44198409081602d4014884c832733644298791032633641f1838d149223cc4d58a270aee))) (q (q (ReplayFast.packedGroup 6 0x270c01d84e3056e0b2c40b88b9101e05a4233850b0bba1834131880489c7281c4e1803b03a6138c0b4880f11d62172271c03b03a6138a2b7c7051c1e076c42e44e3866a0cdc4f784e10c6a1754131885283a7074c12fc5fb0cfd074e503817d10be006c19a8337138600ec12f81d31426137c077899d073a18d42e9848484bf00ec3ff817d066a217c00d80210dba15bc3a983f309b6388c43d844f08d208542ce8a0280770b14301803b09c6097c528868702d21bec51688590d2d1bee3818a2a89c700ec51589c3126e332c45f84e303ae2c4c1cd89788cf7162421844e5858a00dc3ff89288077270c01d82c509ca29442d0868689cb270c01d825f058a139416280370eaa03bc41c44e586360ba212fc2c5117900ee4e1803b04be0b144f7880f02d213922d0c169101d139634384e3862219a212fc17d0cf60cdc1ae892a807724bc01d88bb0fcd00ee4e188b5007624f419e88ac807724bc0c5894b0cf605a43068951067a292431a8945101e01e427284e303ae1bec38b825f04ba2c4c70785a1007525464078930807702f401d8dc8929724bc19b87bb128b0b1417680ef02220d743968b69126124be162856e883705f420d4929861e074449448ff866e34ba45ec17d0d0e345a40bc81710e122e6436885c916f1a9445148ad86ba24f2453c1f105d91c7e0ec871e8e530764394473b914e334c25681d90e7522a60ed8b1308fa0b7a450c4a70e8d2236256873890af16246a5483996d227ba418c39d0736252a3ffc02513891ff635288a88ff705f41fb857b05a11fe671187df89be18d23e8c19705d11ece169885e8d7f013435f47b187ce29223cfce1704360c223c9c5d309911d662cc85728eaf03f416f4745872214c2381c59908d1098e0ed82628dff13843a246fd8c422ccc42f46f58ffe13620e9c17d03a6136233fc17d12da29fa2bdc10f0122067a2b7c17d0201158e1f984ee8a8313242ed82d88a27076c288c2d908d7176429744698a1615ca20ec0fd16e50db60ed8e0e802f006c012841c802b005c00a817d058a1a1c334836d0dd619ec1b38e5086db0054162817d0d0e0bb408886690cf60d941b684d91c42072221fcde305d10d1623382ed0a7a03bc2bd432b87c610a2185c31105d1076618f8adc806f0c7456e40238896102200ac015058a3514011832b03b226e40ec8345006e28ac4d189751aee0c2a1a2c96b11fe283a01bc1d9065600541628345006e23fc4d2403791fe0f9c3e880370f650d164a2843f0b0e0d140b489f883b30cac00a846903b22664235851107ce22344c945119a0a386c44689df0ac62792234c4691c9a144453e8a1e8a23393453e89850dea26ca234c51108d2127453e89ee8a231384288849d09ed14465a58e61129907664e58951131612a466981d91a2a229a235c705128111a6730896e887f25d44a287d112ed10760948a128833116c22b895a856b012c0cf41d992a21cec22b898282e7166438b410195ae0cd200bc017065600542b4817d03b2216c0b984df02020ad40be8857140e106413c8469114510664638d2f0f3e183419b8a390c620cd42ca81d10bf617bc2b086db09b50ad65158a2d117e09e630685990c610406195801503b205cc26f80170ad204040be885b065609e424f84f684f30ad420c89fb19aa09e220cc46913c10ad64c789fb1321040600a817d065615a40ec885b02020ad40b984df13f6181c30a84a7035e1d5a15ac8bd19a6129c0d78758820300541958569139e2744080817283b3336420c8017065600542b4817309be0ad449e893f0b3218dc19b81d8856b137c15a843f083a11a622d84f885670d54159441d91460cf420e443f9b02231a15ac17d09be0b2c19a83370506282420e845b140e13bc3f08599015e114c14782b518e910764d985990c6d106666c8937065600542b48a2d145605f40b984df0b32360431b8793117d0e362258406868b0cd414189f484f3334c45641d982fa34c4159417382fa24bc26c41018b32137c6d040f588b2333a03ec45b0fbd00de2b18a2c802b005c00a832b104600dc41b882b108e0c2c42e4037802a005c1958345104600dc2a0807d0616334c3fc407d99a61fea01bc01506560d144118cd30ff900561a2801706561ec400a8e61006e25bc45c8a1f0df61bf43f389a1093a0e5c22b82b908fe121c20f84f50832175c234846b020201f421f84e505b2076432385730b4236fa01bc80f006e1bd45a58984806f26cc451838d0c1a138415c82790ade18c200ac32b0f62062c19288a1117e26944bc87030dfe20e45078a2b0d2e0ae41cb860d19ca17741f3841d106206942898511006e03d40b9867f0029228645084a31aee25144b583e70fa2386c4bb856312e5228666988a1112e0c2c45b47b18aea1ec44a8888d13951ec64ac8a0a868b005c4f483448d2f269441c8a0f19b628aa1a2c32b141a0b2c34b8a1110be006c014824707621ec42c3834508ce284c07784811c9a12744a687d1130d284e0cf80c9013528460b4880f13dd1a5e4d28979141e28ac1f383970f66158c34b4a0d9396274c505c9e30e0a264a4fcc46719b527d63d8825113d7006c01483b093d30cac4e6495994fa12a44a089510e0a25624e6c12b14f927261d1853c938f163404889cc868b287c4b78a210b322dfa10fc21f0689265e45f849d1135) (ReplayFast.packedGroup 6 0xcf419d88828bbf24c4270893681bf037c07085fc895b181c256446b815e07221cbc2cf06090d260d680b685570cec733425d88ae097213cc47509ad09761cb849d1975091e1a480b681070974173403b923e129c39540218556005c24d801500760b2c3ff8247010618e42c488570a0a177c0da86f50332217c19a81d1004221ec5818ddd0b9d020e66c8a0719b21f8413c846b00760b2c041446b802e00542358a0703621c02235ccd90fc200ec23580168e0326fc253874c848f0b2c123446b88d609e6475827888d73454235843f094e1c0c3a7446b88d61f8237dc9c30ea212944b4446b94123784495403b802e126c00a803b0c72162442b85050bce11ac08081990deb10b450e83f11a0500ee66c803a8dcb128c25787388dab1f54253870e82c337444df403b8076058436a87c50fee05cc3de46d582c209e43528703118d1a5e2fd84908077005c01d80150362270c3a88697094a259234bc4a5122e259c0b988948cbb30bc5c783d71859005e30d80168c3305f426d45dd832e0402260c6f705a1108626d84f08567182c5014017802e214c15983e996a2281a1dcc59307d10db605683548567076c3f042798e0621ca0b0c8170fe904ee1be83c8802f00ec00b40b387ce267201dc2c50771005e30d8016805b074c1734017802e00ec01640b1873a02ca01dc0150bce18e442b82cb058a186401d8279104a142c09d84670162239c3de413b8fce0db44d040b19b260e7445b402d802e0b2c16285e7056e188401685930c5a0584058827910da119c6c9839d1366228c285813a84f320dc43887b110b9058600a85fb0a0229fa058c9e3115e27944e5850b027616646b284c104f100ee3ed803b108d00b600a81b705960b1415b865d005a02c42858a06816321b401b84ad0bb900b616582c505a6179c2fd801503161884192817d14fe136c1fb8141056602c43fd82d1064600b4048850109fe2fe42108c93184e30d464386e502c22c1a32ec81910e221cc0b988048c330b1416985fb002a05f453f84db09ce101c00e88d51425097e3fb81db10e5005e12f8017055706dc00a40179386005c4f782ab1339005e00a817d10be18640d880168c331a1c17383110201097e30c8a06848f05f442f824704bd186600a86190c7218842c48b4710a623ac3f0446b8b12005431c817d08d6008442f46198e062822256c60d116911ae0be88d7066a06d42738afa887f1c0c4e0430b815e13c2131c33d161d097e00a817d10be06d401080b707e6139c71140b38736253201dc6a5115d00de23389c2802b00dc00a89f1007600dc00a8a7d0952258a041c11f061500ee0418037806e0adc162843f0076218447d87e8807710fc01b85fb0076098c059849b09261244089839104be11ac38884af0f95097e01b843f058a212a059c263087e00dc16589a8807712b430c803b087e00dc165825f0cba1f5c3dc87e30c12119c059465d91521ff2256c03b0a1610fc01b82cb058a0adc400883d0c12097c6fc8854887f00dc2fd843f0cba12b424d849302261e443ae84ab130912b601b843f095a1a5c16582b70ec20b6234bc4ad087e1fd432e80370bf61392256c43f006e0b1425688708cbb10fc01b82cb058a00ec30c849f108622ac35287d8895b0b2c401446b83b62c4a21fc43f04c6142c01b82cb056e17ec23587cd0d2e1972235c263006e0b1440f8a7c887f10fc1318037059623ac235865c887f098c01b82c5105e29f212fc25f006d098e3f082630076142c01b82b70bf61f32131c037058a214a01bc03713e600dc3ee86d504c610fc2568a7c8dbb147c6ff46d5806e27da31ac33711f9186630d803a887f273401d4263806e098c425441b90ce00aa131c263087e047c30382ed0c2a126c249846f083510fe01b884b03b2098c01b843f114226e221fca7d04c50e7e1d0849684c700dc43280370076047c17682e90e020e7a01bc43f0c3200dc13184e10c6a1a5e25487c88c6b181c0ed8635066e0cd416c867f82d219962ed84c8895b126c0ed82df162603bc256465d99a61eda01bc619006e207a30cca7d087d174e18a87aa8b3f0c542b7c63b0da9098e1318995125a10fa131c43f0c0e15bc1318615093e26da131c43f04c629f4235c49f0fa9098e0ed817d08d6098a2b7c037109210fc01b817d066a0cdc69b84df0dea213a272c1db05be0b6407785d909c71d1424b443f887e00ec01b885309c2138c0b487e10992076c23285d7107d138e19a83370c6a1f842ea8262895b0e4424c443f807626544f74037877200ec73080368837078c0f888288773047c21f439f863e07c40f18cd1072b12ec24941d383c607c401540378076074c01b84e5072a1cfc30c88aa872b074c3dd8d1684bb1f4434341d383a600ec12e8d15111a29f212eca7d095a1ca438f833d0c0e249c39d41d38076181c0be868705da04444468614807700ec041c01513f900ee04187eb007621940ed8b511455020e3f089c30076020c16582b70bf623ec43888050a16183433f8df910b9020e0e989c30076106c0418a1f09c2203c0b4885b066a23fc46240838316214c2b781db16260e7c1ca839b0a1629242b983b904ba16642cf80bd0106197433286730ce20fac2308cf8883705f442d84e310e223140ed841a89c705f419a833710a6098c52485d507c61fe20e9c7e103a6)) (q (ReplayFast.packedGroup 6 0x1ac00383be846308c45c24b4b966e095a59ec0c116712cee3628be285ef0bdc5ef4b398a962e12599c62f17d52c961c38496964311142208be30cce2f92105c2730415087610e8bdc84471b145f0420b84422f6a09ac22317b9003e5ed823317b900260d3805905ea00246df86491bce003c10540098012002c09a4b1f97ca2b3c5f14b07827a2f4a210c579084105460a88bdc886b2c3421b843508762f8c5f28bed0a9a2b3a0a9c1531c2d2be63548af88273073413780c508a611345f58be500f210dc02e866311761ab46dd8d671b7e08140d481a505e22f4c09c8bd49607198c5ed80c5006601b43298d7f15ae2fb422688bb17c92bde0668b0d170a198c0198af1818601b2118c23117b9198e1eb83d5079e2e145f4866317c10bf617e8bdc85ef0bdc5ee4ae78cce2f8a46dc05b0cde1a3c0b7801307dd22de1a78bd48457168c115466b8a8a11146dd8de7077e004c35e45a3818a09dc1eb89b2839709bc02d868f0cda356c0e5866b04b2168c5738d290ada0cbc42f422b970a08ac5ee40018002002c46d47d98fb22f7c0d181a717aa2f4c45b81b51b351f6622585790fb12ba610c8bdc95af2f6c13980c507ae26cc565cbd9159308945ee4abb827e2f7455cc15502ae2e141ec8be88a9708dc5ee45478a96151a466c8cd178e0f5c65d48cd879e0f4c5e7488b85ce34cc026812490fb21f4445833f119921f619e833b10f92abe492878101fe206235cc6b9183210545f346b9882e10445f2446181861ae42304aab9c0e28c23a4c74916f92a9602585ff0c022b22230c41108c127a602589e88e3b0dfc1da471b8e361c7254fc39915c92a4607481808f8f0cf43e34a8f83a60baa4eec58f13b92a360a28c08950f10f45c04a73959e10b2271c4650bae138a537c1eb0e5129461d38dd310c11b7e36f826a945f009c2398a2b8302136a514c02b02fe275a512c3f309ce135202fc58f075a017a511c51b03ce218215ec1ef10c103ce15e80f305b52886066804294330f5c57b4a1187ea15f24f8c601097206f4259474987ae2dc239cc0c301822cd216cc5d905b11c560be885a88fb27c439c847d0e2a03f43a885ff0e92342429647158c06214c30184a70e291ce64f886010e72270a507c3df07c22d8a506c27704de2cea505c1cd13f709bc10349f9845a295a4fac217047127ce66c89f693e325c43018cd90362214c30089c301fe1e5a4b8c601025525564b88e5b12a927a62ff86010d5527863c780fd0ed5087e13a82f5043e08224eac31b0add0c364bb830c8f230c243c88e1693a304b426d46c180361b024e7c0cd038527361ee8c6e93970e9c248483d88a620f24e2c3fb1c4526fe229844b142d26664cc8d9c818f12c424c403f807e031a286c16b06fe01ca1c9c04f0921077e12d8013000e1a346e7864b010a077c28683930a5926e606e80e109ad233e18888ce8b4b169450b471f8bda1c7a4d9c4451c4926c605d806c8f2713843c986309353009409149a5966e093a4d1c53b1295266670e8290932f182444a498f8302262e00c80270765260e29f81cd040d25de0718e1692eb03340e4400d801a25ce009868e92df0dfc1c6496b9ada08e24b3c3210add25961fd84da92b3139c28247a9848e1ea41b9495182320bba230c43508c1252e02881fe928b1d34015810505d124b608f8d329053180c414492999a2124248bc40309a91e8e66c87a291ff0c3c69948fd861e233a47cc0510fd123ae1378e1491af092c11e801491ab015c716469f8aa633a2338c6710d3d22f63fd8d28917710f41bd83bc9173094c12781d50af922de07184d0915b0dac31645b58af216d2455cc4d05ea31ea454c0c100d922861f1857c912f06bc0c0488d83ae2b7a43ccb970a8a2eb243ac6010bfa122c17648718b1e374c29e486d84e62ba2432c09511f109962c882648ecf15e43b348618b1a2a42042c0bd010921762c18cfc829b036c0a6408181760202101c05b0405215e409801490ab180425c8b4c909301042234843809e0ec241fc14105920ba241ec27f0f4d20e66088bb1028a309a417cce10ac11a866318c3b17f21a8462647cd826e0c22063c0c701351ce639c84af129d0ace30382b28abb15742fe471b86761c6a3cac2d10f991c163ca87048e8b0eb43a247cd99a21f340154129809e04a2081c02b02f2275a06bc10301ad0a6e135829b04ad1d1e0fe874690530b0c5784825923e128c48b481f874a11bc24b48178d920722401c1790212067a400c111039109e60bd82788fff09ec12947fd84f6093a3fdc2c505d11fe6071813c816727bc0598a068fd30dfc01547e7816a093a3f1c2a904d505ae0b580728fbb385c18447c990d627ba3cac79509521f223ecc28b0b711f5619d835c8fa3203420447cd8e76042c0bc80ed02a6266a3e4c893112e127c44d474799ce1d343e446f58dea1d1a3e4c10905d11f1e19d88748f770df43a647b993aa26c23d5c925067623b23c8c30901ce17f23b0c5a9049d1d76084802a8ea71f2c24f87c68e9b0b1c164802a8e8b0e943a2449d8f9e1fac24e87da8e8b047c3a2474791a60cfc44845e38bc626e23a2ccf105da0b1c015473f823e0bba39dccd10056042c249472b812a10b2034cbb100d22fe2394c11105dd1c7e2fd83048e230cec43c4705932e22ba37fc6ff0e8d1c0630985fc8deb) (ReplayFast.packedGroup 6 0x2ce2035c26f00ba030c219822b17da11342298be517d601e41bd86631af600240d48bd30a962e1445d86ad1c26359c32d806f01ce050c4654059851a04e45818b84803f145c29e40138a9a33a469385b30ad60e242c0853c801b0df46934009843a2f8c220801f001a2fac00480a717da114c05b8b0d0012029c5f680a5001a2fac17b801317b208745f1806b17a60164051801f0a9620f43318b8517b605c407286ad1c26359c32d81a3025e01ba072c21d17c6004c5ec8663003e029c5f6800d17d620f45ed854b170a23ac29f806b17a6028c02c800905ee02940b88453016e22ec3ec8be4814f2f9c10e8be300262f6417b80a30a9604d2004c01317b208745f1806b17a6028c17b828517da1514004828317bd004e140800d17d6004c5ea80eb01d201ac5e980a301a6007c0128a7b14f20bdc0728bed014e02942298217016e0bc432481a717be0c2c277817f037e0d4a072cbe7044e2e1410e820b17c5003656582f7001902960098bd5004e009403c80e517c900360358bd3035208745f1801317aa028c0138025001a15145f680a500f22f9414280e5889a15e412b817f081902960358bd3014606a45ee801317aa03a406981330c92050c17882f517be0d946f18322801b290c00683c2802708745f1806b17a60164051807703422b245ec801317b6029459e853f01ca2fac221866f1c260552072c01317b6039400f8b3d046202dc10e8be302ee10dc586417784ea2f7c0098bdb01ca007c59e8231016e01ac5e981a100ee016405180d31b62361c13f82f106ae0c941f7817684ff01dc5648bd900d62f4c0d0801317b62cf4052853f01460f0213ac01306c62f6a009c01317da007c13f82f70f4e08c60098bed00d62f4c0d08077043a2f8c02c80a3086611343378be517ce384c11840a580262fb40358bd3034201dc10e8be300b2028c5ed8b3d05fa19bc70980a5089a2f945f3823186f6198c1de40a580d62f4c0b4801317da2f6c072827505e22b245ec82f517be02945f5801f016e2cf40d080a300ee016417e8db11b0e034c6b183570af20c9411840a5803e02dc0528d6285fb03940098bed043a2f8c00f8433087a02dc5f285791ac509d6072821d17c6007c17e8bdb167a09d21b1c0e5167a2b245ec806b17a60d8c34443ef897e0c2a1b1c21d17c6007c17ec433086e0bf2072c0e500270bdc10e8be3088a2b245ec854500d62f4c0d0807700b2028c336866f1ace384c35e8013078509d60358bd300ee068406980a30c91087613a821d0aa62f6210ec06b17a6009c10e81a90eda2faa10ec06b17a6087417a8bdf05060bc45ee83ef17b60d8c1aa43ef804e349c0518b3d07de09d429f806b17a6087417a8bdf05e22fb42aa81cb09e201dc1ac88b68aab2fb42de8be689e32cf40e58297001636d434d43ef804e10cc6884275804e0f2210ec0270792221c2278beb00d62f4c21981a917ce030c051844917ca01e402c866d1ace14fc2a9820917b1039e073806c834722a4073c0050409038e17a820480d701ac07180e5850a2fb2071c06b01c609ec5ed40e381c62f64140806a81c72c8459e80e500b6038c5ea8077014636fc03580b5004e34445f185450cd60f041788aba81cb01ac05a80ad01c62f5407380e5004e007c0d281a317d62f7c43d854b1c6e0a1c5f68b8517b62f6410e8be30b462f9a10eca7b14f21a2a0b7cbe50a7e2b3a09ac66313662e12035c06b17be1b1c5ee406b826a2f6402d80e317aa01dc07280a3004a0cdc0d1806b05ee0874219845108a611343378be317d62f940b784c306f609d41f7421d80d60bdc0718bd503460cdc09a8bd900ee039c07280a3004a29ec53c84f10a7e15545f1821d0aae15b42bc8beb17ca110c26188da8aaf108410e44f180d6038c19b80e5004a13c45f28579043913c6013806b0aae35ac5f182f701c62f5403b80a3034604d45ec805b09e219bc0b7837b0b7215b446f83ee8aaf01ac17b80e317aa01dc05181a3026a2f6402d802701ca039c278866f02de0cdc0128beb0ab22f94261821d0ada0fbc1bd85568ab315e426b840c8aaf35ac5f144f19ad62f8c220c43717cd0bf658680b680d701ac17bc0c317cd09d62b6821c80d72fb413a806a82ab25cc1e1406b96660bdc013887f17c62f7409a8bd90a8a016c0718bd500ee028c0d18dbf0cae36ec17e813f0286055455c806b17090bf609a8bd90a8a038c5ea80770146068c6e542f7888a110458f427581c609d4308813f05ee2fb419b80270032007c012862f17d60bf44df858513ae093a17ec01f016e06ec27742f781c60cdc0728025043909d6071833701ce03940128a7b14f217f428e821d866a095a09ac2fd01ce03940128a7b14f2085c09a8be30ab2157c2fe413594f229ec07380e5004a085c0538bed026a2e145f3820b84422b5a051c26d04162fb401280a3043a153c10b421d814608745ed827105ed082e10580a28463357c5f240a78aae1572052c42108ea13c2051cbd904ea2f7c1378bdb0146007c71b40a397b209bc5ed827517be09b46ba827717da11345f2845117c60dec2298beb003e09bc5ed827517be029c05280a301a6009c00c832505a20ccc5ea84c31abe19f4341816f07de15b47048bd7039a191c0198230877f06a40d28bd317aa038c0a8c1511c2d0856166821510cd030e0618b3880d7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12602486ce800f326461d8c931916001c6264649862234ca323c5fb08de11c40e98a5e8c8b1ee43a88969095627da317c42d1be610a22f3c1ef014901c603882388a2b0de42b0435f939617dc43042bd8a2e0af2042c0851b323712194c515014905b60b6832884fb0d4c13e835e8b7316b450b434380a214ec35541ed8b720d0a0f0c1e103da00aa2dcc33b067e1dba2dac5b513c203e407b88468b6b1d0c38680ff0e3116ce15d8b768b4b262c51545a38bde179c2fa85fb1695165e2b28a268abf180444f4443820e045c01543bd877a110a294c3f7145d00862948020802f14a400b42758c7609d22aec31f14dd156601789b08aaf11342da45558b161f8a111c19d044515160cb822a878315fc2d2429b8b160a6a152c0bd15d5020e162808284ef0064358420187821bea0c9c56d0325030e2c482a4814f0df459240798cce10b2035c0c9147d00fe0648692807b048c093804f15a9001e01e800717f100f60e686bd1b12194c01c80a7176203cc11a8c62800f073435e86951c2615140358c871bce1a6c13b81d7040200f46478423000e318c11c80c50b7a030c01f403d839a1af434a8e130a8a01e4346805d06f638ac5d8803d1ad901e60e686bd0d2a384c2a2807500f21bcc5fc8c8f0aca324c0358c870a97012c1bf8423076500f6687814f1822309c01e80d50c89001e2a28d6f1b12194c2aa8007014e152a2aac5451ade1a5470986850a9708d45d844f18bda3842071c0e3119a0f641ea83d11789038e07184f107be0f6c5e444f1996a0f845e140e381c632da230cd8d19110cae19584c6888b162c52c444385820052220c5ff16f110f628a8860886b084c19642c18b22352a0efc58b19d507763008a9481c7038c66040e58c76039205dc0bb1472167451d40bb8b32166c51b405780ea015c05d8da681e7073402d825b007201d434681df1b9e192c32282c101e60772130c07f04c1106e28e852104ad10361fd89d108ea0494027804710b90fbe2be82850b6d0fb631e8b4687831b9439784a7129d0a1e11c8287042d0efe2848b7a877b160c6a5401f8b02007a1ddcdc70f790e26418895b07322642032c0650f750de646e8d1086ef006c012812486c702b40e0432390360e7440e4313809e2202185c2e516150bf6064809c85ef18f46a542eb863a0b9a149c711123d0a3603c8a8685030c7c08c84930bf611bc2388a8e84ff0b0c414841a84eb162c3c1423194d607e4052422b81ba060a111c0c9043b011c04c42198c72072a105c5831b3d0816014824f04aa0a146fb4203863e1ca20a5c11b029507de08d8ab08397187456941a38b5222220bbc74d05d905c61d4849682df0b0c189811505d505560f588ce82a31644135414b83ee2ac20a3c027003a048a0a0c7f70fd6116c3e94139889602da09ac62906e504ce6128c0f028a2eba075c83901d630140a58b8c81d705240a38b8a81cb0aa41b940e3919a0f745e540d18ade15aa05cc51d0a2e15aa055c2c902122aca052c58f0a79028e1c883e310c90286126802a80ef07dc09082ec80cf160c2c8801480c318a421440598c42296201ac5910e55003e38d833d067e1c92005c5cd182100261fa80058b06285a000cacb17ba0004137823317b500060008435159600145ee83650a962e140078bd7039a000405c8005006a194c6c4820505e2002c10380e517a600241a7820303422f52005c00f17ae073401a86531b1208145ee8005000202e42a58b8500ae018433b8365001500d60078bd70a962e140198001015e2c3409780a716762f82007c22d17b9002e03b800b17aa19e4102400981ca2f4c00080b90a962e1403b80a117aa19e432c40058002001400080b90a962e1402b80e517a62f7c0d380091b7e379c33b8653015e028c5f0800f17b20bd46b883c1034600d429f8067014e33a45f1400f81ca2f4c5ef81a70a962e1402b80010172002433b865301462f845ee8219001e2f5a004cbdf01ca2f4c00080ab001201e40058be500b22f5c0e788f917c2028c3298d8901c62ba45ec40a38002152c5c2812f1619016603c8be501ca2f4c5ef800115922f6417a8e051b12194c57b8ae6801f0004057800e806b2c34000400f95ee1a7c5f1400581a22f6a000c05917c60004002844f077e2faa002c05917c600040028bd3034e2f7c0328afa800b2f9c075805917c601940078ac917b209bc2a58b850012050417880350ca636241028209000a14fc5678ce9016e2f945f08285014a2fb201acbe700b22f8c2a58b85025e088a000cbe701d601645f1800f15922f64137854b170a2cf40518be1006a0f7446a800100f205ba051c05917c60df402c8be31a222f9c075805917c6003c5648bd9167a11442248bed17ca16f403c83c90a7e028c0e58bde825f00d41ee8af0814703ac0078ac917b209bc2a58b85167a015c004868f0782001417882f50d86028c5e940eb96422fb402c8be301d3153458e40e580120542030c2f10012050c0978b0680b32f9c1dd800f15922f64137854b170a2cf42d1805907ae10dc5f6864f0a7e0a1405b806117a603a436680e481d3069c5ef8a7b14f206a45f586bb01cf171c69540e580ae05c2061c2590525029e1eb8af0814b0f7435c846106f22bc42cb86530ce60fb2051c143027901ae21b83cf06ed01665f18bd900d62f5c02c8bed0b46) (ReplayFast.packedGroup 6 0x9aa017c02f0101017602e828c8027114400944a78586222a210c4530841127e2538a02843f03044cc41a7834e087a24ec49f09391d1e3a38a42895318e4480449f8ea6127c25487d68c130c6c4f08608951b013c447494992922a32564c17903a52aee2c581dc9573199c214429984220a6411c4aad84660542368c591011a1b424c4c39b0732262254fc7c304712a3615188db063604845464a9182a22a3e14c8256951b1f0c5464a798bf60b8453c4a8d95b607ac11c84470b4702b42d14a87997631bc2de8cbe931f0c24203812d131d0ede02783b6914f37d4103473387360e6439948438bfa1aa424688429103191c1cf8a388627180c18988a7110129fe0f181f105ca22ea3a0c4a3095e1d02452c1f1009e0bba140c281114929ee2fd8a79873e05c6163831902e21d320fec31f0e9a07f2238c31b0bf611c453bc46f005907f64438025005907a608f86cd092e07f40f447a7863e1e9c3fd4a6f83e22caa477c8ef0bf90986147826094d7307c0a48ba894c705e437847b382fe1eca52ac12d05d1161e2c385ff14ed28e652181f103c628e2521c2e705de046c3a64a398eba1d341744a2f94aa19a21bbc2c706ed02260bc8103033e03b4044850306d635a443f41e983d22172514c3a50de1080e0f98202944f0e94163831893c307cc4a849d7824e00024e8c1d315611cf625784a30e7926f606f8124936311c44d849b98cf213524d9c1f3119d26c60fa81e50de1269e1a583028e4b163c39249979b0601ca412c38d120d129e25389bc8e97188441244a7894e1d2a4c8c2f30c5d167e1a3859e931f380c2258308931b05341814973957a263c701430988da274206dc0db0611258642e85fc8837010424b434d8506106a17cc34d016d036e16182f91c2e036c174431982420c621c9c5f70a3e0e4c1d98490810f10b426a80870cf10e4e1c98492830f03740c3430785960d1c183885a86330434378427f8c22084c18c87cd0c0605bc13f47cd859e1f3223cc347062a11e20b7c1f102dd257e06e812492830fe40304419883225024a7c45b15c92526162831b15b524ce19f893291b3185c46c891b199a226a4a2c6171253246c665889a922f35340e14909880615f247cc95f09c22582475c11f0c8e124a46fc2a312d61df246dc31b18f1235630b8968919333644b448858b5616b405b47c78f8e232444248cd86a2225463d88c98f8e0cfc46446578cae285a465cb3704a91c4622286010e210a0625882808c1304643044617932e185a45dc85d092500f64dc803c8cc302bc0e044158cc2071a208c4151176104c2088bf09177320c20b8bf4882b2fdc6468415190922ce55f8493093211c42378189116522de08f87fa91670ad41d945158bee17ec28a437786ee0bb21a0c2ad06811bde065809c8d071bdc34148b18dee387a33ec6f70cf919e637b86788c8f1bdc32341e18dee0782221c6f708850b4637b82d0853f1bdc14f42818dee0a020bbc6f702ed08c637b823082731bdc09c46dd8dee1b7213fc6f704fd068e37b81a291571bdc57c48a98dee23e2357c6f70d5d227e37b8a28913b1bdc53543418dee0d02444c6f712511ea637b87a8910f1bdc4a241038dee040a1a4c6f706911e5637b87948fd31bdc3f447478dee1d1a123c6f7048d1cee37b873a8e9b1bdc3a647458dee1d123f9c6f70fe521fe37b8afa90f71bdc71b48678dee2422432c6f71c81218e37b8a6285431bdc15040b78dee02da42ec6f719a121362c48b46907b16c410c801690730b1418f8ada86c3075c1b081509053261c4a687b7105225e2418c98712362c3c3e7482f8c06072a2e4c5c909b120a622d8cba904b180c6ef481d8a3a20ba195cd9307220caa40dcadf13011fb63018cdc8fc70f9c6b244198832254a3ecc4c312bd02861d480a08f970eb46a884968f770c7c33447b988a613ba3dbc95d016225fa015c6f70cf2245c01540a18dee0ecc4b2817f0141149637b85248f4f0414016c6f700591e0e1ce89148ee31614316476f8dee29fc12086788edb0e84248475d8dee046c3ae474f804a09040c4472f87a6315a395c3370fbd1c960fc826a8d1f1a3c174471b8c762962364c6c905d91b3608f86cc8e33047c3478a5e8e23072c00a46fb8d1e0bb2379c11f092d1b3e2ce84688d9b297c364c5fb092d1b1e2c78a588d87047c24c46bd8b2a17020a8c09502a1044608887fa8d7722ac61346b9823e1ac624b85fb05d11ab62c58b468d3f082c2fb8a82856b013c15a469388da335a304cad9155a0b2430481d38dee074a304c32118f22b642fd839f035e1a4c25886090d3e289c4d587ef12fe1e943f6884c8d3f2b642fd839f064231e40d7869309621e5c3f08969133a1ab44fb4609864231e456c85fb073e06bc34984b11a661a7c30488b11166225444e87b70ee21ab622b8a9e8d3f3524349c11915b21a3e2fd84928477086c11d46898afa0a144d24357816a0d5a05fc863109502f605e8bf7018a2fba05ec0bd017e3182342c82512551a0e66884968cfb187c2fe867988ea11cc01546778b3232ca339c5170b720fba2f3c5170bcd19be257874e8cdb24443ea893e86cf0d9c364466b951a2ea202bc14500ad0cc61988a908cc725244c6839b134d196e4838a66893f128c24f87ca8cb3399c3f846578cce1582168c35105a20402327c63d06e5)) (q (ReplayFast.packedGroup 6 0x5470545398c7602e40d786cd11fa08040018b470b960c6c68b856715ed02e618d80b8895717cc23780510767157c1d943ed9ade081c1378c7686af17ec237831905d9059e5dc83cf177502e60b386090172033429c40b98c0612ac18780b8860b14cc3ad430390b60d1c108c977060502e6255861d02ce182430183ed114a02e41828cf111fa0b9c33482ef0bf617bc1638065144e223c3f4856b06ae1a242a78239026a084448b454f8ad602e411082ad110a15821abc5850546285c2a78238860b0fb44528167060a18240f98a5503c6223c1be847111a90c1630484bb091e18f40df82ef11fe236c3fd81e304520dcc1ab830493ab0f841eb8c0088e32b9c58543ed8956059c23882e7003e17ec2b5849105ce0b1c177812111fa223c334861d0c1212ec1f6858504221ff411c4211837e0884108447182ce18240f98a550ad6059c0f181f1111e009c11481eb0c0611c435882e314dd27363338b1d151512ae25589d4917b1eb4487816d143d19c630986a88cbb33643a846518cba19444e644ab895622f431e81e30f51118e338846281b7084c06d47a984a2095405680b50f5129be4a4846111a929562b5821b01b512ae25589d585ce0b1c45e866904a927365c98b90895712ac4ea88bd1a39265e27580e3139912ae66c896902ce18243228cd90955252633389970e5d22f60b386091291223e3a68a8c895712ac50341678636059c290822f02cd20761fc81fc860b091c6944167860a180c0b3830f8c76072a0b3c16706360c14187881d14aa007c2b5481d861e1cc60f9856a861f1cc40b3831b060a0c3c173866905de08e42f7888f0aa6153c023881d0b7316143be430f82ce0c1428e861d061e159418d81f103c607ac2dc88bd11a916e61d783b506fe160c01385b9049e04943fd48bd83d6078c0f8816709720c14398831b01c6199c28e861d0c0615342a88a17137a22f409a47318636059c151822906ee19a43fe42eb8c2e1cc20b3ca6f02ce23f4175874d063619a41828b1f047206e432f821184222b0c05b835702692c7e0b382eb058e0c6c33482a30ff920be333846082cf0c140b3863b105d2b0e4428211142e0ffc05b416783c607cc537831b060a187410d81bd0ad612cc0dc816705c60534561879903fa22146fb83af01c62352586cb0d173a0f7c62b4b0d87c20f6c5cc425d998e26d44f2825d14592c2e6458dc31761273647c8c96863b0a141274305939a0c1418d8520860b0c744e6837711fa0c1431d831b055e159c1434b07809e26f2581cb9518920f5c6234afb809e0ed24e6c31b060a07ac4e6863b1a3a0dca57cc3af08c12736157830492cf2734639431d863a259c117815905dd259e18e83050c760abc2b3896711fa0b9c57bc2c7050d259e18281eb1a3a259a578caf1173d059e699816695e331641ee8c5e95d72e7c62e83d718bd20fe63e8c2905ea313a32acb1d071d05860b08a06894f19545cd4305860a1bba187c30f094d059e41f816693c7121c4f14ad988621022561c60305c604143974a97804e007409249f7815a070a33ec58d07462b0a2cbc603058a19f2182ccd90b2d0046308801081b70b0c30883050586184406d475385de0454334860303f21c9404c80ad16951cbe2a888dd1a0e0de2253c603094d195632a83dd07ae315232ac72f18b519461ee83d318610a1e14383728957165c18d84aa8c9b195432683cf0ca114e6021844702420bba255c4ab045e148668782ee895712ac31e8295168e1d4c29c8bb1192615ac1eb852119151d4e255863d052a2d1c30489490c061d4c230866708e210ac2c98a9703e63514245866913c317bc465447188e2354c24b47538a6e27842c9446188c21d4c6d18bae93c3123c1d089e08957182456c89f709561d42574c4710922124c1d0810d02e305c40164ae795ce2ebc1ea8bac95cf0f646dc4ad98636182425d86970a7e18242908c8b1b862ec46b6822f044e08d45fc8c3b189a318c56bc1cd01e627ea290c60912922d3c2a886030a4211c42fe82c5119514862fc851f0a422a3618c82e88b2f165c1008a8c940316642ce8a00951b25a418d84b9151a1a5a253c8ff094e184406f4a8d8aca270c6a089fc8b2f06f418e8a8d12d22b5c4e98d410b2d2b5e50484b3025611746494acb88ae26d2546c31d096604ac34b475399020f3c5d5469781761d4a29cc5390a6e1a5c1734a55951a0bba296c47f0bae14b2430c15104f62d2a2d1c1511b2e00d40e7805106fe22a4081827910150a6e2d180990535045e5288861020e045c44e41f984ca07e46be82e7022a2b2a511c52d0bae12124e4ca51074e288c0fd868284cb07e42c882ed04ca17e44e4426583f20bb40bb85f904c923864708a548f070e643c14ab3863e2acc2fa8ada8f7707cc3dd47d782061f5c378429f853e173a559c6030b1631e441c81eb054e2b6c6ef811504d6168c04c407783f201dc559881f075a1d32565c3a30e9927860b882e893330e943a6496b9a06241a480ca5110c2222e08e810b11390e5607783948faf05e416847a79b2e1fa401a47538b5e32623a2c4bd169908c6153858b04611bce32f82388c8f191c37941e983e607a2118c26b0cbe25aa03bccf1046202942fc807682e317ec0b84711858a1e9a1cfc6210e210a3631c85ce83d31d140f4428988de0e7a040c6250512) (ReplayFast.packedGroup 6 0x24344fa4299921624ec66688c280270afc63c80ef02e207ac4a880b906a20ebc46c829b002615ac56d82c70bde17d42fd8c7903d6180c547829909621b5214cc1590531004e05c8171057e07ac4a88c7901de236414d83af15b60d444a2858503fa15ac2ab858501de236414d83af0bf217ec1a88013142e0e1411a83a28aaf09ac258c90d0d860e8a009c23f075e155c009415d857e31e4077817103d6254456d82c701720d444a2815d0e6a236425880b9053512c666c8459896604ac27587c919610a6e43e82930e16362a0aec171057e07ac4a88adb058e31e405c8351128a116466c829b0dea0ebc46c870f193a057412e4459857e07ac2c28459054e09ac2b3890d0de5116615f858515b617d405c863f168d0fa61f7845311c21372009c013071d0afe15f8569057e221c05c835102e22514301868f1bbe1c342c481fd0c3e01cc66c83f1143a1bd46f785f0857f05c44a28681057e07cc33e81fc857f05c4340870d057e02e43bc42bf817205c4340845919b2221c37a82bf0962336437a88d9103a075c1f4481d85de0b9c07782b713b61e2222cc945103a147422c81e306391a060b889450c061a3c0f982ef05ce04142fd85f50bde17e416386808557241451a8939055628c2347c0b90d1e21f466c82be8ef3336405d86f51a8e19ba385c6f509460a4a347c171110e12c405c8cd90dea2364385877905de0b9c07782b714461e22258c4b10d1d018e03184848d1f046434749db8736288a4a2c1f1165122ae2fd85f513c11c3638684598c3a0bbc17381150bf617bc2fc8458910f05c444380b90052133412748879156078c0f8888691570bbc1738105022a0b1c378466f99b202ec49d871711850afe48288c1057e19ba39ac529110d1c8656f8b13146d1c3e38589fc8e1b07c40f1881d063a148c443431d8b060c742be470b87320e6c4c946818a8a0952193c32711e919be193890488b7331c22d4545803e16043f4868888b3180c40e85830d110d562568632860b29ac63d4171863605c2175c4af0fc228244ce86810f2d070611782e682e305c416287fb0cd207c405c81c1024a037408041c182e20b1456d8a1f0172180c0e0863903960d8c51741c182e21fec33481e3058a07040f8885d09220c641c8876d0a8607cc0eb8adb01720c14175836304360d5422c87130e6e1d7c340870c88b31c2c39a866f08b21512385c5330d761c822a2c70f0e6a2b94385430582e219a40f881e310ba07043fd8319058a2b6c05c810d0c06188424888ab06fa150c4a2836319ea181410d8355060a2b9c25586bb0f7a224414788c6838312e405c854506da07022a2c171058a19a40f881e315b6287c05c83350ff604341b184ff0a8a00ac51749a18c2e246c19e889a844723641a8813d040203ac50d4171817205c4111835111b7080466c89da8f130c9c47646b399b21bd2358c61d0d65181e37a80bb18fd088e25c817181720d440b88adb18f217ec09082230922019446c8607001e28ea303c35114761bd43038305895e1852111c17118f203bc56d82c90bea17ec05c8a1f091e19840c084ff0a06135c3f68b470446161466c8409082226843c44171860a1a3c18280b9021a1ac4248817111b61b04521c363049d28ee5738a2799562ef41eb8ca491b7289c52d46b18bf629da0b8c3a102e10c1605c849b11b60bbc17486b103ae07cc1648391027a0d4430d86f50cd60c1246dc0b906a2123c6a98cd90dea336446c83a30cce10ac46d4a1f8172071250dc00f0925276e37a8c7a9343238c69c89a08927124c5de49d58c061c646b680cf015a1b5248cc2c5040a1d32489c22f01c51e0e48c89130f0614c24d6c2770279250630e83a1128229623b0c57f0ec215f20c1c18302010f4e5de83d319491f9e3f383ca92f32d4456f8a3692db018c240496794762d4451a491796a214cc4d68adf073a276a481c40314551d1e24f874691ff06a461b48fd890e270a46dc411133922f60758722914b12dc3d4c4eb0f5122762758cd90f5121364b684d68f531f2464b474794362cfc4ef47198086111c02082ee8dab09ac2c28b4a8cd719ac60f450d8c3e189430e80730a1a2b620b6c7a5142a24140b688c08d87154c11c46ad917a2312355cb0d15e118261eb8c208be7275460145cb8b9617cc1ef83e118d917ce5d283db1745172e4b38ba68a43180c084811b05c222742fe415f82be12f453c82ec892732ac1ee8c9e87470e8c0b3c16707a60f7465143a3993a2edc1eb8c9a86f31b543ed84a50e250c6e510852081730e8c18d837901720bbc0d78a208747343c1bcc5cb06f202e418d85f3092614ec1d18a428927124c05c8379063606bc0db86450be615ac06d88a515d21aac58588d48be702e418d83790a9e14dc29d8565017206bc47e81b70c8a000c30188d10de5153e47583ae89572e9c63983d718e10de625580b906361d1c28c83790c5207cc29e4379895602e418d8d7d0e8e00a40f9801f0f51094e30182e106f202d412945398c2e20a2255c0b90d8606bc10084930ad60c6c06d890311a9116e4c3894d08b625e2249c0b9035e153c29c863b017215a42f9811f0e3212ac24945f3817215a429c863b035e08041d78003109914e629c85cb817206bc2a7c0b9036e12ea29cc63b063602e435c81af036e173400186030d5a14e40e580b9036e))) (q (q (ReplayFast.packedGroup 6 0xb2448c8189142502b600980b9015a0b142ee87fa82c3268441840ad802602b4174811f15b60b9c2b28add135a02e41a8822f0436080425c86bb19b20d4437a83050e4502b6009809b036228e416480b906a2004c09e816106fa154c2a686b9040212e435d8167015a0b8c117822282cf0d4466c86f5118a19dc46340ad858e17e42f786570b0a093c3fe80ad0e321b0a0b0c2c9027a15942fc85ef01720d4404d801302c231e4177822f043608ec0e08cd902ce05c4440820109721aec45e41718172180c2c98acd0a0605c20b3c0b90026336437a8c79059204f400e88d906a20624509888102ce19ac10087431b261d520e0c5ab0b5a218a0b0c0130172047c1a884b911b5026e0098603013618841628a3915b600542918161038215fc2be88270ace184a101c17d08e6100c26d41c1813619a41178013058a2b6c00a8a3902c237dc3fd810903e207cc0f18add116e18842b586030e5e0ebc25e85cd01c605720cbc9250e2e22ba0b0c0b90d4e004c04d82c50ff6065c19a409b802628e410180130052070405c816104aa007401380291bee061c201809a8383159c0e0409b849e02b404d839c8407080c009802902c237dc10281eb1521080e009820306fa1ae41be80b906a204ac25988d919b21bd412e8caa84070a040b08013046202e466c83510dea15ac05d81e9040612f42e68cb28463147c1188565075e0c6c10d873e85030074013802902c2004c05c8523050215f42c2824f015a02d404d839d09de00aa18dc2310ac2153c2f78add09750a06009837f070a05842b5837f0a4608c635c80b90aca2364118823b0ac21ca411384bd01c508c62f782e709660a020b0c01302c228e20e0c1eb0aba08c20b0c01302c20df435c8387038202e41a88cd90dea0c6c22c438583e6007a0e0c3851471058605c835102c2070403984190b120fa2212c48708f611fa20cc0b906a2070403981610c0618fc3f686b119c5070600981610382180c20c8add0bea039a20cc0130172058451c8cd906fe1ae437a81c10b120d4425e85cd16ba0fa62e38b468383004c05c8a3907f233641fb802715da0fa405c83510dea18fc0e08b4687d310941cec8010ed107062fa81c10be10c6e3dc84d482eb02b405785b682c302e40b0817506a201cc30180e6850302e40b8c54f02e1087629982aa82eb004c0ba80b90c7e1574101835102c201cc301856b0c5a164c2d585ad069105d60ba8adb0bde17ec0f584bb01720d440b080730026275405c88eb0b9a0d440ddc8cd0d02289a0c3c5230ec105d605c8013097623ac2e688cd02ea08bc38c82e7015a0b1c127417581720d443598a2682c3004c0b0872914720dfc05c8171002628e41bf86b9096505c648988d882c3004c51c816106fe1ae405c85cd119a0c6c0714161802628e41bf86b90969004e0c3821d02ea004c0b88711004e0b144a280b905021d2c0c1847309aa06ec4588df702c10afe50089ff0b36281214cc29907aa0f845e6429997a20f64661416199b21eec2b584df0e2211cc3fd80ef0cd2075c01487bb1a5a147c2cb838f0c0a0e4431882bf0532058215fc9e3053316644b34281843a05d400981710e2220e405c8027058a060c23984d509de02d42298df7145d0986319863111d2177c2708717117d08760ba801302e21c4401382c501720fdc0c1417582ea061e00982c50c42180c0b8871111ba1544309417582e2061c0ba80130f7634b41d7866903ae1fec3018567045e0874071821919b2245c4bf4175802619a411781710f7634b41d78839128a027c0eb8711004e00a43fd82c50172180c2b5821d02ea185c3e78785129a246c1308986843b03bc24d821c8453100c0c1421d875e08720c3c01302e21c4416281870ace1eec69687fb0cd2075c3108603045e08a430988dc845303bc11483af0966038a114c28104521c144aa8b7510350a064ab895d11ee224a10ec21d08c208a653e897f0162121a10ec3af08c225746698892830f05c40098187017219a43dd822f043a0ce41e5421d9a5a0ebc3fd80ef0cd2075c10e80e304520a042eb848512c62b7c1ce866285031e0c297897b12fa371c44c422992ae256c48a8dc71125087669687fb01de19a40eb849b075e087423084810bae14bc4b1421d875e118420c84fb12a507e62998a34830f004c0b887110f7620e44a2809f004e00a43348d2d058a180c1d784b3025605740bac22f04522524071415d875e14e2009c171128a02e415f8adb03d631e42fd85f912a203bc00985690aca163c6be81f903fa0e441bf837d0cbe1bcc54583ef07d216540578453030e087413585e1046a071c05c868106a21c2c0ae8895186631f43ec817482bb02e41a8815d0d0a0a042518a090532371c45a470b81721a041a8870b090e34fc4ae470b82ba121c140c281186605d426189b68de707ac56d82c70bde17d42fd8a8f0ea50fa61f48a8a8d031bd43e385578e1629f20aecbbf194e0f5c6564063978232841ee8cae802705c415f81eb12a2180c0ae8adb0bea004c6ef894503fa14a42ab80b919b205b437a8c7901de0d4446c86810d5a31fc031868f8b322792031c39b00c51a0666c867d8dea12c22abc0b902e20afc0f5895118f203bc009894503fa236414d8df7096316541aa401382ba0afc56d82c703d605c400982a71566162c135823f0ace) (ReplayFast.packedGroup 6 0xb8466c85dd06a2236437a85f107461544129400580c2003c3238013063e02e4119822d156201ac25c80e30a9a199c002835100761bd43878493193a0f845db403b8b960d442ab849300c61d0401d83790b7a333a035c61702c10186007801305c203bc30e864701720c7c30185dd06a2236425c820101c6124c2a68d0b0cce21f41498465000a2624241403992720cf4460402f927a0cf4462400f80260c7c05c822d044a003c017803900c201ac576841480d71b2417685ef0bf2158433086c480c302e4009822d005e2ac40308039001e0894364867d00d5027e37a835480d71224558860300ba17bc176405d8a3a01742b040619532003a02ec51d0c3a15343628657016a059a01cc013063e12e4007402f801e004c11680b9063e0b8425c848f005e0d4446c8cd90dea17c41d185490aa221d2017c013063e000c00780b9045a089425c848b091e043409082e10c06188436e88750aa200e466c805d125200bc120815d1bda0e3a017c6210916123c2c9862d09fa33640178cdf09a900be66c80b3005d017605c853f002608b4112800f063e000c25c848f09160b843108121021a1b7443a8551007201742c88ded0851017666c848b091e04340c1896919b20c942a184a70ca2017417a81a7118e37843de405d944a0e8c1b6887e8073004c08682e1017209340ae8229071d00be2a180ef094e194401782f50ee61ef46a788a2805f03e450487e10d322c3c48e400f80260894116823301720c7c01786fb001d00ce5de8c5318d6310c60b8c2b195230e465280c1006609bc06a81a100b9003e01c8ab111b2003c0564039956214fc17685fb056e0b2401c8cd911b2003c1a8806102e201ac3338a2a80d733640dd40398bf217bc2fd88d9001e0d4429f86030b0600e413580930e9a01ac6fb854d02e101ae03281c08073160c1a888d9001e17c401c868880c30e440b68529076a012c1008c5318d6310c56b8bfc80732364007835100721b9412e403998a631ac621826f039a081c0798bfd0a96124a017c013044a08b41198003063e02e417080df005e0d4446c806119b21bd401c80290d8201aa01cc0b9005e0d44009831f000608b411282e10466037c030809f19b21bd42f88cf111b2048429f860305aa1cbc0b8848d0a8e00e204fc39311b20d4404f80290d82336437a806a813f18743018357063208ec2a3837f0afa1614521406191b20d440908cf10c06018466c86f50dba0a0401485f100d612342a385fd0aa20a14513406b82e21984688406181de180c30e851d0d62018424685470416336447a87971a7227ba030cad5092201842f686670ece1582017c0b900260c7c0018233045a089406f82e1054a01ac360802e80d733640908cf10dba188429f860305aa0d5c18c823b0e5e151c1bf8391013e24a401cc06b050a00e204fc2450afa027c314850509be0b04173891b1b02226a173c2eb00710b063918ccb0e590a9605c8013063e000c119822d044a0b8406f8cd9024233c4310853f0c060b54140802904820934017848d0fe6151c2a882a5130e25fc3818984854b0a146a98038850b0a645048599140d0a061ab876d0631037e06f88d905020804177425d86f209743af8b0f0e59037e140837705c2180c31082851252037c160870f050203bc35585cb01c609bc2a4854d0aa21b6c4de85fd008e1194152825d0eb61d0c1fe8736854b32ec6228bff150e0a9465c40df850a24a414080de84bb12944578ccb1249037e31080e30a92154412e89bd01be18a42c18591008e141442f84d108550b0628e862101c615342a885fd0cce15f412586290a0a133c08042858c2e1b9430d425d9572038a001c0030ad5059e2c289a48007004c11b800282bf059c025876882bb0c644e8402f802629fc1628cf101720972001c013017218fc18f8603046608b4112815d02be00bc160863f0c0614fc0af802f077a2ac41bb82c50d6218fc1de8281152e173425e800310be257c06e804705ce0d3c5fe8c5318d6310c12880f3039a0a141f642e790be18fc1de89a104a202d40c180e30856134c345402f8b9a12f4001863f06a223640e2818b168e336437a8c5318d6310c5de802f17fa109c249415f838a1b340af88ea84bb2b540c1415d80260c7c17385cd097a0ebc0ae861b04ba1c3c65d42ef86a2003c249409b81361692173c013063e0b9c174c01301720c7c0e242e7897623aa01ccb0309562bac0e683ed0d1a192c171803907890b8e2f98b88853710c438e862e85032a5c57d423b82422222118c661079505c6118817107a508c664d8bb707b2327a111c3ad133107b6246870082db1ab468f816c8383080451341bb8d5a05b46a0878882e30f7c1e88bb8815b0ebc05688d8801f07b4149800f053502b61a880ad0972080464f40ad8e1e02b439e8a7c815b1ccc1cc84af16ea02b207cc9ab146a1fbc07a8938815b186c451400f81f2003a04dc94712de25ca009c6030026026c056821902e212a404141718136180c056821902e207ac70541718136180c056821905ce17ec2fa85ef0b62232a056c0ad058a1fec00980b90bb902b605681710b5e02e466c83510c0d05c60dd82e703e605c20ddc09b002606c4056873100261cfc16480ad0bf228e400e82c70bde17ec30e80b906a2180c0b88545040212e44e689d5037505c6056856a82cf)) (q (ReplayFast.packedGroup 6 0x3ce03b833702fe123c3cf86051a1e18cc23080f2823f047c04cc03300761fec077866903e6075c1628adb19b2026208fc04f006600ec33481f103c619e4447840309b634b416280130666086c07c41198256321a082c5950c6d026604c8aab015b2b7c4fe409982da26ac3d288690fdd013e01d82c500661fec33481e315b601ac07781f303ae336405c860301320ebc0e080ad043213ac259812b009d02b60e0811f02da07e466487ee813300cc01d80b91a5a0714019860300760b1433481e315b61fec03581f3043215aa01dccd90066004c04c81191366070401d80ab03ae04b201dc09902e2041466c80330026055401d8119136605bc05c80ab03ae078c0d3857f015a16a458c412d8e4227f208cc11902e1026666c80990402065c0e0817101de23f204cc03b0c3e00cc00982c30c0605c408681210132058430280ab043611b409688410e56135a04cc0130132233a0cbc0331366004a01dccd9032e02ac0f981d7037600ec4b483991339070638787b683771c8401d416782ce0aaa0cbc1710156075c07781970066004c4d980b919b2069c0dd86390f9204ac4b684f713a506ee30180330026187405c8cd91366065c05581d715a6069e10e8aab15be0aaa0cbc61d017205c408c81890afe07740e241898066004c4d9856a83070834107824e82e300cc699801282cf059c0b6c5310bae142424289de82cf2b7c5554161931e209c184415f8fb6264c03f878e82bb1fd468f87ee823f24e449d891d077e2492065c99109a900e61588038812f025c065803881f3084419a40df83e2078c69981050161035617c83348163081437840ad8a4a2424378407180e202da055c8cf0005027e1018a388133078c33c890303a50186517820f1081017622983ee808f166c2e040338622000a017c319001f160c4a04003801e02e40018cd90dea0d72007c0b9001e000e017803303d6000c153858b04d60674558403b946626ac518883b142900ce01781eb1562000c2c582a704d6011c122803305d21d2c04c80399ac60a32017c0030ad200bc01982c50c42180c01c811f0c8e19c402e4039800600bc30186210076005405c8013006600e441e831f040100e666c8a331462230401c859d0c1e18ca01dc02f01720b1431080030c0615fc4978a950076297c32388eb03c607c43eb83830d520dfc24d86050afa165430a82608077180c31080030afe2a54009831f0b9a00ea027c7c9197900ee53e802f009e02e4019803b0b2a065c03080b1090e03bc55881d70849018651880391a8d013e02782c5000615e4310857f006610a43098312807700bc009822d0c061884001857f00660b1455881f702120184292803b0af9013e3018621000615fc54a8013063e02e46fb806115622b244cd403b8c26209a017c0330172004c18f82c50076188400186030ad208b411282371562013c174874b015602b42458231091e184c37e887501aa037c26f84ad19b20d3c31880f3094e19441d182f5013e00ba079c9850b3a260206fca670cc220d206ac1d500d502b61b181010d2612443608250815718e455882c50c42180c54b837710be149c30984b911de141204fc59d118501de567887714cd01ae115885e809f180c10c81c48067159c001c003017200cc66c804f127e231c05d8716809f00cc05c8cd9000602ec027806b005e0cf422f88c280d700cc05c80031cce19ba027c0b90066336449e800313da24ea001c565000500ce05c804f0066019666c866c806702e4009804f19b21bd40018565070a145c0f98237044a08cc18f809f0066088c035807700c900ce04f86f506a2145c2c080050c3a02b406a872501560544563808f07622a2c1f7838108a604f426a818901be12e4100803318a6073462140df8c26148206acb0f0cb102b604f86f50a2e187430180650e4a2b1c5458175147e09943098b0680cb2c3c032409f8dea399c49d406b8c3a180c0f6404f8172013c031ccd9127e332c463404f800615941228cd9009e018c2e080030aca091466c804f00cb0eec3f840638b36018a027c0b900260c7c0018565070a07cc28b82c5049a33642c0893b0c16166c027892f03d224c41a28924809f2ac402782c50c660cdc19a80dd1452257a031c8c304c61fc2030c24d0eb9017655882c50172074c0bc810080771fe4080400f99b2224461188d28007000c2b54005959e1adc2be4003802608dc002803b001e180c0f5806105da17bc2fa85fb1562017443083af0026000c45980b919b21bd416485f904660894031808f00ca12c42b0406390c21b543b484ff016a38cc533405d801e00ec0f5806105da17bc2fd80b900262ac40028603046608940a883af1166126c02e4061807607ac002800f0026047c55683ae80770014001800f002602e4301822d044a00ec55882ed0bea01844758a7b0772126c2f785fb0c06017602e85950c36027a030c5ef0bea17ec30183af11960b2416385f9063a0fec0af403b85c2047c57d83af0bba0812002c0b9002600140f5803b156223641a8800f04b2191c29f82d5046608940a88cd900c100ee00780b90026001466c81eb04b2191c29f82d5046608940a8803b06a22364030c6f50e1e2edc6208c5118d22cc40e6826f114d00ee009800f01720b842ee400580760014009822d0c062ac445582ec8077003c00980b9000a) (ReplayFast.packedGroup 6 0xd2c01e8315037e0da405b80d10ad601dc6b68d0f088e011400c80c31c2e33642788497097208040174077807a027c1a581bf016e0c541b480d10ad60d1c11c807701f21e6c2298aa081f30da418a823906960d1c58c40778ad606dc31e84b909fe27c40ee855f0396077c2e28077022a042427880f9092d042613b815281a3027c01e8347062a15ac068811b0f85034604f834719c1027e18a8109013e0abc2b5409f807a18f4373403d8976191401e818b013e03442b5853f0426030618a8c4d068e0d2c1ac82f106d2318c13782091bce1a6c0608d6d14421a82060cc4d18c609bc5d8823901820a4412c8b1881a30c54157863b169a36dc31d834703ee358204fc3150456034201ec9cf0c8a12ec18a82310976191468983750796027c01e8127182208ee66c85b484630c545a68611042611e4078822b069634a41a682570b0a1e4401685fb066215e4210854d09ba027a115c315021108a62238de9083507c6259863f0d8d05ee432826a80bf17dc02f885c828f051c24a4097874e025a089c58f03de17fc46f8a9b19d500ae0f78cd90b1e15944ee88df03e2023c106820f0e2a19e4426825702f6145c01586f0818f044c1d380c680bb017400f413b959e04ec214422382461a44012820a843b17fc17b8581015908460eb801e8417060c4d3824e840f119c195416f8aca045e28b83a7022e0b5c0fa885d0d0605bc22140ab81560d7c4d889ca840b14d4058405d93d6093a015c5850806017401542038fb603fc3b141fd83b61d5a051cd1f014615c2061c0c3085507de1b981b3069607da053c147014d07e60a3828883ef15fc05b81a3101a22e20f9c11d056a125a0f8c4eb0f92074432284bb198907b60d980b683d725dc42641e98bee17ec3c841e3873620b20ecc0ab0e760ea408e849883ab0ebc25981c10256074465d41d38b1202dc061862e83a3116c5168acb130d071612184428377090437841a795061ee4105419b8342066c0d08adf034e1f4c1cc87ce8343068467d87f0834f076c29588371a1a20aa0d2c46d109906866c78cfb10dd066e4c08399135d065e02681fe831318743b8418788f236940844177846a08bc0a841098426184408441718b0a2214016416f874237dc1fc865482db0e841fc8267085d059e5a8884e81e30094166820d0fb9003e2c180f1001e040a096c82f0851017602e857c824304b42fb8120805709e4015416182c223fc60d416183420694614415d818a03045d74155825210c20a7cdf7029b0934378412d87f61862092c58309da37c4508412184161ee44e24103849a040a08fc7f9027a0b4c19a40a18142348a08dc79b01ca169c0df86ae822b1b044a5410d866e249a084c435072e385a07cc1470792102c22a40f38792118204dc581013502ae237876c813702d4339403d807a2afa03bc46d00ee026c05540df804e04240bb40dd8c760e7a06dc2a1048e0dca06ac7e91371033e165830d0669032e2ca88a0816317dc445849681530c5c05440ad85960d1c0e880f8815701dc55e40a9847202960a7832c813f13ac64b8c8b19262ec41eb88f88113130439d885d0de2123c0444099854636aa04bc0a5111621c2045c0cf04d5020e0df81a280ef051c4c7406b831a1a82030c3fb041609141f784530b9100ee1fd820b02ea18ba01cc595151500ce4c9807f0fb500be0e08c86805b147432b401399ae217a008c5f70af9000e0098011058a000c18882130f3205346994011802602e4301802d00060b0c3088213002237641a9827f016a0a2c28a402d8066004c06d8002802700e400183111a660554162801303121d2c2c4802d147200546fb83f90b4e10b40cd808b01a900b60018311007205540c480130b121d2c46781f103c634cc162802f00d61a1c33c80dd005a0fdc065402f800600e40c480130e96233c0f881e300761c446fb85a7005e19e42778a82805f062400980390006233c188874b03c634cc017804f8256336427587c90966325a01dc0030622062400980390e96233c0f18d33005e04ac66c81f1024a12dc4af80e112ca1ea201cc0130072000c0aa8649119e046c08481e3016100e6027803b0172000c0aa8cd9002601dc0b880ef015607cc0f880390256018201cc5890071018647a806112560cec24085db064d00e601c8097053501de027803b00060c440aa801319b2180c30e81710156377c09580df081a2292027c00302aa004c161831102e2043409080b1005200b201dccd9007602e405581d703e625e4155403b802602e4001815519b205c401d804f022a08140fe404f81de103450487470b361f842e0892a8077004c0018155021a048405881e3119d004e0198013058a2b6c01d8083006600ec00988b70cd207cc66c82c50ff603bc0eb81d9013e0264056849e8027013c019801302aa382c46740618f562112027c03b006633640278061002605544d98d150c92233c07781d703c628e403b81870b9a100c04cc96d13be2b7c4ec4077875e173425a87e7122620a2030c04f0066336405c86030432004c4d98649119e03bc0eb8166809f00ec019892d000500ee04c8033007602e469681c5023e00cc01d8669058a2b6c027868702fe004c69680610ff607cc47881d719b201dc2b5863901e62b544ac83910152343c0ae8533135628cc3d28a3112fe01fc2ce829905c5)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c08d86d88097146429e4019800600646918589014e10a200cc019011a18e402583a108da0e9c05080810b12000c32d80a71321012e00c808d0c72020402583fb010e0bcc0a9404b8b12044c0258113011a18e400c80e10ad202042c4862f076a02bc01484ef01a9012e025842c8227000c05340e1804a1eca053c08d0c72158c48340878b120fec34f824d010e068a049c0a71181023604683fb07e61624371829e811b162430f862d0b1210b42f2861900321624064862e803316240898093054e0064135808d1162173a00cc0190b12099c2164093803218e408b80950c7602340e34019854e00641fb858903c2024c135401982260fdc1f98589004a006444f887f10ce0234135867b01c218e427740e18032187c22080e08227044c40484d508e6045c049c0930375045e2c4842c8227091400189068133166404c41098b6a275a048c095012103b6014801d03fd03861d986e881bf21e45da40d38a22059a068c003009204fa065c9e70979028e093812301c2124204cc50b0145025e09c803481231ddc0cf40818242005203bc091075610ba034c33b01a1009e04c8dd8800f001c01385690bfe1ac403b863e804f001c2ff86b1012a33dc11f8862800f009c0bb8006804f07bc5564007800e06c42b4814300ee02540c58259004e025c14a81f1025601a2013c53b1b2d001e0038029004e00743d34007800607bc06f8025012a163c21680cb138e034c224844d1b2e0e9c2ff8151010217a428182010466088400340df812a163c21680cb138e034c1f98d97074e341c0aa874f033d034e0da858f0bfe2874566850104f21dbc07886de819715a403b846b012a17fc31f83bd19ba205c28640c38296200c13380de817f138449a80cb0c61026e432855480ab01542b940618056174a02fc48f0251017600d89a880a73364463404f897e13aa01dc02b00290016001861d009200ec2f389dd0096090c0198315000a1bc41c083a5096633640958052800b00ec0a185e70a2e16042b280050ad208fc4ee81ef00660c5401582f101a604dc027840f00ee02fc08b86d1024a108c0c2812b096602dc6478161191630d46138c970866130c1bd83eb026219d435a404f826e0b3c013803b0bce277402582431a42017c0e2803f01d900ee001861d0092145c0198315005615a42b2818300c200940f2824900e206bc0c0804f080200ec0d2805c809f160404d8117009d026e2758cd9022501c61a0807080c30c5401985690aca2734015820b0306093c09b834b013609ec0d780a90e3e2634052818111522134030400b897a002a019c0030c3a00ca02ec0c300b903e666c894c80571874001802b006706f4024402b82e233641a383150212091409a814110b6167c0158479000605a407c8175116200cc53381138f92074464a40f9848a0c541a38109026a050417e859f000600ac23c8a8b0afa044c26f818d08220e440d080f91b0a28c20a0c02b048a10b406481528213167c015831508f2091442d8347028233640c3810919221bdc5fd818d082632520c6c9af1b0a26d20c3c24500063364156859f005611e45718a8b02a6066c4fe41538b0618ba0a0ccd902a50426084802b062a11e42cf814082a7216c26f802b062a11e42cf800302d209143e48a6700660506089803a80671e5c0c8803302821b8441b4141831e01fc08dc2030f69044e2fb85eb09aa0c1a015c18702e2054c42d81130c7a366c18a859f0006092c12283470c3a046c196802b037202dc1fa8401013a33643e48c3d192a31945fd825b0281061e1b8811282a7054c0b8c0030c3a06bc0244153868e046c10d832c8237044c31e824b10b62d14269840103d606e405b411382260c541a38373035e08841814113868e0c5442d837306821004084cb4504420cb207cc873146a363c3fb40cf8fca033a078c1fb03ce1bc2030c153093204ac4cb403b8b06018401d40d18b3206ac31b84c30dd9030e04d8b18814f076c05340c18c7a36ba05fc5650a2e16341fd803500c1029e0018804813f029c1e4406b97e62e1c1eb8bf68093336418a802f0bfe00ac035809f009212e410081b7024e16d46084049862a00bc2ff802b00d6027c02481bf0451027e18a84bb0c8a014e2b2856900a61ea434b8517034d012618a802f0056027c0898303036e01240f281f50a76088c3414049862a06dc2ff806b060608e414e80490ffe145c2c0824f0f9626a2024c5ff00d6125c29b88d08057089c024802f062a02fc25c8201024e06dc2b4802b19b20c540db87a90e2a060a05fccd9005e0c5404f8113043a338204fc31509761914055856900a707446494049805e0c5402984b90402304430d82010972083c10683150b6a06dc2b480490e2a093c015c02b00ef0a8c0f7815080a701dc0db8315005e01dc089820d0442027c17f83010bfe086c52882fd00a614d41d6896080a7014c341409f862a193c03bc3150976191455f889c809313ac0248c9680d717b40f4404d99b21f22024c6ff017e03f42f1403d99b21d8a017c02f0426027c1a3803d062a0d640db81bf06d201246b68a211a1e111c6f480191c2e06042788497097208040354049862a027c1b4802f0c2203c4109803d037e14fc11c804902e2061a024c315036e0d1c02481ff134600640268e17030213c424b84b904020634060402f813e) (ReplayFast.packedGroup 6 0x342d8412f801a2d2a091c00d07790456006821881f3003410a40f7801a215a07ac00d102503ce006885881d7003467540e9801a352a06ac00d11a1033e006862c818b214c07b87968163166442740a99706232204cc2130c220b2c06740858732232203cc5d50c6501be1cd88c880db16040b740578a2e02c428c851b075a0352018c099004100360188b49119200341ea83db168601b45a0400d801a08dc42a800d046e058c5a64031846e00360068057119200c41ec83e116d900c6018805780f2015c006c00d01e6189c31580e90b9d015e0378b710c0212cc27f805680df232402b83d716fa13fc30088c907ae12cc5be403180de11f40188a4080df1804100405780ae003407986270c56173c30088c901d20214075806f0e91021602b80798c0229b452b806f82ca12e202bc627093614144b8405199b224fa018c15b14ad0036464803101ea17fc0068a69149e014452e8057149615ac0e6853f13f62b5c34a8a3d1c2627a45528a6114ca10dc1bd83c280af00344fc4051801a27e40068a69079e29842ff856b0a9a29d421d853f07b629b401880c501ea293c07986010472292c07c8051148a06a453884ff1a01003601880f501e617fc30086030e72003458d8057141e2df42b5853f169208b407c8afd15a2282c56b8d891526194c6ce8143028a045455a4057801a015c5b683d916fa01bc1168b4880df17fc2b5853f01ea2c6c07987390062180457e8a0b1b12194c6ce81430971015e2ff8601075e03d458d80310c560df44f486e914e62a4c57e853f15ad003601880f50bfe18041ee83d700ae2c4458a83af13d20d0c006840f150a2bbc59182730b7a021202bc3d707ba015c1168b410c020d0c5a14057806209bc1f083dd01ea03cc2ff8601047215ac037813115ea2bfc1be89e9001a1dd407c8afb15022c145808ac1153a10ec0d4805680df14fc1eb83e107ba03cc39c8601141636243298d9d028601bc25c8b6480df050c300806d09722dc2036c6010bfe0ebc3158078806303d407985ff0c022cd45298b090e7200c43298d8911920f741eb8b2d165e0d0c006856b15e628344c1403181e617fc3008603025e2cb4091855b0ab201b40378af3151200c40a18aa3164e02a44038127012a0eda091c0f3025e2cb42ff86010c560f5c1d78b2f00f327a403c4115833a049a07ac0f5022a154c11281228263286457e412381d6232208dccd90fd504561128a5681f318040ab84b881eb17fc2b540f381e603d4315866701f201e44f4842881f317fc30083af04662d04464823307ba2d2207ac233168608cc46483d71691036e66c80da81e708cc11a8a5681db24442cc890e81d72d241eb8b4281bb000c02440db83621d42068c765124d033648281db1021021e00c8087120e0fc427440cb99b2280a025c3a5009501460288d78819301446ae40c1941237843f040bd86460e640f140a986160b9435f40a1800600ba04fc7af0b321eb202ec9ed00b9027616c8530812317643ac408381ea2322035c0ef012101762b28a0280a3336437c404183de02a2005c621018100060a180010976159c0a18041000215a42cf8621055e18ec02e81c31a26273c00580c90abe01ac360898b050e04f4028812301d501ae0a38ad5079a1014238841101f1017607985690c7603741de83af0b9a321c009ccd9038100060a180410c42167c03581bf036e15a427982af0c760d642dd8567010616242c585c5013a0004009805d1092065c14340138c76050c04f813f002603ac27f890708aa036a009cde9088e08a455e801b0025000605e812704760ebc6038c0f182a0004605886d0876105c231408383ba173c093823b014101ae0db863b0afe0774093823b02350106157806b008215fc31d80830b9d010603580410c3a050c02440418286032c00580ed019a37a425d80408017049c11d800a819718ec035861d0afe06dc0a180f30c5901ae0a18135026e01aa03accd90f2d01ae0a181350282032c035860104762a9a035c0cb0ad223540a1813502820a542b382af0c760d642dd8155037e0344075815309fe05740ef8133176610e4098809f08c237cc0358075022a09b414b869d1ab218245c64115855e074c360811513e904c611d8923181a0ebc67484510261034614a80d082ab050c09a8141052a055406880ea82ab050c25d4153980e30740a28ba08197050c09a8141052a159c2b482af0c7606dc09f80eb097a032c2af81250d8204541434141826e15bc0a981b701db03b4079c601028103b62b488d50ade0a542b382af0c7622b42c4858b01da0a1c01486c101e503b6076811501e5054e02e8da4828304ac3a24137852a012209ac22f028635b42aa80cd088e006c12a41318b12173a094c1cf04d5049631d8444811735b404584468243090400a411b954e2aa431640458932011445d40a399b21f82020c4990082028a016c6110059045e00180e08147028c24c4087810e2092056c02b0159044e2c8816c81af0b3c06b40e199b221ca004c5ab0011004e2fd801281ab298c42f40bb862a2932054c2a306b2216c23c859f068e0c5409a83730efa18f40cc80c9038602a466c8143048a16bc12c80bb187e319c63f8271043e089c5da40af867624fa053c7130f6a03f43ed40a1954e039a049c3e30ae1023604987bc810f00644b540818f6a)) (q (ReplayFast.packedGroup 6 0x8044a1820880e70914018817d0c420904134832f033e040404b8079040213bc0f881c900e5025e37783e31c36032c3088137071a101c0a8807388d6043c6834031848a025c018807f03ba1bbc03980e5002635cc52483e702b101ce03981c2812f048c024809680e716ec0398123012f091404b863e80e701fc0ee82450dde166403987e30f4101ce06186ee806327cc0398245018a048c31f824100fe07740b48073048a1bbc06280cd006204862708b17138103360d7816e818b1bbc0e180c38dae0672039c169009201cc3d084e1048a030c58b81a68187000c0f3407380e60f9c26589f2817708f40d982010272082204bc123047a06cc1b8836b012e168a05bc23d0366025c05b81ff00f102b62b2808d8dde021e06582bf08bd01fe0ef82450ad214fc15f845f0ddd01e60be82028093091409080870186052c3d34033837a002e0628079036e0234005822900fe031405682268017000c0dd80790066088c00540338066000c03c865d062a000405d82bf0b5e2d4c02440bb815a000c06282df01f605d42b280cc8017031400540338c7a04d400181bb006601e40db808d018a01fe5b9819502ce01fc0d2408d80f2000c0ae80c5011a0584056815a811b031407d40798c7a023401980bb068e0cdc00181bb01ca031407d82db01da01e2046c003037603940628b7305b6089402985d90eb201ca005c2df05b60234005804c8453000c0dd422781f605d40bb8d4f02c1083e5c68c27041e3082112c04d05b5088e0628b7282b72dcc0ad42218b32066210fcd1f03b903160de865d036e02e4062421d862a063a10dc6a502b5086636980e6842b05a410041e9800607a40d08513034505ae05f89350c160f8c1e080ca816302c40b540b5828e02d2107c3d91191083625288c884171174464420989ae0e2a101c4d90715080626d838a83ff0fcc1c541fb87f60e2a0fcc401071507de201838a83eb139c1c5417f82fe0e2a0bec17d071507c6239838a839311d41c541ad8c3e0e2a000c003000101de2c68076825b04b44644193911a07720b5c6ef02d61bbc2b280b282df12ec0ec416b8ada02c422f80ca805b084c01641638b86212a0acc1a51996066a023c047019504fe50b80ca824b1c240b04119830e0cfc0b641118d4a0692059c46903b9026e0c2849d040d013615d82b902dd01160d081db034500fe22b88c880270a9c01f8013008a03946ea403f80260114072809b0c720d9c0e44013808a162c3df8133007e000c2b48245012a1bbc0f381dd0026347a01fc13301ca162c01f404581ca375c09280e50b16011401fc4cd067200fa022c283024a03942c5804508d600fe01f824503ae1bbc2b48b5103b901161228125022206b42b48349010e011437781e7023204fc711804d0166324209fc44f15f2232208cc1390325011609280e512ea04440228087848a021c01a4045824a03944ba81110ad2058c0ac804500260ebc08c404583ce090c022412581ca04cc31c809b8b1609f2039c2450ddd009e092827501720aa431d858b004e2aec08a81bd0cba00041b280730fa220340fc816a804f026c31d858b004d039609f82a90c76162c2e785950ad2077423486ee804f009c067409b824a039419089f701ca0c843bd8d13013500662b486ef03ba00640f5c50b119234340ce40198ad21bbc0ee801909d6241c3ce84c483cf162c0f3809503d600642758907085907ae0f381bf00d701ac0dd41e99a1a23220f3c1250dde15a40ee850b0dde06740dd80e70e1206fc4ca8b57071507962b281dc83c715a428981dc83bf159406541dd99b227f2076ccd901d9031666c80c4819b3364066405d99b20172060ccd90181057e66c815e813f336404f40af99b202ba046ccd90119029e66c80a682133364084408199b202020eaccd90d2d074e66c81d483a3336412f41cf99b207420e6ccd90d1d072e66c8aae81673364059403799b200da0e3ccd910d5071666c89c28387336450441c199b222d20dfccd911e906ee66c88528373336446941a999b224da0d3ccd91325069666c88a2834733643e941a199b220da0ceccd91339066e66c891c833333644da419799b220620c8ccd91021063e66c8804831b3364423418999b222420c3ccd9115d061666c87da830733643e2417b99b222fa0bbccd911c505d666c87c082e33364488416f99b2220a0b6ccd911d9059e66c87bc82cb33643c0416199b21dfa0aeccd90ed5056e66c877282af18d4697415599b2008437589fc82a733643fb85990fe902c605880e082a309e41c5414788da0e2a056c315015905162cc83e719fe336a071c4b701c504a655e838a80b7016c1ae412580460492044c59101d209046cb83a1011103261fa85a708a902d626a838a815b06f4056408b9c060e2a02dc337013100fe43d817a804706bc05a8625054609ac047808b016a18941518a9b04d6023c0a882590c860a54320805b04de187c30e835906ca00fc03986230812008c6c883c7019102d611782950c3e18740f7836500e6346446480b50a96193205ac2a300e6187c312861d0c4204a41f2880b016a22a46cb8408819310cc06441438b1218ec067408987520222071c0e3119101ae03580fa81cf3364495400d801a039a0a0c00d031104fe006830e827b00344214137801a209a09ac00d0d6104ce00684a88263) (ReplayFast.packedGroup 6 0x2b200dc00d0026003c0eb8901002e14f42b4801b00960eb426080030c42284c19a882102161a4409e805f0cba343c0a68e0d0c220c0417d80cb0b5e0754107814901bd006e006800f03ae012c00980170a7a0eb426089010c42006c50983350216053400a80eb05a1006e009800d001e075c02580170a7a0eb40bc814d0dde15a42b28086802f17e402b400f8006188400780eb006e05a400881c70a8206ea007c00f00b200342b4863f074e031c1028d3b0a7a010c116812c801f016400685690c7e02ec00780ef05be065c66480e0801f0164008800d002615a440f800f142605a40bc814d0dde06740a281c2801f0eb42818498801b02ec00981dd002e0034007801b0022000c0128029005a144c425402d823a138c0e3811d099205a415a8d35093100a60ee81db008a212c270803f09f1009600980030036004400b80150176077401a8029004a02dc29881db00f1009600d8035000600340ee80a70179006e009803b002e006c00a400f8076004c00b8015001e006e2bf801c801f00ec00b8011038e003c25682190381003e0098017002a003c00881c7013200b419b8104801f032c00b8013002a0774001800f0afe0044012801b006a119c3058ae10052203c15b80d08053005c0ee80bb013a212a012c0250052053200dc1dd017606ec42e84e4801f004c00b8015049a004c01d80030196005c00680bb03ba003c42e808900fe006c56f899f0089006e27280e0801f000c00981dd01961424006800f03a20e24298400f8076032c00b800d03ba02ec479819703420a3c0b1400d802e025401d80170246019c31f80110026005402780cd0276032400b803b024618fc00980150c42003c00d8025001a053a007c013002e00540ec84bb001e0a0c1a440cd802e004c00a8009049609340ec8349097500ee00b8013007607040ee80bb0d4a08a2062c1af0cb902e605c81ba812b019c04a4021909612840c64017802606dc01080c3002e045400e4021818a000c00981dd01ea033c01080bb01aa0334009802101aa032c47980ba819f188407580cf032d0356125800910c5033e0ee85130175033602380e0818b005c08a81b70026007606080e6802f07740098017093603340be8011018a18a406785fb058a0824100838d003a284c0d88806819f05f419a828310c607d428240cd833a07743d886ee818b051c0458201092207d441940c38c52004c2c181548177004c05140a780260b5423b801108ce02740d183fd0e0e029c0d8849c816f141c2e880be81370b2c1478b0f066e0cd40b48a4718960f8c0ee8565019627b437786bd151500d60098621030a000c0c680b71382026c065803501d6247c14780bb1896077205dc1df0137004c0c280b713821884305859b013603ac2e0891e816f004c0c28003031a004407a85690aea077427080bb0cfe23ea01ac013002a1474008857509c2004c00a803507c615f42ca86310c6e1e4c306833702d235cc0c34035802215d42708034813715d400884e11825025604a8037002603a403c863f0ad2077405b801301d218fc2b481dd012a01e400880bb0186138404d40c380260054074863f0ad2077400881fd0cba15ec233816b0bee141c29288e701ae070205dc0130022061447d82b70baa043419a409581d201e4009801102d2025431f856903ba02dc05d818511f6138433240bb812e004205bc11b0aea02760ed806f013902560b48011012a15d404bc1c7162d025607981690022048400884e1002600540158169012a061c3068631099616542cd83e3027d02562d0801080f3000c008818d109601e4074863f0b4200da008c17d002101e6001884b031a01e40b4880f02f901e62b481dd00060634008846700f20684001818d10461c1a03cc003109613840c68823040d00de01b80130c42033c03c885b06b2005446b824d0022062c192836b035e03541b78335023e17e42be85ab08a6085c0e38c2918ca31f461b883f01b209c43514079802600541ff844906d606bc19a81030bf60ad46e081f301c500de46b81ec806b00dc26340118c42033c008803500f217ec19a828310c501e62808208806b1884075801303ea082403c85fb07c607e4224844d02021bbc42f80f9012d004631080cf0026005446b803503f201e41008453002100d60f6863f002600540f680350692025412680b70de213bc0a840b7856a37041e680e2812b07c40fb82008113060c479819680ff046c479884a806b05f40a38201049a07cc0fb879480631bbc2cc807f0165004e01a8013006205f4310813100fe077412286ef0a16022405b4035848a01fc0ee8621002604c4018817d012a1bbc0b48cdb0a1615dc23483e3006a088204ac6ef08ce10fa024c1c301ce05cc0e0403180fe07740188591012a01242164031802601fc01886210262077412286ef0a1602de2b98b57044101ce06582bf1a8d00c603f81dd006201e4024c3e3048a29243774031802601240da803080930cd411e85fb10c607d41044031802607d443f40138062004c0918049016e18fa009c07f03ba0914377850b006205f40398013066a17ec10083e30aed01ce018817d00e6216c25680bb066e030c3ef8078818702ec018817d00e606cc03f82470896022c0e940bb80e600c40be83350bf602ea04bce1b019501ce018817d0c7e03a403983350bf6))) (q (q (ReplayFast.packedGroup 6 0x4c00a81e48027001c001801303ba003c0dd80a303b614cc00d839101de005a00dc1dd1b7a02e200bc001092e126409484650bf6126c0e38157005a13d200ac001109605ec08d81db1b1e36f4297839101de175c24b81290bf6071c0ab40118006077400780150146004408881a0802b000c0ee884b02f61a9408d40118006077400780a30022086c0ae401183ba02144a7400f800a1844007802b00c1003e00780110b0a1bbc2c880050aca07ac0ee4011800600142b281dd0376144c051400f800e003c0e780050c22000400881ad028e005405a8d3109de26fc09740158002001418a80110c22005410987cd112e250c0454015802206b406e4011862a0042009c565000900460e3804f1929003e0028565062a003c05084bb0c8a2d3a007c001000a001c1098315001a18443e6800f0dde000c15181bb03ba034c0eb8a9f014a11a419b86cb01d9003e004823f00e2044c0f0400d83ba028c00185130375001e2b38005800a15a40034005800a032c37786cf03b9001e00282bf00661bbc06580070a1e00040e384df012602d2003c005057e1e1c0654005800e160400240078002001c30e871a801713bc00540078002001c019800d097602ac2b5400d800e0004036856a801707ec05a4007801a001c0de800d039e032c3c681c2800f032c0058007038500362b481dd01961424000802703d100162bf856a8003000c0dd800f001a1bbc0028001008602440e280ff05ba075c01f400d848a0016051801103ae076c0ee8001038a00142dd80ac800b0034002801f072204ac40a8074802307140028e6300e9003e00781be801b00cc006400f800a0aec0e28b5f00e9001e2cd8040800b001400981bf000a0034009800700460b5436581af0cba16cc0178118800f00340db80010b76001c0f789dd00ba023c377801f00822b1401c4005801a00cc00286ef00020174007400580220004007800d000a0054105801711ca13ea00bcc23030d0056611817a802300540df400f808e00a2000c00d038603940078011002a000400b8185004a05b200bc001002e004400680fd01890006000800d000608740078011002a000c6118190802f000c0078011002a000400680170322006c18b8c23031d006e00181c3001e005c425818d001a19740108b69090e06b42c38143017a077200bc001001a0c540078011002a0892008c001001a000c0088321024d0046001800d0002005c00680010642004400681c3001e12dc2e68ab70285005e190823a802300340e180e505fa000c00081bb0642000c00681c301ca003c11d81090b9a392c0af400f800200dc00640018386159c00780cb03260002007c5690385000600681c3000219740de800d038615a40ee8003001e0634072818503b604ac2598c3a801f0044095800e8023070c0068001002d003e0e1856900760772006c01b0386003c0088183045200340b2891f006a21444dd8e63072208440ee401184520b54006800f0396006c07d80310371003e0068229003a003c00c8010801f003400e8229001e398c01e40298a22077200ec22903ae0074014804783ba076c0514029801a00d411481d7003a0b5400f83910052020200ec229001a00640928229001e03fc01a86d90722007c024400f801e006c00e403b80de14b201ac0e70036003401d804704521bbc01a859901fe015201ac6ef02c2027c19d86ed00d206ac31b816907c600d201ecde10079011e00d80311bc2028a01dc6ef003607340078031123e17040c2401d806237840c2400f82da1f5448f400d801a02ec0df87d5001a02ec00d800f0076247c0c1819b0372000c0cb85b30cba0074377807d036206a200ec141036218fa006c0e70076011c006801d0ddd011e01d800f051e0d6c19d808302ed00762cc85c0801f006c00e800300d6000c01d8051001e05d400781b90322012c0234051801e064402b800f06c206e2007c0c3001d00ee00d8117003601444e0803b02e202bc1ae403b802a00ec06d404b8f16079200dc0030376039c384804b003606fa025c04b038a214403a404b80a6012c48f40258ad2009202bcdeb037d014e0258053000606140f1818c80a7006402587d502d9012e2b4804980de0772008cdeb00220b7a022c181040101060e785be802b00340098014805711e4072802b057e1bbc02080b28087004c03a403f803200cc001803f003203940e1403f803206ec07282450dde004c2cc803f00861c0c0ee4043865216fc1c8820b039e1e8c1d388510ae900fe00c80e5011900660188133048a000c00c4031848a00c437780631242032c02d8050807703f41068e4a806f0c84005403589be080a016c20b00a500965b781dc802f06f432e400d801a1604007401182c203fc0b6400f8c42005c0758011001e00d401b8169012d005e00680250a2e006c00b8011001e00d401681890c1a02fc0d48003032e107406d402d8036005c0168ccb00a500b600680bb0053159402340258c42004c00a80eb0dde006c00b8048803715a400640178596005c19a83370176216c0738b0f0385005e0b4800f006a0044009800d002e291c1f180771aae10b200bc017001a004c2b4802b0039005e0b48003002603dc310801501d61bbc008800f006a119c05d8cdb0336068404d8198801f004c0068569001e075c02580170a7a0eb400d8179029a) (ReplayFast.packedGroup 3 0x6fa002c013001e001c00280030002002c00a801100121bbc058804d002e0e441d3821e802f000400486ef028e04a424880ef09760b7408381d7008a10f41f181dd1aca076c0a94011802a002c0038005038615940084015801e00040a38013000606ec11281af0729002e00281e5000e002c0ce81cf010a107c299807b1a3e075c2dc86ee801700140008015001300240054015800606ec00980070002051c377850b08d215dc07683e3042a1c9a009c015048a004a00ac6ef0006004c0dd800f000e070c00084ad0b32024431884df038e02d4045817f007e0f8c0eb8d6505ba0774077881f01e1004e00780050006)) (q (ReplayFast.packedGroup 2 0x6000800b00120af400481bb001615a400086ef001a27240e180ef0b320152006c00501ce002c0048005003215a4006817102ee03b4054400d801615a419d856500e5002600480c10ad2002e0068005003200243ea81be801300140734007800a0cec07340058066003c002800713e624cc0e040078026) (ReplayFast.packedGroup 1 0x1800b0aca001400585690012006403280cb0566166c00080070c650006004859b0002001400c80a902ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27522 : (runProg 6 (evenMask 217) (s27522,get4 s27522 0) p27522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u52 := (R u116 Z2666 116)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5320,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5808 u43 43) u107 107),Z917,Z917⟩,⟨Z1911,Z7018,Z1911,Z1911⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z268,Z5428,Z268,Z268⟩,⟨(R u85 (R u71 Z1167 71) 85),Z6046,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7741 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨Z460,Z5568,Z460,Z460⟩,⟨Z1385,Z6390,Z1385,Z1385⟩,(R u80 Z2490 80),(R Z4666 u124 124)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5700 u100 100) u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),(R Z6688 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2803 126),(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5355 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5835 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1956,(R Z7250 u28 28),Z1956,Z1956⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z308 7),Z5457,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1217,Z6120,Z1217,Z1217⟩,⟨Z2255,Z7775,Z2255,Z2255⟩,Z3609⟩,⟨⟨Z486,Z5611,Z486,Z486⟩,⟨(R u84 Z1437 84),Z6440,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u121 Z2548 121),Z4807⟩,⟨⟨(R u7 Z716 7),(R Z5730 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z6829 u28 28),Z1743,Z1743⟩,(R u63 Z2840 63),Z5038⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5377,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1054 85),Z5958,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1993 7),Z7531,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317⟩,⟨⟨(R u7 Z340 7),(R Z5497 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),Z6178,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2306,(R Z7823 u104 104),Z2306,Z2306⟩,Z3756⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5653 u100 100),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u63 Z1568 63),(R Z6538 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2626,Z4865⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5758 u43 43) u107 107),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R Z1790 u43 43),Z6855,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5399,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6002,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2053,(R (R Z7692 u28 28) u104 104),Z2053,Z2053⟩,Z3375⟩,⟨⟨(R u65 Z422 65),Z5539,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z6260,Z1317,Z1317⟩,(R u63 Z2404 63),Z4302⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6600,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,Z2665,Z4931⟩,⟨⟨(R u84 Z891 84),Z5783,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z6893,Z1836,Z1836⟩,(R u121 Z2950 121),(R (R (R Z5283 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5333,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5814 u43 43) u107 107) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u69 69),(R Z7128 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z3022 57)⟩,⟨⟨Z287,Z5435,Z287,Z287⟩,⟨(R u71 Z1174 71),Z6058,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,(R (R Z7749 u28 28) u104 104),Z2164,Z2164⟩,Z3491⟩,⟨⟨Z472,Z5578,Z472,Z472⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,(R u57 Z2509 57),Z4710⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5708 u43 43) u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z6727,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2812 126),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5359 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5845 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7254 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z317 7),Z5466,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,(R Z6132 u28 28),Z1223,Z1223⟩,⟨Z2259,Z7783,Z2259,Z2259⟩,Z3644⟩,⟨⟨Z490,(R (R Z5622 u43 43) u107 107),Z490,Z490⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6496 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2560,Z4828⟩,⟨⟨(R u7 Z723 7),Z5739,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R Z6839 u28 28),Z1756,Z1756⟩,Z2855,Z5048⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5382 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1062 85),Z5968,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u71 Z2016 71),(R Z7557 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3322⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5509 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1271 121),(R Z6196 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3866⟩,⟨⟨Z555,(R Z5658 u100 100),Z555,Z555⟩,⟨Z1581,(R (R Z6550 u28 28) u104 104),Z1581,Z1581⟩,(R u116 Z2642 116),(R (R Z4870 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5765,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6864 u104 104),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u116 Z2911 116),(R (R (R Z5249 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5405,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 Z1112 85),(R Z6010 u104 104),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u57 Z2091 57),Z7697,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3384⟩,⟨⟨(R u65 Z430 65),Z5547,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),(R Z6276 u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R Z2449 u79 79) u107 107),(R (R Z4434 u43 43) u107 107)⟩,⟨⟨Z599,(R (R (R (R Z5678 u43 43) u100 100) u107 107) u124 124),Z599,Z599⟩,⟨(R u80 Z1640 80),Z6628,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 (R u84 Z2705 84) 116),Z4949⟩,⟨⟨Z899,(R (R Z5790 u43 43) u107 107),Z899,Z899⟩,⟨Z1888,Z6897,Z1888,Z1888⟩,(R u121 Z2954 121),Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5338 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),Z5824,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,(R Z7133 u28 28),Z1925,Z1925⟩,(R u121 Z3059 121)⟩,⟨⟨Z291,(R Z5441 u124 124),Z291,Z291⟩,⟨(R Z1203 u20 20),Z6080,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2183 u110 110),(R Z7756 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3503⟩,⟨⟨Z478,(R Z5584 u124 124),Z478,Z478⟩,⟨(R u84 Z1422 84),Z6418,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2524 57),Z4777⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5714,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1712,Z6757,Z1712,Z1712⟩,(R u126 Z2818 126),(R (R Z5023 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5366,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),(R Z5855 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7273 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R (R Z5474 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),Z6144,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2281,Z7791,Z2281,Z2281⟩,Z3661⟩,⟨⟨Z514,(R Z5630 u124 124),Z514,Z514⟩,⟨Z1485,Z6508,Z1485,Z1485⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u80 Z797 80),Z5747,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1760 u100 100),(R Z6844 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2873 u127 127),Z5202⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5387 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5980,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u71 Z2022 71),Z7597,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5518,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1279 121),(R Z6214 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2336,Z4082⟩,⟨⟨(R u80 Z578 80),(R Z5664 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z6560 u28 28),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u116 Z2647 116),(R (R (R Z4874 u43 43) u107 107) u124 124)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5771,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1820,(R Z6877 u104 104),Z1820,Z1820⟩,(R u57 Z2939 57),Z5262⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5413 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1137 7),Z6018,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7714,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨Z443,(R (R Z5555 u43 43) u107 107),Z443,Z443⟩,⟨Z1341,Z6352,Z1341,Z1341⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z4574⟩,⟨⟨Z615,(R Z5687 u100 100),Z615,Z615⟩,⟨(R u80 Z1652 80),Z6638,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u84 Z904 84),(R (R Z5796 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,(R Z6993 u28 28),Z1898,Z1898⟩,(R u121 Z2958 121),(R Z5305 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5350 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),Z5829,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7158 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z295 u69 69),(R Z5448 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1209 84),Z6100,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2188 u110 110),(R Z7765 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3546⟩,⟨⟨Z482,(R Z5592 u100 100),Z482,Z482⟩,⟨(R u84 Z1428 84),Z6428,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2541 121),(R Z4797 u124 124)⟩,⟨⟨(R u80 Z680 80),(R (R Z5721 u43 43) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1724,Z6810,Z1724,Z1724⟩,(R u63 Z2827 63),Z5030⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5373 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),(R Z5866 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z7366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3304 126)⟩,⟨⟨Z334,(R Z5486 u124 124),Z334,Z334⟩,⟨(R u57 Z1239 57),Z6158,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z7804,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3689⟩,⟨⟨(R Z540 u79 79),(R Z5641 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1554,Z6524,Z1554,Z1554⟩,(R u116 Z2599 116),(R (R Z4859 u43 43) u107 107)⟩,⟨⟨(R u80 Z801 80),(R (R Z5754 u43 43) u107 107),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1764 u100 100),Z6849,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2877 u127 127),Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5393,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5992 u28 28),Z1076,Z1076⟩,⟨Z2042,Z7608,Z2042,Z2042⟩,Z3357⟩,⟨⟨(R u1 Z398 1),(R (R Z5530 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6240,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2345 u110 110),(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R u80 Z583 80),(R Z5668 u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1606,Z6580,Z1606,Z1606⟩,Z2655,Z4886⟩,⟨⟨Z869,(R Z5777 u124 124),Z869,Z869⟩,⟨Z1827,Z6888,Z1827,Z1827⟩,(R u57 Z2946 57),Z5273⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5422 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z6030,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,(R Z7735 u28 28),Z2140,Z2140⟩,Z3441⟩,⟨⟨Z453,Z5561,Z453,Z453⟩,⟨Z1373,Z6376,Z1373,Z1373⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R Z4615 u43 43) u107 107) u124 124)⟩,⟨⟨Z631,(R (R Z5691 u100 100) u124 124),Z631,Z631⟩,⟨(R u1 Z1666 1),Z6664,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u85 Z2761 85),Z4973⟩,⟨⟨Z908,(R (R Z5803 u43 43) u107 107),Z908,Z908⟩,⟨Z1903,(R Z6997 u28 28),Z1903,Z1903⟩,(R u121 Z2962 121),(R Z5315 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R (R (R Z5809 u43 43) u107 107) u124 124),Z935,Z935⟩,⟨Z1914,(R Z7027 u104 104),Z1914,Z1914⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z269,(R Z5429 u124 124),Z269,Z269⟩,⟨(R u85 (R u71 Z1169 71) 85),Z6048,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7742 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3449⟩,⟨⟨Z467,Z5574,Z467,Z467⟩,⟨Z1388,Z6392,Z1388,Z1388⟩,(R u80 Z2499 80),(R Z4667 u124 124)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5702 u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),Z6708,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2806 126),(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5356 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),Z5839,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R Z7251 u28 28),Z1957,Z1957⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z309 7),(R Z5462 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1219 84),Z6126,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2256,(R Z7777 u104 104),Z2256,Z2256⟩,Z3611⟩,⟨⟨Z487,Z5613,Z487,Z487⟩,⟨(R Z1443 u124 124),Z6446,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u121 Z2550 121),(R Z4811 u124 124)⟩,⟨⟨(R u7 Z719 7),Z5734,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z6831,Z1744,Z1744⟩,Z2848,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1056 85),Z5960,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1995 7),Z7535,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318⟩,⟨⟨(R u7 Z341 7),(R Z5501 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z6180,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R Z7826 u104 104),Z2310,Z2310⟩,Z3823⟩,⟨⟨Z546,(R (R (R Z5654 u43 43) u100 100) u107 107),Z546,Z546⟩,⟨(R u63 Z1569 63),(R Z6542 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2631,(R Z4866 u124 124)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R (R Z5759 u43 43) u107 107) u124 124),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z1791 u43 43),Z6856,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z5243⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5400,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1103 85),Z6004,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2054,(R Z7693 u28 28),Z2054,Z2054⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R Z5540 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z6264,Z1322,Z1322⟩,(R u63 Z2409 63),Z4355⟩,⟨⟨(R u80 Z590 80),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1637,(R Z6610 u104 104),Z1637,Z1637⟩,(R u116 Z2693 116),(R Z4935 u124 124)⟩,⟨⟨(R u84 Z892 84),(R Z5784 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z6894,Z1871,Z1871⟩,(R u121 Z2951 121),Z5285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5334,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,Z5817,Z943,Z943⟩,⟨(R Z1922 u69 69),(R Z7129 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z288,Z5437,Z288,Z288⟩,⟨(R u71 Z1175 71),Z6060,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z7750 u28 28),Z2166,Z2166⟩,Z3498⟩,⟨⟨Z473,(R Z5579 u124 124),Z473,Z473⟩,⟨Z1392,Z6408,Z1392,Z1392⟩,(R u57 Z2512 57),(R (R Z4742 u43 43) u107 107)⟩,⟨⟨Z652,Z5709,Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z6738 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2813 126),Z5015⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5361 u100 100) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1010 84),(R Z5848 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7261,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z319 71),Z5469,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z6134,Z1224,Z1224⟩,⟨Z2260,(R Z7787 u104 104),Z2260,Z2260⟩,Z3645⟩,⟨⟨Z491,(R (R (R Z5623 u43 43) u107 107) u124 124),Z491,Z491⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z6500,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,Z2570,(R (R Z4829 u43 43) u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z5741 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z6840 u28 28),Z1757,Z1757⟩,Z2863,Z5051⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5383 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1064 85),Z5974,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u71 Z2018 71),(R Z7591 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3323⟩,⟨⟨(R u71 Z363 71),Z5513,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z6200,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3868⟩,⟨⟨Z561,(R Z5660 u100 100),Z561,Z561⟩,⟨Z1584,(R (R Z6552 u28 28) u104 104),Z1584,Z1584⟩,(R u116 Z2644 116),(R (R Z4871 u43 43) u107 107)⟩,⟨⟨Z811,(R Z5766 u124 124),Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),Z6865,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u116 Z2917 116),(R Z5251 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z5406 u124 124),Z163,Z163⟩,⟨(R Z1128 u94 94),(R Z6012 u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),Z7701,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3385⟩,⟨⟨(R u65 Z431 65),Z5548,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z6284,Z1338,Z1338⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z4455⟩,⟨⟨Z606,(R Z5680 u100 100),Z606,Z606⟩,⟨(R u80 Z1642 80),Z6632,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z4950 u124 124)⟩,⟨⟨(R u84 Z901 84),(R (R Z5792 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,Z6898,Z1893,Z1893⟩,(R u121 Z2955 121),(R Z5296 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5342,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),Z5825,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1928,(R Z7134 u28 28),Z1928,Z1928⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z292,(R Z5444 u100 100),Z292,Z292⟩,⟨(R Z1205 u20 20),(R Z6082 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2185 u110 110),(R (R Z7759 u28 28) u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3505⟩,⟨⟨Z479,(R Z5587 u100 100),Z479,Z479⟩,⟨Z1423,Z6420,Z1423,Z1423⟩,(R u57 Z2525 57),(R Z4782 u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5715 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1718,(R Z6759 u104 104),Z1718,Z1718⟩,Z2821,(R (R Z5025 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5367,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5858 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1977,(R Z7353 u28 28),Z1977,Z1977⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z329 71),(R (R Z5475 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,Z6148,Z1228,Z1228⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7793,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3663⟩,⟨⟨(R Z515 u43 43),Z5632,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u85 Z1487 85),Z6512,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4849⟩,⟨⟨(R u80 Z798 80),(R Z5748 u124 124),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1761 u100 100),(R Z6845 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2874,Z5204⟩⟩,⟨⟨⟨Z87,(R (R (R Z5388 u43 43) u107 107) u124 124),Z87,Z87⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5986,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u71 Z2023 71),Z7601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3351⟩,⟨⟨Z387,(R Z5519 u124 124),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z6216 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2339,Z4094⟩,⟨⟨(R u80 Z579 80),(R Z5665 u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z6568 u28 28),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R u116 Z2649 116),Z4879⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5772 u124 124),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1822,Z6884,Z1822,Z1822⟩,(R u57 Z2940 57),(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5415 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1139 7),Z6020,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z7723 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨Z446,(R (R Z5556 u43 43) u107 107),Z446,Z446⟩,⟨Z1352,Z6358,Z1352,Z1352⟩,Z2454,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨Z620,(R Z5688 u100 100),Z620,Z620⟩,⟨(R Z1654 u94 94),Z6644,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z4964 u124 124)⟩,⟨⟨(R u84 Z905 84),(R (R Z5798 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,(R Z6994 u28 28),Z1899,Z1899⟩,(R u121 Z2959 121),Z5307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5352 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5830 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7178 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z296 u69 69),(R (R Z5452 u100 100) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1212,Z6108,Z1212,Z1212⟩,⟨Z2242,Z7769,Z2242,Z2242⟩,Z3547⟩,⟨⟨Z483,(R (R Z5596 u100 100) u124 124),Z483,Z483⟩,⟨(R u84 Z1431 84),(R Z6430 u104 104),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2542 121),Z4799⟩,⟨⟨Z683,(R (R Z5722 u43 43) u107 107),Z683,Z683⟩,⟨Z1726,Z6811,Z1726,Z1726⟩,(R u63 Z2830 63),Z5032⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5374,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1050 85),(R Z5869 u124 124),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u7 Z1987 7),(R Z7527 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z335 7),Z5488,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z6166,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),(R Z7808 u104 104),(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3690⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z5645 u124 124),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u63 Z1557 63),Z6530,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u116 Z2602 116),Z4860⟩,⟨⟨(R u80 Z802 80),(R (R Z5755 u43 43) u107 107),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1765,(R Z6851 u104 104),Z1765,Z1765⟩,Z2878,Z5218⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5394,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5996,Z1088,Z1088⟩,⟨Z2044,(R Z7613 u104 104),Z2044,Z2044⟩,Z3359⟩,⟨⟨(R u65 Z415 65),Z5534,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6244,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2346 u110 110),Z4286⟩,⟨⟨(R u80 Z584 80),(R Z5669 u100 100),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6584 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2656,(R Z4892 u124 124)⟩,⟨⟨Z882,Z5779,Z882,Z882⟩,⟨Z1829,Z6890,Z1829,Z1829⟩,(R u57 Z2947 57),(R Z5275 u124 124)⟩⟩,⟨⟨⟨Z247,Z5423,Z247,Z247⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6032,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2145,(R Z7737 u28 28),Z2145,Z2145⟩,Z3443⟩,⟨⟨Z454,Z5562,Z454,Z454⟩,⟨Z1374,Z6380,Z1374,Z1374⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z4641 u124 124)⟩,⟨⟨Z632,(R Z5693 u100 100),Z632,Z632⟩,⟨(R u1 Z1672 1),Z6672,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u85 Z2764 85),Z4975⟩,⟨⟨Z909,(R (R Z5804 u43 43) u107 107),Z909,Z909⟩,⟨Z1905,(R Z6998 u28 28),Z1905,Z1905⟩,(R u121 Z2963 121),Z5316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5325 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R Z5811 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u69 69),(R Z7043 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3018⟩,⟨⟨Z270,(R Z5431 u100 100),Z270,Z270⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6050,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7743 u28 28) u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3488⟩,⟨⟨Z469,(R Z5575 u124 124),Z469,Z469⟩,⟨Z1389,Z6398,Z1389,Z1389⟩,(R (R Z2501 u104 104) u110 110),Z4682⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5703 u100 100) u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),Z6713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2807 126),(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5357 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5840,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1960,(R (R Z7252 u28 28) u104 104),Z1960,Z1960⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z312 7),(R (R Z5464 u43 43) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1220 84),Z6128,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2257,Z7778,Z2257,Z2257⟩,Z3613⟩,⟨⟨Z488,(R Z5615 u124 124),Z488,Z488⟩,⟨Z1447,Z6448,Z1447,Z1447⟩,(R u121 Z2551 121),Z4813⟩,⟨⟨(R u7 Z720 7),(R Z5736 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z6834 u104 104),Z1746,Z1746⟩,Z2852,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5379,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1058 85),Z5962,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u7 Z1996 7),Z7542,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨(R u7 Z344 7),(R Z5504 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),Z6184,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,(R Z7843 u104 104),Z2313,Z2313⟩,Z3824⟩,⟨⟨Z548,(R Z5656 u100 100),Z548,Z548⟩,⟨Z1574,(R Z6544 u28 28),Z1574,Z1574⟩,Z2632,(R (R Z4868 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5762,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6858 u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u116 Z2905 116),(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5401 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1105 85),Z6006,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2083,(R Z7694 u28 28),Z2083,Z2083⟩,Z3380⟩,⟨⟨(R u65 Z427 65),Z5544,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z6268,Z1328,Z1328⟩,(R u63 Z2411 63),Z4406⟩,⟨⟨(R u80 Z591 80),(R (R (R Z5676 u43 43) u100 100) u107 107),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u80 Z1638 80),Z6614,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 (R u84 Z2696 84) 116),Z4946⟩,⟨⟨(R u84 Z894 84),(R Z5786 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,Z6895,Z1876,Z1876⟩,(R u121 Z2952 121),Z5288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5336,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),Z5819,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1923 u69 69),(R Z7130 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z289,Z5439,Z289,Z289⟩,⟨Z1182,Z6068,Z1182,Z1182⟩,⟨Z2171,(R (R Z7754 u28 28) u104 104),Z2171,Z2171⟩,Z3500⟩,⟨⟨Z476,Z5581,Z476,Z476⟩,⟨Z1393,(R Z6412 u28 28),Z1393,Z1393⟩,(R u57 Z2515 57),(R Z4749 u124 124)⟩,⟨⟨Z657,Z5712,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z6754 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2815 126),Z5017⟩⟩,⟨⟨⟨Z35,Z5363,Z35,Z35⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5850 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7265,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u71 Z321 71),Z5470,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),Z6136,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2261,(R Z7788 u104 104),Z2261,Z2261⟩,Z3649⟩,⟨⟨Z492,Z5627,Z492,Z492⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z6502,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4836 u124 124)⟩,⟨⟨(R u80 Z795 80),Z5743,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1758,(R Z6841 u28 28),Z1758,Z1758⟩,Z2864,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5384 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1067 85),Z5976,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u71 Z2019 71),(R Z7593 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3325⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5515,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1276 121),Z6208,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z3927 u100 100)⟩,⟨⟨(R u80 Z573 80),(R (R Z5661 u100 100) u124 124),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1590,(R Z6554 u28 28),Z1590,Z1590⟩,(R u116 Z2645 116),(R (R Z4872 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),Z5768,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z6868,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u116 Z2922 116),(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5409,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,Z6014,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z7707 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨Z436,(R Z5549 u124 124),Z436,Z436⟩,⟨(R Z1339 u94 94),Z6292,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2451 u79 79) u127 127),Z4562⟩,⟨⟨Z609,(R Z5684 u100 100),Z609,Z609⟩,⟨(R u80 Z1649 80),(R Z6634 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2719,Z4952⟩,⟨⟨(R u84 Z902 84),(R (R Z5793 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,Z6900,Z1894,Z1894⟩,(R u121 Z2956 121),Z5299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5348,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5826 u124 124),Z958,Z958⟩,⟨Z1931,(R Z7136 u28 28),Z1931,Z1931⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z293,(R (R (R Z5445 u43 43) u100 100) u107 107),Z293,Z293⟩,⟨Z1206,(R Z6084 u104 104),Z1206,Z1206⟩,⟨Z2186,(R (R Z7760 u28 28) u104 104),Z2186,Z2186⟩,Z3506⟩,⟨⟨Z480,(R Z5588 u100 100),Z480,Z480⟩,⟨(R u84 Z1425 84),Z6422,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2535 121),(R (R Z4790 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5717 u43 43) u107 107),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1720,Z6802,Z1720,Z1720⟩,Z2825,(R (R Z5026 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5369,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5860 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),(R Z7358 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5479 u43 43) u107 107) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R Z6150 u104 104),Z1232,Z1232⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z7798 u104 104),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3666⟩,⟨⟨(R Z519 u43 43),Z5634,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1496 u94 94),(R Z6514 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u116 Z2589 116),(R (R Z4850 u43 43) u107 107)⟩,⟨⟨(R u80 Z799 80),(R Z5750 u124 124),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1762 u100 100),(R Z6847 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2875 u127 127),(R Z5206 u124 124)⟩⟩,⟨⟨⟨Z88,Z5390,Z88,Z88⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5988,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z2024 u104 104),Z7605,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z5526 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z6224,Z1288,Z1288⟩,(R Z2342 u110 110),Z4098⟩,⟨⟨Z580,(R Z5666 u100 100),Z580,Z580⟩,⟨(R (R Z1604 u79 79) u127 127),Z6572,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2651,(R Z4881 u124 124)⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5775,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1823,Z6885,Z1823,Z1823⟩,(R u57 Z2941 57),(R (R Z5268 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5419 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z6026,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z7726 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨Z450,(R (R (R Z5557 u43 43) u107 107) u124 124),Z450,Z450⟩,⟨Z1358,Z6370,Z1358,Z1358⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z4606 u43 43) u107 107)⟩,⟨⟨Z621,(R Z5689 u100 100),Z621,Z621⟩,⟨Z1659,Z6652,Z1659,Z1659⟩,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z4966⟩,⟨⟨(R u84 Z906 84),(R (R Z5799 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1900,(R Z6995 u28 28),Z1900,Z1900⟩,(R u121 Z2960 121),(R Z5308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5353 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),Z5832,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7238 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z297 u69 69),(R (R Z5455 u43 43) u107 107),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1213 84),Z6114,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,(R Z7771 u104 104),Z2253,Z2253⟩,Z3550⟩,⟨⟨Z484,(R Z5606 u124 124),Z484,Z484⟩,⟨Z1432,(R Z6432 u104 104),Z1432,Z1432⟩,(R u121 Z2544 121),Z4800⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5723 u43 43) u107 107) u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1729,(R Z6813 u104 104),Z1729,Z1729⟩,(R u63 Z2836 63),Z5033⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1051 85),Z5954,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1990 7),(R Z7528 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z337 7),Z5491,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z6168,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7812,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3691⟩,⟨⟨(R Z543 u107 107),(R Z5648 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u63 Z1560 63),Z6532,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2611,Z4862⟩,⟨⟨(R u80 Z803 80),(R (R Z5756 u43 43) u107 107),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1787 u43 43),Z6852,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2888,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5395 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z5998,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z2047,Z7614,Z2047,Z2047⟩,Z3372⟩,⟨⟨(R u65 Z418 65),Z5537,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6252,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2347,Z4290⟩,⟨⟨(R u80 Z585 80),(R (R Z5670 u100 100) u124 124),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6588,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,Z2657,(R Z4899 u124 124)⟩,⟨⟨(R Z885 u20 20),Z5780,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,(R Z6891 u28 28),Z1831,Z1831⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5278 u43 43) u107 107)⟩⟩,⟨⟨⟨Z263,Z5425,Z263,Z263⟩,⟨(R u71 Z1163 71),Z6036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z7738 u28 28),Z2151,Z2151⟩,Z3445⟩,⟨⟨Z456,Z5563,Z456,Z456⟩,⟨Z1375,(R Z6382 u104 104),Z1375,Z1375⟩,Z2486,(R Z4643 u124 124)⟩,⟨⟨Z635,(R Z5695 u100 100),Z635,Z635⟩,⟨(R u65 Z1689 65),(R Z6674 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2766,Z4976⟩,⟨⟨Z910,(R (R (R Z5805 u43 43) u107 107) u124 124),Z910,Z910⟩,⟨Z1908,Z7005,Z1908,Z1908⟩,(R u121 Z2964 121),Z5317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5330,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5812 u43 43) u107 107) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u69 69),(R Z7118 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z286,Z5432,Z286,Z286⟩,⟨(R u71 Z1172 71),Z6052,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7744 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨Z470,Z5577,Z470,Z470⟩,⟨Z1390,Z6400,Z1390,Z1390⟩,Z2507,Z4694⟩,⟨⟨(R Z650 u69 69),(R (R Z5705 u100 100) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),(R Z6721 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2809 126),Z5006⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5358 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5841 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1969,(R Z7253 u28 28),Z1969,Z1969⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z316 7),Z5465,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1221 84),(R Z6130 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2258,Z7779,Z2258,Z2258⟩,Z3642⟩,⟨⟨Z489,(R (R Z5621 u43 43) u107 107),Z489,Z489⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R Z6494 u28 28),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,Z2556,Z4822⟩,⟨⟨(R u7 Z722 7),Z5738,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6835,Z1755,Z1755⟩,Z2854,Z5047⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5380 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1060 85),Z5964,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u7 Z1997 7),Z7548,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R u71 Z361 71),(R Z5506 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z6192,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3854⟩,⟨⟨Z550,(R Z5657 u100 100),Z550,Z550⟩,⟨Z1580,(R Z6548 u28 28),Z1580,Z1580⟩,(R u116 Z2640 116),(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z5764,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1814 u100 100),Z6859,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2909 116),(R Z5248 u100 100)⟩⟩,⟨⟨⟨Z156,Z5404,Z156,Z156⟩,⟨(R u85 Z1108 85),Z6008,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u57 Z2089 57),(R Z7696 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),Z5545,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z6272,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2429,Z4407⟩,⟨⟨Z596,(R (R (R Z5677 u43 43) u100 100) u107 107),Z596,Z596⟩,⟨Z1639,Z6620,Z1639,Z1639⟩,(R u116 (R u84 Z2699 84) 116),Z4948⟩,⟨⟨Z897,(R (R Z5789 u43 43) u107 107),Z897,Z897⟩,⟨Z1879,(R Z6896 u104 104),Z1879,Z1879⟩,(R u121 Z2953 121),(R Z5290 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R Z5821 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1924,(R (R Z7132 u28 28) u104 104),Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨Z290,Z5440,Z290,Z290⟩,⟨Z1197,Z6076,Z1197,Z1197⟩,⟨Z2177,(R Z7755 u28 28),Z2177,Z2177⟩,Z3501⟩,⟨⟨Z477,(R Z5582 u124 124),Z477,Z477⟩,⟨Z1421,Z6416,Z1421,Z1421⟩,(R u57 Z2518 57),(R (R Z4775 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5713,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1706,Z6756,Z1706,Z1706⟩,(R u126 Z2816 126),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5364 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5854,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1975 u110 110),(R Z7267 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z322 71),(R Z5471 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),Z6142,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2262,(R Z7790 u104 104),Z2262,Z2262⟩,Z3651⟩,⟨⟨Z499,Z5628,Z499,Z499⟩,⟨(R u85 Z1484 85),Z6506,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z4840 u43 43) u100 100) u107 107)⟩,⟨⟨(R u80 Z796 80),(R Z5745 u124 124),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1759 u100 100),(R (R Z6843 u28 28) u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2872 u127 127),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5386 u43 43) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5978,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u71 Z2021 71),(R Z7594 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),Z5517,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z6212,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2334,Z4058⟩,⟨⟨(R u80 Z577 80),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1600 u79 79),(R Z6556 u28 28),(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u116 Z2646 116),(R (R Z4873 u43 43) u107 107)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5770,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1819,(R Z6874 u104 104),Z1819,Z1819⟩,(R Z2928 u104 104),(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5410 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),Z6016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7708,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z440,(R (R Z5551 u43 43) u107 107),Z440,Z440⟩,⟨(R Z1340 u94 94),Z6350,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),Z4566⟩,⟨⟨Z612,(R (R Z5685 u100 100) u124 124),Z612,Z612⟩,⟨(R u80 Z1651 80),(R Z6636 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2731,Z4953⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5794 u43 43) u107 107) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,(R Z6982 u28 28),Z1897,Z1897⟩,(R u121 Z2957 121),(R Z5301 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5349,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5828,Z969,Z969⟩,⟨Z1937,Z7141,Z1937,Z1937⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z294 u69 69),(R Z5447 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1207 u20 20),Z6092,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2187 u110 110),(R Z7763 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3545⟩,⟨⟨Z481,(R (R (R Z5589 u43 43) u100 100) u107 107),Z481,Z481⟩,⟨Z1426,Z6424,Z1426,Z1426⟩,(R u121 Z2538 121),Z4795⟩,⟨⟨(R u80 Z679 80),(R (R Z5718 u43 43) u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1723,(R Z6808 u28 28),Z1723,Z1723⟩,Z2826,(R (R (R Z5027 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5371 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5864 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1984 7),(R Z7359 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5481,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1235,Z6156,Z1235,Z1235⟩,⟨(R (R Z2291 u107 107) u124 124),Z7799,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3670⟩,⟨⟨Z522,(R Z5636 u124 124),Z522,Z522⟩,⟨Z1553,(R Z6516 u104 104),Z1553,Z1553⟩,(R u116 Z2598 116),(R Z4857 u124 124)⟩,⟨⟨(R u80 Z800 80),(R (R Z5753 u43 43) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,(R Z2876 u127 127),(R (R Z5213 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5391,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5990 u28 28),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2041,(R Z7607 u104 104),Z2041,Z2041⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R Z5528 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1296,Z6232,Z1296,Z1296⟩,(R Z2344 u110 110),Z4106⟩,⟨⟨Z582,(R Z5667 u100 100),Z582,Z582⟩,⟨(R (R Z1605 u79 79) u127 127),Z6576,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2652,Z4885⟩,⟨⟨Z864,Z5776,Z864,Z864⟩,⟨Z1825,Z6887,Z1825,Z1825⟩,(R u57 Z2945 57),Z5270⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5420,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z6028,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z7729,Z2136,Z2136⟩,Z3428⟩,⟨⟨Z452,Z5560,Z452,Z452⟩,⟨Z1372,Z6374,Z1372,Z1372⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R Z4614 u43 43) u107 107) u124 124)⟩,⟨⟨Z625,(R Z5690 u100 100),Z625,Z625⟩,⟨(R u1 Z1663 1),(R Z6656 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z4972⟩,⟨⟨Z907,(R (R (R Z5800 u43 43) u107 107) u124 124),Z907,Z907⟩,⟨Z1902,(R (R Z6996 u28 28) u104 104),Z1902,Z1902⟩,(R u121 Z2961 121),(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z5833 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7248 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z298 u69 69),Z5456,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1215 84),Z6118,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,Z7772,Z2254,Z2254⟩,Z3551⟩,⟨⟨Z485,(R (R Z5608 u43 43) u107 107),Z485,Z485⟩,⟨(R u84 Z1434 84),Z6436,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2547 121),Z4803⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5728,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1732,Z6814,Z1732,Z1732⟩,(R u63 Z2839 63),Z5036⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5376,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1053 85),Z5956,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1992 7),(R Z7530 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u7 Z338 7),(R Z5492 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z6172,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z7814,Z2295,Z2295⟩,Z3696⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z5650 u124 124),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u63 Z1566 63),(R Z6536 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2613,Z4864⟩,⟨⟨(R u80 Z804 80),(R (R Z5757 u43 43) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1788,Z6853,Z1788,Z1788⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z5231⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5397,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z6000,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z2052,(R Z7623 u104 104),Z2052,Z2052⟩,Z3373⟩,⟨⟨(R u65 Z421 65),Z5538,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6256 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2401,Z4298⟩,⟨⟨Z588,(R (R (R Z5672 u43 43) u100 100) u107 107),Z588,Z588⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6592,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,Z2659,(R Z4901 u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z5781 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,(R u121 Z2949 121),(R (R Z5281 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z5427,Z267,Z267⟩,⟨(R u71 Z1165 71),Z6040,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7740 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨Z459,Z5566,Z459,Z459⟩,⟨Z1378,Z6386,Z1378,Z1378⟩,(R u80 Z2487 80),(R Z4665 u124 124)⟩,⟨⟨Z644,(R (R Z5696 u100 100) u124 124),Z644,Z644⟩,⟨(R u65 Z1692 65),(R Z6680 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2800 126),(R Z4977 u124 124)⟩,⟨⟨Z915,(R (R Z5807 u43 43) u107 107),Z915,Z915⟩,⟨Z1909,Z7012,Z1909,Z1909⟩,(R u126 (R u121 Z2996 121) 126),Z5319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27522 ok27522)
