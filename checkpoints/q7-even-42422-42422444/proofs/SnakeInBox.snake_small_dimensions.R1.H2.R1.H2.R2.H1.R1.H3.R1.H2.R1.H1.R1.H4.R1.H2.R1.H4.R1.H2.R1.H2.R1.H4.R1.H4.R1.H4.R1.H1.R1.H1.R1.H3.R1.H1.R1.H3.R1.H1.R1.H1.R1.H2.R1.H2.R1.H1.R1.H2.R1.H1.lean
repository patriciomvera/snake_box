import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s32266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116998269764829248) (lf 57349) (lf 57349)) (node (lf 35736342732825) (lf 125358553464916) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 828744804203675660) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 114356189331536) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1253513) (lf 102264782405656) (lf 1253513) (lf 1253513)) (node (lf 12416589961) (lf 134699570495500) (lf 12416589961) (lf 12416589961)) (node (lf 990904631520952460) (lf 101165002588180) (lf 990904631520952460) (lf 990904631520952460)) (lf 2040053)) (node (node (lf 1812111379) (lf 9150611967044938924060) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 1103486374122078256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547348) (lf 1071941381092212762) (lf 48384216547348) (lf 48384216547348)) (lf 3277079)) (node (node (lf 101715094462613) (lf 9150666023434607001652) (lf 101715094462613) (lf 101715094462613)) (node (lf 34088820293674) (lf 7010438362724686807048) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321435) (lf 792726999885283370) (lf 15101321435) (lf 15101321435)) (lf 3342697))) (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 8486529217773582450784) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850871302) (lf 792710506137124876) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 15973564586)) (node (node (lf 95118293049477) (lf 8412724187497681911832) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 1103472078725873686) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 7010456384819777716246) (lf 16040730831) (lf 16040730831)) (lf 141303956299961)) (node (node (lf 29139004497941) (lf 8265096202707324796972) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 16443179112) (lf 12953460881) (lf 12953460881)) (node (lf 16577519767) (lf 12348751904) (lf 16577519767) (lf 16577519767)) (lf 3211559)) (node (node (lf 120409073885339) (lf 9150593969139103825978) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592303) (lf 828752500516749320) (lf 4362592303) (lf 4362592303)) (node (lf 53332220182560) (lf 101166881636400) (lf 53332220182560) (lf 53332220182560)) (lf 1008889888475185176))) (node (node (node (lf 2483200005) (lf 15301640203) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 131956831289446) (lf 11611185315) (lf 11611185315)) (node (lf 13289160840) (lf 1071933684510818316) (lf 13289160840) (lf 13289160840)) (lf 62129856913457)) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 134701314785312) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 747680007421476886) (lf 132505178595533) (lf 132505178595533)) (lf 3162371)) (node (node (lf 117108525703317) (lf 8264979113515059462196) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 134703462809670) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 122052770775072) (lf 52232909840411) (lf 52232909840411)) (lf 3178821)) (node (node (lf 17594132414484) (lf 8855464081656258527296) (lf 17594132414484) (lf 17594132414484)) (node (lf 141300197744825) (lf 101164197412872) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 909834889216999492) (lf 15504007363) (lf 15504007363)) (lf 1116978477548142603))) (node (node (node (lf 319495) (lf 9150287705672744402968) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 1103496267042521096) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 828752501322055700) (lf 42336231399437) (lf 42336231399437)) (lf 974899)) (node (node (lf 5435957261) (lf 9150449837458353291292) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1103490771363348516) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 82470352125974) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 10268893331) (lf 116560312827956) (lf 10268893331) (lf 10268893331)) (node (lf 34088216215574) (lf 6051162634893771505672) (lf 34088216215574) (lf 34088216215574)) (node (lf 14832853205) (lf 828759099599880230) (lf 14832853205) (lf 14832853205)) (lf 3244369)) (node (node (lf 4228128799) (lf 125358016593996) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 6272559594774731063308) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 122058139566174) (lf 1892455) (lf 1892455)) (lf 1026919677798285323)))) (node (node (node (node (lf 548869) (lf 954875276826345483) (lf 548869) (lf 548869)) (node (lf 35736342700049) (lf 9150666041026793046100) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369609413) (lf 7231817308207136849932) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243941) (lf 130849266532440) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 105563317338136) (lf 614411) (lf 614411)) (node (lf 101166211170440) (lf 1103475377126588436) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 8781505944386189901844) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1103496269726875696) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 90165859352608) (lf 121510330671253) (lf 121510330671253)) (lf 3244315)) (node (node (lf 828746454143238280) (lf 8855301948771138011194) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276715) (lf 8781325793804024987656) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 999900283755282474) (lf 15101321375) (lf 15101321375)) (lf 3342703))) (node (node (node (lf 1335443) (lf 1117012562409111563) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8855473106447699329120) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 936849886958714892) (lf 15503777987) (lf 15503777987)) (lf 62129856897071)) (node (node (lf 774704907479523460) (lf 123155503644696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550758563) (lf 134702523662358) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 855766396733489174) (lf 14966972615) (lf 14966972615)) (lf 140754200461496)) (node (node (lf 46732801187861) (lf 119858310889516) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 1103496270666399806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135254024700054) (lf 936853181466918944) (lf 135254024700054) (lf 135254024700054)) (lf 3326247)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 8781397851398063046664) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709958095056) (lf 855780693203468336) (lf 123709958095056) (lf 123709958095056)) (lf 1035911486239457304))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 1103463281693196296) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 7674521155976508391444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129386946608)) (node (node (lf 1695889) (lf 7084360458003596869660) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 134703328296992) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101206733) (lf 792716003695263766) (lf 15101206733) (lf 15101206733)) (lf 3260675)) (node (node (lf 99516339626117) (lf 8412580087702768582708) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557064724) (lf 134704133767248) (lf 3557064724) (lf 3557064724)) (node (lf 122610379350171) (lf 765702102512386084) (lf 122610379350171) (lf 122610379350171)) (lf 3342661)) (node (node (lf 86322065875085) (lf 126456722931776) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922744) (lf 855758702970912776) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 108863999901766) (lf 1876069) (lf 1876069)) (lf 918828887084204043))) (node (node (node (lf 1368199) (lf 8264916047727113371672) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1103463281961631756) (lf 15503515811) (lf 15503515811)) (node (lf 42336164282380) (lf 828753600833699860) (lf 42336164282380) (lf 42336164282380)) (lf 64877763379250)) (node (node (lf 3288604689) (lf 8486457122796149047324) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 134701181108260) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 882790193923620890) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 1253401) (lf 8412724202890844700724) (lf 1253401) (lf 1253401)) (node (lf 64875347099670) (lf 5534689829625983565832) (lf 64875347099670) (lf 64875347099670)) (node (lf 15101305037) (lf 891813892429758502) (lf 15101305037) (lf 15101305037)) (lf 3178841)) (node (node (lf 6375596059) (lf 9150666036628746534988) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7231790286609372577804) (lf 15235375299) (lf 15235375299)) (node (lf 65427989127207) (lf 936853182003937342) (lf 65427989127207) (lf 65427989127207)) (lf 1116991671687872523)))) (node (node (node (node (lf 548875) (lf 981901273039798283) (lf 548875) (lf 548875)) (node (lf 87046201075363972919820312) (lf 8486529214475047567450) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15369543813) (lf 882782497342226444) (lf 15369543813) (lf 15369543813)) (lf 1621357445551800420)) (node (node (lf 81000833945388945089052676) (lf 112160387203096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438613270563) (lf 1103489670777962516) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 909808494495481876) (lf 6375989323) (lf 6375989323)) (lf 16712130791)) (node (node (lf 10403111059) (lf 7822230229749414133804) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 1103512762401538096) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 91265370996768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553)) (node (node (lf 50031738724379) (lf 8412670162993851039802) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 101164196823048) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 882798991359115306) (lf 1843297) (lf 1843297)) (lf 702645113813434392))) (node (node (node (lf 1089541) (lf 1117015860944044043) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 855760901994168332) (lf 15503843527) (lf 15503843527)) (lf 16175194343)) (node (node (lf 918828892453707908) (lf 125354526933016) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131661) (lf 1103492969447112726) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 1071939182068498454) (lf 62128917192783) (lf 62128917192783)) (lf 17181868252)) (node (node (lf 86321931657363) (lf 9150611975841031946284) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 1103496271069052996) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332377) (lf 1071961172301299744) (lf 53332287332377) (lf 53332287332377)) (lf 3178801)) (node (node (lf 981886983818403986) (lf 8855392024062220468288) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105565935485086) (lf 7231889363602151653384) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589652176) (lf 936845485422542896) (lf 140752589652176) (lf 140752589652176)) (lf 10201653272))) (node (node (node (lf 11074117765) (lf 16644104312) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 1103473177297993736) (lf 15369347237) (lf 15369347237)) (node (lf 14698520779) (lf 7674539170375017906196) (lf 14698520779) (lf 14698520779)) (lf 141303419117745)) (node (node (lf 1433759) (lf 9150395794262824747036) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 16442392608) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 7305766419586253045782) (lf 123709085556881) (lf 123709085556881)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 134705073340504) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 101166076461092) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 86321998758028) (lf 116561923440716) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 74773770731528) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442468) (lf 936859785516154954) (lf 57181383442468) (lf 57181383442468)) (lf 1035922481355735084))) (node (node (node (lf 9739988966106397196292) (lf 8412526029114077249560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 1103472078054785036) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 828755799856988180) (lf 114912724082829) (lf 114912724082829)) (lf 2007219)) (node (node (lf 11879456909) (lf 8486484144393913319452) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1103486373450989606) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 828759098794573850) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 18143619768329) (lf 123157382692916) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 7674512142180183867400) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 999900283486847014) (lf 14832738461) (lf 14832738461)) (lf 3342681)) (node (node (lf 10671579287) (lf 8412724220483030745172) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 666609716570521612) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 1071961172301512766) (lf 131407143526599) (lf 131407143526599)) (lf 1026922976333217803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080980467862077524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7453232280287582666764) (lf 1630279) (lf 1630279)) (lf 16040681643)) (node (node (lf 95117487743109) (lf 8855392002071987912728) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994520702000933650442) (lf 134700107235348) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 8781587009179482718228) (lf 7449862223) (lf 7449862223)) (lf 66528373178456)) (node (node (lf 14161240211) (lf 9150422824656682041388) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 134703731900490) (lf 16174686381) (lf 16174686381)) (node (lf 14161600663) (lf 96762929217568) (lf 14161600663) (lf 14161600663)) (lf 3178789)) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 74773770272776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 1071950177185234986) (lf 53332287299617) (lf 53332287299617)) (lf 864774695634010119))) (node (node (node (lf 4630585349) (lf 1080989263955099748) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 9150666049822886068324) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 909804096448970764) (lf 14027366537) (lf 14027366537)) (lf 16040911023)) (node (node (lf 647179) (lf 9150666008041444212760) (lf 647179) (lf 647179)) (node (lf 26391299309580) (lf 134700509429786) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396716473473078771728) (lf 738672808166719510) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17248952545)) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 1103512763743715396) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248486494232) (lf 114355115524128) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3309873)) (node (node (lf 18143888236557) (lf 8855446067257749012544) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 855785093397463048) (lf 4362584112) (lf 4362584112)) (node (lf 1876195) (lf 909831590682116158) (lf 1876195) (lf 1876195)) (lf 954848891969896476))) (node (node (node (lf 13221798021) (lf 8264843990133075312664) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 1103486371437723656) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982156300482) (lf 81369766297620) (lf 981897982156300482) (lf 981897982156300482)) (lf 1153054011731607728)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1103478676735262756) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 891795196571336726) (lf 16174948497) (lf 16174948497)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 8412670159695316156468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296204436) (lf 134706147213416) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 999920078253801626) (lf 936838888352776228) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195211)) (node (node (lf 120956816359564) (lf 123158993305676) (lf 120956816359564) (lf 120956816359564)) (node (lf 13356277955) (lf 5682263784414951669772) (lf 13356277955) (lf 13356277955)) (node (lf 134155788370116) (lf 114361558040656) (lf 134155788370116) (lf 134155788370116)) (lf 837768490630152203))) (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (node (lf 12416508041) (lf 1103486371706159116) (lf 12416508041) (lf 12416508041)) (node (lf 121510062301325) (lf 7674638249566820237332) (lf 121510062301325) (lf 121510062301325)) (lf 1859795)) (node (node (lf 14027202705) (lf 9150593952646429409308) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 1103489672254357546) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 101165405241370) (lf 48933972369429) (lf 48933972369429)) (lf 3326229)) (node (node (lf 48930482233365) (lf 125356405981236) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622809) (lf 6124994647185017716744) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 1071947978161979430) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3318163)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565911115702276) (lf 675616912067182604) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805726941351) (lf 1071965570348023878) (lf 135805726941351) (lf 135805726941351)) (lf 1008911876090232839))))) (node (node (node (node (node (lf 90117) (lf 1116998268757737483) (lf 90117) (lf 90117)) (node (lf 53328528777241) (lf 8855473099850629562452) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 675616915825278988) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 1071971067906162768) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 106507) (lf 8412580072309605793816) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 1103464382010146836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990906280989720716) (lf 7674701299961603538964) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007269)) (node (node (lf 3422724115) (lf 125354795368476) (lf 3422724115) (lf 3422724115)) (node (lf 11216124826914795126800) (lf 1103489672657010736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734747664404) (lf 999883786651680794) (lf 46734747664404) (lf 46734747664404)) (lf 3326231)) (node (node (lf 101715094462601) (lf 131953475846196) (lf 101715094462601) (lf 101715094462601)) (node (lf 34088820293658) (lf 7674521149379438624776) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 891813892698193962) (lf 123710025195727) (lf 123710025195727)) (lf 3162479))) (node (node (node (lf 1204359) (lf 14227767307) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 8855464099248444571744) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 855785093665898508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15168258218)) (node (node (lf 112710479093893) (lf 8486511163792654336024) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550774955) (lf 1103473178237517846) (lf 12550774955) (lf 12550774955)) (node (lf 13893198023) (lf 747680004065984534) (lf 13893198023) (lf 13893198023)) (lf 140754200477940)) (node (node (lf 46731190542357) (lf 8855392013067104190508) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 134706147819630) (lf 16174817457) (lf 16174817457)) (node (lf 135254830104774) (lf 122058139484192) (lf 135254830104774) (lf 135254830104774)) (lf 3227943)) (node (node (lf 102815008776339) (lf 123157785346106) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 828753600028393480) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025212113) (lf 999900284157935664) (lf 123710025212113) (lf 123710025212113)) (lf 1008889885857349643))) (node (node (node (lf 4630683653) (lf 1080990363466727526) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 136354877866086) (lf 12148056227) (lf 12148056227)) (node (lf 13960265864) (lf 999876090070286348) (lf 13960265864) (lf 13960265864)) (lf 62129856716849)) (node (node (lf 1187975) (lf 8855211860285916020764) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 134701985955872) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 6494019608349008805910) (lf 15101206735) (lf 15101206735)) (lf 3187075)) (node (node (lf 99516071190661) (lf 8855274923874838855732) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557179428) (lf 134703731114058) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083914) (lf 130849266532384) (lf 51683154083914) (lf 51683154083914)) (lf 3195205)) (node (node (lf 17594132414476) (lf 9150611986836148224064) (lf 17594132414476) (lf 17594132414476)) (node (lf 141300197744817) (lf 1071957875511640072) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 936856486981271620) (lf 15504007331) (lf 15504007331)) (lf 10469212171))) (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 134699301928968) (lf 6912598055) (lf 6912598055)) (node (lf 44535388872717) (lf 7010501419716539875348) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1103492970386636836) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 1071939182068957206) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 10671562903) (lf 8412697181293080428596) (lf 10671562903) (lf 10671562903)) (node (lf 64875347197990) (lf 6272523563778688778248) (lf 64875347197990) (lf 64875347197990)) (node (lf 14832853197) (lf 792724799788285990) (lf 14832853197) (lf 14832853197)) (lf 3260753)) (node (node (lf 6375612447) (lf 8855473095452583051340) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 6493920523659648335884) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482279) (lf 1071978769453793374) (lf 57731273482279) (lf 57731273482279)) (lf 1080962875676033076)))) (node (node (node (node (lf 155655) (lf 981896874993221643) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 131955623329876) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931077) (lf 693631314334793740) (lf 13758931077) (lf 13758931077)) (lf 66527500755045)) (node (node (lf 1155085) (lf 8265060162915189489688) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 1103478675661520916) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 7674728321559367811092) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 10403094675) (lf 9150666010240467468316) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 134701986283568) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364932) (lf 101166210138144) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277083)) (node (node (lf 101165338640520) (lf 9150449853951027707962) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015911276699) (lf 693629111553441800) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070927) (lf 101166479114282) (lf 14967070927) (lf 14967070927)) (lf 3252619))) (node (node (node (lf 1597587) (lf 14630469643) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 9150621011627589025888) (lf 12013854883) (lf 12013854883)) (node (lf 1695943) (lf 101164465717260) (lf 1695943) (lf 1695943)) (lf 1648379043718676526)) (node (node (lf 918820095555379332) (lf 8486529178191163850776) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 837765199746654370) (lf 1103486372377247766) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 936831191234117654) (lf 16040714439) (lf 16040714439)) (lf 2105589)) (node (node (lf 83417800140907063963435012) (lf 8412724198492798189612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 134702925807678) (lf 1466419) (lf 1466419)) (node (lf 135254830006422) (lf 104459510726688) (lf 135254830006422) (lf 135254830006422)) (lf 3162411)) (node (node (lf 837756402579759250) (lf 131953878499386) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105565935583406) (lf 6494019600652427411464) (lf 105565935583406) (lf 105565935583406)) (node (lf 140752589668572) (lf 8781505959779352690736) (lf 140752589668572) (lf 140752589668572)) (lf 1080947482513244184))) (node (node (node (lf 11074084997) (lf 1117024658043895920) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 1103464381204840456) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175202411205714526218) (lf 675621313871790100) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 141303419363537)) (node (node (lf 1302663) (lf 8412526031313100505116) (lf 1302663) (lf 1302663)) (node (lf 95119165653132) (lf 134703462531104) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948557) (lf 855785094336987158) (lf 16174948557) (lf 16174948557)) (lf 3318163)) (node (node (lf 117108525670533) (lf 8486367063997741006900) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740197) (lf 1103503968455868496) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 792723700276658212) (lf 121510733373595) (lf 121510733373595)) (lf 3162439)) (node (node (lf 121506572230805) (lf 136352327729216) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922736) (lf 8781505937789120135176) (lf 140750441922736) (lf 140750441922736)) (node (lf 57731139264549) (lf 999907981276201030) (lf 57731139264549) (lf 57731139264549)) (lf 954857688062918700))) (node (node (node (lf 1630343) (lf 8412490000317058220056) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 1103464381473275916) (lf 15503581351) (lf 15503581351)) (node (lf 43985633050636) (lf 7010510426915794632724) (lf 43985633050636) (lf 43985633050636)) (lf 2023669)) (node (node (lf 5436088337) (lf 8855392004271011168284) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1103512761596231716) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 84668301180954) (lf 1794259) (lf 1794259)) (lf 3260687)) (node (node (lf 18143619768341) (lf 8486511179185817124916) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 666607513789169672) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 909828290939273254) (lf 15101304989) (lf 15101304989)) (lf 3211609)) (node (node (lf 4228112407) (lf 131955086458956) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 7305577262904345001996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 8191291221909447508030) (lf 57731273252903) (lf 57731273252903)) (lf 12080701492)))) (node (node (node (node (lf 286739) (lf 1026937272333533268) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 8855464095949909688410) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 76971719786508) (lf 117111747289221) (lf 117111747289221)) (lf 1621361844068098148)) (node (node (lf 81000834017446539126980612) (lf 8265096191712208519192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1103490770289606676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 936830092259754004) (lf 7449731147) (lf 7449731147)) (lf 2040055)) (node (node (lf 12013723795) (lf 8855247897879028072492) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 134702926594110) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653250196) (lf 91266444738592) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244321)) (node (node (lf 85231410240267290920763402) (lf 8486457139288823463994) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 855758700152094728) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018385) (lf 891806190613872682) (lf 53332690018385) (lf 53332690018385)) (lf 774702707851493400))) (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382981) (lf 882782498684698636) (lf 14027382981) (lf 14027382981)) (lf 16175194319)) (node (node (lf 253969) (lf 8855473066865280729112) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1103496267982045206) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 6272631657866327261206) (lf 62128917192781) (lf 62128917192781)) (lf 17249018097)) (node (node (lf 99516071190675) (lf 125355869110316) (lf 99516071190675) (lf 99516071190675)) (node (lf 483379) (lf 134703328460868) (lf 483379) (lf 483379)) (node (lf 66526426865689) (lf 108857557303328) (lf 66526426865689) (lf 66526426865689)) (lf 3211569)) (node (node (lf 981886983952621714) (lf 9150539929242110165056) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015844126878) (lf 765686709349597192) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 96764003287088) (lf 1859683) (lf 1859683)) (lf 810733703893778460))) (node (node (node (lf 13221601413) (lf 16643981323) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 1103475376321282056) (lf 12148056197) (lf 12148056197)) (node (lf 13893198019) (lf 101165002129428) (lf 13893198019) (lf 13893198019)) (lf 140753663541456)) (node (node (lf 1695903) (lf 98966515908636) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 134705073340448) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 855766398478565398) (lf 132505178579089) (lf 132505178579089)) (lf 3227913)) (node (node (lf 7822122132367603810436) (lf 8855355988668131672116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476296319140) (lf 16442523736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410684874907) (lf 855774095059959844) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 120956816408724) (lf 119860458373196) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033730115) (lf 1071931485487562760) (lf 5033730115) (lf 5033730115)) (node (lf 55531914428452) (lf 111063023157322) (lf 55531914428452) (lf 55531914428452)) (lf 1080958476085461003))) (node (node (node (lf 1188959098322862084) (lf 8486313005409049673752) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 1103475376589717516) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 7010528441314304147476) (lf 112713566560397) (lf 112713566560397)) (lf 2023651)) (node (node (lf 14026940557) (lf 8412724189696705167388) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 134701315194918) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 792718202718519322) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 48930482233367) (lf 8486529193584326639668) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526425) (lf 666607517547266056) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 101166210678822) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162463)) (node (node (lf 12819095707) (lf 8486511196778003169364) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 8191020978444014092300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526567) (lf 1071964470836396100) (lf 131407143526567) (lf 131407143526567)) (lf 12482723851)))) (node (node (node (node (lf 1106053) (lf 1080980466318344203) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 9150666044325327929434) (lf 2617548835) (lf 2617548835)) (node (lf 1468216364241534982) (lf 828755799320117260) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 15235375275)) (node (node (lf 95118293082253) (lf 9150539907251877609496) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 134700107366420) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 81370840498196) (lf 14027448523) (lf 14027448523)) (lf 8121139304)) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 134704134553680) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716423) (lf 104465953177632) (lf 16577716423) (lf 16577716423)) (lf 3195173)) (node (node (lf 120407194837147) (lf 8412724206189379584058) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1071931485487104008) (lf 1564735) (lf 1564735)) (node (lf 53332622901328) (lf 855785096081817648) (lf 53332622901328) (lf 53332622901328)) (lf 864774695634010123))) (node (node (node (lf 1409392645) (lf 1080989262411497483) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 131956697071716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13960265924) (lf 909804097522712588) (lf 13960265924) (lf 13960265924)) (lf 1080995317645164718)) (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (node (lf 24741830492172) (lf 1103486372645683226) (lf 24741830492172) (lf 24741830492172)) (node (lf 12396716473473078755344) (lf 828753600967917590) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 17248952513)) (node (node (lf 117110136283283) (lf 9150666019036560490540) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 1103492972668338246) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297240) (lf 114356189265952) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326257)) (node (node (lf 15944730714125) (lf 9150593972437638709312) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 936849886690279432) (lf 4362584096) (lf 4362584096)) (node (lf 15369789635) (lf 104465953390654) (lf 15369789635) (lf 15369789635)) (lf 954848888546885643))) (node (node (node (lf 1105927) (lf 8412417942723020161048) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 1103489669972656136) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 81370840039444) (lf 1679437) (lf 1679437)) (lf 140753663295664)) (node (node (lf 1140957193) (lf 8412580074508629049372) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 134702523777060) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 8781541974282720559126) (lf 132506252353681) (lf 132506252353681)) (lf 3178765)) (node (node (lf 7822230220957885309060) (lf 8486457135990288580660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228276263) (lf 5460866824533992112136) (lf 4228276263) (lf 4228276263)) (node (lf 990912328639266970) (lf 999889283538681892) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342667)) (node (node (lf 1302559) (lf 8486529206778466173004) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 666609712812425228) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370084) (lf 114361558171728) (lf 134155788370084) (lf 134155788370084)) (lf 864790088797028363))) (node (node (node (lf 10268844169) (lf 8264979098121896673304) (lf 10268844169) (lf 10268844169)) (node (lf 12416589989) (lf 1103490769752735756) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989769924) (lf 792714904183635988) (lf 990906280989769924) (lf 990906280989769924)) (lf 1859763)) (node (node (lf 936845489248239752) (lf 123155772080156) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622125) (lf 134701583630378) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 101165405372442) (lf 46734814781461) (lf 46734814781461)) (lf 3162391)) (node (node (lf 48929945329673) (lf 8855473082258443518004) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120764056) (lf 6272568599774962565128) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12913153249393756454942) (lf 828759099868315690) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342687)) (node (node (lf 14966841503) (lf 8486529211176512684116) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 6051207673089068548108) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 936859779073704010) (lf 131407143297191) (lf 131407143297191)) (lf 1008911876090232843))))) (node (node (node (node (node (lf 155653) (lf 12886007872) (lf 155653) (lf 155653)) (node (lf 53328528777233) (lf 9150621005030519259220) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182403) (lf 6272586616372495335436) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 999913473465630800) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 221195) (lf 8855301930079440338968) (lf 221195) (lf 221195)) (node (lf 101166882275492) (lf 134700106776596) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 855765298966937620) (lf 1695823) (lf 1695823)) (lf 2007253)) (node (node (lf 5570207763) (lf 8855473069064303984668) (lf 5570207763) (lf 5570207763)) (node (lf 91882494649641645491191824) (lf 1103490772168654896) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48384216432660) (lf 101166075904032) (lf 48384216432660) (lf 48384216432660)) (lf 3162395)) (node (node (lf 84122707067016) (lf 136351522422836) (lf 84122707067016) (lf 84122707067016)) (node (lf 34088820228122) (lf 675614716802023432) (lf 34088820228122) (lf 34088820228122)) (node (lf 123710025195679) (lf 936849888971980842) (lf 123710025195679) (lf 123710025195679)) (lf 3285391))) (node (node (node (lf 1335431) (lf 1008926169741606923) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 9150612004428334268512) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 882806691430170636) (lf 13893165251) (lf 13893165251)) (lf 130857051963562)) (node (node (lf 112711552835717) (lf 8855446045267516456984) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452195) (lf 1103475377260806166) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 792716001010778134) (lf 14966972619) (lf 14966972619)) (lf 1153058410315284664)) (node (node (lf 46732801155093) (lf 9150539918246993887276) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 1103489673596534846) (lf 16174686353) (lf 16174686353)) (node (lf 122059885166742) (lf 12348882976) (lf 122059885166742) (lf 122059885166742)) (lf 3260711)) (node (node (lf 120407194820755) (lf 9150611983537613340730) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405487) (lf 7305658325498614562824) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 101166881767472) (lf 141302345490641) (lf 141302345490641)) (lf 1026904286984699928))) (node (node (node (lf 4630814725) (lf 1117019160485757030) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 136355548954736) (lf 15369281699) (lf 15369281699)) (node (lf 13960249480) (lf 675621310113693716) (lf 13960249480) (lf 13960249480)) (lf 62129454063665)) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 16443179040) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948559) (lf 7010528442413815775254) (lf 16174948559) (lf 16174948559)) (lf 3195139)) (node (node (lf 117108257235077) (lf 9150422829054728552500) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557179412) (lf 134703731245130) (lf 3557179412) (lf 3557179412)) (node (lf 51683154018330) (lf 828753601907441700) (lf 51683154018330) (lf 51683154018330)) (lf 3227973)) (node (node (lf 15944663597068) (lf 125357211287616) (lf 15944663597068) (lf 15944663597068)) (node (lf 141300197695665) (lf 7305766411889671651336) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 999906881764573252) (lf 1859779) (lf 1859779)) (lf 810742494416699403))) (node (node (node (lf 1122439) (lf 6641602569237720039448) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 134699302060040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43985633099844) (lf 7674584206371291693076) (lf 43985633099844) (lf 43985633099844)) (lf 811059)) (node (node (lf 3288473609) (lf 9150503880653881835548) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 134701180977188) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 101165404782618) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 10671546515) (lf 8855419039062914973748) (lf 10671546515) (lf 10671546515)) (node (lf 64875347197974) (lf 6493884492663606050824) (lf 64875347197974) (lf 64875347197974)) (node (lf 14832853149) (lf 855785095410728998) (lf 14832853149) (lf 14832853149)) (lf 3293521)) (node (node (lf 2080595991) (lf 9150621000632472748108) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 828743704692031500) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 130854232637544) (lf 61029942616135) (lf 61029942616135)) (lf 1080962874132037643)))) (node (node (node (node (lf 155659) (lf 1117004866834595916) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 136353669906516) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369674949) (lf 101164465258508) (lf 15369674949) (lf 15369674949)) (lf 66528037642343)) (node (node (lf 42334217805837) (lf 8412634115505134338072) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882259080) (lf 134702523645972) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 7674737328758622568468) (lf 7449747535) (lf 7449747535)) (lf 991351)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 1103503966308384816) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364884) (lf 855775192826560544) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326235)) (node (node (lf 101165338624136) (lf 8265060181606887161914) (lf 101165338624136) (lf 101165338624136)) (node (lf 105015911211163) (lf 747672307484590088) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 855777393594843178) (lf 14967070879) (lf 14967070879)) (lf 3187075))) (node (node (node (lf 1597603) (lf 1026943867054456843) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 126458870415456) (lf 15235080355) (lf 15235080355)) (node (lf 1892551) (lf 101164465848332) (lf 1892551) (lf 1892551)) (lf 13503521126143398363182)) (node (node (lf 918828891648401540) (lf 8855464059666025971736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417261) (lf 1103489670912180246) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 82469277925398) (lf 16040845519) (lf 16040845519)) (lf 2105565)) (node (node (lf 83418980732527781374738436) (lf 9150593961442522431532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434227) (lf 1103503967247908926) (lf 434227) (lf 434227)) (node (lf 1108007568218308758) (lf 999903577189629984) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195179)) (node (node (lf 981871590655615122) (lf 136351925076026) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105565935583390) (lf 828755799051681800) (lf 105565935583390) (lf 105565935583390)) (node (lf 1153045214564942032) (lf 891809489148756016) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1080947480969019403))) (node (node (node (lf 13221568645) (lf 16107233392) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 134699301470216) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 675621314945531924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 141303419363505)) (node (node (lf 1433735) (lf 8486313007608072929308) (lf 1433735) (lf 1433735)) (node (lf 96768634421388) (lf 134703730999328) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432081) (lf 101165136805910) (lf 14027432081) (lf 14027432081)) (lf 3350935)) (node (node (lf 117110136348821) (lf 8855301945472603127860) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740181) (lf 134704133898320) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066955) (lf 855785095276511268) (lf 122610245066955) (lf 122610245066955)) (lf 3211591)) (node (node (lf 121506572230797) (lf 8265096220299510841420) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441873584) (lf 891787498916200456) (lf 140750441873584) (lf 140750441873584)) (node (lf 57731139018789) (lf 108864000032838) (lf 57731139018789) (lf 57731139018789)) (lf 1008900880973791243))) (node (node (node (lf 1122313) (lf 9150359763266782461976) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 1103466580496564236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 7674593213570546450452) (lf 114912724082885) (lf 114912724082885)) (lf 2007267)) (node (node (lf 5436219409) (lf 9150539909450900865052) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1103478676869480486) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 828753601236353050) (lf 1728707) (lf 1728707)) (lf 3293455)) (node (node (lf 13745439023113) (lf 8855446060660679245876) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 828743704423596040) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832804045) (lf 936849888703545382) (lf 14832804045) (lf 14832804045)) (lf 3227993)) (node (node (lf 6375596055) (lf 136353133035596) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7453151215494289850380) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 999903577189843006) (lf 65428391780423) (lf 65428391780423)) (lf 12080021515)))) (node (node (node (node (lf 548883) (lf 1026937269984591883) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 9150612001129799385178) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 738667310608580620) (lf 125907840311429) (lf 125907840311429)) (lf 16040878283)) (node (node (lf 81000834017453136398098442) (lf 8412670144302153367576) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994466657705893576714) (lf 1103492969312894996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 8191291198819703324692) (lf 6375989319) (lf 6375989319)) (lf 2023655)) (node (node (lf 14161207443) (lf 9150395803058917769260) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 134703329247300) (lf 12953460909) (lf 12953460909)) (node (lf 14967005383) (lf 101166478606368) (lf 14967005383) (lf 14967005383)) (lf 3277089)) (node (node (lf 85232590831888008332066826) (lf 8855392020763685584954) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 936823494652723208) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018337) (lf 909820589123387434) (lf 53332690018337) (lf 53332690018337)) (lf 774702701744422923))) (node (node (node (lf 1409359877) (lf 15033171979) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9150621013826612281444) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 7453376395475658784780) (lf 13356277897) (lf 13356277897)) (lf 16175194287)) (node (node (lf 385041) (lf 9150620972045170425880) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 134700241453078) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 6493992586751244533782) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17249018081)) (node (node (lf 117108257235091) (lf 8855473077860397006892) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 1103503967650562116) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 108858631045152) (lf 66526963769369) (lf 66526963769369)) (lf 3244337)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 765686710423339016) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1071953475720118320) (lf 6913040483) (lf 6913040483)) (lf 810733698323546123))) (node (node (node (lf 11074183301) (lf 6346382606463792283672) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 1103478674856214536) (lf 15369412773) (lf 15369412773)) (node (lf 14698537163) (lf 855765297221861396) (lf 14698537163) (lf 14698537163)) (lf 140753663541424)) (node (node (lf 1695919) (lf 8264979100320919928860) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 16442523680) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 8781505945485701529622) (lf 16175079633) (lf 16175079633)) (lf 3260681)) (node (node (lf 7822230220957885309074) (lf 9150503893848021368884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319124) (lf 134706147213400) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999920078253867210) (lf 891802892078989348) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342663)) (node (node (lf 120956816408716) (lf 8412724216084984234060) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033746499) (lf 999873891047030792) (lf 5033746499) (lf 5033746499)) (node (lf 57181383196708) (lf 999910180299456586) (lf 57181383196708) (lf 57181383196708)) (lf 1116987274648551468))) (node (node (node (lf 1188963496369373188) (lf 8855247886883911794712) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416589991) (lf 1103478675124649996) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301381) (lf 7674611227969055965204) (lf 121510062301381) (lf 121510062301381)) (lf 2023635)) (node (node (lf 11879456905) (lf 8486511165991677591580) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 134701315325990) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 855785094605422618) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 48929945346057) (lf 8855464075059188760628) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711688377) (lf 666607518621007880) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1071957877524906022) (lf 1826911) (lf 1826911)) (lf 3244383)) (node (node (lf 14966579355) (lf 8855446078252865290324) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 666609717644263436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127008828350631) (lf 909835982286176326) (lf 127008828350631) (lf 127008828350631)) (lf 918839882200645643)))) (node (node (node (node (lf 1204357) (lf 1117009264881107028) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 131956025983066) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 7453250294686092181516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15973761226)) (node (node (lf 112710479126669) (lf 116558433779736) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468587) (lf 1103512760522489876) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 1071938082557329428) (lf 14027448519) (lf 14027448519)) (lf 8121139288)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 16443179096) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966907031) (lf 107764488110112) (lf 14966907031) (lf 14966907031)) (lf 3227941)) (node (node (lf 102814874558611) (lf 8486511182484352008250) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592315) (lf 6272631650169745866760) (lf 4362592315) (lf 4362592315)) (node (lf 53332622901280) (lf 882806693846089776) (lf 53332622901280) (lf 53332622901280)) (lf 918817895927611416))) (node (node (node (lf 2483134469) (lf 1117018060974129252) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 136354743648356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114362498449544) (lf 936825694213242892) (lf 114362498449544) (lf 114362498449544)) (lf 1974385)) (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 134700510019610) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 7010510428015306260502) (lf 14027448525) (lf 14027448525)) (lf 17248821441)) (node (node (lf 86321931657349) (lf 131952938975276) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 134703462678598) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987481624) (lf 6980042784) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3162431)) (node (node (lf 18143888187405) (lf 123158187999296) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 101164197281800) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 999903583229689918) (lf 15369789603) (lf 15369789603)) (lf 981870486713761803))) (node (node (node (lf 73735) (lf 8486204919017992585240) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 1103490769484300296) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 6272631656766815633428) (lf 44535388921925) (lf 44535388921925)) (lf 974947)) (node (node (lf 2214731789) (lf 8486367050803601473564) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1103486373316771876) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966672) (lf 909809594007109654) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195149)) (node (node (lf 1237015) (lf 8855392017465150701620) (lf 1237015) (lf 1237015)) (node (lf 3422871575) (lf 5682227753418909384712) (lf 3422871575) (lf 3422871575)) (node (lf 999919527894007962) (lf 1071946878650351652) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178833)) (node (node (lf 2214846491) (lf 8855464088253328293964) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 6051198665889813790732) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 12348883032) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 954862086109429812))) (node (node (node (lf 10268844169) (lf 8486340027006813945880) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 1103492968776024076) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 855785094202769428) (lf 936861435992506508) (lf 936861435992506508)) (lf 1728691)) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 134701583761450) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 909811793030365210) (lf 48933972254741) (lf 48933972254741)) (lf 3211543)) (node (node (lf 48930482233353) (lf 9150620987438333214772) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 6493929528659879837704) (lf 1531963) (lf 1531963)) (node (lf 1576312652513787934) (lf 7231916403891613597738) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3228009)) (node (node (lf 999903581552459926) (lf 8855464092651374805076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295802051) (lf 6272568601973985820684) (lf 14295802051) (lf 14295802051)) (node (lf 135805189808295) (lf 999910174259609674) (lf 135805189808295) (lf 135805189808295)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 286725) (lf 12885426187) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867589) (lf 828747003226963980) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720617126) (lf 122052770775128) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 352267) (lf 9150449835259330035736) (lf 352267) (lf 352267)) (node (lf 96768164659336) (lf 1103472078591655956) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 855765300040679444) (lf 5436465227) (lf 5436465227)) (lf 2007221)) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1103492971191943216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 855774093314916384) (lf 117112149942421) (lf 117112149942421)) (lf 3195163)) (node (node (lf 101165338640532) (lf 8265006138411358617658) (lf 101165338640532) (lf 101165338640532)) (node (lf 32438948806682) (lf 675614717875765256) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321423) (lf 101166478983210) (lf 15101321423) (lf 15101321423)) (lf 3309935))) (node (node (node (lf 1597575) (lf 1026940568519524363) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 909828289194442764) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 112711552966797) (lf 9150593950447406153752) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550791339) (lf 1103478675795738646) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 101165136347158) (lf 16040714443) (lf 16040714443)) (lf 136905708437688)) (node (node (lf 29139004465157) (lf 116559775957036) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607889) (lf 1103490773108179006) (lf 132504104607889) (lf 132504104607889)) (node (lf 135254830104726) (lf 891817184522125344) (lf 135254830104726) (lf 135254830104726)) (lf 3309863)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 747672310840082440) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 855780692129726512) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1026904284635267083))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 1103458883646619656) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 828744804740546580) (lf 1663051) (lf 1663051)) (lf 62129789796432)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 134702925594656) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353743) (lf 765694405930991638) (lf 132506252353743) (lf 132506252353743)) (lf 3252619)) (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140413874196) (lf 1103512764146368586) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033282596890) (lf 6494019616045590200356) (lf 50033282596890) (lf 50033282596890)) (lf 3260741)) (node (node (lf 17594132365324) (lf 8855473088855513284672) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115624272048) (lf 855758701897170952) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859747) (lf 107764488405060) (lf 1859747) (lf 1859747)) (lf 864785690750451723))) (node (node (node (lf 1237127) (lf 7822194189957278826520) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 1103512759717183496) (lf 11745419427) (lf 11745419427)) (node (lf 43985633099788) (lf 738671708655091732) (lf 43985633099788) (lf 43985633099788)) (lf 679987)) (node (node (lf 5435957257) (lf 8412670146501176623132) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1103503965503078436) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 855768595756744730) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 711652314142883974) (lf 119858847760436) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 64874541793302) (lf 828739306377019400) (lf 64874541793302) (lf 64874541793302)) (node (lf 15101305045) (lf 882806693175001126) (lf 15101305045) (lf 15101305045)) (lf 3342673)) (node (node (lf 4228112411) (lf 126457528238156) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7010429357724455305228) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 909831584239665214) (lf 61029942616103) (lf 61029942616103)) (lf 1116991672695062580)))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 8486511200076538052698) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295801989) (lf 855760899175350284) (lf 14295801989) (lf 14295801989)) (lf 66528037642341)) (node (node (lf 80999653353768227677749252) (lf 8486421091800106762264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1103486372243030036) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 7674755343157132083220) (lf 5302214727) (lf 5302214727)) (lf 974951)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 134701986414640) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 936839987327189024) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178785)) (node (node (lf 1269787) (lf 9150503897146556252218) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 765686706262507528) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 855777394668585002) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 1080987063388209163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 9150666047623862812768) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 855760900920426508) (lf 15503777987) (lf 15503777987)) (lf 13503521126143398363182)) (node (node (lf 918828892453732493) (lf 9150611964845915668504) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055131685) (lf 1103490770423824406) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 82470351667222) (lf 1712209) (lf 1712209)) (lf 2007261)) (node (node (lf 83418980840616371656237060) (lf 123156845821996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959857203) (lf 134702925938750) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 104460584468512) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 981886983952629915) (lf 9150503900445091135552) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299262110) (lf 7010528434717234380808) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668560) (lf 909823887658270768) (lf 140752589668560) (lf 140752589668560)) (lf 1116976279532273688))) (node (node (node (lf 10000375941) (lf 16107044875) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 1103472077786349576) (lf 11611185285) (lf 11611185285)) (node (lf 13758980291) (lf 828747003763834900) (lf 13758980291) (lf 13758980291)) (lf 132507191877809)) (node (node (lf 1695879) (lf 8855247889082935050268) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 134704133701664) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 101165136936982) (lf 132506252353741) (lf 132506252353741)) (lf 3178761)) (node (node (lf 117110136283269) (lf 9150449850652492824628) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 1103512764549021776) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 101166076330020) (lf 122610245066907) (lf 122610245066907)) (lf 3227975)) (node (node (lf 121506572181645) (lf 9150539935839179931724) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 8781541966586139164680) (lf 1597507) (lf 1597507)) (node (lf 57181383442500) (lf 1071965575314260038) (lf 57181383442500) (lf 57181383442500)) (lf 1026915279751708683))) (node (node (node (lf 9739988966106397196292) (lf 94568200896536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 134699569905676) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301387) (lf 6494019607249497178132) (lf 121510062301387) (lf 121510062301387)) (lf 2007251)) (node (node (lf 9731940489) (lf 116558702215196) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 134702523793446) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 765696604954247194) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 48929945346069) (lf 9150593965840568942644) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 7010429355525432049672) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 101166210547750) (lf 14832803997) (lf 14832803997)) (lf 3277145)) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 7674512144379207122956) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 104460584681534) (lf 61029808136231) (lf 61029808136231)) (lf 864793387331960843)))) (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 548899) (lf 548899)) (node (lf 87046201075363972785569808) (lf 125358956118106) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8412670172895966150788) (lf 828753600296828940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040878251)) (node (node (lf 86321394720901) (lf 8486457120597125791768) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994520702001000833034) (lf 1103496267847827476) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 936830093333495828) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 12013756563) (lf 98967589650476) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 134703463465030) (lf 11879686289) (lf 11879686289)) (node (lf 14967005335) (lf 93464394285088) (lf 14967005335) (lf 14967005335)) (lf 3326241)) (node (node (lf 85232590957989897410068490) (lf 9150539925943575281722) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 74772696530952) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 936842186887659562) (lf 53332689952801) (lf 53332689952801)) (lf 810731504870522904))) (node (node (node (lf 2483101701) (lf 1035953267681312868) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 126459138850916) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027382921) (lf 891789697939456012) (lf 14027382921) (lf 14027382921)) (lf 16040911055)) (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 134700241584150) (lf 26391299309604) (lf 26391299309604)) (node (lf 12396716465226540220432) (lf 828752501456273430) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17249018049)) (node (node (lf 99516339626131) (lf 9150620983040286703660) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 134703328591940) (lf 12148170915) (lf 12148170915)) (node (lf 1549291054346960920) (lf 111056580591648) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3260721)) (node (node (lf 18143888236565) (lf 8412724209487914467392) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 792708307113869320) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 891817192172601406) (lf 15504023779) (lf 15504023779)) (lf 864776894657298443))) (node (node (node (lf 13221666949) (lf 7822122132363240767512) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 134702523547656) (lf 15369281669) (lf 15369281669)) (node (lf 14698504387) (lf 936830091722489876) (lf 14698504387) (lf 14698504387)) (lf 132507124760752)) (node (node (lf 927837191354318982) (lf 8855274910680699322396) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 1103473179177041956) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 891795195497594902) (lf 15101206673) (lf 15101206673)) (lf 3293449)) (node (node (lf 7822230218758660702340) (lf 112162266251316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 134705073422430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999920078253867162) (lf 909817290588504100) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162443)) (node (node (lf 990878240020267148) (lf 9150593979034708475980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570650179) (lf 5534689831825006821388) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 111063023288394) (lf 125909316706469) (lf 125909316706469)) (lf 11543085067))) (node (node (node (lf 1188963496839159814) (lf 9150395792063801491480) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879637129) (lf 134702523580428) (lf 11879637129) (lf 11879637129)) (node (lf 114912724033677) (lf 765693306419363860) (lf 114912724033677) (lf 114912724033677)) (lf 2023603)) (node (node (lf 14026940553) (lf 8855446047466539712540) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1103486373719425066) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369477) (lf 891813891624452122) (lf 48933972369477) (lf 48933972369477)) (lf 3277077)) (node (node (lf 18143619751945) (lf 9150611980239078457396) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 675614713043927048) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034767) (lf 936839987864404006) (lf 53332690034767) (lf 53332690034767)) (lf 3277151)) (node (node (lf 12819095703) (lf 9150593983432754987092) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565910645915652) (lf 8781316788803793485836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805726941383) (lf 936857580050448454) (lf 135805726941383) (lf 135805726941383)) (lf 954868679756480523)))) (node (node (node (node (lf 1335429) (lf 1117009263874179083) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558381068294) (lf 765688908372852748) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 15973761194)) (node (node (lf 112711552868493) (lf 119856968712216) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 134700240994326) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 693636808134836246) (lf 14966989007) (lf 14966989007)) (lf 8121024600)) (node (node (lf 46732801122323) (lf 112161729380396) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833297) (lf 134705074077790) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577716375) (lf 108863999754272) (lf 16577716375) (lf 16577716375)) (lf 3162407)) (node (node (lf 120407060603027) (lf 8855446063959214129210) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 6493992579054663139336) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332622835744) (lf 891813893100847152) (lf 53332622835744) (lf 53332622835744)) (lf 954846692946640920))) (node (node (node (lf 4630618117) (lf 15301927012) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 9150666050922397696102) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114362498449544) (lf 76972793987084) (lf 114362498449544) (lf 114362498449544)) (lf 62129856913489)) (node (node (lf 647215) (lf 6641602571436743295004) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 134701180551200) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 7305658333195195957270) (lf 123709085573325) (lf 123709085573325)) (lf 1157561459784024256)) (node (node (lf 99516339658901) (lf 136350985551916) (lf 99516339658901) (lf 99516339658901)) (node (lf 837768498751226002) (lf 1103503967784779846) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 130849266401312) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 144131132739452940) (lf 8486529200181396406336) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 106115691389105) (lf 999900281473581064) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 104465953521726) (lf 1892579) (lf 1892579)) (lf 1116978478555529244))) (node (node (node (lf 188423) (lf 8855139800492854706200) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 1103492968507588616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 6493992585651732906004) (lf 44535388921869) (lf 44535388921869)) (lf 974931)) (node (node (lf 3288473613) (lf 8855301932278463594524) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1103489671851704356) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 936831191771381782) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 10256524826167014998022) (lf 9150539922645040398388) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228177943) (lf 630578716770140168) (lf 4228177943) (lf 4228177943)) (node (lf 15101305051) (lf 828755801064947750) (lf 15101305051) (lf 15101305051)) (lf 3211601)) (node (node (lf 2214846487) (lf 9150611993433217990732) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 6124985642184786214924) (lf 15235326147) (lf 15235326147)) (node (lf 134155788124324) (lf 130854232637528) (lf 134155788124324) (lf 134155788124324)) (lf 1026919680147488820))) (node (node (node (lf 1187977) (lf 9150422813661565763608) (lf 1187977) (lf 1187977)) (node (lf 12416491657) (lf 134699570364428) (lf 12416491657) (lf 12416491657)) (node (lf 990906280989769868) (lf 936849887495585812) (lf 990906280989769868) (lf 990906280989769868)) (lf 1108019663920054450)) (node (node (lf 1543675923) (lf 8855464061865049227292) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 134702523875376) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 936833390794637338) (lf 48384216547396) (lf 48384216547396)) (lf 3227927)) (node (node (lf 84122774184073) (lf 126455917625396) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 828744803935240200) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102422429726) (lf 792726998811541546) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3309929)) (node (node (lf 53330676293663) (lf 9150611997831264501844) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369543875) (lf 6493929530858903093260) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846534) (lf 1071967769371279434) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080969471201902603))))))
set_option maxRecDepth 524288 in
private def p32266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db63c5876c8e3b1e2c38e46f58f161bd23c1c78d1dfd1b063c686c08f031e343c147578f1a1d5a39fc73f0f111dfe39f87808ef71cfc3bd47718e7e1dc23b3c73f0ecd1d2639f87488ef31de43c347778ef21dfa3b7c7850eed1d0e3c2876e8e2b1e1438a46c58f1e1b1238dc78f0e851b263c7871a80331b2400c46c58d8a0062360c6c1003101be071805d00dd3d760ee8f5c8d4b1a4c35246a98d021aa271bc6811c6d395602a8e549c731a0471c45db8d06176a1abc68706ad38660348e1884db01a4136450d8d0a14320b3c06702cd177e34185de8bbb1a0c2ee45138d0a144a287c6850a1d142e342850a8a231a1428843558d0e0d521acc68706b10d4e34383528d4f1a043534f6583023b8a724c6871c91382e0348e0a9ec70bdc765472b8e560a527b0c68f0cd13d7e0be820e80df3b7c0374f5d810a04040db819280ef166403b4f5b8b8a00ba750c2d501d20edc180472d9d421cb27acc58f1eaf13ac2ad475b8e7e1d6a7aac3fb1ea7132c23d47058f1a1c127a8c08301be0ad401e808e9e9f00ac20b4f4d83ea3cea7a5c02d082d3d260b185289e8f10b42944e919d220a62375c64509710996030826481831bac0604f458eba12d27a1c4350a453d0622f89da9e7f03e479ec49d01ad3cee07c8f39893e035a51fca3f01253cde25580d69e6b0c3c06b4f338622035a798c0f501ad1bde3c286f69e5f190c25b4f2d876e0832795c4d50cb53ca63a586ce9e4f03cc0574f2581e602a2791c3d508993c8607c8f1c9e3f1d343acc78f0eb13c7617280d68dcb017406086e50f1a1b3c03980071cf93c6e18f80d69e3306d478bc05301553c5607c8f128e9f0ba41d946e981821b94374878d0f161b3c3a780710012106a789c06905ce035a03bc0771e233afc10a44cd899a035a787c03301253c36072848f0d8d3a96243805d1d493c2e06086e50f1a1d7425b44d389a6035a377c6ef01813bee02e8efa9e13014c0544f0780ba05c40af4f058b2e38aa781c6d30ec11b1e02e86c69e031b0c2104eff8dca030277ec32307953bee06086e50f1a1b3c0394e7d9cfa099237dc05d0df601da778c05d1de13be636987348df71b3c3c686fb02bd3bde0718ef580ba01da779c4c90b613bc601b806e9ddf017474c4eed80ba00e40384eeb876e0c1a774c59709713b9e21686049d1b030474682149dcb1bfc38447458f161d12771c1091d851d5639f8754947f28fc06046e78dce0302715c0c1097238ac3724ee185d6194a76fcebf04193b7602e80db011e01c476dc6d30dbd0a4e04382929db31d9c39f86e29d6703c41618eb29daf06041e44ed589c214cc28046ed8dda0302727c32f06891cae3958e4f06013b4e19783869da307cc1d94ecf8c161a6a379c6f30f1e1b42766c32f07053b2e25080d69d930be41454ec7895a163a366c0ef0d993b160628e729d87019c0fb81669d230304748872c9d831e3439547238f161c8a75fc7130da71e2c3694ebd82e2083275dc32f06853ae606983b29d6f0ecc0fd852c9d6b1cb475083028dbb1e3c36e4e779cee0c0a759c05101513a9e0438061043e3a9c14a87211d631e3c3964eaf80c23a9a51fc6e50f1a1b6a393c0f308ee1c7e02980ac8d9b011c05446cb940622cc2998a3e8d871d5406086cd0ddd107638f87270d861b2c367875308393ab637480c08d8f030437286e90d861b1c367874f083b10740394eab8f161d3a754c7270ef21d4a753c21f04c93a961ea84229d47023c18086dd1d431e3c3994e9f8936035a37fc78b0dfd1ce63658738883b002420e4e9d8f1a1bea74dc05f006e038c0b88e9980de39d60608e750d9d1c2e3c2870a9d2f0bcc1d94e879d0e1c7a74ac78d0e3d1c1e3c787068e971e343a54e9381821c1c748c78f0dcd3a3e387820e9d1b39d43874e8b81821ba436386ff02bd3a2637d8e878f1a1b3a742c7111d071e3c3794e81886e148a73fc6cb0e4d39f639380c10d961bb273dc111036539e61808e7781821cc473ac78d0dc939ce02780a8875b031406383b287570eb406883aa9ce31a14203856d0a151a9634286a49cdf08ac116867e838306440e04e6d89b2035a735c2f907711a8e34086b30d4539a6722802e9ccf082c1dd4e658d0a138c2b781410a19398e10383ba9cc302042214e5f8d021a8a189c3270626035a72ec66d1c3d396e17782aa9cb3158c228847a8bb31a0c2ec4e578a3a145408d4e55869e04340a8452b87c214aa4f4c68706d60d4a4f1c10902a1276e4ed89dd93ba182430789e493bb27a430589e293b7277c4ee860d13b51aa635a86a89ca70c0c728c71f1c9f1e343984e4d818a03242c7473d8f1a1cf2725c7510e031e143804e49866a0d4a723c0cf005d391611282270cfd390e34986a29c83194c32d82eb1c7f12b406b4e3d8ad211fa71dc6730cf2149a71cc6b70d5138de34886a68ee71e343b94e358212054a719c569090538c634086a89c5f12d4716c74b1c571e343ae4e2985d618ea295c4a308b1149629586750a4916962d285a30d61389e21985249c470f6c7114e25893e163a711c46d04bb126c22c424b84ba092c0174e218d1a14d434e4e1f8ae21ac270ec2290555386e2b486b09c3317ec7054e178986135c06b4e15823206b2709c68d0d39384627384e9005d383e34e866106853836199839d0701382e11482ed04d9) (ReplayFast.packedGroup 6 0x123c1ea90f588463c7c22650f381f21372878c49321df0f542f78422a1db17bc21050eb811212443c150e985be07bc75650e781be03a45af50e5843608ea871c36d21c3050c1ac50df809e436a86ec5930af9436e07882bf015943660f9838d0355435e17282bd21ab088c15550d38d161a6a868ca45127e43144e550cf8c1e1752866c60d0d350f96276851b07ca19fa66cc06719b140c62719030a197382c14350c98cf21812863c4e10a01431617f83b8a187404c20d50c197e205d45eb4cdb8a761dc436c4cd980d6149265fccd919b6179c65f436989124084210436186c219841b450bf855e0a4a85ec03308be024285dc05502ad42e62fd826c9f5b00cc06d8fac9f33010c7cc50b785de035a85ac0e500e142ce36a8070a16313f429b46f389fa1bcc03850af87160eaa856c0ff020e2f62379c6f3025942ae08b81b29fcf3f9c03850a98d8a1b42853c03500e13a2e02f8e8a832707947b687090325429602c802ea1471a4c35a8e5e8e5b0b44180872d05254286168821d055e0a5284fc4970bca108a1d7c1f3071a0eba84ec38d1cb5426e046846aa13303c405650978ae2029c0ec5095879a3f3c2d850938b6a1742848c3751c71423e09f8354a11b09341a9508b828e0db41aa50898ace1ac2843c5670a15056e08581aa82ab056c00e8154a10b142c33c85d8a1070bbc1d8508189ca142a83ec68120f941fe07984dca0fb1acc358507b81e602b283cc32d068541de2b084e50a1941d6044808307e211a2839c4e50a2141c635d83230ca941be271850ea0db14bc34e506b84aa0d62834c5330d39419e35c86b0a0cb02040c650638d7213542d8506189c6143282fc4091fbd41761518396a0b7183c34d50598b72187282bc6bd079141562b184510aa9414e20685d8a0a30204222504f810a0224817504d8cce0e1a825c6bb06460f321d7c2ef075d4126280865f0d39168610585a0a08f19742e74f0f8b7a3c3a822c1a1208713ac2ab4f1b861a3c6a820c14d06ad40fe17f82b8a07b04a40e2503b86e60f3281cc2a30c3d40de2dc85daa06b0a8c1c850338112020c25984668387021404182070385136e24f84db01ad40c60a6850ca05f13842a34ed185de0e34768502d80c21d4c7558e7f1d5a003c132502b8112124c3c150298ac6156a813c6dd0e9940961ea9023884640867948072a03f06f4047501d8072406e0728072a03316fc30e501781be118401f8092a02b15ac0ec50139e5201c2808c0470155403e2c584eb0aa940360f88111035538562a78e14a01703242df8f968b5f15242d1858e8b5316bc35685a89f7f023c7df820ea013045c19a81aaa00f06040b35005876e0784037500389d6157c2c08554a00306340b34fff81c200fc23180929d6b0abc10e8eb49ffb0bac3c74fb59f6a18ea7adc5c71eb517c62f885f70cfd3fee2b786b09ff30ba41944ff787ca0f8c33f4e91810e0b6c1bf8e909d0f3a1c1324ff589c6142a7f9c10902fe059a7f8c1f707613fbe24587829fdb019c0fb80d69fd701c47f4cedb01213f9e36c876709713f9602a810906a23f8e0c081509fc307e40b34e8f9d3a3a3a7efc5b90bb13f7632886b09fb716d42e94fd981b600cc0384fd785ba3ab27eac56d0d613f4e1bf82db0e0a3b047e9801305313f4e1bf81e703253f461d380d69f9f0ba40fd8f3a9f9b07ec71f4fcb82a6056c08683529f9318ec2df86229f8f138c7384fc58b3212d27e1c3d108353f0631980d69ec707dc0338f629f7f1b743884fbd806606e40374fbb84ca005c2114fb9895a3e5a71fc2f71c7d3ede2dc86229f6b16fc3024fb39dea3c0c25a4fb18b323ebe77a8ebf041d37f66ff84991bf930ee2318090986b30d42f58c3a9f5b01c47d5c6cf1f533a747bc4fa78b32083a00cc15f0e020062797cf2f00e90e06197838088f303cc0e7847901553e9619983829f47002420d4e5385a6179c3208e5304c93e8621b85249f3f1e0c7474f9d8052097a7cdc137048600ba7ccc4fd02593e5e17b863a9f2b07ec7b34f9382be3b940ca4f918c4616e42e3825e9f1f0ab40564f8d8d9e3bd27c5c21f1d820a641be83a89f130df41d94f879c8a097a7c2c03700e53e0e343868106f53e060728ef49eff3aec0954f7d87a2108a7bdc10902cd3de60f2810702bd3dde265865a9d6b0b4475a82949eeb00a4089835504bd39762048e5d0bb13dce1be83b507513dc60ee81b7006a01ba7b7c6cf1d3a1e327b6c6ff02bd1cae04382af043a1caa7b5c6d300e50f7e1ef83dd0cfd3da60f487829ecf0bdc1d84f3f872e0eaa797c6cf1d3a057a791c6b31c613a8e06f803d056a3a8a787c5bb005d3c36754842280ef017403b472b85a21caa751c0831d4528fe0418a3e9cfb018473e4f0781da3cba77fc0891e191076031841c9d37077c74d4eeb81ce12d2774c48b1dd13b7616a8eea9d4f0224791457f893215fa721c0831db91e3e0358f3e8f1b077c783478b81063c3a3c4c2d91d4d01ce02e807280eb017403a407180ba01c20c9c0850325024e0418092852b021c14a4195810a06520cbc085032d107e031841e811f020c047444b8112112a20dc0630835108e03184228843018c210415f80be057a224c089089102460418090812b020c04a47878966119214cc08705311136044844c852f021c14b47858d02390a3bec78b0ef9)) (q (ReplayFast.packedGroup 6 0x13b4017526585f20ef2931c60f222149860948e4ea4ab0fa492a525f89de00ba92ec68b2199496e20a890ca4b307c492bc111035949561ed85d88cc3198434d5253840e071a2e7c5b50c12173a7b0c32d1ec1494634985228b3f081c2cf524f85160af4144524d82520494431524b805e0cf4924c4ef0cfd491e0768f0aa48b1ab432d524382463b52920c52f0a0948fe18d82cca47b0c54166523b80b2120a20ac1292215096e20a825b0bb948e62058482a3e30c748f8523782520d2291ac2510bb948ce12885dea46309442ed522f8406220a916c081030948ae085815896a32d442c9859915a548a6333834496a32b442cb8b50a44f14bc29888769ed7039c7b54fbf81ba3efa800c1f920013e6e1298f9a9f63039c7d84e9183ce3a4203bc0e700ed3dd60848f74a3bf12548ef52258c16434a8b6c0e722d943a603090e89ebf038c7af50dd891643721b4c0e706d116be0fa85ae9e0f123478351b9807a46e28aac1e922a944ee2b1913aa1cb00dc87250ed892e43b261dc0e11875064e0838192a03f00ec80f4f2b8d723caa7b8c1771ee13ba60758ee89dbb03a476e5223892611322bfc1ef0afd485e2b29216a3df121c8f751eb83ea47aa910c1f523a9474688491d0a38700ec8e151958ae2465274bc1f71d2d439e07290e6a43f182484950b985ea42e2822c565208941ae1b5906a8f17036c3c54e39866a0e422a7c1f50a9d0dde1bb8e389c2b07d470a4479809e11e270ec2ed1c394876028825ea4370a0432b52198bde107290bc1a10ab148560d092138aae19f41cb5211810a021c769520f895a483617880d6a417183c34f45a78b02169a374c6e90006004486152098cf61812903c177006a4012902c3350725408e1e8841e9f1f0abc750441da0461072182c7610c860b5c75684b9096e07fc22d8f8f0609480e256920183f6163a8ffc05502b147f62b3850c93cb28141f889e49c8700cc721454f8232153a71fc06501de38fa808c0ef202147ee024810902fe054a8fcc4e50aad47de0fa815aa3eb170c01751f38a5e1a628f8c6bb0cb147be1e9845d089147b61cb83b2a3d712942a8858ea3d3044476151e78b8a113c30e51e58ad6419a85ac0352169401e0849006a3c71a542ff51e1844209b2772c2a3058d065e77281969c57191471551df810a018c0f486c31f85477619686688f431e8429791830f5d458e2f79162a3b715c40ec51d98ada14428ebc6310c0547562a881ac8a5b19bc335852ca3a70334061837306514746033806b0a4a033c06590770b1d43268648528a39f077c8e6c0ff02bd472e0f6815ea3930bfc1de51c789ea04b28e2c1df00dd470e0de80dd012147062b79060a37f118404851678bd60b4c074902d0846004400b9166a37b01ac03491bb8d2a18128dcc2b5012546de1e286b0a36b1bbc8d9c77b0af146c607282d3235f1e0c74586cf000a01c28d6c21f1cf945962f391649d5f0b64757480190960bfc40051a180d246828d5c17303be08528d4c2b1056a2e728d3c56d1fe9198633083449edf3dbc77851a58b6e176a8d1c6790ce614a28d0c065050d467e34a91808c0f1aec35846038c0e19cc301519d8ada41828cdc0331d3146660088422a32f114430e5195814e120a8c9c21b22cd46461ea84489717138427f4b5f8faa1f9c11c883c96bb2d745af81bb17152d760de81b716b9463e11c85d4a047005c0039022a31b00e4038918b87ea1c6c368517980ce01948bc51898d9e1d2c20d5027a04e02428c3c06b00ca110a5e6c06b00ca2f4c2f78bcca30b3be4181518399b21a4c8bfc0cf019601ac033917f0b1d4606035806709c614a28bfc4eb0a5145f65de817316fd45e68bb917916da019c032917b82d62dfa8bcc06722ee01945c85177a2ee05c40bb8c46a2ef314c0b68ca697072e0c0b58b70a2eb15940d081d2a2e70d7c69747b982e205dc62447b38f661ee28b8c5650d6145be03580690b6e18128b6c6d50ea245ae20d800900e145a630c861b0bfd459e1698e7c883b107413251658436458e1708264a2c3055c0a8915f8ade142a7b5c4b51ed61d828aec6370b7e17fa8adc47322b30f6c22c5157820206ec0ca454f8a9e06ca8aac541032d454e27683e90cfd45462a8852aa29f185433f514d8b4e336470b514b84020eea8a4d1492296216c09288e6a29704840948894a29321c4465812312b11ee63c8879f02521e5a3d9d1490f6604943dc5149824604843ee5147811a071a8a2c6bd0d61450e32f8500a28315ac2d6513f8ba2197632e869a89f7198c27d85d2a27b07540e9804f015944ee2288480a27316d42e751378b720a7430f5135814e0b22899c3ff082200ba7a7c01d1e9d44c602980b0a25f04741a3512d849a0d62895c40d08813a1e7438072a25302041464d8b9b1630b41588da4a24f16d43344fbd83ba3ef2892c0810315448e1f885cea2430fc427f511f8ae211fa88ec3230cb50ae617c82b8a237020488cc42d0881445e3188654989f314c62781b917c944560928344a22704a41a251118d1a1a6a887c32d221b04841a2510b865a0d127a3c6951e8d44262b39060a20f14bc82451058a62431a881c3791c6144060199025891e40921c1c33307053b5e3568ed6a1ff1a1c358438383220e0a87ec03300e23b6c3c550fb8a5e384a87cc6ab046308bc118867ea1ef) (ReplayFast.packedGroup 6 0x42062b09080860b1cd41824f6d82de3db27c5c2d91f153c36810841a8e4b17bc7869162800f1c9436a8071000e0992861c17122da1c043c68015000a430a9e3c319049a0a32185c31b0616035a8d2c25123494f162ec92c72265140627081230a0148fe04d923ea7870bd432a53c18cea19dc08d53bf862218d432b53bd81de02b29ddc5bb080a17629b0c56526c14ee638386d0a76f17e433f5361a6c2156c80781f501ad4ed607b828aa767058c0c553b183b2075408590baa75f015c0ab538fa71e272a6f5c02f033a37aa9d6c4ed07d5273629a89cca75718d49ce8658a75318d430f517b8b02410a8bbd177172245ec5b653a78c62187a924c69524914d5e70e9356a74b361c6d082b118554e8e0d981d4a74304fc0ec539f8b1e47ac6a4c1fb0725305660a8d7f18420acc6a54c15982a0abc15a8c1e982b30541588d489fa3067c7e8539d85ca0bac30f539b85ca0aaa5c5ca0d1716287a61dc03f18754e6619a8354a72f07c40888166a72b07cc0d95301866a4c0262cc3db005d2e165c28c5916e605c4625539382be00343c153918b72187c3118633195b495422c4b85972e2e140bb8cac972f05ac0b68b9687cf0f9c22c517fa2fe3362679c67b0ce6468c84783550a4607e409b816699d733cc1db8ceaa71f0e744d6538d8b724164311822326fd4e2e0cd8556a71300dc1b4538785ce18029c2c3d926f54e0e9bf90589aa7369c6a982af1b19353e6d08d4f055e361a9c0c5db0cf60d4a9bfc6230c6a0aaa9bec137005d4dee19b8339005d46c603091b0a6f305f47d8537782ce1492410c82110a214bc41953758ade384401781390a194dce053911ea6e304fc1ac536f873a22029b6cbb918fa05dc68d46e980c61ba29b5c56b24d14da6086810f0cfd4d9e089867ea6cb15c424053638d5a074a9b0c5650aa94cae2dc9230a46b042c0ea5213822614a2748c21f1d213f46279855684b716e4151861f04b63f440d0856524263e541ca4fd19fa20a8c0538251059545be760870e9cbb026c164425b8b720a8c30f8623094e1a0c9ae8e5d0cee096c0d0856524260e543038fcd22de3ee212dcfd10d060a8c2dc86230c3e129c9ae8e5d0cee096c89a844f26564b848b78e289fa30a8c2dc86230c3e129c91a8458874b0e947e8535f8ad6451272ec397072206640d083a501ae009c22c8e5d078644d29aec09b06360b229adc01b004e0194035841708814d6626485a8a6af1a543005355884e110a9a9c5291fc2148a4bdc60b0c1e25ea9a8c1a10ab54d3e06380c507614d361b5904aa6971af42b58ef2a6930ba41d85347a66e0d4a9a2c4ed22a60faa9a1c6bd268315ac2d8533f98820ad46ae44d1846a174a25fc4d1097e035a99ec56f0a194ce629a8894a5ef02b40ea51f58d2a19fc2e0c5c123e93d4e2038f528b87170c97b504583424ce4822531784720d241a1811d0cca4c5c288533b9cce22f299cc58d21054cde1218253005d4cd62e084290c094cce94f893ca66308d44f4532f86e6412a996c42d08754cae35d8e1ea6533b6425a532781021102992c32509b2195a991c28f056d476e05191da9f3b01547ce5321a53e259a98fc39b21894c760928348a6371a4c98cc3790d4d4c5e1f685d2a62b0ca41434513880e144a989c01f0052055a266c4bd09993cde0358f36a62308e41a1530f824a442a986c5270a5212a42c7530b83a60754984c04f02ad4c1e06984dca60b0bfc977530389da109c1f5530186da423a2eec2550bb94bfe741874c83af014c0eb52fda2661762841c39721060e4a97dc2e507213b9e34a8ee6a5f310b422152f784d2181297ac60504e61102824c53320914bce21691e2a5e30dcc0c652ef84160ef232fc69d0cbe13fa976c2570bbd4bae4fc85351139381e7008d3d0b2e381a974d2e107214b9e3468698a5cb0f2413d83caa5c7103496b4deba5c20e4a696d2e31bd6166469652e38b2a164c6944ded9a5637a42cb8deca5c30cec19e802ea5bf0edc69b4d099a120edc6a5480190021f5296ec3910c2e19fa96dc12d1d0a083a96cc683067616f433f45138ade050428952d78ade3fd296ac2730c054b4e1c9839705de3fc2968c239219d4b3e08e9060a59b013c07880a8a59719ec1c852c9823a442a963c5bd048a176a124c5bd0492176a962c6950cfd4b0e344869ca58308d494783b8a57f03a48c952bda216047428652bb8ac2139402c80550a2107360e682ca8ef31de43a95049824a412295cc3f10a054ade0918878a56b19ac33685fea56719dc33d85fea56313542d452af8eee1d4a956c3250cb54aae297896aa54b12bc95252a98d764aa2770cee10cb54aa61918f76a54f0c9406b52a5877a0be432d4f33864a3cca951c695085a148a950c4eb0a454a7e11c9078a42b159490a529d8d661e1294dd28d144d4a6626a8652a52f023415d446987e20234234529580a202aa949c32d25154a4618c82c6a51f0be4163528d8252441a945c23506854a261469287a0220b32942c4f30352155a941c08b05994a060949229a452140a93fc129209148d61ed9234a4fb0e440f981aca4f70ec41c852799046413c4155277840e080445052759c22142c28683db027200ba917d22f11b549ce06983b0a4e3042c0a8526f823a393a936c02b0042055a935c18f03a90d1e1968346a4d31a0435a86b0a4cf))) (q (q (ReplayFast.packedGroup 6 0x19ac340866f0a52148c2218163093e51248f19411289d049e7368127166139b6335866f00ce01ac2944b318cd61aac337944b0956109ca29852702c6241ca268e6d254e196a483c66b0cde149c0b1811d0d5e1a04483860901ae2cc407984d903b2242a598c081088a035c59886af0d02076407d832512152cc634186ab0d021a1402980f1082e196c04e890a920f19ac337852702c6047435786830d561a043428a05120e13f406b914d03b2025c04e8a2b16a203cc20b8b30a8a7512c040811d28a314740c2544f8b3e513634086850d0e51343048a0902522602a26c6810d0a1a1c502812912f9512e040866b0cde148c221849f0cde19aca08863a8b3f241c304890a824f020408e866d0cd61a04343866f237a10b497c85290a4612bc25081630aea5124a25812711a2385c2cf896ea897047434086872896513409492f1129d513697888e0a8971aac340868513663cec81d41278cde19ac216852902c6020497c84a10cda46f40b4811d0d021a14a24944b11da14e4093874301ae385c36a80d913ee01c41038a4ca897047433691bd085a1284a2481290d02243aa24c6af03b24e9c06b54478d56131432984ab088551163579062a80319ac355866f019210ac2628e410a454f7e26c865aa77b1a0434388b5024a25f29d3c0f301de110a96ec6af0d564b6e26b85b0a51f010c9ef52199ae6333c1af8dbea42f0e3c70a92dca3bf042c910518b873a38341dc9167851e4a3a7fdc6851ff5408e9b4802e9df340a48fb85549d5308e489f4ea3853e0e5a6f1c04f0161378622892169bab0a14143808106f535260fa8d489b9b13ac1f34dcb8ac615526e2c5970425369602e80e505a203026d1c3b705aa3a8a6cfcef91de123f630788fc9b3b1a142b086b09b3703fc0ef92da9b07157c2b581ac9af715bca004d23808e4ef268fc05120f5345627190610a16015c7f14ce580ae142a603c5bf274d262e4c58ce5180d33ee238804f20f533de085810f0aad33c62b7851099d318c480c498b837a301a104cdb70bd63592025c17f02123f84025817f086e09fc139827d087208224c4c2d30ea717ac00842098212019c9cb816701a2076c3a989890412349468a8d0b1a3a347c2f593ed1d523aba104c87d281a08246d28dcd1b8e35cc67d80e905a6477a104c989041233b46b28d691ac2359c07482d523bd08261048db719d2366a4c4c223005e13b48b0824d240a0aaa104c395041121f634a85c3266a00ba104c3c7041227242f58cf71b0637241bf85951316261c30684d51311082616f83b719e236746cf8d7b0bd6477c1bf820910f933a624a91668ea704240b381db1a4635c46f08dcb1b8a17ac81187531cfe368c2f58eaf1b12459c24b848f1bc618646ea4c11892e4862606c03907a611848c58ab981b601ca537c1e101d61bba536ca6f157206f45364a6f837606dc5374c09981206ec0db8c10981330240de8ce8980f30340db8c068e4b087c24b872499cb06ec672544386a20f32a20c213287f1c5439b517da2fa05f40b88ccc976f1af42b386850d612df65be817d02e233225becb7d02e62edaa1ec02902a150ee019808ea86b16e4a1a5439a6d20542a1bc107032950d69ce8f3aa86708c41555431894a15448ac542f894a4562a16c53f03593be677c8300a8570b547464ca183c232827f1c1091fc550a61ea848f0845509e35e85670b61509639c8edca847021c0428c048e5b0874157872ca8432f8c5ee872b17c13e9e0b58be49cf3021c16882af1cf123d63a486e291bb23d442e820b11b938960fc8e249bdb03ac7d34d2d9a5a37b24f1c04913c5507e0248156946b28844fd852f1469004681684230022507600b8e7c8ef31de44de88890406238a3bcc77911f6080445447798416081c431462d8ef218b2a0dc451205150660a38358a82f03948c28072a82b0bd48f04f4b80b23d2c12f521389de484c33f5413890e12daa08c5230a5207e406b84d900fe110aa07c05904bd503634986a6a8174dec017813306a9502621685fea80f020497c5405828e143a496c56520f92486252845890d32484434852f10cd21b6492892d0a6221b2490c5350a662482a01c5bf0c015006708850aa7ff115c2aa53fd89de14a288bc6bb0646445a9fdc31d27f31aec1e553f780b2316283fc47120fd4fd61c986711c3d4fce0e481aca7e303b418184b70ece1cea9dcc035020206dc0718195277201c29f7c1ed23994fb624a8fc2a7d712247e153e981ee01940fd8f38a7cf123c1ea841aa7cb04040ee81949fd711847f553e38b2a078c7af53e182224882379c0350de54f7e1e893dd89fa0fca9edc5b90c3d47e62b091f8a7b335bc1af8dbaa587036c812518380d601a430148218b7e40e2065c693104220cc8c188510a6a14bc06780cb0046006c34a8cd90b1e4b0c0a891d10f3d4b0e03380650046006c0c281592102211c2069225107d2086419918310a214d44108e650f61460e961918310a14f5e11a8286a7ab125c10d8724a7a748943d253d180ce01940c253cf86e6062a9e6c16d02d62e62854d0a900e50d8e199839d06c54f2e35d831d0ca94f2681c82a3259545b6244916c8b5f127c2d751cf82d6473a9b2c0a726c94d462b293509ea715b47a951418d7a450271fc1fb1c7d46e606f91b8a03f037480f517b8abe45ea7e8c5651fa1) (ReplayFast.packedGroup 6 0x2b52a22d44512bd513e355865aa88f182c459497392f625cc3068974a88b0fc44aa541181ce039458450d39e26180244bc4a5095a1872439c3d9082d17fe3a5876883af18b42104097912e025c0eb84fd10e604948698683116217fca00d225116d434e3408683115e17fc89c88b490e71a0c340868710e625dc2ff913912f921ce34386830a6621cc438489783ae025c340868521a6225c44d50d382f2025c56a48978bfe434c44b48738d0e1a0443b85ff244a21ca9d3c21b24af0b4c13248e7812e2c820ebc1d711cd3ca6794807493e72d444f98ace9697122c7b549f38b2a16645a541d7810204740c289f3012e1abc34186ab0d0a19bc56a81d7036a06dc55e81f124ae049c7d8851d084e16ac2aa907f088a014c8c7c473082d3ec62208443274e29b623b8f1683af05a404b808114ca00d403a86d50e2a1b3c3a5811d030a463c093851d1682110422193a727ce11dc5a281d71e2d239e0408169012e299401a807511ce1b3c368874b0dba2b545408b4501c6470c0de93e71fd6117c5a08b371699239e040811d030a05a404b803500ea1b4436a8e830e2a239ca008a6d157a04047cc8b4115aa2cdc0ee8fb11699500608e86af03b24f8456a8a81037a463e5ab93e315a92cde2198b3691cf111c08e86af03b202040c2866b0cde106447393e10a45239e0b4803500ea1b4474186dd0d5e025c3558a6d157a04044738f990b6212bc54080db08ca0242473ca6d02d200d403a86d11d06025c08e8abd020204ac35781d9280213f44738a81231e390a473c6830d02239c4805401806a01d436a8743012e444429c502781c24f9c22f9026a77b1a0c340868712ee04a4480428384da0a0a0ebc6af0d061a141ed9159082e15440eb53a981ce3bb28eec66b0cde148a77ec6af0d5616242d54dd58cda4ea257cc66b0cde149a4fbc8f9025227da4f9c169012e0204532803500ea1b5c39c944712da18f408e86ab030a2b5403389f301ae0c4458786551dba0bdc59749f3823a4532130c6ab0ca63b84736866b0cde390406b84ab0a45025e34186810d0e025c2ff899104c225bc6ea93bc92df1a0c340868525b9098613086ab23b9098673685ff13221abc33586810d0a1a1c337826112d625bc4b689f301a6504457c80292802149c7f681f11dfa4c2c1bd87791589500634086870a3a07ec77e837b15522bbc1af8b129dfb1aac77e4af992da27cc736866b0cde034ca088427023a1abc33886ab0d0a1a1ca00851d03ea16346a481fb02364c2c57c540192da27cc736866b0cde034ca0884270d5e19c435586850d0e149c7f681f102ca0e4c985904315f300bca2784fd15f210cc77e945095f301e433686ab088a194c32d840b063214ac9bf49f39cda500406b496b9cda1abc35585ab0b62162470b42618bfe26444b5826104d9264634189f30a662be4a22899111564ce630688ac95f314cc29792270c1622824f9c6830d0a4ab4a2283670c164ce44f8436793e614d444b426184c21a04342868715f2257c502889b065a1a3c0b7836695f31a0c340868709fa4ef457c94451bab37544bb860913012be611082290d061aac34086850d0e25bc57c8433086a196c18c827510da295c56d817b10ee08e44574af98d021a1457c8adf28a20c8c1638b03055e21b2a28c6810d0e0dec58a544f8d021a14343895f1136048447652278a5e14cc451496f8d061a0434292dd0d021a1c6ea922712dd5136476812511a12646956860f0c1626424b5c5ff0cd619bc294852303f225aaa25c52f0a66229296ec9ff141218245024dd58d061a049de812511722cc630488ae932314cc459496b82ce00a413645ff9cda1a0c336866b0d0a19bc21685ff0c0a14a429182f503f212b40b3801d0056035c03f84430882133420b40978cda19ac04b896b085a09ac302496b812e1a044c88a430d0625ac51b860f148125ae04086ab0d0a1a1ca2283110caa0bd4143823512d641e44ad496b8a5e41e44b54991812e264404b8b310c121aac34086871baa26048eec311224f18d432a4dd5823a0204978868f012e2cc430485b523ba449c52885e71baa299a893c169006a01d436a87430a7213e489351dd8d561a0434282f505ce195450484f923b9449e196868f224e2cc26eac6810d0e0bac9498dd496631a0c3408a3c93230204341860b0c1a26442978b31288a28ea598c683144d264634186710d561a1434392ad12b20c4432a82f105ee0bd41c882871322241e11a8eba812f0204093811d012e241c2168081229a049c736868301ae4b744b692ad0a5e512c511860b1661512e34186810d0a18343078a34a55b1a0c34292ad2893183430789faa55b1a0c34292a793fa182c501514d82c606124b6c6ab12d92cc62168081024e39b4357866b0d5619bca28852702c6035c8a68a2912db136495649078102049c736811d0cd61a1433785290886058ca2494111c2e241c307896d11ee14bc475496d8d0e2cc4297812912d92cc63428a0a920f1a0c34288e714021a0c343852f025225a2473c6830d0a239c29788f2824f19ac337842b0a46127c2214097810239b408e86af0d061a043428687024e27fc4bb8129120207640c281632892035c21380f3013a025c20b8444824f020408e8127030a2cc42158427085a39b40b1851d120e035c992944c96630204736811d0cda)) (q (ReplayFast.packedGroup 6 0xb6c7564d7d85a60b645f18f2117c1356e1ef90a49a8f108c662c5eb17e932de01b8cb581ce01ca63fcbe318e30a045f246eb81da1baa637c5eb04c9319e5bd8bf498c30abc1814c5f892e108262ec5e528ce427c9578610989f021c8d64c4797c20ebc5ec4c09822243625dfcc09177d31162f784971d561c8c2118c1b802e458a604c0ed18030b846084bfb8bce3abc394873f0c5719042f382d30c55003e2f3800f28fd2efe5ad8bbd84fe2f925ddcbd7176b14745f94bb397b603ec0f08fcd17cd003e001800f1d0d2ec604484870dc92eb628e8bd697430d7c5eb4b918e5e2f925bfc3b717cd2dee32182d70bca12240eb4b5d96ba2dce1388be496bb2fd42f2938917b91cbe5ed81db03ba078c0f08bd917e62f9c9cb8169030614745ad8beb0e4a3aac369916a8e4b3b445f093970e5e1cd43928bdf05e609c413a837317ba2f8c1d4821d055e0df414947258a3a3b445f08beb272e060c5ad81690a2e147c0338a690e4a2fdc17b8fcd1f2a0ecc1da83bf07162f8c33f83070c7a402a392c72521da002480949f18bde0f4424b842293173a841db81e1288123ee1618726845b026c0ec4041808207ec94e92b10459239e205886780f21112432c05502a52176299853513e1215e18c9454845b12ac2fd82f5217208b41158029003e478402081f303f6031431e8623206e239c32784370866132c2958dcd21022ebc0558397058e0eac1da932f269a4584432886910ce452442e84fd10ae2d74488485791f6215c29a88ec90bb302447d885d244a23b4298886091cf01040f990b90456239c32d83231e7d24764c58c4e91cf1aec79f40418bf60bd45bd929d0c2a239c02086ab0d761ae4325891c96db0edc68b491d8bf60f8403490b9003e4ba45a5891d16cf2d845b19225271d2d8e4e4839d13512d864e2839d134d24766968a33144e4894516491b923a0e7448d4b4b8a2a146c7374aa1933222242988533146522269b7888894d74784146404196f601047e38d9d0a55220e6908b9102ea329a020c2f50bf6010400f826c80830bd42fd8b7b07c21854473804100d24dec8f083530bf60bd403484ab16f618541f088e7008247849bd89e9217200a4343929d04f20dbc13a8f2b0cb63ddca2a84330a56373483d858d0cfe2ebc2908153110621a45c2886e9107305444189b3147f22f445b92251161220e5b08882936705d40bd817d1889239e8f085da91832a841598a6a90db038c75e44b7896e0acc1578bfe896f2fec1588cb480832dec02081f90b1a145428d852b09963ddc13a82770316111485c80291cde4ebc162ca8d11ce2c72020cb7b095617ec17a929d018a18f425b80411e56196c7bb8437086614ac6e68baf2172478400f802902b202ac16281f10a42155c3578e6e858b0a345d781db030a0b1242ac9b311c204a44a742c5858a0dec1da885510ce21a6434886c90ab0b1442a9149147e23045a591a916c52d2e0bd80e5216a1b3c36b8e9d0e72473418382d5198928fe162885516c205ec488c8d3113923066a38d810b9a35f2433c86718de2f8415a8c5c90cf317c5b08be301ca5082020c27716f6193c222827504de18540ed90b9003e00a4115949108b611cc9d9815710ce010445fc5190f17148433f4041808231fc5f28b6d18c231c462380e7056605d487e40418082306c6c28d89175a00ec2c98b4a80831e2c5dd8bb917422dfc5b38bbf05b6010402f82b301c2122c51f478b806a05ec03a86cf0da23a7436e91cd180232dc159878a90cf239c54644b796f617ec17a863d10ce14ac2658f7704de09d413b845b088a11cc1368029096e4ecc9d744b79856361c640803b177a036c55c86d10db21b743b38093056635646ad848b096d219e2fd82f5018a13ac82a8baf10ce0c6485c91e1003e02ac16248678bf613ac5d782f520aa031431e80af1762196c21b90b923c2007c0148159229a219660a885518ee2dcc6338c7b17e2036c75a485590aa21944608125117d21960908123122121564338855025221925d8c4eb20aa193c13782772172007ca488444975f15949c54bab8ae211ea5cecb9d191e11845f74b9d88c611745f64b8f86fe0a625bdc5fb05ea188c116826c91072ed45ce8bb1171e2ebc5bd8bab176617341db817311055246016822d0bb6105aa47cae5012e2a1aa46c3d1213d522e24485990971522602c8416a90f036c87e5485809e05628c7c0530d061a148c7541388ba504ca41c75f0eb2112aa40c05702b1463e1ed918ea8271174a09547f85c21b927f3c0e71fcd51f659e8097152551ee04b8a48a8f33b6425b5403834e481295bc6312805493600a841a91d30e5c0f9839090bb217447481251199234e92692b711a545ce65791731a2551de33d861723d951d608b81aa96bb05ec5ae499993320e744da5473a73a449aa38c4e325894e0612a9380a8df10cc2ec546d8d5a11fa2e5c5cb0cd151ae2b881d4a8d315ac8315463881a3fd262fc2b30562317a5e7cd1b02e2332a5cfc5eb179d2d96a318b61973e2d841578b64973f0ac41598b9ea41319dc904546797ba17345f454658372083aa31cb63173a0ad45d55461826a05840c4545f857e0ba41cb81f301ad51762dc802b05460cf481c8fb7072e129c0d48458a8b70a8c77294598596515e07880aaa8ab093416354538d5e1aac2d854518c8a) (q (ReplayFast.packedGroup 6 0xc6e0148a69059e0c6c9588bf704da4e245eb8113022a351a9c4c2cf00460d6c9588bf700520c6c136863701ae02ec07e938900fe2d6c0af939382e22f6a9c4c2cf00520c6c13685e127122fac05f8730a7130c6c9c492b117ed4e2601490b8a5630c6c16b91aca36709b46a3c5f3276d0c6e5ef82d917c20b7c5f3831b071a00ac011801d25c20b845fb802914d2185c6a38bf309de492c28f811a9a8f2f7c16c8be105c22fdc30c8bed05be2f9c18d838d17b20df40118bdb1afa2fbc05f80bb01fa165c2a0915523661c3218dcbdf05a62f8c1ad82cf1a8e0b7c5f3802301ae0b645f080291cb60c6c1d44d4797be0b7c5f382cf06b60ecc1708bf7094e2fb42558beb07aa12b45f982d917c20b7c5f380bf01fa0df41c68bd922aa1c247558d469afb0b845fb835b094235f2957c0bb0e5d45360f18f048e7f179c17082650e521cfc8a651ab891a125c5f7878f17d52ece24682e31d592eb62cc8f3f0e6e2fcc24581e3173b12d422d91cd0a551cde2cc8bf50dd6123439b8bf696ff3cfc2578bed173a121c25a4737895e01ac17c873717662dfa39bcbf500d61cdc5f3807f1f991cde32285991e7e0edc76e87370e2a46ac5d64b7f895e0be45ad80fb02fa3f345bf80769b0f12ac1ad82eb1b0d473629f857898e30bac7654b8f81c605f403846e585ba0a521ebc48d03be017c79f85990c7e362425c435b87ae2f7c5c78bef06b6122c958435b971e2fbc0ed8bdb06b62f9c0fb81f303f62f5c8568bf323522fc40af87030ef643721adcb8f17de3cfc3728b5b18e22f6c1eb8bdf00c2076c16f80c10e2a51045eb81f917e6165c8e6835b042947361db8c7e86b70d6c5f851a982e62fc2638c3d723522f7a372c3d717be46a45ed8b8f17de3cfc63883d717be076c8e686e517e60b7c169859717ce519c77a86d50e2a0ee410a4f3f81d62f6a638cc7117d62e3c5f783d717be3cfc5ad8bdb086a2fd45f48bf10bce16645fb8f0118e22fac5c78bef07ae2f7c03081db255e4e2406087830ede1d7425a845b0a5614fc2c6857917e54e261eb939317bd4abe5c78bef17da2e741e990eda90612d279fcf3f07ae098c5ef4f3f9e7e515400193889e03021c0448be10c322fb2638cb8f17de12246388bd703e22f6404281db07ae2f7c0308bdb01d607dc5f382df1d5a3aac0fc8bf301a60344782863d084243b42f0863b17ed0d6e1ad92af17ed31c65c78bef17b603ac24483d717be01840ed944117ce07cc5ec808528fe3c041eb8bdf05a62f8c5c78bef17b6122407590c318e151fe1eb8cc517bd51061eb92bf86be2f7a5c7d2bf17c62e3c638cc7116b54afe5fa8b8f16b62f6c1eb8bdf03b60b4c074843717d617ac95f8010971f2fd45c78e7d81c62f6a5c7cb8f07ae2f7c0ed944117d617ac00882df17ce519c73e8e891de9519e0fb90c0a8ab0f5c5ef91cd28aa2fcaa20d44117da02241eb8bdf239a2fcc5c78f3f28ab3bd436786d31d3a43a473e8be6a8830f5c5ef8b8f03b610cc5f48039269a2fdc9c4939385b24e2e30c8be0a7133cfc1eb8bdf00c2076c74c91a9810a2f640f881f323514d36170800e971f4d345fb80b7171e1b3c9b7cf3f1de947361eb91cd17bd4d361eb8bdf09324ac295fc3d717be1254958cbf3239b07e40fd91a997ae458e1af8be6971f3a7476083d717be458c5f38b8f17e607e45d0516383ee07cc5ed8bd7215a1e325c7c0bf07ae2f7c2488bed174207c45ec861917c2087c5c743d7a39a3cfc1eb4d8581d22f6a1ebcbe504f236141eb8bf49b0b361474e8e7d83b607dc0f98bd7215a057a6c2c6cf1b0a473273cc2d722c536167c091ac8e631c0c3aa842087af46a45ed435b97e23cfc5ad81db17b605cc5eb8be503e209e4140827f17b22f7c5fa8be317ba021403082df04360edc0748d851cfa39e437387190e6217a42f1835b17c21d6476e86450c120d1430c8669047e2fb41eb804508d6112a957cbdb17ca05f45ad81f117b202140fc8bf303b612645fa8279050209fc5ef8be317ba179c95f52478ede1d4279fcf3f17e147366308b5aa35b45ac5f151a9a2d646a45fb8be31b3f2d6c5f383b705aa038c5b98bdd006e367c1578be11c32382c5f585e10c3240945f651a996b6038c5f3916b17c6190476e873516e61b4c7788bdca2d709d45f251638c820c1a5fdc06b01ae42dc17982e917c22f7c5fd8be2a29b0b84242862e9e5317947948420a1fb039c77d4f0d817e02d416783d521fa17848f08bdd006e3c3287ec0b5204a00dc76850b5896608541d083b89ca30f4c2254c5d97d20f4462e4c6784ee319c5f14c6184f22f925dfc64301da0b3c17982ef17be2f845df8bdd1d5e394463050a58c86491a809d01304293a6e2fd8beb17ea036406480c5018e3a6c5ad80f71b0e2fbc5ed8be30c8a0b4415783030e761d9ca458bf09d37036401b80730d9e3b0474d90a117c53a6e07c8bef1d3612242468beb0bf62fda74dc0f917de00dc2f08e9b06d22faa74dcbdb01b2017404385fb17ee0b7474d878317ae078c5da5055877e3e52809c16902e2059c5eb4f7385a20abc6cf8f730525402e07286cf1dea3cfe0be8bda9e0b122c7824f3181b22fbc07b8f2197b62d6c5f8817d1de93b465f2827117b93af62f38bf49d0f2ef45ee4d898ec21d7437f93929b0f01947984d8583c20b543c14d81810e) (ReplayFast.packedGroup 6 0xe645ae8bea941f0e646338bea8f1700445f986c7022a2f5c011835b17de127c5ed80d703be03dc5ad817107322fac18d86e88d8f008c1ad80d91e7e035c24f8bee802300445ef811517ae07b41cc8beb063645ac5f18be51b0a09e41388b5b17ba00dc03986d90f163bec3aa85e1233100465ed8a0f17c60e645f586c717ee17bc08a8bd706362f9400880e3172100460f680108d8f3c045ed8a0f17c60bac363811517ae07b418d80fd1d1605c47d38b9185022d6a5bfc5ef0021283e6c2811517ae07b41cc8beb063623c666280108eb704540c793c107324ff22fec2e704d9108e5ad81711b3d0f5e6308bde873304545eb80fd07ae2fbc21b8b5b21820e6405e80b702be3a242fe439987ae2fbc21b8b5b08662fa401c811521822f5c07e839917e607b4797439987ae2fbc3ad811517ae008c1ad839917c63f3c07c8be71e264afa1ccc3d717de10dc5ad811517ae36142bf839887af04545eb857f022a0f5c5ad90c11e7e2f5c07e86fa87af2fc408a8bd7063603f421a842317b62fd45f481df0b320f5c0af8bf70e06361c3b3877b17c62eb45bf4399822a2f5c18d80fd11e2057c1cc8e8a91e30454860478b8636382c5f080871df51d6e08a8bd7063603f424284a9094612745f98bed17de07b40448f3f1d16108c5eb472d9b0a3bd22fec43321823bb45f4457f83be2f6a211d1a917b50e663808003216508168b58bde822b0c6c07e8a690222044c08a8bd9010a0814211839917ee0bac17b82f105ea2f8c5f38be117be36141bf80610afe2fac28e8bf325622fb48aa84911d2515fe102839917ee0bd45ef82f117c2087c18d857f198a09922bfc20507322fdc17a8bdf02222f6417b8be705e22f841bf821f06363cc21ccc2050afe2f8c17282e717c22f7c2fe8721073217847574399840a15fc5f182e717be04445ec82e917ce0b945f0837f02260e645fa85e7135117f60888bd9040a15fc5f182e917ce0b945f0837f05ce2f7c10f831b1d2115fe2bf8b5b00ba04445ec8d850846021418d85fd1d5a1bbe369936e8aff04445ec82050afe2f7c1798be705da2f841bf8be717b60edc6c2872d04e62f722bfcd85084604445ec80850afe2fcc24c86ef16b63af46c291931d0d1bbe21185f5a69a2fd22bfc5fd1b0a108c030811117b2021418d8ead0a3a31145f544238222108c5ec420597b61d6c5fb85fd02222f640ee85f517be1d6c5fb8ebd0bea2f7c18d802306b6081406b80d90dde2fac2bf8bed022a044c5348c4f17c2186c3c546ef8eb62fdc011835b040a035c06c85f517be04445ec8085063617bc24b8bdb03ba40b46a3457f8eb62fdc249802306b6081406b80d90afe2f9c2fa8bdf00c204445ec808502260c6c07e86ef17d6395c1d98bf306fa07a474991548ddf1d6c5fb85f517be17bc377475b86b615fc5f38111022a044c534875b28ee19fa3adc20511e218ec31e835b0222044c2bf8be70eb62fb401180d701b22f6418d80fd07660ec41be83b506262f8c18387330e0e455428f8bf291e329a41ad8111022604542bf8be70eb62fb42f085f10dde2faa3adc61923d91bbe011835b040a035c06c85f517be04445ec831b091e0044211c1dd17b50816102842289873aac9f342058bea044408a8f3f0d8e2fbc24f849b0aba0812226ce7d16b508165ec8f3f17de126c5f6849f17e6150424e8bf703a2180c5ed8bdf1e7e2fbc24e8beb0bde23c410284c3141d108e242831b172212142fa8bdf00c204445ec808506361bb475686ef1cfe3aac3ad8ea717ee11342518beb0bde306c2428422889b04445ec8085063612142fa8bdf00c21bbc3ad8ea717da2fdc242808506360184377875b1d5a1b4c755844d0a822fcc25490ef17d543d61ea8422889b121422683d507a62fac5f484351e413a9e24284ab095a129c5f58bf317da15047534f318e423a4675882988aff15fc79886c702222f642fa8bdf0226045487a806114d2147c33f86171d213cc62bf86c702222f64042831b03ce17d45ef80610226045487a86ef0eb63cc438580fd14d22fcc9c48bed0a8245541bf8be10c2e19fc22683d50a422faa9c4cbd900c21864748ce9117c143d653490f517e612542488beb17da4ac630a878aa1eb29a428e8beb21ea123c5f650f58c2a147c33f4f318afe1b1c0888bd903ce17d45ef8061010a0c6c011835b0daa030424280d721ea2fcc79884890a3a2faa798c57f0daa04445ec81e7010a0c6c2fa8bdf00c21b1c060802306b6121479880d6a48f18ec2f08eaf271543d62458f308d8f008c1ad80d91e7e035c2508bee8aff04445ec85f517be008c1ad8bf70d8e036479f80d717de127424f849b17d62fcc5f6854121e2491c2bf46c797ee04445ec81e70bea2f7c0308085063617f40608ead0ede3aac3638beb0bde351ea0e84228d8f04445ec81e700460d6c28e8bf317e215fc86e853f0a822fbc5f684cd0a5517f608981110932125c5f98e5717d517d608a8113005229a413686c717d617d42fe867e8d8f29a408a8113005209b46a38bf70bc204445ec831b25621b1c24b8f3f17de126c24f8bed17e60f542a090f48d8f31843638b5aa56329a408a8113005209b46a38bf700460d6c06b92b116b6319c07b8beea563008c1ad80d701b20454089802904da04445ec831b0d8f29a46a38bf7092e17840428b910d8d))))) (q (q (q (ReplayFast.packedGroup 6 0x18645f08eaf1d2a1b3c8608ef48ddf0f5c2188bdf05a602e45ad8d8509121076662841c8a9315240d646c7806e01cc3678ec1214110c621882ed17c20bd45fb83d71b0a2fd43208b731d6a2f72218c06906b610c45f78e9f17da1bbc3638bea8ddf10c45f7806906b63cf2363c43117de01a41ad86c71e722fca363c43117de01a45fa848f07ae361405c8b5b06b6035c2508bf70bca0b5c77f85f18d8e2f92218c06907ae0be41ad8bf501ae17c45fa86ef08622faa377c3d716f618dc5fb46c7a55e07b45eb43d797c62fd410283d706b6179c2f58bf717d611361758f3687af02e45ad83d700d201ac73e8bdf17d62f9413d8bdd043600dc03986cf0e963a5413280bf08410f5e10286c717ee02e41ad86ef1e3a2f842268eaf1d2a1b3c1eb46ef85c202e45ad835b01aa1214377841d17d61e3c25484a317de2fcc5f6863f17621cfc0f481ef043e2f645f38be1071a435c10d8bdc8ddf02e422646c781722d6c1ad811505d62fbc06b8f3f0956129c5f58bed1d4a1d5436c83d781723c820c1c2d71d5902e663f8bbd0d8e2fdc03280b917de03dc1ad8183093a035c5ee83d717ea19041678d8517b6179c10d82651ca61c8c157873517c23b741778be68d8f019405c8bef01ee0d6c0c1849d01ae361417c8bdb05e20bdc5f383b7177a50820c1c0b917de03dc5ed806506b62fac0c186c717ee128406b82f505e20bdc5ef8be117ce3abc39187351f1e3a1a363cbeb01722fbc5fa8641177a10e462e418381ee2fd4032835b0bd617945ef8bf705ea3b2a05cc3d717ea19145ed80b917ae1b1c3778beb03061cec3b38ee91769060e5ed80111dba2f9c5f281831d851bbe16984890bd61bac3b08eab0e463eea05cc2d31b0a2fd45ed81df01722fac244875281731b1c5f880b917b6077c169806117ea19146c280651e0a2fcc03f86ef091a2fdc7e6873717ce50943b246ef85a6018471540b997b6077c16980611b0a2fd405c8bf102e6362437546c797b616645f8462b89123df22f8cbe30c8a3614136822104522f7475a8be0884745ac254806900ba0d6c5f1851d17ae430439686d30be2108c06b45f19e7e0bcc17682f517ce2f845fb81eb010e2eca211c5f100220d6c5f18be5084617d63678ec10bea2f9c1388bdd0dae1ce47058be11f1e2f6a2fac0c704e22f7406c835b04da382c10c8f7317c117c6768803709b70364039422b845609b225fcd850ddd108e0b4816721810c6e3758bf4832f10cc5f48b5b00ba01ac1ad8bdf1afa065c5f6831b17ee04545f1901d0d9e108c5f38bdb1b0a01741e08bb51741108e1ad806b022a2f8c6c2849d05ee035c5ed84d907822fcc2168fb88783078c875431b832e2fb40358bdf1afa2d6c2198be9007212741ad84930636035c3c780d9051601cc2fa8bdb0da607840f181df03ba2f9c5f98bd70e4a2f6218dcbf517be179c24983d316b600e41ad80c717f62f9c18d8be105ca2f8c1458d850bea07ac3978bd686370d6c10f8eaf0e423a5475887590d9e0a64911807506fa0dfc29f90c11cf62f620cbc06b17be35f45ad843317d200e45f88bf5032e2fdc2f3831b07822f8c1728be11d5e3a543678b8f17b50f065fa8bdf0bce2d6c17c8d85203a190414386cf0dae08d474a87391d5e0aec181431b88662fa401c8bf5093a01ac1ad80d70f1e03645f180730d9e1e04315419780d610cc5f48b5b093a0d6c08a8be3203a1b3c74a819701ae1364923419796b610cc5f4835b00d604545f1901d0da6361417b82f117ce2f84043835f17ae14745f990e916b602dc2198be9007201cc36a8715017a2fc4035801106b612645fb811517c6065c5b98bdf06360bdc5f38ba102ce2f6c0b483998b2a0edc10a431b86b601ac24c8bf7022a2f8c2488bed016e10cc5f4803900e61b5438a86cf017a2fc45ed817d0b2a186410a8be1076a0edc7c58be6832f01ac08a849d050e0bd42fd80d709b218ea08ac0f918e1001e5ed8b5b022a0d6c00382eb1e75045608a8171016e02f4008835b00d201ac5ef8beb06be123c5f38bed1dea3e5436a83b506360ecc38a90ad17b20df48098591032d001e5ed8b5b17c6001c5ef842317b62d6c0038bdf022a29a41cc83c123d62fb42478beb0bf62d2c13643c186b604548568bd91f12065a1ccc15d090a0d6c25f84db1f7217ec2fc8beb091e2fb46e68528800f04540b880b7017a02fc008835b06be2f945f38f9507660ed41e0837d073242b45ec81970b22136c8098fb90e2a17840034197817a480c29f81970f190e661ad801114d20e2c18d8bed091e2fac1cc92030a921ac21ccc4db202a3ee470a85f0863747ac80a9220822b0bd417b916317bd0046015839917d61d6c5ec8011090a1254247848917e62fb45f7855108b213248f5401193e200445f986c70f162f7c1cc8beb022a2f5c18d8bdb03be23c24f8c78b17be0e645f5811517ae283c5ae8bf70bde0d7c5f382e905de2f8c5f08bbf1d5e2fbc394875521e227c45f68e2317d12d763c58bdf022a2d745eb4a0f8f162f7c08a8bd7141e2fdc5aec2f722c5283e3ad8bd900222fcc2a88bed0a7e1e2c5ef839917d617bc87b478b8f160bb45f0808706360b9c5f18d85022a2f5c02f82f317ce07ac75686ff01fa2f6c745878d1f4e09e45ad478b8eb62f6408c8117005229a43c591b317ed1e2e3c58a0f16b6) (ReplayFast.packedGroup 6 0x106c2ff853696ff14ac12e843c96f71e141bd4b73a7c63afc5c74b5d82f237b47428f988de704043794b5b996a12248c44b4b83aa013c0e94a69a0424f9a507c10f24cd161e2c385a9093a14924f8c10b035923c602780aa91071ab488e486d89e613c4125478f8d0e4dec33f478b8c460b2c253915a8f0316145d74765805a0aac17891e68d87523424b86c28eb71acc881475385460b2a39fc6b91c351cde35c90888e5f33a4603852b22d11cb69e292c71e1e44cc97647258c622082377c6bb063a196a317c6351f81104e20991d88beb17d40918125119d17d6475812112b90d9e91383668be31324719457f83ea06ca2bed17d1105136e1b793c6897f0cb494590368903041c7c94431826e074a211c2a30c45107e0a792bb04591076228862284b309640a7835687331ab423d8f2509010d6e065917e8637042c9f9418381d2060a0cbc1bd1b4502e635681d8815f07cc0e8403185d6193c194401781d63fba008c63b094e188a007c471015d0026239871e800f00245ef916b00122f7c05c8b5b000e2f8c16b82d100222fdc5f08beb1c163c342fc916917d900265f2800705be2f9c1708bf70012030c6be8bef05a62f8c0078bd701722d6c5ed8171017e02ec06c801717ba00dc77886d50db21c543b3905517e6165c77490b51ed5005e00382d304f62f8a008c00705a22f8416b8bf705a638645ef4007802202e418d800901f62f6c0038beb032e3b440078bd701722d6c0b8831b17c6002406c80c706b63bc436786d71d821ce400b8be11f1e00c45f340178dae1ce418d8be30022001c5f5800901b238645fb8bf50c8239e476e83b5002d0c6e008800f17ae0024063835b01f246ac5f78bf709160c6c5f98bdf17ca41548b1431b800e2fac05c8b5b091612345f98bf70bf6108a003c00f17ae02e42448497092a2fbc5fb800717e500460078bd701722d6c9c98010845b0cd41ab4031843a3dca008c03107322f7c18d800900220d6c0438089010a2f845f68bd904520e3486c909d0366152c1164399801e02e45ad90c1001e2f5c00480d901722d6c02e8399076a107436786d50e2a2f6c0ef886d0f060f5e04281c4873300c40078bd7073215fc1eb441d8012036405c8ef516b50f5e1eb8be3001e2f5c05c91b116b50f5e0188be5077e0c6c1ccc087010a311a18dc00f17ae00245ed81df01b202e45ad805d235d00c60078bd717ce4afc8d6800f17ae2f9c95f800f17ae2f9c0f580b916b6017400480d907321e0c36783d717d20c6c018803717ba088400480c7018602e45ad801104da17840178c5907b22fb477f8bea8637003c5eb8be703d602e45ad805d001203641cc87830d9e0c6a1ebc0b916b600e418d439997ce003c5eb839917ba0d7c5b98bde87332f6c05c8b5b001a003c5eb800901b205c47b7431b81722d6c26d8008840b165c2be400f801e081418d87730012003c5ed80f917de0e645f5851d17e22fcc0f190dc87330c6c3a58009001e03e45f78489198a108218dc6cf0635003e05c8b5b17c612fc389800f17d614745f98bf117c602e45ad800901b22f6c0be81e30b2a08541da83b7002f4d3c5f3400f97c6003c5ef82d306361b3c3a58e95198a099400b841e863702e45ad800901b200441ad816702d23bd2007c01106b6059c5f18009018e02e45ad8a69001e2fac28c85210a3a2fc47378bf304da42e42f08bf717ea126416b900b0c821e04317400f82d2002406c80b916b63e340b48be30012036405c8b5b0e962f9413893e717ba2fb477885f50bc2108424b8bf71d364e2a004c3d71b0a00245f583990862003c25485f117e5003e3778be7086200245f5806b06b6003c5eb81ed17e63f3420e8bf6801f003c5f7839900122fac1eb80b916b614745f88bf30b2612fc3b0831a8ddf10c400486ef17d510c63968be1073200245f5806b07ae10c45ef82d301722d6c6c2805d06b61c94756808917da128c06b82f117ee10b42188bdf1d7a2122396c39907ae10c45ef82d301722d6c6c2805d010e3ab4392c0b916b612fc1eb4723807232d2007c39900122fac03583d708622f7c16980b916b6361402e835b093a003c06b82f117c2021c3918ead0da640742198be88e47003c0048beb00d612741ad80d705ee2f9c377c1eb03de2eea007cbf7073200245f583d708622f7c16980b916b636143778be717ea2e84007851d03de2fca377c00917d612741ad841d97f62fd21ccc00917d601ac1eb843117be02e45ad8d8506b612141cc8ba121822f9c85b8be1083a2fbc3778bf708662fa401c80710d9e2fd474a85e71d5d107620e8bf308622f7c1cc8ba117ce00245f5806b091a3f345fb46ef883a2fcc2188bdf07322e845f3800917d601ac7e6441d88622f7c1cc8ba117ce00245f5806b06b6122c24c849117de2fdc5f682f71d3d0e66008835b02ce02f40048beb01722d6c1eb8d8502d214745f88bf3091612645f78bf71ec612fc5f3871307322f6a004c41d017a002220ec0b916b60f5c6c2843117be0b4c20e40098e46019c377848f00122fb2377c3d708622f7c1698d8511e100263778bef06b63a7c1eb843117be0b4c05c8b5b1b0a30445fb8bf505e217ac5f08eaf0e523a543aa86cf083e002480d472387ae10c45ef82d31b0a1c8c5fb849716fd1c8e1eb843117be0b4c05c8b5b1b0a2fd42f58eff17da)) (q (ReplayFast.packedGroup 6 0x1ac03284410a12141c8d492bd0fc546a688591a8906f183441b51ad8c1e182442251a98fce183c3ef51a182b206128cdd265050d464e888881ca323205c8c891810046006c1b7919aa32301ac032844327a213548c84817902e51a48c0836f06b5205e40b9103230239941bc881c902f440c03380652326205c0a08184902f1a3440c869b0c1e183440991a5102d464e8c091d32341440e8c0836f2206464c8d49469106601ac0338065030a110408e83ed248246ae88587e6a207440c8c98850a2071a3427a80cf019a01ac03380650a4a468c8818581088611048de84c91c4618ec82c935aa35346041b784f50036008c8cdc15927a1466611a822ca3270de48c05191828e3b428c2c25505111ea62b3919f28c64f4c3d45181a2aa45aa8bfc7af0f42384a8bec1e3041d45ae033806503161ec28b1d3d91999455603380650af944760a68cf1222b19f41aa5103a0da20ca87bc06900ca0a22878c06b00ca14bc22184d5106543be0348067243143ae2068fde9e4b019426a8f24a14b0aa41cb508b854641741ca867b03f63d9c81c44d38cfe0e3ca194189828e0db4269806500ce0622269d08b0cfa0db426990a4a1d3187431182f1286542966c2940b07fa4292269c3372115130626084d2a10b103472f86ad210943763399052a18f1a0c96c924aa1871aac3294ed98c7e19146da4e058d7a16aa652cd410b3238122a6c54d094a0f9a398c73102bd0c1624683048127121c22f84b51db2024a288ce110a212ffe21492b297f32ffc65280df17f12ffe07480dd17fd430627e85fea16b04d428750b389fa010c1fb50ad836a4882852ce112809425633f8d4389e6350a844cf4709da497a6a1c4f1005d34d60ef8dec9a27350c69a85ef1a2541fe7978c1aa0ab108c2539038a05b28c4522902393064a3450542d9843e0b6414a4ce78b8e0a8430f46fb82ea1bea650c1751a7d327e0ba8d1083cf079c0f281df03d6339a0f3cc9f03ba079c6544c9f9942327a810ce0b0c3d404e15182c8835306a4279811a9ed302147b44c6f843631ba805c1f3071651d27f7c0e5230a4072608c0db1821236647188d89f7717142e381349a773eec69d85931c0d3f06032804920453eee2ca8e069f4f06942c690429f4b013420b4f9389d6149a63bc00718ee0ac463d4f8b8b8a115c312485f8bea217c09488749f1312348524f7d9c0619046d84f75948629143048a3c9ee728342988a329edf0eac9709082926f24dc49d860912613db622a85590ab63f3433c86249c97392c7bc4f6b806a038c0bb80709e7f15949d04f3d810e0b447564f1f9d6a3c7c9f34f398d7215a4267865b08fe03c47844f378cfa139c274933720813c2623f8f0908f53cc615082328a0314c42804b69824a431a488c4a708b10e0e1ce838291df05cc5b448d391a62444477812112c13cbe31c90188493092497e4f059e0a1c4a792c06b08853c8629583e70a513c3e120824f005d3c360748301287e0852782c6ff1ef1238e1ce88e29137138c843487790ee5134091812112bd21de44d8861025221da4a3c39d128d3c061ce8fa49dff0cbc88a4c5b98b64f3465749cd8a66273277cca2f0a622822779c2df05b6357a768c0cb230122964528885040e217a5d9ca012536240a0a2cbb30ab504d609a8145005d38ce0ee8e32977707745dd4ecb80722dca761c0eb29153af634294709b4b021c6d24eb5891e4642753c6bd18e132d635e8cb49b3b1aec6ce4ea586f238da018c0f90061278e0bf89e292df4ab44b74e9b863a0b1a55cc03315713a4e34a93349d23126c83f4e8b82de4fba744c1b727c93a1e04194229cf707c473d4a6d81e629b2182c0e906093a1607f8f6c9cff12949cf4e7d8ade49d273cc0e5204901de0be80769cdb00747ba4b9782de2e5a734c5691de5395e30e862309564832535ca6b0515394e02a8e689c670374a324e2b82a2055402b90809c370b4c6374dcd8ad211ea6d1c2b12875101602a802f02a242ec12f84051af5367e03381f11c2d36260f990b68a9307d408581cb0a910f0e1e186b09b0f1aec88e4327864e4f7a6c2c145081e143a6bec6bd0ad6425482b4d47a7620b32662c42d0d2a138c2914cc38a661a6265ac56b0b5532ce1bc86a886c70d8c3c48e0c98ff0bd41454c718ace16aa39bc6850e6d319e5f68e0b07212f3e5e78bb898c3020c02e80db233531769b0845501ae313e2c68bae988f044c19f4c4588a23be4279815300ae013c89d4c1b8c4618745fec2f10c752fee35e90fe976315b428544b7976212dc5fe4bf78a5204249a94bf5855208ca5f9c3ab1b752fc66858cbb02e22e8a5f7cd5f06fe35925f6c2f304d92fae1d58d1a97d316d48914be7896619225f2c13f031913de27b866891eb00fc1f988f501212f8620e867928351b0e03186c286270c4c9fc4bdb97c23f3417b81fb17b607547ca83b30342480c35e92da97c32f6c0ea81fb05ee2f8476381a107652f86035806717b639b48d191bd17c12f8e34a8fb497c3419c7dc4bdf8912430a5eec1df041d2f6e2b2856b24052f660b891c497af19343584bbf82f237b25dec1791f312eee0bb93b8976b01ac9c24bb3835606c40fa85548927124c7284bb1811612dc65982b519852eb600f802902a52e861a890ba972314dc3b4876d0e961c4c20d80bd016e083a2ffc4950b2a) (ReplayFast.packedGroup 6 0x21b600d886c941f006c50745c1803617025afc01b23e91e3e00d878e8627006c189462f803618ba56bc01b1d3d2ac600d8d5a955f006c9fb411580360452551c01b28bd2a0e00d8f3490fb006ca1a4851803635ea426c01b10f9212e00d92e88617006c18548478036502a396c01b0e59211600d8dea9087006c62c43a580360e9241fc01b26e920e600d937a899b006c266483780364cda419c01b25c1207600d8e7c9027006c899480d80363c723f5c01b216d1f9e00d8f1a8fbb006c7cd47d580363f323e8c01b1f9d1f2e00d8f4c8f7f006c79d47b380363902125c01b0495035e00d80d68f63006c70b402f803600ba3d7c01b1c211eae19a836f21191ea606190388f4b048472747a187e2411c8f9469f8a661a7a3cfc52f1c1d1e76343873e8f2f029c1654793a08e1a6a32ec65d22451e4633d8f950c3d168e15192cb08451006058913100a2177a1bad39d01e20ca21adc36f1c9108462568f58819f006c6a193ff005d0336061867e81970cf419a81508187006c7ad406b8abe16aa034c13300cf006c9a340658ac61ac202dc4011761009e1c681ae804b006c0a4937c80471ae494c401b8196006c1ba91808037032c035806700ca009c011801b0fba1ea4409802502ae0dac061841700b615f4221879f09921e8202dc01b0f520d6c3ee802500d2460c108802302ae016c428406986b6032c19180cf019a01ac0348be30f61084600d87a901961f74011802502ae0dac87b40c38196006c3ee87a9004600940ab836b00d201948c2402590261ea41ad80270036030c13d8025206e105a012c0c3004a032c3c8835b0ae246da061c21110260fb4065835b062a0c8c3ee91790f5e1eac3c9879701864b443d240c38f521f748bc879f10261e441ad80cb062a030c00d8409015a40548bf4211804a204c3d480cb0f220d6c013801b06d641ac8bc84170ae20f0c3ce405b8b464b9a012c01b0d0e0d6c0658315004a1a0c12f806900ca016c1df828880b7030c1ad80cb062a204c357879103b20024341868707da0c8c3ee806500b61ecc3df82110f5e1eac3c987a525a21e5a3dfc35f158d1ece00d868706b6032c18a80250d06097c3c881b5076a01a40328ac114a22b5c01b8bd880b701ac034806700ca016c5588a9f15062abc5258aab0112123c071803502ee078474c82df15451ec6065835b0646033c71447a98f2215bc7fa80cb0f520dac3c8835b062a006c0618407015a15bc0ec8507081a467c3f587b1107e489498b87d08f630d6c065831506462d7c42247a9880e10341ad80cb062a01a4032801b004a20dc1ad80cb062a006c06180ad0f2215bc0a681d88f3b1f743d7884321dd1e463ee87b101961e441b591548f231f2c00d80230fba0544061835b01960c5405487910f5e1efc3f38121000e02344068fc7261e20723c8c7d50fba1e443d48ed08f231f543ee835b01960c543c887cb0036008c0a880c301521e7c3d99107000e45ac419808d078a39a43ce47d58036008c3ee81510faa442476847d58036008c3ee815100ce01943d9884710711f2e00d80230fba05441ad80cb062a1f543c988390a6647443e542e185c23042421c7dd06b6032c19187ab06d601a4032860f051209543d2483980ce01945c2483784be0a222d1c25501960c8c41c85a3106e20e6305860f10850db61b690568b47032c191825510710d6e425918706b601ac0328441004e006c264884d082e1a0c5bc85a319b12de68a280ca909b1a142b3884c96cb15a45fd484d819645141ad484b819601a4032836b0515085e35e83cc842305c40b58a488167085c0598210908f26cc4778ba6907b19f48fe4819829a33c240bc56120e520165b28c1502ea12da400c48908351f8e29f845889a314fc0ca40cb89a2032c034806b0c06033c0668be28fbf095481b40cb8196211a324ccd3178e05c469544d181961f7c42340cb89a24a74065883f0c9203342f080cf0c761f8c03580691a251f8e304884c8c9303342f080cf0c7601ac034806700ca1f8c3248819197e05f45c385eb16f11f8e3ee87b08c9305cc0b887e289a3032c40b87dd100a0334061806700ca1ebc41e864909a2082c4198f25065220045be464980ca01ac8c08443095e17843ee80690c920a1c126837a8c930be418c884b235a1922268c83d0b6a01944028069233620f4032806b08820fb42684ba780ce01944d98b7702de2daa065c8170196214240cc06b00d2019c6608cd70bd63382065c0cb00ca01ac22184410812030c06790a309b9032e03580650882103440b91811e4a032c3ee8833100a01ac03487af103a082c298881881971a8c1b880ca902f1a2c9128ba7219a205a5d3d2250d161f7403580650d3a11048788f25106614d43d2840d0f3d20666888d330bd634f240bc7dd00d601943d58839088210348348818902701ac03284408fc701a40328bcd174d1f7e035806923ad1f7640b910310261f748c0837906de08d4035806508820fb43ef90790fcd1f7e83c87e3219e1f7a422c84b107a487c4224817a3020dbc409827b1e560d6a3eed18106de08d440b90790fb9205e03580652255204e8c0806900ce0194011801b102e4644409836f050e474c919840d2341204e8c8910323020de48d48819102620743079192a35346041b7837900ce01940c2811d235244448d551a9823a))) (q (q (ReplayFast.packedGroup 6 0x37474652759a8a305c1598d5ea4cf00ac01081529f973f2c1ac4ed981c60852700ced91c1236cc3218e00a4cb3c941aa520d917a28cc101890e9d73035475c4e3586a60d5402a8e3490cb10b434a90cf0a520d4c1aa84ef10c9450e90683588d33450c34c44f789ee1a6292fc235227d198e2ba85a88a07198c281524b893e14920add00902b50d6e12a835a9133211444c802e89b7020426d5247872e23a44f85241846a4c8a91ac20111ed223e45184b3111d22660ce8d431799217e8ca884326e517d642f85f5113148be33b90cea44f19dc86784271071488e7a6865aa43303ac0b54bfb8d0e479240ccbfb103126de42d8d2091ef237c10588f690b7216c93b922f136d3fae06d8fea882719f42094069866a01a22d6c55f0b59368e06d8da2840b122c1024dc581d6371246dc0eb11b52f7e0718bdea087141c821402783e6009a2ddc5890b51100e2dd8402a42f0e3490b478b8f16187a907c487282542a602e90a8988b158c6224f29892e3ca27c4c2d71f113fae01f8fea99e719e46794bb189d62ec27e2c03720091bce0bd86f2802f078c00b420583c608124c5c0e9131537162448fc491b7078c6e2485b91b6216c10588f2a41b015c7e55203833a20da8fec3fb264d47d6474927aa3e7015c20b51ed8d2a10b42719352a3c30dbc82550e184a643828ecd1d1210d475e0b68ce0a3a7094c02b8358a1e33c9441b8358885f00ac21790f088270cdc7928413107146c62d9867b26621742877c42d0d2a170c87744e986de20e48d8406786d619f427484e700cd474620783fd1e4a1ebc8fe4f7d885a1a542718bf720dd3b6676c8f7ca38b15ac91a9014a37b01b414451b386de4192877d0cf06d627a41aa825321dd066e062819aa35305848d4852f254d2ed61b7808120a239849aa8bb52363211c0148066a28b09548a2836f06a546be51d8a418c1629023a7c1fb0e9d42661619098938f270430589c6a193159c86451ad89c646b2456d447115946b634a842d17ee433c1aa406986de01a49cc50e384a6438a482c36f062a09348944875a0d221d247ec9050c1a23f287dc6bd1cd125a64ac90fb12d146ae80890caa353288c3058a28920b241430588fea3430fb488d495b92b6384a6cdc3151b35058634a842d264e170c1fd840b005e058465f519f831a04240c5519b9c2627d43078fbaa3270ff47fa519185a6505a8c3c1f31ecd46163058b629c7310b44264dbda40a38e40cc82a701ad33d6305897890e73984439905098fb33d46dc8bb91b7a346c63e85411775460e21b92d4a303110c2228429082d45fe18c88571c1609346c64559834e45fc2ac867d1a9145fe0d3855aa16f132c85b5179867a13bc0b281a3023545ae2168f490cfa45760b18d490a4945560b0922ca28b19ec19b8339102617628a0c3670c163eea899ca010a6622c246ec8dd077544c6503852f1459256e955895a83530cf40d44fbb90ba3eea895c08106e60c8c146828b23c20bd47ac415b82b60d52881c56f1cca432287bc40f07fa20e2864c695085a138c5fb9060a18f43241298243218d2f96040836f17c943c62769352a1df283c5fb50cf8cfa0ce49a950c986a60d640a48838a18f009441c8354876707ec0fb85248627031c06280c907660c4a85bc3fb085210fa7a4c695085a3d22541c337150542d634a842d21913cce040869509c610b4a308d85264e170c799509586e644a27e7c4af280d3c9e7938fce911b22341634c718b1231c2844c0f3252941ce09a9060828b157c0a245c1906e08b2099c36f0d0e0cd472493990486094c09985c11d3d363694382868807100c2ec407b862e01ec146447fa6d2054a04fc09f08fd2db66c68b6d1afd41ae1b3860d13eb512c4fa85351131415e9638257005d411e1e485ab0fa216c2821c10f275d40c606380d509b916b62c285aca03318cc8ac45bd881a16f246ec8dd0402081c451488da52a0b222ded3bb0bb219e42de8cd290d7216c446808d10d53f3e8988d2308893f3618c8ee49f77228429788949f370ff441f4f6f86320a8c89a4f6d8abe1ac27adc01d0159066e2b2819b2279313e2758c4e9eb31aec32a4f4d898a136406b4f25829e3c92672cce50a193cee35686549e6f0c647954f3583f6035a799c3fd005d3c9609d802e9e3b157c2d885ab0b0a1ec278dc3bb02f20d12787c58308aa1552768c36b27320cd44f4824304a61a1c2df8e9f941e4b125afc4ed16bd3a6608581529b370dcc10b416b82d6366a73ec5bf1d79395e96491089ca70cd482244cf8d72133c2b485b09c8315bc8184e2b8aca410a70bc0a728d538462e58eba9c1f1af41e54deba2f616048068f9296fb2df465a4dd18ad6074c73d81869b8718dc31c80d69b8318dc8ae84a32031362667b8e2a9afb0c2418b80d6985306641854c25985235f422f845d184935f66e08463184d30a66148dd108c2370a2a7c54f228135ee0a693989ab74e5c0e94c7f85d631fa6a1c1f303a52a0e5d683568a230c84541401b80361442699c01b241d130600d84c09a23006c84a4cd98036350a669c01b216932fe00d908898bb006c7dd4c598036431a608c01b1ca52fee00d8f3697c7006c7874135803604d25ecc01b1ed92f3600d8f6e978f006c72b4249803609225d8c01b18b92e9e00d8d8896fb006c6be4405803610125bcc01b1e65) (ReplayFast.packedGroup 6 0x59a5f4c0d108d229aa41ec83d06a92ed63118f2f05552d960338e351ef60d3c234828c83130cd441c8765031128be064832914d522a660385bf0c624d5a3dfc02b0b8a054c1aa93990cee11d41f090ce899b0c945354475a6fe1872234c0d1018a0ca20d6c1ad21050db69cb8ee307250dae1d588890ef234ba141c3290505062633d8bd51071019e033836b0312085c1b6830f0102062c0fb90e30f622ed21adc52f140106261b5904b08d2019c03485c5005a0dac9cc90e301023b44507818908ae28bc3a7838d0aba3ee430e418988d2019c19a8069084e457434385c521c60dac9cc802d141e19fc7688c6708ea392411a802b06b64c043d58189035a0e5c1c9828f05de133484880b10f7e00ac0d6842701020ed45359355022a05a40c5851f2262241468988a90b2a289c4fc8be913b127a6505852f146111d61b584692732019c034802d26020cd48718ed1141e109c633915d13d228bc21385c508ae4eb4040836b05164d5423a81151c4e15746048f8a945f0cd4034842722ba00b47688c6706d64e6421385c508ae4eb4871802d141e00ac040836b05164d5423a8e271dae033a4f4c46900ce0cd4034842722ba00ac1b58e4926021eac87181ad072e0e4c17789e9099b0fec94c84cc93d311a419a8067260201a4015842722ba06b41cb828f21220dac72482350f5627a43dfc7bf127d27a603384691da20d6c9738905a35e18343078a368f7f27b494b890e8e9f17145ea862300220f841ed9031087911a603391e108d20dac832806688eb438c18787bf176911a6234834f00ce438c274802b0d0e2d7c213824d00ce438c27485c5005a020423a929907b61d3c21e446980ce24144f486770cfa019c87184e90b8a020434390e925320f841ed845708a611a23a7d03108ff0aac00844698cee19f479085231c4a10f2033c36b20960dac03383591d660d520a2c4570289019e23480670d0e4d7a033c46908fe0dac35e806704fa0f32033c47f04aa11a41218067069e1d3c5b2825302a6042c1cb82a7145e1ec47a784448fbb1f74456474f88d20dac10b847f04a611a4121806702a60dac86b90ef0e9e33dc75b474f8d7a1d3c9724eb780561af41e490470b523ae47cb856904ba188267bc55f19ed019e2b391d100ce142a23fc4690d0e27a433e86770cf60cdc8ec935f08fe01e4965868713d219ec234867d066e476433b935f08fe01e4968446986d611a41aa92d51d67094c9134d419d2210fa681ce9705e63ada621c42708752f5622786229153310c5ea8d411f7a340a234c36b209611a22d9c533115111d62e28eb288d34b541218469004a094c50784750b66115c9a845b388d211d496a834f048600942e281370b66059c21385250b173b1c73f861c88eb11a409b8475189e059c96a8243004a109c7e4836b19e614942c58457183511d696a824308d20094213847506d60f1c7718eb924021492759c61d0c460bc49554a2b8486094c34392ba942310a41ef92f4899b0e642668eb308f9225e03f8dc32305120e508893e88d311d496a834f0486094c1b584691da2120c0a98e3502160e5c9028a2f05de4a6c03f80d70856468c44b8524940b22d450285311455451e7b988bc9df33be445c500f9f7648941b34e5b88aa403a508c90f241a451c4f64483a5aa090c50886ad288511a696a82530486283c23a834f049a0dac1e686ad1422054c71a810b10ca120c2ad8cf7188a4b54126824306d60f1c72d929b00fe1f5422383cd0d6e095496484dd0c3e46c44ed8469121745047ba44699c02384c4858a39141211a449d51b1a5aa095488891b11479464e4fa88b88907054c01583cd0d5a4b2494d86cd25c2163c29283c7086e10d47cb8e5b0906464a970c0d121aa18ec8c992e9086e4b82974c6cd090610d4970d1a30021464e22c86209f934b5412182531dab1a1c1a792ba94230dac09d919321e11f76307860d115627ec76a8a108b6706645174475a5aa11d43ee8137064209f4213844108860fec26e80d3093e4dda280cbc11a4a05c4667447588ea4b549708837021e0dac12682551cda090c129926504de0c84187827d046a5034216842b01ae3f2428d81fb0b1a15f43c785b325d2458c8a08501143622ba974cddd0ba23eec4574fc9a5aa4b8441b810b061e0c8423a842b01ae28bc86b842d1c520dac12682551cda38ec30f4a2f874e481250dc609097b183c5214475a5aa4b8441b810b06d6093412a8e6d0486094c932830f04fa1a1c2208443082e11b423a84bd0786481486b8fc92346187a280c90b1412286c45c8501145d4b8696a827d04a600ac0a992db87fa109c22052d586d64b6c03c92d4a5b70dac968828ca5b3128487952d186d60c3c87792d0a5ab489c1a952d186a60a2419b826ca5970dac14652c99d720f1a963c03916b54b1608386faa57f4e5c0ea51d7806e29a262dcc9b23ae2f42626cc5b02ee05c462652bb8b7e4ac69248b5f005d4abe8ac8c1aa55b4f345c352aba1aa188a94dc28b17da0f1a759ceb30799499641c9264a22b44542875299889e13a26e7cd6f02ea32ea5d4cba90bce17ac6e74ba99ad217946ba4ba59bb6371c2318c2c973f2e7c5d285e517514a1e30c844f28b10046008861ea4f70bc41554e47a4ee38a400885c51c8d49de061861e99c334f45e8817119c12e7e2f38b9e9d1b)) (q (ReplayFast.packedGroup 6 0x53c26d814f21c2050c0a384e9211a0fec33d867d25320fac21284291835051e0a1824d028e056e18c9288828f053c870814309d20934a0c908d0cf619f403386bf21fe15cc22b861d028e306c06984ad02b615720a3c0810c3a18dc89490f326a9050e9c0814303461a1c39f814f21c2068c0a3814309aa21ca0a1c14f0506438494c814309d2090c2e2836a8507053c8a281a30d5213dc1418a13147913de141814f0346051c35485fd046a13da0a2c4e919b200ac0a244f7916a13da3a7d2a7141113de2ea909309ed17f60a7808105060d4c19b825c89ef44444f2447fa71e2d8c4cc868d0b6a13dc89c4283829e068c87081470102460403384d7050611fc2df86870d2a284420b911a88ff0d3c8d94283810244a46978288828f051c41e41a3a81a068a12ec28d0bfa0a220a1c35906a6050c33e86770cf609720d1c1a3029e241414141a38506068c0a7825504a6090c11a874f108e020401585c51376020423f89cd147a291450d85d5243e27923a7c14f0506094c1218847029e02041418253048600ac2e289bb0506090c0a78081145611fe2e28457123a1d3c30e82f108fd28ae0d1828304860954129814f0102284c4e6c42908820f744e64a13916a44424e6c081230232fc71292a2937711d442189b787c2110248ec5bf08ae2ed2482c25304864a641b585c5108d0dae311927b0c390a0e0d1814f06b20d4c0a1833701020a0c1468289062209b41b590b7108d0dae1a9833701020a24146831104da19ec2ed867706b2050c8c0864f28110a0e0d1814f06a619ec33b867d06b2050c12e836b00ce45140408353066e19dc33e83590286241420b83d90a4614a47129407050524160408353066e19dc33e83590286019c88d828309d21efe213852286d71a1c874845709d10976343929921d1068e0a7814728320d54121833921e20ff488a414f80ce053c0d1836b066a39249cc825302a6499c6898d4911fe1efc724939904a6090c19a836d0d0e16a4264825d2576225a3dfc335211a392412a87be91ff157c9424865942627f492188fe86d7068c0a786a906d609348a1912d1f96013c2f8807924ce423479b867b0cee433c216842b183637ac5bf436b86d6068c0a7886504aa053c0d1836b0f7f2194129824309aa1ae434387bf0cb61cfc20b886784fa1112432c4d52286219c7e5436b829e0dac12a825300ce24744328b6710ca0eac45ccdbf116b24147ba48978a4a38ec2158c1a8bbb48945b1436b86d6053c1a9867b228617747e5807906b22d944328a3e86d7053c7e5807906b22d942be41a3a81a310c12982550486053c033868706d60cd49cc8d1306da054c6a4810f03464aec44b85270d1222f421fd1410d35068e1b58335029e310c12993991d320e4c1cd81a3049a0e5c0338d131a920314762836d04aa090c34392bb0afa09f421f8525086a10dc32b865b0c321ab47848f7322822e944e6443f82a6043c29386890d3a272c5198e63121d0dae033814f1886095421f8d8f06d608d41d588891b7636a42da85d10c1622f244bce13117910fe1b58c4300ce0eac12a814f04a6048c21f8273123a36fc8b191411ee510fe5e78e35069e4db21b5c1a3188609341218c070556387486b80d1277e225c14541a39886094c12a824d029e019c1b583352732344c1b6815301a2034c0d18d491d8a11a445a8be90c7610fc45c91931b5239348358b309173149421b8e011c2622e221fc525086e10fc7b985330a6a27e221fcddd1c0210fc52248b586d60cd45158c428a03080c10089ba887f10fc30789b6887f34846158cf9037223da1b5cc4304aa019c21f8d8f0a020dac34c88b518fb182445c46998c1e22b221fcc4300ce0eac12a814f04a610fc1398501123a048c6df916320d63dca091d38f133214cc46c938f1da2266409186988a03310c129814f123a219221fc0670756310c12a824d087e2fa460485011da22f3a48ed2271c6910fe621824d00ce0eac1298243085a3b541aa917706724acc9cb900102ce20e431b80c5031202a426e891d087e0f6c63e4e4da222451a6d4c3671169363e4448d8e923b247446c4c43829e0d4c54191431f9601e4621828d05120c2488c826c9b1f0eac6d44c4380f219ec033828d05120b9c136842d23c600c421f42839886163c72680d50505310e06880c50505053e0a7824304a6310c665c7af23b1310e0a782530486019c6218e7104fa3adc1aa813b19960db479287af07fa142c84086ad035a196c6a48fa09997053c62182431ce209f475b8355027643c48d68067075609cc7918255046a0ff4213843b0096458c66588891b1e36a642d8d1a9b1f500445e4c319b1e36a41588c3099970eac75c8ed11a3605cc6654ed196c246149c74eb9875636fc5b0909316c53ade33e834f222a143421c92449ce33adc1aa92db1e49310e033814f04a6090c75c807f1d6e0d5409d8e711e4a1ebc02d83fd2102310c0d64e7189c639c403383ab029e3ae475b83550276090c878807f07fa109c21d804b2496137275cc14f04a6093412180671d6e0d5409d8eb91e4a1ebc02d83fd210206b40628c4381a613746214eb99e4a1ebc1fe805b235a109c21e903105561d3a75bc34f21ee4452759c8a7040e221a0a7c35306b2053c9134e6d8c5e49da697c2e70651344e19a939919ef3a648414c099cda) (q (ReplayFast.packedGroup 6 0x22d488883dd127e291498f89ca884b109423a83931d32015c22244db8d1a1a74835869a88ff27b41f885032245114e02b804f0be10f962288e590ab2015c67b43e39a92152484143dd8ef245ca1abc35702fa05cc5c04357972605d4654425d8f02035a12ac2730d7d08ce34a842d219e39f2091c1230b7e012c1b78695085a433c302827106ad05362df92f280d303e4034412380961a1c1a8834d024605240a684532575053612e812300960d341a885bf07ca08cc13c814d086e46ea0a6c137029205343438255265908ce09b8149029a1a1c8c0823304d20f74220841707c60f7a1eec429004908ce033828707ba03e4214823300490f96091814900960d341a885bf0d0e0f9474f425d824604dc0a4804b06e2019c34385710d621afc139802504d238e2091c04b069a16fc75e804b04ba01e4091425d8096097423f42338b7e09a411982a5262913361fe8f2487cb16fc1f2447fa232015c0258123869a16fc1b78687024511d69a78ff888a716fc1348f30884b03e47fc92fb06510fae4e182ff12610f961348bf487bb0f7414343e38b7e09a470e85f9108618921eec0310c050d66759886086ab31349568b74869f216c1dd89c286733c942e0425d869a39f212acb5f082d0626188880d0c9e2b5c310413f803e0972091cbad1d3d01ee091888880d34e74194404b8d0e01a4025856b20ce04fc724825500d235ec025806700f60cd41218c672732423c1b6811d211a431c82284270a4a161c6a4908303923524354818900fe09f406b82a7067222f443787dd1b150ce645a8ddd1a4a05cc667418983120a9c1c882e9051506263d88442827f012c3548069218e019c034813f06aa05341a98255211e0eac03d868709da171433f868911724e3c768899919862222067c581019d04fe03490c7004219dc33e804b0ad604fc0c4937106b106261a7824d067207640c481d3015a03140d9436b80fe370a139c3fb089e13245d5407b80d21a1c03d833504e501ee343807b06a6090c12992ba80f71a5402580690cfa04fc03d835980d2431c0109226827f400c2c090c707c2148a03dc13f1ba1012e025833500d2431c847939906da171403d861d066e39fc1f08524866f06842b284f108ae156a142c4270a49072e06a927280f750340258069066a431c03d86310c6a072c3178199072e186414285711ea90a160258335211a3924034807b0c6218d40e5862f03320e5c30c86331b7a431c12980ad03aa1ab414283d907650a1631a85c5050a193c535843727590a16433865a839701fc266407b80d2012c9cc833500ce1a1c35f81cb00f60cd43438273a18e1714724825304864ac20e5c39303961ac203dcf9705ee49ca025c069218e012c034807b264a0084015802d23ce171430e927708ae09cc846824d06320a745ff826d050909ce05682ab2736034479d93a280f7012c8f384270096171430e83db08a601ec21d40f781ee1372025c069218e109c025414f8a0a13ec27f404b80d2012c0a7827326ca431c2e2876517a909ce1fd90c6829f01a4025844f218d012ea06804a828b268c1ce89bc8267031c064863a809701a45f281330095050e22192d90519012e0348e410096050c0a2807904e60d641218255029e105a139c069009633cc9d690c6829f171423a414580ce01a472086870882110c8e9803105160a3417a825514d6105c2fc90cf07bd050e0348e410096050c03c8d23028a0fb421c8359046a09541398f4f082e0f740a793531d260cda0a7c06707563a4c0a78de71bd237bc7a08c2e829f3b440a7435980d20d641a981370cfa19dc9a9414785d60ca20a2c1450875050e033804b0886050c0189031028e0a3486a85f30c450cde3448283887e451a0a7c5d516c10516250807a828731fc517863a809701a402590c707b64c9a025c04b026748bc846404b8d0e185403490c7245e454c1aa835304aa0f6c0998695028610ec0338031218e008483d825507b644740168619075618d41368a6b0096458c4348aa1186245048a34143894e18ec068845718123b1c292413387b6051203dc4dd00fe1102034c07b029e01a409991e7050601ec0a78069066a1a1c1f2807b029e01a414183e3028604cc6e58067029e01ec3d58143026601a414183d90d0e438419a939900560e647fb85f7066e11f425581ad01a2132c31d43379d8a01940d64283826601ec0a791fd00d1056e2828a0c828704cc0a790e1253104ce03d814f00d2109c0a7813300f643840a141478c0600c41454143810201a4015802d066a019c0a181ad2006210c2204133829e01ec03484270266053c040807b00d200b419a8443088213141ed8ce918ce0a2c0a18b78828b1a4c9a2413380f6053c034802d066a04cc63387ab00ce05148188081051603e4194414580f6053c034808126a9050e213915c8267053c099807b8286423433d92310286423433b86a7029e43840a3807b09d2020426483fb084e10f203dc143049a056c0a781470102050c84683370cf619dc33e90e10d0e13a40a2807b05060dac1ed92af0c3a12b4291436b887a1694291428387c2109460d407b80ce053c0a1908d049a506487084e900f602041d585e122522ffc2149457250e308c5dc8d4d1b6e36e401e92c280f70cac5b0807b1da211fa03dc67d17fe01ec7a48dc28347516416341478286) (ReplayFast.packedGroup 6 0x116223fc2a30b460e549e484a7185111f635d8ffa883f10441d2841e88eb135c03e80fa887f13542af85a681270384049443189c6334a212c5b90c4640649ed441fa72a102e7ad840a882315ac89e440b8ad647149d143ff88220ffc422430b989e48fc2b28e5b17620c2c14e82c687cb467ca40439992461054461437182c64f3a0c8c19112c90dbe16a83b71e190db6a2d80530ea50d560fa80d686a714bc2d9434f8d7a3db219cc55f0aad008e318802285070314983426785421e2a12cc51d087909562b2819f0861094e0289098848f09641a9824724c909367a691f0848728944808207138503de21d8441093603da119c2a3248d08b617c9282835b0fb483741a9924a273c04688ec83131ee45c1415b93fe14c4512414d8c3e18842e28458829300bc50781090a4d04eea2d804f0ea504de317861e823312b460d40cf87a24b1a03dcf0102323832033c9c70c1e18344df404b8a6a28a2012c7df004a033c79b807a804b019c0258025026e0dc49c78b61019e22a42ee4137827604dc067807b0d7205242b590fe8293012c1b78371117a452c487413b819e01ec79b80cf00f62fec09b802500960dbc454813b029205349128908829b4444780860b031e06448bd8a188293384c39b9132827726a491289a6826f04dc033804b06e2272a09bc07b004a033c03389c51e6e1a344548ecf139101ee025837100ce00941b7813b026e033c03d8857051e019c01289bd1c1a268a09bc04b06e200940a480cf00f6215c147806706de272c7068136829301ec067885700960dbc0a48e130a6a14bc44e8e41046645fa0a4c3191c2614d429784cb0cae18647a9889c80f7012c1b88067004a0dbc03d813b828a4e3c710888880f7012c1b8807b00ce0dbc519933b139504de733887e80f701ec0258025019e0dbc454868d1c26390421f4119851e063c5f0407b80960dc40338025019e0dbc03d8119271e272c3bc83ba8233048c34681191da21a6a08cc68d0756384c79381190d36182c46e89c88233216c607886b0a6a24ac479808d13a901ee025837102323f1c09b806706de009403d914700ce012c1b7802507561de469541378232012c1b78fc70499046e2808149041623e208cc0cf1152009608d86870232033c8f280671ca6012c1b7833507ba04dc01285c5084e14946a4858a804b046401281a8826f0cd40678067026e18d48fa82a90c32033c03384cb0ae22eac20583fb004a226209bd1e70ae20094116920303a504663ef814d019e18d408c8067066a47d415480cf009604ec116827f04f6418496d86ad0672196c8bc8f4c8233056c1168119019e012c13d8f2b046a04dc1b7837103110466025837100ce033c0ad822d04f63cac1298235029a0cd431a91f50c2e186409b836f0d0e132c7bb86ad07323c241f683fb018a20dc84181190cfe1a24141869d141a053c51e415b819e012c1b7926702b61e7479584d5050247cc222415b80960dbc08e83710486120c02583710486019c1a8811d019e053419a863523ea186409b8e0b06de132c0d692cd08fa0fb48a3815a8487012c1b78137049906b6143865b0d9a51b20a6c7df026e012c1b780cf06e2008c0a6823506a2090c129827b1e76195c26581890f5e14320c4c24d141a28f44f683f1029e3f6c502414d8096019c067833506de08b409d814d00f2486c74c843721060ecc1c9413b80ce012c1b7833507ba04ec0d6414d845a04dc19a804b06de499c067837100ce05348f980cf0046019c025837106de0cd409b822d1506319c143814d264a0f743438445095e13140c48fdd1a9215cc71d94030c3a0e6c223824d141a0d3c12a83f108c909564eb88e51cc626ba126d00f1c25053601183dd0996239c22286531d32054c1f686ad2106043c1f28d490a4e1a240a6914717150536807869c8293221c28088e0826f033c091c6310299033e3ef80cf00ce012c1b88123049a0d544d6918b1395048e0258371019e019c1aa938f21a1033e19a811b019e048c40c904107fa103c121883e8247048c025837106aa22d45218a0d147a16d42e882552331009619a804b00ce0d440a48137004a030c133425580ce012c1b8811b019e0d5451e83350d0e04741a88149026e030c133802508fe095470f435582461a34025837108a506a6116825304860cd40338837108a06749a79083015a02ba08dc33500ce09341518ee5061247d2067c0cf023604ee033804b06de0cd41ee813b045a205c0d483fd106d04ee20f8561066a012c03383510276030c7fa84cd04cf2fd4154826723e9046e067804b06e2019c091836f066a0f740d6822d04a6090c66586bf0d0e3f543d7827f0a1e143496d883722f2046c9868673255e10ac29285af088506b619a813b035a352447482a9050a3c92067c06700960dbc19a83dd02460dc41b6822d046a09fc1aa80cf084a22d452190931479114e45a869a819f08b4129824300ce012c1b7833507ba157c0d480ce884b1a3434d8425244a1a6430790691405109621288651159109630688ab20d227ea1aac4db117a22d41aa43dda72e4b4a1b6c3350246012c1b7806706a20db493383dd08a6109403c81531d32420c0698d4911fe116444b4425975a319c212828688a7012c19a836f00ce13242298e99210635242d443dd82460cd4025836f175a319c1b6837100ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8462e480652222183c28991a91c25066e76d8ab88323153c33c82108287170436385f480970094025413d86a64baa025c04b00ca444409e935f0cde15ac6cd83151c1e085c1898e131e8e264209ec06500961d9435e8cb52686127c26b841103ea1a242c0841e80974444305860f00ca04f402586bb1ff64f2c0c886310c5e4fec1d38639073222dc5038eff1351012e09e91110c16183c2e48e1300960c542fb837301020904127818b233e0f1c14580c317da3a5ca0384231d22404a09ec7652222182c3078065027a1aec997832320e2445c7fd865b0c6a0d9c35d8ffb222e4cbc7a6819b073222dc5038b69143104f6888860b0c1e172409e8e13009716b402588ac827b44442e4876500ca39941b98081233e063409e80c307ca10b4979911b1e96050a3b2c06526964aa43b291110c1e1de67098fc713e91d9687d932f00ca4444305860f0b92144c1b9906502c20474953910714511b1e0ce869f8262074a344c511079519960a591da8c730c5481d460382164eba23fc47f202517d68f3861f055200ba2e0c13d23b5153e2289350842315c422891971bc206842ac821089834d741d2440b8c062112189cf6523d2074a12ec41104ba099c0fa8cb484bb10440cd825d0f62153a133c411081606ca0c8c31305464d7204fc24104cd019601291110322027c03281c70982170494984da8b83183c99944c1a222183c0c8898280f70a8c26d807b0bb90646091819088d708e415b4191a222182c0e3897f099e2424516928d1f8e281a03dc4e70c6d019603281912222071c03d85f50707183c4d5407b80ca11ac88840658246027c0e391110b820644305863900ca26a41c18a1880cb182c2288f5300ca01ec4c9928d1339019603284c08c73182c4e445c1832244442e4860f038e170447e88d70beb183c0b08fc70bea393a2e0c60b024624220c8c1c7013e4444307860b0c72064430585c08c73233c09188cc8c6f0cf45f14191929a250c03d81911e01136e1518ee50ea6139c05288331096072c26d4625854647d2032c6b900c9180e154884a8983114479c409f804a027a235c60f1481027e0e3809f1f8e4444305860f038e11ac95484c087cb182c30783e512f513068118a30813f43ec0e340658ac61144032866f0cda1554814919703ea18d431784c1013d17f63ab8f448bbb0a8c410863923e9174631893ca838f00940e345cb9c4611020d6c3430692199408e81ad0ba5071e0339293038e17442e5446b9212445c48641c7a4be019a09fc68509c64b6ca3086951c8a36140174067a06e019c4f080250bfa180c2ee81c70276019c81b813f12062d847318a26838f17740339037120624cc0468a27040e071c08e846b239228ea235d06f20c20fb435692a508d5180e2fe8e57206e019c4bc45f98bf225a22fed03700ce240c4bc85f9865a444c50045dda06e019c09f89c48b6714fc29545afa222183c4f540678b5e177401291110c1e172c03385b30bf24a7c2fe893d0276183c731839d135517f630788c30276462c46b45f98c1e16cc3468697205a41b447545b38c1e28c2033c13f004a183c81b85cb00ce26e446f85bf0d1a0cb4946910d136222142d98561198a138c9798f491d8d1776888860b027e16bc81b85d10bba182c94f81230d2e28b448489391cc63f3476845dd827e048c4e445d18c1600942e0c12312fd16be2d7802522221a342e085670b66172e30789828b83183c4c1925b141516ce19692bd09be172c83c45afa222008c30585af0b663f342e045b38c1604fc79589c916c639aa2d7c02512fd0bbe06882ef026d16b62d789f4827f009481b8697027e16b4888897912060cb488688b106e616cc79988b48b5b4444305860f073216b42e891172665174630585c1a53e24e22d6c13f0b820dcc2d685af89c63d1c8f681131cf90f9694f8934873300944c1911712fd04fe09f90370b5e0dcc2ee839922222ecc1f245c1862a4a221f2c02507ca25ca1ccc5dd0b5e0dcc2e885c10c1e02041468315253e0e622e0c5c10b5e17de1b985f68b8317042e845f7862a44a22e8c5dd0b5e0dcc01290370bee25cc307912912ba254c18a83f11f9e17422fbc025027e17ce4b885f192c21e844ab45dd8b5e16ce1b98323225116be09f90370bba466c2d9813f0bba009481b85af0be2183c4b445f193ea384a2eec13f206e17742d9813f206e16bc2eed0710c62450470945d58c864fc209fc025027e175435e8373284e3a9c24f808105120a346388f148bab169c81b9111027e159c83090c9023a442c4b9413f827e17542d3903722224524885887112b225cc46586952486258c2168581254117562ea813f86e604fc1f2c08120ca0f9488d45d58b4e4444307868d0bea442c307887512b9174646789532136244a2e0cea90cc2249c09488c68b67009446986608b5f009443c869f12c116b618a923d23560b1a09fc02501024bc48cf813f02b1169e1918f2a887f1ae421f458b8d7a16b2273c5c517a9016e273805a8b0f43748424549804a3e1a1e6c6ad0799140e075914c8a030f4c90744ff87121e4227dc0c917b113de2ba8d3a89d3039436344db81e22a8a266c5611b1241da1b6cee50ea648fc050847f074a415433d80c3033a417212ec56b1e1e097209dc2a328b60db409d801d0042205c241867b24fa4172241c42320aa) (ReplayFast.packedGroup 6 0x3bc14540039ae2000c0138d6b108a305c0788866908b35c400180271ad621145d180f510cf358416b82d1103320646ba4845804e35ac05d88131ada122c06c88450d9e1b643b987671739215e0dc8cec908b215c6854027902635b424588450ec21d7c36987590dba009c6b080f101ea305c6858ba310af00cc5c78d6e804f204c6b682d505a235946af8857182e009c6b38ab910cb10d45d14027a3de30ec29f8541036a009c676485781de2e8c6858f811ed605a45f88ee318d121164098d6d01b212d422f8c1701e2215c6b04003902635b46b8848b108a305c07780f11ac2215c5d18d0b102635b406c800310c305f46b7400380ba1d843ae86d3002e000c038485f9026215c6b64845908a342a42bc6eb1ae521166b881e30106204c6b6848b01b2215c3c191b50eba14fc25a845b08be211242bc05d00fe2e8a428cc69108f20f46b548458a5635aa421c1bd1d1e473a41ec1b5037233b408591d4906f0ac440cc6191abd205e2ca8d70902703e49da47cb9a162e8c5f881771ef631a21deca9b0d61067e053913b033e11448cb8ce70c4219e433d866d0ce60a74a0d83bd15620b322aac1a10546204a0cfc19f09e6506a12ac25511490ef62b893730f961552116c207077a08b49294813a1164852402d05f27211f7e75d82350772459c1c047dda4de425a3dcd26f03a51ebe9c7811916c11eae17a8e0b00211e762a889208f1f127c79a468b8d161e3c012879c8f432524304894c8f3b25fc4c1860912f11a2e94e868a8cc7198c1ab468b8d1600944c2478f84e240da20fc41f12ed1a2e012897f0d1609c434d903719e91cbe00f943c8bb71a5c025837a8b37021c7eb458581c63b7c77b457f9c7e2f6a2acc4190ab209dc13e8ba91aa235cc9ea8de48ab32f0c2f28bc085c30f5422542a58a862452122c0a30bb508960fd87ea83cf08d481b413d827a451a05cc49b0b7240dc7ef915907b601640f3824501723f7c81b80590b720892122c86d0f1d089612288330449091634182451a2108961128c4681733f7c0f380b909363e4c8ac41e78b723f7c81b80b9048a10cc33a849b22b22abc0f385570d5a51cc7a681650a49079e08885248173156443e849b1fbe45642a89037046a16e42a68575095e1a0c219843920a6135426c8f4d0c5e04dc1769473054a44dc153929d051e1aec55780b91e4e079c28f936683cf03f40f382e11236051446c859b13320514297929713d90b861ab82e11be236ac5e58cd521ce1bea170c2e10afe057c38187010eaa1b5477b8bc517922e7c62f457f9702334465e8bf91801156624d8fdf0b1a4562272c0e701c634a21efc10907be30421ffc1d903aa042ca0f425591ee080c91a89b883a3301c34a92b70452074408c872e83a313940a540a38172132c051905f04bd02e61ff82a704aa097c02a8051017207440cc8f4d24460c942bf43ff8ab2095412f805500a202e212ac68323ca088c7ef85850866095415383ff07663d32189c17302ea2e6212ac5851a3e088c7ef881325c615649c686ad1c46095418993b08b0b3f7c111879d07fe435c2c286568f3b088c971839b213a1e743d086ad0cb60be412981d1023a220c3c283b9139626f488389b48f433f7c02c86830c0e3d9c06292f68f3b194c32b86ad04a607522acc2230556435c893425f8446009412f454fa0ba19ec211409d8aca11442a78de10ab219bc33c85a501391e5e18e82c91d3647c4310847121111e46216869517ed1e2e2c0855f1c091e0628d85151c8918ae2318e2f0c551de6243845d1dd51d9601a90248d3f03b473b8f0b055a116c6914699871642aa344ce9d0e96125492691ca8ccb00e403893a901c6343a237c46f0d6119265c289b30c922e5c0bc8b768c9326cc4778b6a86af0d5c3244663900a246a31ccc5b02de05ec5c3416d98ae2e540b68caa8c63128431d46038052007412f45f59ad212546b845ad8942306a2c2c6170c324e0a2c1d39d1c8d15fe31786528a87249409488c48a2717140ce80c317c602843a9435387aa2d6a0a5c3530296103c67844d7862a02b220fc9810c1225f21fdc9ed07e22832170cb93181e343469382e11a610f9635683c886eb015412f436b899215a423d84470cc6150a126c62f04990d4e7cd88508627067c34f4211889e0fec5d541438ae2050a08cc065023251a47e3821084d33c0c77a42119c26444408c860b024644c2051c571014648ea08cc06502320f940328119042209a42648025232a09ce0538571212e180c0ea42698422019408c85c1013f425c098809e82333f1c10884c9023106162b880a32471046610881191c2616a4888858904d216fc0c242698c1e1a5c2e486990a661d3a0c2d2f306d64be208cc2110992019402582110b5217041a980250ae217241398081030a030c017811904460e6430f905108e63e540ea884b0afd0466108804b00ca170413985710b520d4c0408185005e030c8288e61095204640ea81f50366501c189411986ea11cc14382690231061609886c7030a39ec0e943e580b6425c3328139107e2f8c1508796813f030c264919526e6217c228809e8733097c1118f90813b38f430e8623013a34ca1b3c19d072d0d4e22885830b0a38f404e80d720fe19e4061819f28350c4e06185f51f2e102a08cc1190c390846888860f04221de210bc44f005d)) (q (ReplayFast.packedGroup 6 0x305c0778ba300ba03c46b0804d1ae2342c0f188131ada165c24580030cf619dc33e80d9018e2bbc11782ab09a60e246768d65010a0edca154001809a35c468588131ada165c24580d90106032425a875f0eba1d8c36e87150356236c0488001007a00cc00b8d45174609f46b082fb012906ae0d58c691a16032c06281b5037221f2064c8131ada118c0648d668357204c6b6804d1ae2342c2cb848b01b200ec0de85151ace032499480908193032c4098d6d0192116c22f91591ad5032e29f81eb019633b40d58c170372342a0d5c04d000619f429f80cb23f2157467681eb036a342c0db8c69021a013ca4284571071032e0f581b5102635b40268d710916000c0628117201606ac6b2838f03de357c0658c1701de03c45d18d611a1636942cb83b70e2a1f2c76c40cb800607ac0da900b1aca045c06281ab071e357c0268d7103de204c6b6848b01b2032c6b080f5174601744338d808197000c0f581b5022e03140d5838f1abe021c8058d651de601346b881ef102635b406c85171746342c2cb83a1076e06f410a8c6902d201240654517902635b40268d71091600cc87e41eb9a16204c6b6804d1ae2122c00180d9018a165c0f181eb197615e43bd8717041e05cc6b7451588c64ca461d43a1809a35c40f188131ada165c245870f0ee615ea0f5c11303c6059c2bc81690ef61c5c10740cf820e32ea03ecbbb19d9013600188131ada01f46b380cf07422e8c9d486cf0daa1b643a58e9d0e2a1d9c9f58d690a3a35bc65d804d1ef2359467681eb022e342c2cc8f5f0ef206d49108d6a8743033c03e8d670006204c6b680d9018a03d407783a11ac2305c6858d690106118c28e8d6f1976166402f81df10863e246348d750092145436f86e10dfe1db438a8f790a6e2f7467684f5036a40249154515800619dc4098d6d15de30ec7ff81b503720ac46768d5f242e47da067c0cf1a160e846b4851d08eb35bc0b98cba874301f46b380ef182e00fc4098d6d08c64fac3a687590dba21aa067c07d1ace204c6b68ba30742033c6b443a18a3a373a03ec8131ada01f405e8489090e35a46b5851d1ade32ec21a8ba31b9e342c5d188131ada166410986cf0daa3a7438a878d1ef23d7c07e90ad19d9084e77b8ba280fb35bc03e8ba3042605f4685407d800619dc33e807d086a14a203ec0030cee19f4089851d00fa4d4a109c2130006204c6b68ba31a1616641d08cbb022614748008d6900ae45b438a87430a6e13d423a81dd19da0e2c1d644759bda06d41efc02502b10e86685804d0e021b5477b404d9a16077c00188131ada03643c68f79000a33b485783b50099084e6858d6507422e8c07a83c71ade0e845d180f51ac20edc16a81e10426305c4098d6d018a16641ef816902f205cc6348f7b19750f7e0418e8d0ff211d43cc43a183c2084c60b8083102635b406c805d006635bc0268b8f0d9e0e843c14213902635b407780f11746358468583b703c201dc6b7404d8b3205f47888b8e8007204c6b68003009a2bbc2468489090e35d46b48d6b0a2a146c8a7404d8426305c6b7804d1746342c0be88131ada16640788d6107be1dd47f343df8cca359c685804d1746000c4098d6d15de001401a803718d2351437d8d6917be32ec28f851707bd1bee685804d174635bc00180d90a3a32ec0ef86fa8ccb35bc0268ba30426305c685817d102635b42cc80f11ac2199436a86d90e2a1d9c42f80bd1db20ed41db934f1ac917f62438d6a8427342c0268ba3006635bc00188131ada16645c7817d0da21b5436c86dd0e2a1d9c7198ced0426359c2fe845b08be21b22fec8131ada036406291c3012212d46348487108d084e0268ba31ade00cc5c786d90ece1b4436e88131ada166400180c508c630ec3bc91c310a101366b78003102635b406c80c501de305c68585990426359c231804d036a06f40dc8c6919da20f44f88d6b0a7e121c2fe91ee809b03bc60b88131ada084c6b38463009a35a46b78d0b0b32000c06c8c3b0dc21b8c38a8767096a02f46f681730a9b147465d4213809a033621a8d68809b03bc60b80831a1603d46b08d6f0006204c6b680d915de21cc6b3804d10fe116c22f8d6b07b61534a17879d0a7e33b40dc81dd0426065407e8107019a147c65d42138912018c2cc870d0e161c143b380c10e1e3b0c17e821290ff204c6b684891a1635bc0018dc50ec21d7c75587590dba3e8c435c0ef182e342c8e18c6901b20314048886b036a06e429f887d93e233b2439cd0b01de305c4098d6d08c621cc6e24875896a21ce71693ea90e333b4436d4311ad521ae06c80c52386024475a88508c531d2c9f540038006204c6b68d710b2e342a013c4c30dbd000e6b880031ad2009c60b8d0b0106018c4098d6d091603640f186290a063ab44338ba301ea35843bac6451ae518a631488131ada122c3ba8ba301ea35841688d5f10be1d84755861927ce35aa3bac1e3102635b424580d90192219c3b08775096a116c22f84631ad6359c8e6915890cf01b406286d31fb21f2e0b487ca8c53204c6b6848b01b218a46b5862b87aa117c87646299aea342c03188131ada219c3148ee90eba1dcc10246299a16078c4098d6d0916036406486290c56359c43587610eea12d42bd845b0a7e4562435ceab18bd219e6858d750106204c6b68503108b18fc6b9402781e2) (ReplayFast.packedGroup 6 0xfa660b81b5019610dc2958d6f174614fc7ec8ecb0d9e35c4382915119da0774a1b854c876718f41c4804d000a02e46b38aef08f233ec0e482ad1a161ac47ee8ced03ba35cc3258d61010a35d407482d71fde1b0c1f44389800a0134000838908e223c21c4c13507122e8c064c08101910e2660b80cb1fb21b3c74e8389071f042408584d2871304d48de8205804a47fa002cd6f040a305c09a8005055604d40028003017211045d18d67036a342c76582ef8a3a35c2155c109004a5212102cd73026a001400180b908822e8c6b38d6b07a601340658feb1fb2036c23086cf290e46343ab82ad0b9217346a2805504be342c6af81b90562124c6768d611aea07c47fe417f859e035a002cd6b0172359c6b98d6f000a013c0248055182e2e8c6a285cd1819001665d8d6b0172359c02680cb02fe10dc6b493e70e9a1d4436e87011ef233b400281b50392342c60b803f01ba46fa002c0cb009a10dc6b493e70ea21c047bc8ced0172359c68581df02be0014102845b08c2404460b4205a7ce1d443a1874d0e3602e46b383d301963c7c1fa853f00ca27c429d81f5102d05fe65d8d6b0172359c09a80cb174600e40bf81ed0d9e3a747bc8ced03163a620f6cba3019601d20bfc0b91ace00e406581b51fd6305c0e48d0b19da3eac5c740b9809a04d40658057087210cc5d18d6902fe32ec05c8d6b05564f9c60b875114da1c040e4838881732e8c6b4838f1ae600041ed849b082e137405c83b303ad05fe0268057026a0004084817f08da0f6c24d80c309ba105c05c82ef1fd905fe6b5804d08722e8c68580e3086635a45d180cb27ce1d5436c8ef4809b35b46b78407026a342c02680030a2e32ea0a0c74b1d3a106c00a815e809b35b468580eb028235c40bf8d6700ae032c5d181ed0a2a305c1028fd904b2062c36c81f90ece20f46b584870099145607580cb000223c4285c45b08e635ac2438fb283db2e8c6b68d0b028235c40bf8d67036a09640f68c1684b303ac06580331fb21b4436a86dd0e2a024485e8e3308b621c20f6c1b5174635bc6b681c919da07749bc41419ade35b409a8141036a07b465d80031746342c0f1937883db05040da8d6d1ade032c0f6850b1746096474e815f1a1600145b9450b82ba15d40bf8d67086a149212cc0cb01ce3e320a0c135028244940644205826a032c74c885710b105060bf8d67026a04240a0417f9ade35b409a80cb02fe35c42c9848b1a16081465d800317464ea476586d9036a1d9c26b8eea840b122c2c9820501d6032c3b7877b0ec61c5c25a850b17b905fe68583ed026a145465d825900070424024817f0005145628a8ba30a2f02040ef8d6f1ada04d4065802502aa507c0da810b1bda3c14676451582ba35b46b7859901d604d4065806d2752062c36a871517ba06d4064450b836a135a283ce4b27d5135e000845b08c623c460b44d3871232ea23ac6d31dd911562ca8cdb171d0e3e065847708da305c1558d6a82830094a4041359ade0e3c6b684f50196000422a81411f8e50344788c171cc2109c09a84d30e861b547ec8ba3086a420468585990b7a11d2269c0cb15de14dc29c859300ce1e046b84475a02214ac61289d7038e275222ac38f1f8e11d41fe840d0a12015c6b98d6f1ada13d40658001281a11542698d6908861224012815113c603f40858cbb0a4a33b40f284d70e6235ac5d483a112423e9c31744d380023c5c60b80cb086a2e8c7ec84d30da91156a06838f1f8e11d42068d731ade35b4065845525f2342c2cc88a11146182c4534455827250341c78fc708ea0ff420680571ae635bc6b684f50196000421a884d1ad2135c6b58507189e115406b93bf0742223c459450788b224840698f7b0a49135e06593e70ea2134e3a184070a6d11d66b78d6d0196359c840843b0a5635ac22e888b080f166468543a187424ce445743a18c1631f21c7c38f074235ac6b383d309ea032c7fa8479182e00fc23083f30e821d243a586d927ce3f641f4cd6907cf10dc5d143a19ade3f1c000849b09ba0e3c27a908108b20f9c295802d005600841e783e90a16207423c8c170d5a35a424d80cb1ae61104a3981d71a1617fc6b8922127d207e46768d65079232ec0dc88e303250e3e7e380010a0e10cc21c83fd1ae60e3c711849b09ba075c1d091f903e2389a1d0c1db174635bc3ce8ced03f2342c65d80e32589075e31e8d690002035c31782cf1aea2ea424b81d6871f10e45d18fc7000210cc6b48d6f0a1213d46b5838f1ae2127c26e80cb15de4f9c3aa86d91f023f746b0438f87aa032c2ff8d0a87133de4676436f97460aae1ea848f23123f62065c0cb1a1508be4fa8ef8842b0384a3c809083d74fac6b440cb819611d20bcc6290e81036623188f4819705a49cb80cb18d205e46b740cb82d204247f0816910c22e8c0008049004a0424a0f8151019615bc6b880d90872101c8218d6d0b52165c2918ee30cee35941c98145078e135c0ea40d9821205a44308ba3009200940a892d7283d032e21a92d6819300940aa404d88be12d2001c02502ad00060628001182e03bc3e58001182e03bc5d1805d01e235840268d711a16078c4098d6d0b2e032c245800301b203140d58d5f01920ab477b836f0d9e1b5436c8d650e2a1d9c34c82151dd233b417e8f68835701740f1848b1e7a1b4c77b40c98002))) (q (q (ReplayFast.packedGroup 6 0x140d88ced00b6084c5d1405b9a1602e46b38d6f003200142c880cb000201b40ac818b0daa1c547198c17009e39cc478815302a2016c2098246836308146b88d6f02ba02e46b38019000a16440658d0b04262e8c0c5803902b2115436a87430a6e13d40f581530362311402a80668427012444d83de840b057405c8019000a38548fb908703d6062c02483de83d705540a980551c91056601c8b8e819f001406780b91135033e00c80cf182e05641558cba82b305740678c17083202e46b3800501962bbc29285810b120c6c2d28ced0a0e35b2067c159000a033c2648d6c82b305646b5848f000200644788c170172359c230803f07a235bc002859101963f0c3a687510e361d0c1fa80650a750566000801911e2305c20c80050b22032c0f58cbb02b217d4685820523be33b2102cf051c6507ae05c8d670032032c8fd8ba31fb21b3c3a593ed1ae24f841484159803235bc05c8d67000a16440658fc30ea21c043a18f790a7633b4033810b0409033e05c8d67003200142c8848909ae038443a40b98032032c05c8d69019e35b45368c1702b235ac1b780cf026905660678d6d08722e8c1ed846d003229b460b805701963f6436786d51d3a1d0c0f584f5082e40dc1c7824b02b107ae6b780050b22032c29b40cf817212bc22180b9019e032600c80c8819f35a42448019000a164400080cf07b6016c6b58f17182e038431540cf89ea35a46b78489095e00142c880cb0a6e1da43b6874b0ec24f9c6b585a90b021294490915b08b6305c07084b48173219405c84331ad902e60f58c17006601b406780050b22032c7ec86d90ece02e422d845f1ad6128c29582131fce18f413488451ae909a625783d90b2200046b986eb1ac20bac06b858b028e2f8c1444213891616046b840b981963f6436c87670daa1c5406d8019000a164425a848b090e35c46b59221017233b20f5c019019629b46b684351746039c13481ea819f006400285910002033c60b88f114da07946b641eb803229b46b6800111e200142c880e70325079606584351746039c28540cf821232ec0858ced019610d47d68ba2809b006400285910196135c9d48f031dd500660028019182e079406582131ace01346b68d0b039233b40ee8591036a03ac10787130da64ea45d187170ece3aac38785a9058607ac067852b096a11746b542c38196084c6b3804d1ada006460b8d0b039233b40ee80050b2206d4075820f0e261b4c9d48ba30e221c1c29f9081286e000c65d40cf891a121c6ba80cf1ad5079606582131ace01346b68019182e342c0e48ced03ba00142c881b501d6083c38986d327522e8c38b87670e1e116c2d48dcd096a12346ba80cf9c7e18646b28fd31abd01361098d670032305c68581c919da077400281b50b22032c0678ba301c60132067c437000a35a426482131ace0f446b780630032305c68581c919da0774042804f036a0014065800115de02b40f282c321b616946a28d5f1ae2011410e93ed0bfe1d3427a86c50006033a0f2c59101962bbc6b080e9041e1c4c75593ed03c9084e00c8c171a16072467681dd036a0014109843307660f9e21c8ba28767164406580e3041e1c4c38a86d307663bc46a243b38e4e2bbc47d82c10b4a35846af85f51b49084e00c8c171a16072467681dd036a00142c880cb1ada03ac10787130da6084c6b683b31ad2122400c8c171a16072467681dd000a164406581b501d6083c389876d1ade050465d800309ea14da1d9c8650032305c68581c919da07740028591019606d46b680eb1f5d064e22d84730bfa12d200cc005036a164400c8d6703262e8c68583b31ada096606d80cb1fb2096436a8d710e2a45f21d9c3b319da342c0c98ba3000a35bc06d81b50b22032c0008fd90da21b5436e8715041e4f8c0f08d711aca127c5d387d11abe368c6b043b3811600142b5926a8327342c1d98d6d000a00646b38193011615ac0da8591019616a40ea81f5086a35a424481411fe632ea0a0c1df17ba050438743b380320e2621c8d668327038409ac4391ad900660c980191add013610784750e2500661f68005003232ec0268291026a2e8a148cced000a16440658fd90daa1c5405cce331a15013600c8cbb07da06d40028aef1a1601346b483d10172118c6b6813517463b2c0f2c5a51ae104d644d8002817300fc065810711ea2e8c27a8002809b342c00c8cbb007e06d400285910196013422d80910dc21c5410781e305dd0136685803f036a00142c880cb009a024436d86e10eae1c5410780bd03c635c48a88e511ad5013623184611ada02e46b54019800a2df401f81b5019601343a886e1003230ec0488d691ada116c2308d6b0a5614fc05c8ced03ca120205cc1b522a235c46858ecb07cd01360da80050b22032c38a8bdd1a1500661e8803f0b22032c9f5841b27ce35b405e84971ad635d46858fbf055a00c441b8d60800b032c09a804d0172359c0028389036a006422d8471182e00fc0838ba3086e000c6b48cbb0522024436f86db0dfe1a247bc8d7123d633b2148c04d003200142388c170327037468541079fb2036c7f440199a1602e46b38135009a00141c4849b000213741d983e91ad20f440318c1701ba35cc01f8083036a032c22080031976077c29291eb19da041c7bc819300321bf438186dd0eaa023c84f82911031) (ReplayFast.packedGroup 6 0x3ac10787130e1e1c5c37f876d0ece3a2c65d81f1022200346b384731dd201f4000816b01ad003607585930196078c10787170ece1c4c3b686f50e1e111c0028c6900022ef4774800b001a01f40bf801681cf038460b8447005635b402d8d6f0b26122c0028c69019606d4808845b08e6359c02184fd01ce12d43b087450eda0fe4032853c81cf00ac6b680eb1a15016e5d180e700b500ae0708c17088e00045778471005635c408781b52022062e5d1805b01c6342a087c10f0aa62bbc00080e1182e00ac6b884711ade062c5d7901114da342c5d18ecb1acd062e087854b000a41dc577800101c2305c0158d7108e2126c6b7844718d22b5c0c5901114da4a545d1805b1ace019c07284fd11da3584934907d21e5062e0878aef0002038460b802b1ae211c46b784471fa2342c0f1814702d62e8c071805a82d70b3c0238d23005e0ab414e821919ce357c14a916f0315051e2ca800518d2032c1e783db07c2359c6b484fd1721043e577800101c2305c0158d7108e2126c6b7800518d2032c8ad852b08b2359c6b483cf2182342a015c4710aa207d43ce802b004217140d980ad2072169476340e19ade0014634808b0076342c06e81bd01c203646b8810f19da15447118d6709fa051c65d816b0b2247aa0a3d3e1202a47aa087cd0b01c235c40028c69037a03646b7810103ba033c0fc81070dea2ef40878d670e22388c38384d0820f1c4c0d840e1888e03840028c691ade032c06e81e3037a165406c820f08721c4c6b38eab27da054a070cba301b6016e6b78d6b000a31a45d18035019603846b68593091601c47f386cf0daa1d0c03e805b028d01f63a585931ad6032c25184a71ad235d431f8c5f0bda1a6c29d405b9ade03846b685931746122c065800518d200d403886d90ece12d422d91590a7e2e8c6b78d6d000a31a4065803500e21b3c74e8e8b197601f436c87670b26122c221805b1ae501f60028c6903e201f468540e18aea35bc0028c69174600d406580010936038408384dd00e21b3c3a58e9d1d1632ec0d284331ad217d46b981d70842076c0fb8ba90dd2359430c8ef2834b35bc0028c690196359c27e93ed1ad214ac83b8d0b031a16544494107800a31a401a80cb08b611c460b8107037a342a070c5911ade00146348ba3006a032c03886cf0daa3a743b987431d1632ec0708147a162359a070c5911746388c29f8575000a31a401a80cb000235cc2198d690bea3ca42bc8d7503de3d8c6b240b381b20f9c06c800518d200ec065806d020e3f64721845b0d9e1b4436a874b1d061c547648d61055a001463480cb248202cc6ba93db086635a484f83cf002a471ca4440b381960004250864f028e43cc1da85910166342a06cc1a5174603640028c6901c204046768d6d0076032c083845b08be35ac1ed879d1ae207b468541a5800a31a407080ff1976040467680fd03e202040b340e181c2110c0028c690076032c06c821501c22e8c7ec86d11d0604ac1a0812d09ea1b3c3828e43055a041c22d83db094614ac1448f4b0bae0a2c29f800518d200049ce80d703b6415c8ab81a519d9038606c84351ada03646b78215000a31a401d80cb01c2116c109812d0de21be43828771048e35c4125c5930a6d091e1ed800518d21e74a178ced0a7e3a2468542139ada085406c83db01c2116c27a8d731f4a084c3228d6104fa40da109cd6d1ad203646b78213042903866b68d691ade03840028c690076024437187671b8a342a10ac0d901960014634803b1ada35ac22f81071746409c06640d99ada359c065800518d235bc61d86df0dea038427e8f99002a0362109c3db1a1612240028c690076085422f8d6b08b6038406585991d861d8c38a820f1c66078c676879d1ae1081623980011e2e00148e0800108e61c7c02983db2656105a0f6c00518d206f42cb825883d7473c65d410f800a31a40db8101019635bc0878f9907122e8a0d8c00115ae126c0028c690e123d740d88d61101a0ba45f741b1800a31a408081dd0e12065429f800115ae062c6ba80cb01d2083c6b78e231ace001463481010196033c7cc85950de235c43a5851d1ad2125c7e1418b81960bac17b8d6101923592087c00518d207745df8d6d01c61bcc6b38e230a7e2eea067c1dd000a31a40808cbb019e2e8c0718e850de61c246b381950a7e388a067c005197631a408080cb0872359c7cc8fa90de103260748f2c81734fb497f8f9880b7000425c86eb0c7e35842268d74809b001463480cb03f207d465d8d0b19da06dc5ee4019a7523c0c3bc4005800a006405c8d67019e35a402d8cbb019235b444d91fb1746013424582ee819302e400280c91136016c65d80b91ace35bc00c91fb1746056468540c98da21c6c0678d690172359c00c8005000210dc26484d5174623c46b986a90072305c06483cf07c210a46b5846113ba0fd2064c0cf1ad210dc02d8cbb02122bbc064867d0cee304414440c9819e35a40008019000a13244788c170daa1c54369805b197616440658d0b1c6633b428e805b197600146cf82cf021207c46c18019201a00040678d691a1610dc5d184c911e2305c06d808300ba35c42d581e30d7a3ab415384990722461c6ba405b8172359c065805b021633b40648ba300723eac0f640c980b6001405c810f210e03220a9c4371ad1016e0ae80b90032)) (q (ReplayFast.packedGroup 6 0x35b42cb80eb0922117425a87611d56200200ccd6f001a35ac04480191ace002c24881e300c600ac5d1800518d213f41e980cb086e17fc6b44063816a018c5d1800518d200646b380430016032c03886d50e8635bc2ca90b080c700346b580191ace0f4c005800518d2032c21b8d69218235ba00ccd6f0032002c0f1800518d216541f3804d806a2e3c75f8f5e8033001463481b5037a29b460b400b801a35ac0028c691ae235bc005848f1ad200645d18035171e1b3c74e851d03d500660068d6b0016123c6b484870165002e0058d75003235940f08d6f1ae200346b58089000a31a40008063174600d40718b8f01721b4436a82d51de61b7438a8d611a6602b402681f5182e166467682bf1ada06dc37987271acd018e0058d75003235946b78d71001a35ac0028c69000202a4031807d05aa3bcc6b08d3304fa07d46a28ced020206dc06684391ae6359c2e683d3177a42cc3a486f8819b00146348d71001635d400080191aca02a4031807d1de634cc0fa8ced036e04040fc8cbb03c235bc0658d6d0b322d740a080cd1acd018e6b880631ad2017c2a640a99ae212b46b7800518d2032c57780eb01d235b46b081150c9e07e46b9827d030e10e42d28d450bbe359c87985cd233a13f444a407d9ae2002c6ba84ad003235940f08d6f001a35ac044800518d2000437386ed0f061b7439c870f015a305c023807d036a06dc0548ced055a07d406b82eb1d42358203ec1e1001a35ac04486e70dba1e0c38780ad182e3ab43a280cb019237b46b08d6d087235cc03e8d66815b07840028c69019606f400e901f019208341568d61076a00c2005c0191aca07846b7800d1ad602240028c6905c6002c6b380ad182e00ec06e801d07ce02e602e80b8815b00646b282e303c235bc0068d6b0112001463480ad1746017401a80e3017339d45c740ad8016359c00c8d6505c635bc21a8d6900c604d40f0800d1ad60224065800101d616645378f9f0ece016e0da81931e2d002e00c8d6505c607846b7800d1ad602240028c6909fa00ac5d1805b00be002c0318cbb1ad202b422e80b3886e35b2056c00d1ad60f4c0028c690086032c1f987410e8e1d5c37b8449025a14fc0da81b724b233b202dc00d1ad602246b780191aca0784171802b1746016c07580dd01d235b460b8d611ae601f43a0874b291a054a03ec00d1ad60f4c0028c6909fa010c85983f30b9a116c1298d4480b700346b5808903c20b8c0158ba307a6001463484fd0086032c75686e720561bd43a28eb10e1e0fcc22d8461182e011c8088d23036a0ab40648f991ac2004c86d86e51abd00ae02e80e31cea056200ccd6f1ae2001400081fb0032127c3f58d5f0056359c02d8ba3031a017407181590da61f546ba859b03ba077c6768cbb02223f8202dcd710002016c3ea8d7480b700ac6b881fb0002006424f87eb0fa235846af82dd1ace35cc3208153291a1794316402b80320f9c071800518d200d46b881fb0002006424f87eb1ade2e3c36886dd0056305c0de808f24ea02cc6b9402b8da23a0c3678ec1000a31a401a81fb0002127c3f58d5f01961c9c53687d50f1e1f4415681b51aea0b3c6b086e5052e42840098f7e803335bc6b8800d1ad6001463480cb000235b400e80eb0b32305c3ea8d7500562e8c01a8019171e3f9c6b386cf0db2190c0298ec10ece35840c980ad21b6094c1568d5f1a8a0874372402b801a35ac6b88d6d01d635bc0158d6907aa01b400087d51aea016c2ac8d73285218fc75587611d85016e00e8c171ae235b4075802b1ad2018c02380010faa35d40068d6b011235842618304805700043ea8d7503f600346b584a901ae0ba46b086430a0200aa00ec00518d206f406c400d80fa0074006802b886a359a006c05b036a00741f084a3001a33b40158d7103d20014634810101c2305c6b780cb09fa3e6437886f90e0a1dc40ca853f08b211c41258d6c80b7038460b807d008e00ac6b8800d19da35bc0028c6901960004055847108e635b46b3859309fa14dc0028c690202032c3b58e8300b63e6200ec0e1182e01f40238d6f000a31a40008d69017202ac22d847108e635b400e8d66817300ac6b88d6f1ad20014634800d19da04040708c17019606d405c82051acd01f60158d71088e062a015c00518d20034676802b00b706dc685402b81c2305c015847300b6359a015c00518d212940068ced01c2305c0158021008e11645d1853f1776342a015c02b1ace038460b8001015606d402dcd0b000a31a46b7800d19da04040658f990dea07745ae8d6d020e07e4067402b81c2081460b401d82f24a3a00bc01d067a4174054400d81c2305c000802b1ada00346b884a50aa207d406b82cf002e06d491081af003a045c05580a9206a116c15687d505d235d46b0848d0ba9005e0158d6d1ade038460b800d1ae212942a8915b1ace001463484fd0086005c65d8d0b0b32486200bc00d1ae20014088900101c2305c0068d7127c2342c2a88e7b022212948ad8d6703ea000406b802b1ada35bc023801708b6016c153840b0faa49da02dc00518d213f402183cf07c20fcc6b487450ec2371200bc0e1182e35bc0158d6d001a35c468585990aa212948ad8d67000a31a427e80cb124245441e78b911ad100360158d6d01c2305c6b78447000a31a4065859300b6039c68581e3028e) (q (ReplayFast.packedGroup 6 0x103c1fe8fc709c61a142b7933d020e04e40c88c4f04950036021802b1f8e07b4006802d020d00360158043028a07b400c80ef02a6103c1fe811b1a4208242848c53001a046c419815307ba329c0b788bc841303bc0a98025028a0064207906102a20434119800d875600320f6c145003200940778153081e0ff42b0907703da13340a8811b03ca16340868bcd210600320f6d0770ac200642078685020e04e462781918542339c7368bd71cb905167e3868500ca15bc08382a119ce18d40168bd71cba2ec2021c02b0d0a010c0a280650ade1afc3584145808600ac0128019081a0fb40778a43028a44e40b5c193221505162e78982808700ac0778019081a0094271804312ee22bc196834501270474090933d1201010e021868d1446433451040438d1a1a7429a818b0d3500ae0128019081e0ff420680ef09c61a14848869321461a8c3c286ad20c204745fb8433086a010c014872f048208c416582c703920be412281d701263f841d5802b221625c44a38d2c8057442c4b8894b0f4200aa049c3ab03ba0d5c5b08b63028a1824977910b1299010e077801907fa103c012909121461e1435690610d26138c5fb86a7086a10ac08e86a31f8e1a1441f802f02923f8c08593692116024c7ab86150c36068c11a827100860832049c58f01a209b431d81d700870eac0ee835716c6051446c820303d900fe2f380428033009483784e301de064402a916102124b5c1298ff50d5a1e140a9889b041239547be9233007e11e41648e0b249e054c21b852507c60eac00c806510b62d8468d403fa466094c0778ff50d5a1e140a992d704123df48408fc7055a10ec29584452022196c61289db185a34946eb816b1b8e376c01f85990125094e0129233212241bc0c88235023a094c1a4898484a7012c1a4897884130c5496b906f210203bc0c88e55057a491c13e8055046a3fd435684e30f0a054c0129161021215f410641919fea1ab43c280ef1efa3f1c96b82091136094c033811b02a63414919831902a6046c68e8d25031617340c88025221e25da129c31504133fd496b8fc720de0b34808820881ef442c4c140ef81ee0c64129906f1f8e42040168c5d08624c0c2138ff51cca09a430c82c9111a11e4077426984a603dc79d8ff4805b00b412540f784a642047e384e301ee092c66940f784a6226c7e3842720de317407b930284b31a6c83c897284a73f1c1fe82530ac2092c28484e31b0a4554017424b8b8e092a129c3fd09c636147328fc720e60a8412081a284970a8410a42479fb628f2122c02f10663a8a10ac61f1222188a109c34312e108364408ebb10f1082623c8444840b10d49fe41ed8086179c0c1411b82360d620eecce106260772077c0ef087907ae54686b083d31a5421741e59c2a3394938850c83bb2e1c0be8cae83af21e472788808363044c92441af803a2ff20d2c025130502b672780ac832b00944b84193831600940318125031a048408e8193238223f20c9d1c10323167c480418d8e9e512496e418b874222cc25e88aa830f138c5fb40438086328a0c1cb9b194232c20bfc0590a9105e6168821d217d05ae0a98ddc82b7078c24c818281d71aec0754153804a0dea0a5c4bf10f1051e83086ad0d49039e35a80e681930784064400f81e6003a04ec09d0321050642e815a826b41843568784822f0a8c3388dd50c49043e31283aa820f138c0a54101861a0a6c44640eb8d0616e412291711009038664d8db317a230fc6f780e11a7902b6012894101d627e408b8101015a384c4d08379028a2fca056c101015a0ddc70989a0815b041c4cd80eb13f20404012894110f604940568504820f03ac4fc8025128205044d08107022d03ae875899b01d6043c4d040eba1d6266c01280eb1281043e09a899f24160406087810121d6266a080c10f004a25040a389a101d7040408380ea828f043c012894100ca442c2b792ce821f051c4d0810f1336041c43d802512820cb48488987028a3c6a083c135020e267a0a3c0251282050425f899a828304d44cf89f90c1e046432e898c826b043c4cd929d1342048c912899c821f40dc11a8025021d045e987887a821f41e44a04101933a04040129091021e182494e899e821f0eac0a2898710f625041968f1b1bdd04061bc8f232122267c0a28100820f0ddc1bc8e371c6226740738101875618246df40eb90f6443c88188d481cf1adc0a240e1837a481a06cc87700ca4522067d07910f103361a891fe817302e4341873e81733cac05c90590c66193c2dd8b7881733cac05c80cd0abe45ec0d38e5b16f1033635c8cad098e18cc32940cb874e0f2a05cc5b9206e3cac2ec843f21ae109205ac42d0d2a4ff48f640b39b862082056c3ed1fbd02a6027810b0392054203ed0491401018e4b9841e80b70284164404d8ad249a2021cc9f171900ae27b8ca51c0d0066521938f0031007625584a1087500661048dbe801b4e3c68d400b83022e82002c0c705d6434a000cd0b001600646b6859701d600346b58491000a31a40008d6700860f4c22e84b50ec21d149ee8d6e800300ac6b48019003a305c0058d6d0b2e078c0028c69000210d46b78ba3009a079478c402b8032007460b800b1ada165c07581e3001a35ac065800107aa00ac6b38d6f10021d4475587150ec2016c6f6402b801a35ac1ea800b0032) (ReplayFast.packedGroup 6 0x2102041c7f3010e38340418043013a012c420408383ce0094041808520f21f92042c085013a361c838932b206e3f7c88b8e2308661c9c42494150289020e021809d0112012c34e869b0c1a212401280b101d6046c1b9808101061f3c6cd882d0a5e205409f85f68107020c0439079046a0ae484a411b80861e9c7108533105a432440a40eb8086022434d860d10921a0c2df872d0d2a10b490940b182361f82044c68d0085021602180eb010a1a3404e804b10761a0c1a7882f1c421a743d6852f0b7a206a042c043010a497442440858086021404e804b09d61a5442091a5206e16dc12b8c5908063a4c138808901060cdc22b80b1184d02160128085010e04843ec8333070d046e81b823504a2046c3e24121804a010c04e804b097e071a075c09d25520274021804b01d6169c88b882d225638843d340eba65616e407586830d761ac40428083010e10040909255028e08542a58c04828f048430c9070824303ac20090370b7233a430e8849282a0514a378d86822f05543429438813b068c04e84bf0ff90276021868d013a416c3ff409d824202e43fe80250fb64a7c3e38121004a1f6c35c809d0f6e15ac04280870d62045c76987ee8243010c09081e7028d04860218121028f03bc3fe41218346010c3fd809d0f6e4b8c3cf87f6813b02740da804300ca417c3fe411b8106021c15d409d808606d404e87fb017201943fe409d808602743e3800d0fee14bc012927f0fb5027602181b500ce08d43fa8087252d010e021816d013a1e6c01287db0106070409083d6813b009402181e50382046c042808306f2071408e814680870744021809d004a1f1204ec1c103a2010c04e81c30f99027602181c103a20214041809d0f2a08040df409d9966046a021c083010e40fc08d804303da02743ad882e813b070c0e0404383da070402181c30f45010e0f68025013a08240218970841307041008085010606fe09081be83db428c08d41e5813a05b404280830f6e07943ed41d183da08340e88209046227e408d80850106071408e81348463413c412420da6560744106882703a2046c35a86810d6201342b3880b20ea2042106c20d010a0224041854508ce15d425785a8841b0214044902f02361ad434086b1009a159c404420983a202743de8085011240bc00687ba83db02743e1816d0386201a0f2d03d0fed07460e0816d100e070c41a81910235070604e87c2834b00943f641918abe49a208dc191013a1f040428083038a047483b811a832302743e0816d100602140418829038620c40e2811d209e442440f411b903e40f408d409d90a605b48518191100e02744158085011206943598ffb038106960418087034a1f5a0cfc12513f102760cf8191013a201c41a892d03a21f2481987d283a324b40418087034b40fc427419f8fe6021404381a507090656238907a832306540cf8190834b201c1ce87f2833f06940cf82a320aa144c743419fa0260a8c74381991af906560068025032a06942b2907d0112020c04384512276067c88f8c1d05e218c47528272832b159483e8194838f1fc490887e0834b06943598ffb125a49e20e0d02f104506960538195909e065441a41a3804a1f6a0cad033101d064641580850112021c2a3904d0fe506360618422805b026c05080a70aaa06640ce82a31dca02cc01680c30b05062682a816f854613020b6d09110a505160448083186a306208dc0250fd1043615185a30a9e461c31040ef81de0434912811b024605140b2d263141505161f887930c1e27a432f411b821a03bc08d83f1140d046e50391310cbd043603280ad001a440c912893881df046405680ef001a247a077c11901de48944f340ef81de0464012895713a2412429788912342197a080c60f034903be08c89d8816b063488840ad8232071c0569225016a03bc7328e21116d03be88180ac816b48940568a2d03a228c43078ea9032902b605a80ad0232183c75480250be502d60918119004a4a7c4b885f10c16256a056c025253e260a054c97712be51140a740939c3a0102021c1c30f6900ae0568970803306240b6400d801a03bc8f68029016a044c00c840f0d0a4aea006c02b001a010c0258a43003210341f680a9001a024c00c840f1f8e068c70583151b1902a611a82468127003423e800d0032009401580430096290c271933d023a0fb489c860901ed010e006801907fa3f1c0218107049609041854043801a2edc00c840d004a00ac1f680ef1f8e010c2b084cd1b3a07947ab8447020228944ef87871471010e0068bb70032103c1fe80ef1f8e138c02182a30906212c33d8673074e0e5c9cb930c8087006420680ef116200642068025001a2edc01583fd1f8e138c342804300ce040430386bb0dde41c45f18509064e10e431781650c91010e5128901040625dc4808a15134a024c0e0400d801a04340548042821b003401580a900ca043452140a98e6e44240128019081e0ff40778fc70272030c08382a119ce092c31184a71c5245ec05482c8821b0064032856707da1a1483385cf1489010e0069109004a03bc00c840f02a2042c086840d0056159c7e3868520ce417402181018d1a019c11a8258808725dc45789010f4a2692006c02b01de054c00c840f07fa10347e38043001a046c42d8145106618940638100828b2d845f5411b8032))))) (q (q (q (ReplayFast.packedGroup 6 0xd466080730d9e3a5475780be807733341f082ad156a312c67d8c030076332415880bf8c32331a01dc2ad006204541e283bf04f611bc0fe861908b2152c01d407197420d447ce403b855a12dc01891b711822a92004c0150916337c2488495091612646ec8e031bf637dc1f085190a4201c4004803b192500265a482ad021230446ac86150cfe401c1a680c50c32365c15782b31b6230f496693090012457a01dc48b1a7200d424580b7017a02fc0bb90a700de1b3c0da81b70e7a33fc8f4803b201901c624a848b1bee148428c8b49092237ec24c8e031bb205a40c081631a72324c8a78035091602dc05e80bf214e01bc36781b5036e1cf467f9475201600ee1be83a31bd100562458499002a380c00a803b0932377c2488dff076a0ab40388109030233ec62080eb1aba0ad41598db51b3203e41728025065219445bd40eb86a2101411182270c3d01c624c84911bfe0ab464e8071019631040458d3e80e3126405b84951bf210cc6f9803900e61b5c3bb8e0900da35742e680711b6a0bfc15786111b32178486540718932357464e80b7092a37e42198df3007201cc3678e951c12377c1da80bf090a009413a8d79043609942f085190a1e1484038931b02c62de42ef88b480e34e5c0a988d326c6397a01dc0150932338a00ac491055a0054038803b1992337406ec619198e0ac41578c03019632e201dc071002a124401d82ad1ba618649d28d4f019701440ca403b80e20054248803b1b5e032c0798d3718720edc0458de71eca3242065cf6325be379a01dc0b7017e0ab401d80cb01e611c468f8f630c32352c6a98d7f1f0a087407586ce819700ec24a849101620ab42ba8c21006618646bf8c1501ba06d406580b7017e04247b2818106a210145d08da7043203ac36d809108b614ac9cb91f881d73b041ce829881bb3f94065cc7b1a32022e0bb80128077022c1da80cb08e200ea065c619076a032c15780dd007700ec61783b71825037615680f31a3e3d8c6848d528197307c0798f6316d9022e24a84910162186405b80bd0c2a002e065852b0866022c60a82b11b22420480e86cf0e0a037463b81090015037629f915719de4e5c0b480131a2d032e0458c15056200cc22d846d083a364480e86d10dba02440da92591fca33bc0dd8c76816337d46d680b1186e0ac430c8d9281630ab40ca80510c3235541578d92813b06d40074071802a124424a848b19be37dc1da85191bf614846ec8db1169234e41db8de905ee3d940fb83a919260df47b586cf0e0a3d7467f838b229d00ee17b8ff0802b0ab41da80310916337c1da848b055a00c42488dfb1bb20bac05b848504f6356400a832901e230f415986191b2d005613d8d59006e34e43268b790f0a07dc0f881531bd233fc30c81690302365c0388c9306fe1b3c3828f5c8027078c0de8f6b0daa1c5436886dd23864f8c3648e830d9e3a54721803b00de0054095812f002603fc0828103224208fc04e83b905f60d941b0868f04c902760f1806f1d82401415b839d05b60a6200ac1e3037a03747b586d50e2a083c2cb809d019602c436886dd23864f8c741871b0d9e390c01d806f00ba03ac1dc80fb002a0acc83c401588d60adc11b801481f7165c23283c105be36d413a8d78802b03ec00a811f07ed03ee02180fb025903ae02180dd037a00ec15a82fb01d60d0c1e0811f0662119407dc3ef0d81032e02181e3037a03747b586d50e2a083c2cb86d10dba470c9f18e830d9e390c01d806f00ba01b4045857501960be415a82b1240e0bfc17d8eef078212142bb8bbb01d60e1423283f107de03ec09590a906620d0a07dc3ed01fa047c07d811b16da18646f3411b85ee046c67781f31fbe3d34012897482370bdc08d861919f9046e0f9838d21b23d3444081b31e7e250a07dc0fb19fe34b45d38d9681d704b409781030685032e0f181bd01ba3dac36a8715041e165c04e803b037a078c0378e431ed6037436a8715041e0ee42cb93e3076a1b3c15680cb006203ac16f82751aed03ae156803100ba03741e08dfb0c32365c159827b1ab1032e07581e3037a03747b586d50e2a1b4436e91c308b64f8c3678e9d1d8200ec03786d31c86022c065811b017e125424891cf19d635fc60a8dad199236bc08886150a56154c58585210cfe391485c834b067e358c1be821f0531046e1cd805d1b022db2075c04303c606f406e8f6b0daa1c5410786cf0e0a00ec0378f5d1d120e7c2bb8eee819706f47b586d50e2a4f8c06e86cf00ba032c16f83c10c3236ba065c1bd1ed61b5438a93e301d612540658dac81d706f47b586d50e2a4f8c367874b019636b46b186191c1636bc2f090f4819738646b140b18086078c0de8f6b007601bc369805d0932056c0758c60813b02740f181bd1c8600ec03780cb016103ae17183b881970ab47b581bd0daa1c549f182fb076a36841dc803105c6377a058c043013a078c0de80dd1ed61b5438a93e30d9e00ec03783b51c860ab402e808b1dde0f0424c8dd31bbe00c430c93a4813b078c0de80dd1ed61b5438a820f0b2a3762046c971065a084a044c49f06a9021e1d381990196074c0ea93f521be0e52042c95511a2023448a4083830605cc0be8b888087021404180430d1a1a6c30788408107010c0418849244a2104042c4bf0349020e42780830e4a1f5c0d2929f097e) (ReplayFast.packedGroup 6 0xdd40f58b1d09fa27f450481d900c9021e04383ed0881022e30c82c8810f001435786830d561a1c14585fb0442021c53b8aff14ae2c8480e896f0da21b7458e84fd03d60dd415682c9202e186458c408784421a0c343921d048242e203ad09711a1018658a847714ed015601c803715bd013e0238194807b0cbc708401f87e2053a008c23927790016008842d007a001419082750022013c78986af0cd61aac33780b5003e021c68183c8809f19ac6e0403d8cda3b9c008401f8d5e1a0c35586810d0a1a1c0aa8060800b0044091801f08d200442f0866d009e001419480f501e210b4773827504de2c6c52b8a7715b62c5c01e8368800b19b43358004809f11a4336866b01f204549c38328803f004400f804f03ee07ec216852c809f0c241d8401f803e004433682751dcd00c69c780ef16c1007e008830916261a0c338801f206a00c45b0401f8d022c4c33885dd271d001606a80048023007c34386830d02013c0318011016a05aa027c01101161abc35586810d0a1a1c59083bf165e2b5413a828106e62bd453288bd06be05dc55b83bd02124e5c0274011803e19b406c8b2101920a045328037273a004471486310956129c5a68b4106a62d12008c66d003e022c06c939d00220324590828114ca00dc065868114862d6430e8055016205a4590801f0d5e19b433586ab0cde306c03a8b530d9e025c74e83bd03022adc2938f7923d62af206cc681003e1a0c45a40cb8cda4e744b540b581020dc4093851081174444336939d12d61a0c342801f016901562518b410bde382c57a401f81160a0400f868d00a9018606c81ea80ab2c8404089910d3900c64b580ee803f007c045828106461a0452183190c7a000459080610bce2c8c0188b1b04c6032c554835f16263e5458f80551589032e34280030589022e00f808b06460c647c186830d0a1a1c144860321760b12064cae904f62c82045c3230116193c18884cb0cda19ac3378f4d02c6149c294858d084e248430e408b864a09840b181db21861aac77086830cd619c434086850cde4d548288527245a47cc7ca808b1a921ebc55d8a5916562aac27292c4803f09dc173827504da007c9d9812716f1007e014801f0d0a1a1c0ab82c481830a749ce82c8817f05bc2df9054817b037c15a8300816f0cec85240b581de1a3434e8697016a28d43068a22816b1a5c29780b48163054c59040ad8ce619dc77282a311d241546be409d934a08e44a2408b811207d43d9406f8b725174124401583c20b540648715002901b61ad8a27015a24ba035c6851c8a05fc1ba850e8087010c34f40558086140a01dc0431f11008e0218efa802b010c060401380861e0a007c4ed084e4942005c00f001a24a40058a1f001e161c50b80252641003e0058a1f001e27bc012930f12cd002e00a800b097e285a005c00b125202b4754860f0c1628740118a188017002c9958a1680171a5c005800d13dd002e0058a1f244a048c50c400b804a004c50f8a1d0c1e259c0058ea912521e4c33083f1023a425c4e940138026005601289668027442c092800fa636227a005c065143d00262488495090a0ab42ba8015001200ec009800b00d603e41758025006201b46e48b1d1ba62b5c7b181f107ca348467c86151ee2003c6408289021233ec02a81d5185605440b48fbc80d7193c1568031078a09ec03586af16862b942d586191d222bec1598a7e80d700c432782eb04ea0dcc0358fb51c521464951406ba72e0f14036867500de01ac23790f30672172a037c5211be901a635583cb1f05013e98581548017124424a80b10016374c6d782ad00d2013c61c82b51aae088c69b80250116324408481810809013e30b80f30e4e2f1c0f88d3719fa3dc46488181009e41ec0128109234e055a034c2ad1f6e365415882af1872355c02880250731002e05b82ad00162c2c30c8afb0e560ac457280cb14fd002e0058495092210b4058400b892a12440588615001e002c30c806d055a10cc7ef852100d20bdc31a80bf274a06040709319116901a60b18ad71e9a04ca007c2f50bf608ac45f400b8c2a186424a8491016215d4007800b184230549d28d19011631dc0848fe5174215bc95f400f855a003c238852b272e38aa005c575274a002c034846d186640743678c1300de4e5c605406f983e30547b88c771eca3f9461781b51fa501a660a82ad0a564e5c60591f908663f7c0388c771ee2304a005c0b7017a002a009c03b00120054248849509320ab42ba8dfd16aa01a46fc8db5002603740378c41013a34fa037c00f196a01ba04ec4991bbe0ab404582b5193a357408480ea80df3d6474840138932377c2ba84911bfa02f40b481811a7e327400980351882027403740dd9bbe34fc06e8111021234047b88c9c81bb0f84156939702a6340434985191ee2327467d8c11267d02fe065828680d3126424a8df90932002401d8575092237f45aa8015090a377c05f827b00d101ae1e2846f0a5601ac87940699aba40dc7048069061e0f14288846f05063c742954069855a01a42df861b086636646f982b30b9a31044df89c108e23a44306852b0322270a05fc499090a19443c2907116f207c469f8d011ee232740c0815280771264671849119ba125466b8009090a0ab401d80bf01ba332205fc64f1c5100ee00480b7090a15d42f085fb0076)) (q (ReplayFast.packedGroup 6 0x18e34182ad0562097c529405794ca015c0088a61231e297c24380350066009c52882d301da1a0c342864527e20c0c22d873529123aac1ec8a5d00c317aca144057a31e00d402c86830d0e0ab41cc4035804e02f2019c011000a2c2452a9411006a1b5438a80270066015c03081b515fe018c34080050d0619b45878ee70315018e002818116162a9c69a8ac280c3015c008800514aa009c57686850d0e05540028b0915fe06045858aa715860d7c0ef83b900ed015e0028a8b012e2c2a019c0350da21b740028033151605ec585403382d2001434186850d0e49b40aa81b500ae29d40198c3b01222c0c22d91f280af05a43428687000a4c240848ac302e22a9a01ac0050d061a14343872316063e1455c80731dea2b6453a803502d22a2c57f807124da055405391f2804f009c00a40558d5601949a080ee80a71df43bf87350db20c1c7c083b502d2054a013d2f90023018400282870022110421680158cda1eac810401180aa0184219801114c6009c00a8b42804f00145858ae50d061a141ed918f08da022c8f982cd14fe019c06e40158022298c0028b0b00c22b9401b901b0d9e1d2c2198b3d00ae01541ea8e79213e17840438b54802310cc00280270022005405a80e315850056030808508663ec4341868500a63d3c008802700ae018c0728015006e406c53486d50e2a51f40da80f30d0a1a1c9d7816915963f149f18b270f1e2cfa00ac0e5036a03cc02e843300c61a143438ae1091e29a401a8a87275e05a455f8f81002a1b5456e87150f1e4f8c573408580a6004401380610866032c05a80850196001416686830d0a3d3c3408687006e406c36886dd14d229ec15a8f51036a520403382a5152502d603080050169014e008802700c210cc002845b08ee032c02980b5960a475c56c40538196014c042cae1016a29c2029c03720361b3c36887570dba46e453d848f05c100460138061000a004422d846d08ee2b8c58380cf14f90046013806100aa10cc02b8063000a1a0c342801101e63ec48c78053036a2cec5718b07082e00dc80d83cf0d9e1b543a58715213e2d1c25084dd01ae16440ed8f5f1599004634186851e9e009c0308433000a1a0434382cd01aa520403380d9019a2b6453a8a8b0352021400882a4819b018400282cd00ae19ac06f8a71019a45a470540df80aa0184033948f01bb1a0c33586810d0a1a1c27482b5054a24dc8b48a8881b3001416686810d0a1a1c5718b0714fa2a5415a82a481ab032c00281b501162b8c5838a7d1f0a3b6c7a8408b8d5e1a0c34283db23e60762013c06100ae018c35786830d0a009c52f83db231e11b48f981d901b1018e17a8062804f022c0028a550866035435786ab004e03cc7d8872709ba035c0da82ad0b2229342d5898b03f62962013c08b086629740308a4f000a295452380d9036a009c7a840d9949e001452a8a47056a0b3434186851e9e1a04343948100ce0a94524408b886629741ea848f00c2293c0028a5508b611dc52391b90db61d5c225408785ea18c2031c66d05da187a02bc06101790156335866f00aa1274045405596a62994031806100aa00145878ae901ca00dc03986cf0da23a7474a86dd274e2bd406e82f315d20014587822900ae03cc56a82cd150242747a881b91579015e7f68ba7156e07747bc8abc80ab018402b843300aa29940028b0f01ca01cc36886c90d9e3a7476085e100c61abc3558097077a2ba40028b0f07360a341438e0b17da3d9457e8219156e0abc168829302ea3de4766823a80af299403080050d5e1aac5878ae908822d040728037012e29a41de8b4500ae021a06ac66b0cde022e24f852280c70184574808b168203540318b2e81ab1104045c42d011601845ab8b2f03de29945748037000a2c3c16a80e501b22d0421980d5035e03762748afc81b3125401140d5800a29945878ae9165e2d5c5ac80e5006e0b540f784990045033e0cd91b8819b291c2748a728197001407280db14e902f60028286811700145878a6500c22ba4072808b00aa2b5403986d70e720a1c0028b0f165e0edc16a86711f1e3a8405e8afd055a2a041768e1d01e602241c9405580aa296c0228a4e811710cc0308ae9165e2d04031ca65006e001458782d50d5e1a0c355868515aa0784031848f168a463c1ed846d150247cc0cb83bc80c729940028b0f01ca008a030c06100c609c4335866d00b210cc30280870cda16b430e40638116033411a86830d021a1c065907900c503361388060819719b477340c98bd6290a058c6830d0210b40c5408b80c208d400286af0d561a143438441166e29945878b530072022c1de901b0d9e1b4436e80b11742042455b8175019d02c61b98e9d000a2c3c0c08ab704e22bd456a816906be2cbc0ef868502be3de407e8abd019a07241d781b51502368c57e408b812e2d4a043c6830d0a0f6c236841680c3021c00286830d0e295c58a80b104422c84a078433162e01842f28b230192463c04540c994ae001457f80e50cda2c6431182c114ee02d60198a6880c32c542198b17000a2bfc07286af0d061aac342868700c252241ed8b190eca50a40f5875524da1b640b48f8080c3001457f80e5162a11b40309101163102c6002828a810f021c00286af0d061aac34086850d0e2bfc52b8b2305ae00e41458b2104421904a0b82ad243a) (ReplayFast.packedGroup 6 0x2cf430280c88023004400e802300121abc343868507fe0552011c005003a0b3400880130002002435786830cda1aac3408685077a009c43482791e563b9c49b401d8d02004c00888bd0002002400286830cda1a1413c8031003a00cc01a8023150e2a2c2e681411e5628e47738645035e306c54b82c7009d008e00480470cd61a14343926d02aa507c0148023029100d600486af0d561a141de800315aa05cc55b403180121abc33586ab0d0a1a1c01883bd283e000c102403380121a145488003159205cc55640318012000413c80050d5e1a0c336866b0d561a043428439086a196c30285b11215009e0028a8715160ad4003401380260004004800500fe1f5404080688047000400480050afe01a2009c0010026008c34280090cd619bc00880270006149a011c11d002600cc01180311c2500ce004866b0cde3a02018c68509fa27cc4fc402795321a0c34286870bb63eea011c023004e025c5484027801219ac3378f428047001434186ab16162d245a8865b16a6191402a8a2280271abc35585aa800300040048081163a2c8400480050d0619ac34086850d0e19bc162941f021214a47a38437289e242a008c08100110006a2980090cda19ac340843716422c7458b8011000218142f58a4301022642008c2f51dfa1ec2004c0130012004400286ab289e25b424f80350ca9004e00880230cda19ac00986050c7a0014340802714b22c045938af101ca0b4c795828b165e17ac52180ef00a61842013c011000a3cac355867100620e4c0134031801200c4008866d0d5647ac26a93ab12d500c6018800900220014355865b0caa13641788088806319b431140278796009a009c01100261364004849f0046001433586ab0cde14a40fc93c301ad009e34186810061008e0028027001212a400886ab0cb6195426c8023006a292c52c803906be2942013c0090952004431e80050d56008c00984d908661954013803500662c945818aad01ca05d477a86d70e723b7456440338046004c0028033154e0024254801109b21aac32a8035160200e41af8aec8073004c00280110d56195417a8f4d1c320102019c039001212a4008801309b200143558655006a03940198072806b0bdc79a40338dae1ce40728023002610cc013803300ae004431e80350605015e00880050d56195416a82d11c322bda01ac011000a1aac32a82f509b2002425482ad01ae002400886711a92024a019c739002218f40198af11dba2b02019c039002218f48c88739002218f40198edd06be2a7a019c2ad0022132c00286830d0a1a1c14386031a3e29e4158809715ee2a3c05191fe804f004400286ab0caa1364004863d16662c2c80e86d70faa1ce45958edd15a1008e28e80098cde19ac291866b0cde149c00880050d56004c32a843309b200d431e8f6300122c3459a8b2d203a1b5c39c8edd15a50026008863d002600d402b84d909aa00143558655004e2b1c008863d002600d402b84d909aa00143558655004e05740f7805d007200cc58580e505aa505c00480228067004400984d500ae057403180970065018e3408685027901762198ac8804f10cc00280e3004e2c0c599817d1ec63bd459294250dad009e0028027161640747b186d7284a2caa013c0050d0a1a1c2ca817d02b23b2c4fc89710daa06d40948715004e017454583b71ec62a3a02ec6850d0e06040aa4057806a004c008863d000a1aac57c8aff158a136458e91dd08662c5432a81590dae3d8c39c8edd162500d6335866f0a4e004c01a8a63000a295400886810d0a1a1c04b8a4902124c2485d8a47059a293c15a84d510d100d652b818128f6298a019ca8503022a7a013c1e31db1004e0088005289d00460028027050e00d4031807106e60044a298077006608d404a807505fe0edc00980ef0115004e008803300ee018c04a802700e20dcca298681006a08d403a82fd00ae0014a0881691dea1b3c02e8683010e2894042824303fe004c2589355152e04c45f140878cda1a0404340758d021a1c03a8347129d01d634180ef138900d6031807106e60044a29816900ee015c01980270d0600d403a80ef138a03bc04a82ff076e022e88886830ce219143208b29169e24cc17b810e80eb025411a80052822022c156809120f2047434286830d021a1c4b88097040e01d40544095a8a22b3a048cef50dae1ce434086850d0e26d44a78301025202ec16985851581022e11a86810cda0214043d21f1dce290a042c6830d020faa038c077000a004402b8033004e01c414386830d0208d4042864515aa05dc45e913f11610216341866d0d022d34773819280e3018c03b80050022015ca088033004e1a14343803500e22b3c54b8b4d21760424559844302e202c2038c6af0d061aac34286870c8a190c56a83bd15ea2d640aa90bb00e24ec408482c101362adc57e835f02e206ac59787d516ad01de002802727ae1a1c83c898280c70014013828a80af0044222801114c200cc02b864514c9015e019803500b2015c5238063004e2944169801114c203b4341868506061ccc39d86dd0ece01dc120808508b6117c7a78aaf14bd021600280570022298401980ed006a291c02c8063004e294416983030e661b7439d876700ee0b249f88f07090e299c30c8a5e80ef1a0434389830d061a147a589231276116c04a928d0975))) (q (q (ReplayFast.packedGroup 6 0x1f8c2a7406f806a15ac33e8397053e01bc6a18b4b141d01be33e8035003a420a032c0350ad601bc01a8063803a422a02dc025002900d602d8035054641741ca832b066a0e6c05f8053258201b202dc03503320a8c2df80b320aa026c6be82c8806b024c04480350006015e1518394806b096c01a806300ae019405a88b50546013c3238be70c4e0be401dc05b0f5100d615180a70ae200d47b791350d7e00ec23f409384b6027400680930b6a012c27080251ec2005205ac0650966015a00fcebb003d02c608b8134815f198c0eb40838106060c671817117a501be037800b8aae002a054c55b0015028e228800a813f069c005409188ae002a046c54b001502260d0800a80fb13c4005407789e6002a037c4eb0015006e08e8638800700340014017a52a04ea008c011014a11cc017801b0216005a001c2a32522000c151806f180e024c04e85b5046a02442e9405386860052027c33d06cd000e00184db0546139c001863709960e5c18c91870cad000e012809f01460a7412680d30ba20c7435d8003079608947f68e0b0dde3e841434003846a4cac04e85a725524cbc04a804f011a014c6ce8089069201f4001807680a7169c02792a900a600342b9404fa65e025418e86bb01460a7491185a7058208d4151847d009e0f2c057800b023a0234054853100ee393c00f40a3813e014c18e86bb05920b1c05180d101a63ddc44683cd039e0f2c7f6837304fe192404a40a9802a2da402540a3813e014c31781370f2e47c431085c5009e15c42628458813f0c7435d93de800300044fb409d800228f2014c0010051025e000809c812b000445e40938002290a048c00107f5022e00085428113000443b408780024e3a042c00110a90206000861280ff000429d407d8002255203bc00112bd01d6000893e80db00044e5406580022912031c00113d9017600089ac80af0004519404b8002283201ec001131d008e0008918803f00044cb401580022612002c001121d000e298801e8003000c87580008007001400084e30005001601e800880074af42b780048003008c9958003007a22c4000803d00f9000e011932b00460014040806500c63cdc2b5804b049e027c0018057002a1b1c08688330f52129c8ac89b68097008c00280631e6e01940258003804600f4001404b8096015c3a9802d00b9018e031803d1c2614bc5134065800a008c00085f7046a3aec011831506e60f1c1e6803d0bee093c4d386c701860622031c03d00464cac5004023804612fc000402380ca0014036856b000200f434b906300461a3434d88b500c6501c8b5826b0f61012e2b586c726b213242e0804b01863e540a1406d807a01b45b08065000a24cc4e29469218a28ea036c0650d7a39a4002806500da383c1d6841103e61e2c133406d800a0194190830f26960972032c0651c25019e04092f08003384c01e80090b7200944b0852f0e5a25c4277800101721a344bf90cd1305019601e806c80970614108840a800300047a3403d807a0034033403d823203bc03294690b5e0464025806700ca03bc01e810d28d2015c00a867b20aa456424186770a561a5c91291110c1e1a3434e8441010210bc365403d80ea01dc32e806501de51a4080868d1c9e00f427c869c80ef0194077946902c901d603280ef28d201d4931899480eb0fc43c9806501de51a41c1401b8ada006a038c4e717c501a68fc800a80cf03bc931802500ca15ac83193331305018e34b88b50b7e3b9a027c6bb009d017e8ba800a80bb422c2a7905d0a5619f433b852280af06842b282a30aaa0e549ae84fb0749015605382a30ea6404c273824f061220cc3124001800206c2029c0010c0d013e0009170808f0004958404380021522020c0011f8100ee00083c2807300045eb40358002387a019c0011cdd00c600086b08053261419789ac804f158c005402391624c3c500401d80024d7a00ac2a3072247d40e582f70299004e03d90552072030431d40118b8e00a4154833b016e107493e400580ca004400285e10d1a004c0328903099e00947e385f880271a5c229400580ca00144818013004a25e488781611161004e032801180ce08d4012907912f100260128978800b019451b4003855a444451d89c5134e18343468362800319bc34286810d5619ac35780090002004c0408005086e4ad40014005800219b497980090002001435586590102004400986830d0200545888b39169e2d645918645132209fc51c85cd15d5005634280090002001435586590102004c341868128a608bc4858b0f0c862d32008c009000210d495a80130d5e19ac35586810d0a19bc04080038a52025c0018a9d15260ef44c880108027000400286ab0caa004c00080090d0619b433586810d0a2d4c0408003163a2a6413c86010325004e00080050d561954568800116aa00145858b530c822ad402f82d7001203a40ef8013086a10dc5998b49091a00ec231804314fd004e5a98005161600045aa8b3d256a125c4c4801515e500462f28a4280030024000827f0022025c5a9801300020024011802704f20072013c0970021008e0088013001210dc21a8097000a1aac32d86830d022c2c0118ae48023004c0008009000a1a0c3558681002209e45858ae516a6007421b84350cb6008e5a48b330c8a173451c401d95e62d4c336866b0d02) (ReplayFast.packedGroup 6 0x19ec19e905508464c247da85b300be005c0098648801f01b41519013001e013401e888d0076005a007c06d1dca0194809805105460094037800f009e2f8c0c683db07c23502007d0130546005c01d8029111a003c7cb406f801a3b948098051054605a49e492770026013c0aa864880db01b4012806e80e700344b040718f22356c7a3406f803e442c4b88917260a0062036c02501ed0076006801c80c33b949e490390546018433d88e8806714c400240238066008a035c281004501a613a802280cf09ec011406584fe008a025c3bb0059004e0fb8013004d010e0aa8027008645240258c5480c7251c00c4039805e00e2029c20b0a6200b2009c01300a501560098054801f004c03d4001801e0002030c01326910136026800080bb004c3d0405b8026189202cc01309b5015e00991868097004c42d404580260952021c01316c100fe0098998807b4dac000403b80264d3a01cce5f000100d635a800080671a84000402f8d220002016c013136900ae00988c8804f004c1d5401980262542005c7850001001e0008023001609fc632827918da086c64b801918f24a740038027191a10d42168c8b008a173411e87191d823a548b28c99035e428463a4027803231e4011800b04f231b4169827f18ca325c2f58c6f0e421ca47588755084250a424b8c8f1932428430c8c74800f008c005827f18ca09e46368c97003231e415682b5000e348c01387290eaa00ac21a8473191a0184647402b8002009c394877f0046002c13c83790f0a1ab4156801918f209fc63282b5000e1b346ad90b5055e31d494e8c97191606bc2e68c990c820202013c0010046002c13c83790f0a1ab4156801918f209fc63282b5000e1b346ad90b5055e31d494e8c6d0436325c70d9165191a326421a81ae8017000464b8693003231e401280230886002c222802b04e2016463680270d9e00b474a82ad281e010c10c84df0a32495c62485e30bd20d7433440279926006463c8b7101ca009c77a402d8002006463c8023005609c463682d3088610ac216929d16e2039464b86cf0dae3b0439c83030c8232645fe82d918e900ae221842d003231e45b880e5192e3194143803700e61b3c760802a8033004c0118c9704ea31b413d8c65050200b436786d51d3a3a543a19165193200bc624835f190600647bc918718a100be2218b710a3a315c6498c95004e165403f402d805a008c1408b7101c6315a016c02304f631941408f8516e100ae011827118ca1a2c7058e4f02f231d2005c00100460de4349802b272e3144221851d0a32111472f800f192a10ac20486ad00161f8c2a08c8e805731e45b880e518922dc464981751dea1cb436780fd1d3a1e3462b40298026072a013c17d02f6315a011d40d0001007600e889d00434c6c000401d82d2007200fd0a300010076012896111a6442a00ad29d0001004e8488000800b067c4b8400385461d4c9e48ee506da0e540e6803900590006006805b00ca000c00e805d120e000c0008315058e0a3c1c08ed30736063c1e586ad0f71000e00181e700c60012001c057000600160028095263a007a002c001065a44bc0334003813a08e403a400180b60d04014803b0002012c02d8029246e0012000c04b0052016c11a8001007e08d41a0800524c24a0401183ed0bbe025a000c029000a016c001804b000204a488992612452199c01e83ed257200ca000c05b009604a488992290002199c1f6836b0992009a000c129000600a41a0822d0001004601a80a900ee00ba000c0010055000e0088003003a0a8c2d193c9206a0e5419e80150026031403883191119004e9e486330c5e1f9c0099012802b18cc15182c709b61d4c18f803900420232008c01d0022009400a8065800a1054025401785460e4419d833d2792168c25383950026005c04f8021014a085a010c0ab00421f8a00bc2a307220cf49e485a3094e0e54059942d1c52028c446401385460e4419e8395002e168a008c2a300ca19ec19e862300d20e540098011002f031404c942d012220ca009c2a30cf6187c82a8753202609bc7148317002619ec15186230166005c04f40698546019433d861f20aa188c9a7900b09fe3e5c03480110ea6404c1378013002f16cc90440118022005a032c2a30c4a40d447480c726920bdc44690130c420046227801080a70f740898166807f018c02d800d065a00fc0459311097e027201fd10b00b5009e01380a308f500ee042910a8067177c04e400da1d600cc04e800d004a005401d8074806704d43499319253a003401285870d26138c3c281870f221ab4215806b1fea339421a803f0272041c87c8033050e38a493b403fa122009434981870f0a1ab47fa940d086a138c6728587001a01ac21587911f8e4a7408e80b102a234546f1872f0cf6042c029846904ea4d24714908303ae0774041835701ce2d8c46c8203007d014e1438e0b17da319c057403b847206b2014c06300ba0094031806d005200540298235206e021c04e87df0075018e02b8025097e005202bc057013a009494f801480af007403a403ba53e01d201ac07d012202a200ec035003a015c0cc819d00c60ebc9a48f670075018e81a8035066a00541958057003a51a4945802d0ea5015e02b803500c600d42b58b4b00ca01bc00e9083179a19dc3df406580ca034c0fb8e17050a)) (q (ReplayFast.packedGroup 4 0x1c00f800f00662582007c00b003e25c4003811d00224d8c4c18019041634f4695800f00ae34fa008c00d02d2234a007c63f0b41001e8858025001e009c031801f12e2001c642800d0a62014c0254007801a01b48858025001e009c031801f002625c40038169262649b40148065283e012416682c70216073c01880230082186c0088e67220a00b2014c00d02d2442c036800f003e0094013806300524cac93691f306ae11141418f7a805300348858025001e009c031801f0026001c0368169014e15c46a34013801a25c40b4815518aa082c101802a800f0034012910b001e018c013806d055a05a4035830900d2019c0098035007a05546318b6f190e31ac87287190d923a543689165196e322400380390c61004e036806700d201ac012910b001e018c01382ad02d225c400982bf002e00346868c551726303c6838155006e036c87281b50e3a1b7c047401784160062009d10b004a25c4033806900da003c031932b055a05a4009800d00da019c16580a100d201ac012910b001e018c0138169002e055c0848356802f0094885800f00c6009c036932b055a321c62a8c6b18e6082c02e87888027003401381550086318c6438c5518d631cc2e680450b9e1e22007c00d00da00940b4800f00d60c24034806700b601643a98061015a) (q (ReplayFast.packedGroup 3 0x1e000802510f221bc94f88b0800b00940008879000600144588891001a22741f880070b9e22da003c007253e21ba003c02f085a170c0f4800b0d5a01c433c867d09de3b9c0238be300d202841664005800222ea001c001004a000c00e841510f1000e4318001804a00340038001024a05a44698005073600fc83c800d046a001c092811d00161ab40e9819d0e5a280411c8003124d00160068001000e0494016801f1cce0012000c983001a0044007807300c605a400388d30736007c4b88531023a05a400586ad1ab6074c0ce872d0b3a00242ba8525000210b4205897f00f2182400d4011803e005c4b8400f801a) (ReplayFast.packedGroup 1 0xa8021000200940a58007000a000c000802510f200243ee88808013001c00180550009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32266 : (runProg 6 (evenMask 217) (s32266,get4 s32266 0) p32266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z770,(R (R Z5778 u63 63) u127 127),Z770,Z770⟩,⟨Z1743,(R Z6907 u28 28),Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R (R Z7844 u108 108) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4825 u63 63) u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1013 84),(R Z6094 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1975 u118 118),(R (R Z7133 u28 28) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5045,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z6498,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7394 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨Z575,Z5415,Z575,Z575⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6755,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),(R Z7641 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4586 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5838,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6988 u108 108),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨Z290,Z4883,Z290,Z290⟩,⟨(R u117 Z1056 117),Z6178,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2013 71),Z7179,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3104⟩,⟨⟨Z452,Z5270,Z452,Z452⟩,⟨(R u84 Z1225 84),(R (R Z6562 u28 28) u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2235 107),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3500⟩,⟨⟨Z635,Z5570,Z635,Z635⟩,⟨(R u27 Z1558 27),(R Z6796 u28 28),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z7693 u28 28) u108 108),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4691 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R (R Z5867 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z7033 u108 108),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2885⟩,⟨⟨(R u7 Z317 7),Z4927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R Z6298 u80 80),Z1108,Z1108⟩,⟨Z2059,(R Z7223 u108 108),Z2059,Z2059⟩,Z3317⟩,⟨⟨Z479,Z5333,Z479,Z479⟩,⟨Z1288,(R Z6646 u116 116),Z1288,Z1288⟩,⟨Z2310,(R (R Z7486 u80 80) u116 116),Z2310,Z2310⟩,Z3632⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5640,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1639,(R (R Z6846 u28 28) u116 116),Z1639,Z1639⟩,⟨(R u121 Z2547 121),(R Z7742 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z6010,Z917,Z917⟩,⟨Z1931,(R Z7085 u28 28),Z1931,Z1931⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z338 7),Z4989,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z6374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R (R Z7288 u108 108) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u107 Z523 107),(R (R Z5381 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),Z6717,(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨(R u126 Z2380 126),(R Z7578 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3691⟩,⟨⟨(R u7 Z713 7),(R (R Z5742 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6889,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R (R Z7766 u28 28) u116 116),Z2613,Z2613⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4515,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z775,Z5786,Z775,Z775⟩,⟨(R u100 Z1750 100),Z6924,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2667,(R (R Z7851 u108 108) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4837 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6122,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z7144,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨(R u65 Z415 65),(R (R Z5050 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),Z6514,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2180,(R (R Z7407 u80 80) u108 108),Z2180,Z2180⟩,Z3445⟩,⟨⟨(R Z596 u108 108),Z5518,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1484,Z6763,Z1484,Z1484⟩,⟨(R u107 Z2434 107),(R Z7649 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4643,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z5844,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R Z6996 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2832⟩,⟨⟨(R Z294 u69 69),(R (R Z4888 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1067 117),(R Z6194 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),(R Z7193 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z459,(R (R Z5291 u63 63) u127 127),Z459,Z459⟩,⟨Z1232,Z6582,Z1232,Z1232⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7456 u80 80),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3506⟩,⟨⟨Z644,(R (R Z5580 u63 63) u127 127),Z644,Z644⟩,⟨(R Z1600 u91 91),Z6817,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7703 u116 116),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4707 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z5958,Z897,Z897⟩,⟨Z1893,Z7048,Z1893,Z1893⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z322 71),Z4939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6318 u80 80),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2067 100),(R Z7244 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3323⟩,⟨⟨Z483,Z5346,Z483,Z483⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6674 u108 108),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2325,(R Z7508 u108 108),Z2325,Z2325⟩,Z3641⟩,⟨⟨Z683,(R (R Z5646 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6854 u116 116),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2560,(R (R Z7750 u28 28) u108 108),Z2560,Z2560⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4777,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z6030,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7097 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z342 7),Z5016,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z6394 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z7299 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨Z546,Z5397,Z546,Z546⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),Z6731,(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R u126 Z2388 126),(R Z7590 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3725⟩,⟨⟨(R u7 Z720 7),Z5750,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6893,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2622,(R Z7787 u108 108),Z2622,Z2622⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4559,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z781,Z5823,Z781,Z781⟩,⟨(R u100 Z1754 100),(R Z6938 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z269,(R (R Z4858 u63 63) u127 127),Z269,Z269⟩,⟨Z1028,Z6138,Z1028,Z1028⟩,⟨(R u7 Z1992 7),(R Z7159 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z424 65),Z5198,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z6530,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2187,(R (R Z7419 u80 80) u108 108),Z2187,Z2187⟩,Z3470⟩,⟨⟨Z609,Z5545,Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6783 u28 28) u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,(R Z7663 u108 108),Z2454,Z2454⟩,Z3974⟩⟩,⟨⟨⟨Z35,Z4667,Z35,Z35⟩,⟨(R u65 Z856 65),(R (R Z5851 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z7007 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2852 117)⟩,⟨⟨(R Z298 u69 69),(R (R Z4893 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1079,Z6210,Z1079,Z1079⟩,⟨Z2038,(R Z7201 u80 80),Z2038,Z2038⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z467,Z5301,Z467,Z467⟩,⟨(R u57 Z1244 57),Z6610,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2255,(R Z7460 u80 80),Z2255,Z2255⟩,Z3545⟩,⟨⟨(R Z650 u69 69),Z5614,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6821,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7723 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4730 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),Z5978,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1905 117),Z7063,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2924⟩,⟨⟨(R u71 Z330 71),Z4950,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z6334 u80 80) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z7258,Z2071,Z2071⟩,Z3352⟩,⟨⟨Z487,(R (R Z5351 u63 63) u127 127),Z487,Z487⟩,⟨Z1328,(R Z6690 u108 108),Z1328,Z1328⟩,⟨Z2336,(R (R Z7529 u28 28) u116 116),Z2336,Z2336⟩,Z3647⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5716 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z6879 u108 108) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7754 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4234⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4793,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z998 84),Z6046,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,(R Z7108 u28 28),Z1954,Z1954⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z363 71),Z5031,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z6414,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z7343 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨Z551,(R (R Z5402 u63 63) u127 127),Z551,Z551⟩,⟨(R u84 Z1435 84),Z6743,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2394 126),(R Z7594 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3732⟩,⟨⟨(R u71 Z742 71),Z5768,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z6897 u108 108),Z1729,Z1729⟩,⟨Z2651,(R Z7793 u108 108),Z2651,Z2651⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5831 u63 63) u127 127),Z811,Z811⟩,⟨Z1765,Z6965,Z1765,Z1765⟩,(R u117 Z2761 117)⟩,⟨⟨Z285,Z4865,Z285,Z285⟩,⟨(R Z1049 u53 53),(R Z6154 u108 108),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z7166,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z431 65),Z5233,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R Z6546 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2230 107),(R (R Z7440 u80 80) u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3488⟩,⟨⟨Z628,(R (R Z5550 u63 63) u127 127),Z628,Z628⟩,⟨(R Z1499 u125 125),(R (R Z6791 u80 80) u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,(R Z7684 u108 108),Z2472,Z2472⟩,Z3997⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,Z5860,Z882,Z882⟩,⟨(R u100 Z1857 100),(R Z7023 u108 108),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z310 7),Z4901,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6234 u80 80),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u36 36),(R Z7211 u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3304 126)⟩,⟨⟨Z473,(R (R Z5306 u63 63) u127 127),Z473,Z473⟩,⟨(R u121 Z1271 121),Z6626,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2266 u36 36) u43 43),(R (R Z7479 u80 80) u108 108),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3550⟩,⟨⟨Z654,Z5635,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6839 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7735 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4744,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z5994,Z907,Z907⟩,⟨(R Z1919 u69 69),(R (R Z7078 u80 80) u108 108),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2928 u118 118)⟩,⟨⟨Z334,(R (R Z4978 u63 63) u127 127),Z334,Z334⟩,⟨(R u7 Z1141 7),Z6358,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2075 100),(R Z7276 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3359⟩,⟨⟨Z491,Z5376,Z491,Z491⟩,⟨(R Z1340 u94 94),(R Z6710 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2345 u125 125),(R Z7557 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3663⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5737 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),Z6885,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7759 u28 28) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4259⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4798 u63 63) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1004 84),Z6066,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1965,Z7123,Z1965,Z1965⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),Z5040,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z6462,Z1182,Z1182⟩,⟨Z2140,(R (R Z7358 u28 28) u108 108),Z2140,Z2140⟩,Z3420⟩,⟨⟨Z559,(R (R Z5407 u63 63) u127 127),Z559,Z559⟩,⟨(R u84 Z1440 84),Z6751,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2423 u43 43),(R Z7629 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R (R Z5773 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1738 u36 36),(R Z6902 u80 80),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2657,(R Z7829 u108 108),Z2657,Z2657⟩,Z4441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4463,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z771,Z5780,Z771,Z771⟩,⟨Z1744,(R Z6913 u108 108),Z1744,Z1744⟩,⟨(R Z2662 u116 116),(R Z7845 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4832,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z6102,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u118 118),Z7140,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z395 1),(R (R Z5046 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1205 u20 20),Z6502,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7395 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3430⟩,⟨⟨Z580,(R (R Z5416 u63 63) u127 127),Z580,Z580⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6759,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R Z7645 u28 28),Z2429,Z2429⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4587 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5840,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z6992 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨Z291,Z4884,Z291,Z291⟩,⟨(R u117 Z1058 117),Z6182,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2016 71),(R Z7189 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z453,Z5274,Z453,Z453⟩,⟨(R u84 Z1226 84),(R Z6566 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z7450 u28 28) u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3501⟩,⟨⟨Z637,(R (R Z5571 u63 63) u127 127),Z637,Z637⟩,⟨(R Z1577 u63 63),(R Z6808 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2482,(R Z7694 u28 28),Z2482,Z2482⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4698,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R (R Z5868 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7034 u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,Z2888⟩,⟨⟨(R u71 Z319 71),Z4934,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z6306 u80 80),Z1114,Z1114⟩,⟨(R u100 Z2061 100),Z7227,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3318⟩,⟨⟨Z480,Z5337,Z480,Z480⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6658 u108 108),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7488 u80 80) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5641,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1641,(R Z6847 u28 28),Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z7743 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4750 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z935 27),(R Z6014 u108 108),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1937,Z7086,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4990 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z6378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7289 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3380⟩,⟨⟨(R u107 Z526 107),Z5391,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z6719,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u126 Z2382 126),(R Z7584 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3692⟩,⟨⟨(R u7 Z714 7),Z5744,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z6890,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2617,(R Z7767 u28 28),Z2617,Z2617⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4523,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,(R (R Z5787 u63 63) u127 127),Z777,Z777⟩,⟨(R u100 Z1751 100),(R Z6928 u108 108),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2668⟩,⟨⟨Z247,Z4852,Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),Z6126,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z7147,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),Z5054,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z6518 u108 108),Z1210,Z1210⟩,⟨(R Z2183 u108 108),(R (R Z7413 u28 28) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3446⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5519,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1485,(R Z6764 u80 80),Z1485,Z1485⟩,⟨(R u107 Z2438 107),(R (R Z7650 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4647 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5845,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R (R Z6997 u28 28) u108 108),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R (R Z2847 u53 53) u63 63)⟩,⟨⟨(R Z295 u69 69),Z4889,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1070 u69 69),Z6198,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),(R Z7197 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z461,Z5292,Z461,Z461⟩,⟨Z1235,(R Z6586 u108 108),Z1235,Z1235⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z7457 u80 80) u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3517⟩,⟨⟨(R Z646 u69 69),(R (R Z5585 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6818,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7704,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,Z5962,Z899,Z899⟩,⟨(R Z1894 u53 53),(R Z7049 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2912⟩,⟨⟨(R u71 Z327 71),Z4946,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6322 u80 80),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2068 100),(R Z7248 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3326⟩,⟨⟨Z484,Z5347,Z484,Z484⟩,⟨Z1316,Z6678,Z1316,Z1316⟩,⟨Z2330,(R Z7518 u108 108),Z2330,Z2330⟩,Z3642⟩,⟨⟨Z685,(R (R Z5652 u63 63) u127 127),Z685,Z685⟩,⟨(R (R Z1656 u80 80) u94 94),Z6855,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2564,(R Z7751 u28 28),Z2564,Z2564⟩,Z4214⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),Z6034,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7098,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z343 7),Z5018,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z6398,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7303 u80 80) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3386⟩,⟨⟨Z547,Z5398,Z547,Z547⟩,⟨(R u84 Z1431 84),(R Z6733 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2390 126),(R Z7591 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3726⟩,⟨⟨(R u7 Z722 7),(R (R Z5751 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6894,Z1706,Z1706⟩,⟨Z2623,Z7788,Z2623,Z2623⟩,(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,Z5825,Z782,Z782⟩,⟨Z1756,(R (R Z6942 u80 80) u108 108),Z1756,Z1756⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z270,Z4861,Z270,Z270⟩,⟨Z1044,Z6142,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z7163 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z427 65),Z5205,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z6534 u28 28),Z1217,Z1217⟩,⟨(R Z2188 u108 108),(R (R Z7421 u80 80) u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3471⟩,⟨⟨Z620,Z5546,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6784 u80 80),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2459,(R Z7669 u108 108),Z2459,Z2459⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4670 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R (R Z5852 u63 63) u127 127),Z859,Z859⟩,⟨(R u100 Z1845 100),(R Z7012 u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z304 7),Z4895,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z6214,Z1082,Z1082⟩,⟨Z2044,Z7203,Z2044,Z2044⟩,(R u126 Z3301 126)⟩,⟨⟨Z469,(R (R Z5302 u63 63) u127 127),Z469,Z469⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6614 u108 108),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2258,(R (R Z7470 u80 80) u108 108),Z2258,Z2258⟩,Z3546⟩,⟨⟨(R Z651 u69 69),Z5615,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6825 u108 108),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,(R (R Z7728 u108 108) u116 116),Z2507,Z2507⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4731 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z5982,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u117 Z1909 117),(R (R Z7072 u28 28) u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨(R u71 Z331 71),(R (R Z4951 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z6338 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,(R Z7261 u108 108),Z2072,Z2072⟩,Z3353⟩,⟨⟨Z488,Z5370,Z488,Z488⟩,⟨(R Z1336 u94 94),(R (R Z6694 u108 108) u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2339,(R Z7535 u108 108),Z2339,Z2339⟩,Z3649⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5731 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z6880 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7755 u28 28) u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4243⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4794,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z6054,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,Z7109,Z1957,Z1957⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z364 71),Z5036,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z6434 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z7349 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨Z553,Z5403,Z553,Z553⟩,⟨(R u84 Z1437 84),(R Z6744 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2396,(R (R Z7595 u28 28) u116 116),Z2396,Z2396⟩,Z3750⟩,⟨⟨(R u71 Z745 71),Z5769,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),Z6898,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2652,(R Z7814 u108 108),Z2652,Z2652⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5835,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6972 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u117 Z2764 117)⟩,⟨⟨Z287,Z4866,Z287,Z287⟩,⟨Z1051,(R Z6162 u116 116),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R (R Z7168 u108 108) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z436,(R (R Z5234 u63 63) u127 127),Z436,Z436⟩,⟨Z1222,(R Z6550 u28 28),Z1222,Z1222⟩,⟨(R u107 Z2232 107),(R (R Z7444 u28 28) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3489⟩,⟨⟨Z629,Z5566,Z629,Z629⟩,⟨Z1553,(R Z6792 u80 80),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7688 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3999⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4683,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R (R Z5861 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z7025 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z4902 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6258,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2056 u36 36),(R Z7217 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 Z3305 126)⟩,⟨⟨Z476,Z5310,Z476,Z476⟩,⟨(R u121 Z1279 121),Z6630,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R Z7481 u80 80) u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3551⟩,⟨⟨Z657,Z5636,Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6843 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4083⟩⟩,⟨⟨⟨Z88,Z4745,Z88,Z88⟩,⟨Z909,Z5998,Z909,Z909⟩,⟨Z1924,(R (R Z7080 u80 80) u116 116),Z1924,Z1924⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨(R u7 Z335 7),Z4985,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z6362 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,Z7277,Z2076,Z2076⟩,Z3372⟩,⟨⟨Z492,Z5377,Z492,Z492⟩,⟨(R u27 Z1352 27),Z6713,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2346 u125 125),(R Z7561 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3670⟩,⟨⟨Z705,Z5738,Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z6886 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7761 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4263⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4819,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),Z6074,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u118 118),(R Z7124 u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z386 u80 80),(R (R Z5041 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1184,(R Z6478 u108 108),Z1184,Z1184⟩,⟨Z2145,(R (R Z7360 u28 28) u116 116),Z2145,Z2145⟩,Z3422⟩,⟨⟨Z561,Z5409,Z561,Z561⟩,⟨(R Z1443 u91 91),Z6752,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2425 u63 63),(R Z7633 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),Z5774,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1739 100),Z6903,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2658,(R Z7833 u108 108),Z2658,Z2658⟩,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4466 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,Z5781,Z773,Z773⟩,⟨Z1746,Z6920,Z1746,Z1746⟩,⟨(R Z2663 u116 116),(R Z7846 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6110 u80 80),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R Z7141 u108 108),Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z396 1),Z5048,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1206,Z6506,Z1206,Z1206⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7401 u28 28) u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3441⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5417 u63 63) u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6760 u108 108),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2431,(R Z7647 u28 28),Z2431,Z2431⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4623,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5841,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),(R Z6993 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z292,Z4886,Z292,Z292⟩,⟨(R u117 Z1062 117),Z6186,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2018 71),(R Z7191 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3120 u108 108)⟩,⟨⟨Z456,Z5275,Z456,Z456⟩,⟨(R u84 Z1227 84),Z6570,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3503⟩,⟨⟨Z638,Z5575,Z638,Z638⟩,⟨Z1581,Z6811,Z1581,Z1581⟩,⟨Z2488,(R (R Z7695 u28 28) u116 116),Z2488,Z2488⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4702,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R (R Z5872 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z7038 u80 80),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2897⟩,⟨⟨(R u71 Z320 71),Z4935,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R (R Z6310 u28 28) u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2062 100),Z7229,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3319⟩,⟨⟨Z481,Z5338,Z481,Z481⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6666 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7491 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5642 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1650,Z6849,Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7745 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4191⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4768,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),(R Z6022 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7090,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z340 7),Z5010,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z6386 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨(R u107 Z532 107),Z5394,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z6720,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u126 Z2384 126),(R Z7588 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3694⟩,⟨⟨(R u7 Z716 7),Z5745,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z6891 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R (R Z7768 u28 28) u116 116),Z2619,Z2619⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,(R (R Z5788 u63 63) u127 127),Z779,Z779⟩,⟨(R u100 Z1752 100),(R (R Z6936 u28 28) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2671⟩,⟨⟨Z267,Z4853,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6130 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7153,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5055 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z6522,Z1212,Z1212⟩,⟨(R Z2185 u108 108),(R Z7414 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3449⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5535,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1487,(R Z6780 u80 80),Z1487,Z1487⟩,⟨(R u107 Z2440 107),(R Z7656 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z5846 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R (R Z6999 u28 28) u116 116),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R Z2848 u53 53)⟩,⟨⟨(R Z296 u69 69),Z4891,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1076,Z6202,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R Z7198 u80 80) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z462,Z5296,Z462,Z462⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6590,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u107 Z2241 107),(R Z7458 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3519⟩,⟨⟨(R Z647 u69 69),(R (R Z5586 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6819 u28 28),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2504 u80 80),(R Z7714 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4726 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z5970 u80 80),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1897 u53 53),(R Z7051 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2913⟩,⟨⟨(R u71 Z328 71),Z4947,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6326 u80 80),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2069 100),(R (R Z7253 u28 28) u108 108),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3328⟩,⟨⟨Z485,Z5349,Z485,Z485⟩,⟨Z1317,(R Z6682 u116 116),Z1317,Z1317⟩,⟨Z2332,(R Z7522 u28 28),Z2332,Z2332⟩,Z3644⟩,⟨⟨Z687,Z5710,Z687,Z687⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6865 u108 108),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2576,(R (R Z7752 u28 28) u116 116),Z2576,Z2576⟩,Z4227⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨(R Z969 u91 91),Z6038,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,Z7102,Z1951,Z1951⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z344 7),Z5019,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z6406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3388⟩,⟨⟨Z548,Z5400,Z548,Z548⟩,⟨Z1432,(R Z6738 u28 28),Z1432,Z1432⟩,⟨(R u126 Z2391 126),(R Z7592 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3727⟩,⟨⟨(R u7 Z723 7),(R (R Z5752 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6895,Z1712,Z1712⟩,⟨Z2630,(R Z7791 u108 108),Z2630,Z2630⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4567,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,Z5826,Z783,Z783⟩,⟨Z1757,(R Z6955 u108 108),Z1757,Z1757⟩,(R u117 Z2757 117)⟩,⟨⟨Z271,Z4862,Z271,Z271⟩,⟨(R Z1046 u53 53),Z6146,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z7164,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u65 Z428 65),Z5206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z6538 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2226 107),(R (R Z7424 u28 28) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3472⟩,⟨⟨Z621,Z5548,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6788 u80 80),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2461,(R Z7674 u108 108),Z2461,Z2461⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4671 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5855,Z864,Z864⟩,⟨(R u100 Z1848 100),Z7016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z305 7),Z4896,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z6218 u108 108),Z1088,Z1088⟩,⟨(R Z2052 u36 36),Z7204,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3302 126)⟩,⟨⟨Z470,Z5304,Z470,Z470⟩,⟨(R u121 Z1268 121),Z6618,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,(R (R Z7472 u80 80) u116 116),Z2261,Z2261⟩,Z3547⟩,⟨⟨Z652,(R (R Z5616 u63 63) u127 127),Z652,Z652⟩,⟨Z1606,(R Z6827 u116 116),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z7729 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4734,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z5986,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u117 Z1911 117),(R Z7073 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R u71 Z332 71),Z4972,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z6342 u80 80) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2073 100),Z7264,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3355⟩,⟨⟨Z489,Z5371,Z489,Z489⟩,⟨(R Z1337 u94 94),(R Z6698 u108 108),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2342 u125 125),(R Z7548 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3651⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5732,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z6881 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7756 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4246⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4796,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),Z6058,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1961,Z7113,Z1961,Z1961⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),Z5037,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z6442 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z7353 u28 28),Z2136,Z2136⟩,Z3415⟩,⟨⟨Z555,Z5405,Z555,Z555⟩,⟨(R u84 Z1438 84),(R Z6746 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R Z7596 u28 28),Z2401,Z2401⟩,Z3753⟩,⟨⟨(R u71 Z746 71),Z5771,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),(R Z6899 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2655,(R Z7819 u108 108),Z2655,Z2655⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z5836 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),Z6976,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨Z288,(R (R Z4867 u63 63) u127 127),Z288,Z288⟩,⟨(R u117 Z1053 117),Z6166,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),(R Z7169 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z440,(R (R Z5246 u63 63) u127 127),Z440,Z440⟩,⟨Z1223,(R (R Z6554 u28 28) u108 108),Z1223,Z1223⟩,⟨(R u107 Z2233 107),(R (R Z7445 u28 28) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3491⟩,⟨⟨Z631,Z5567,Z631,Z631⟩,⟨(R u27 Z1554 27),Z6794,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7689 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R (R Z5862 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7027 u108 108),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2878⟩,⟨⟨(R u7 Z315 7),(R (R Z4903 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z6286 u116 116),Z1103,Z1103⟩,⟨(R u100 Z2057 100),Z7218,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3306 126)⟩,⟨⟨Z477,(R (R Z5311 u63 63) u127 127),Z477,Z477⟩,⟨(R u121 Z1280 121),(R Z6638 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u36 36),(R (R (R Z7484 u80 80) u108 108) u116 116),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3606⟩,⟨⟨Z663,(R (R Z5637 u63 63) u127 127),Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z6844 u28 28) u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z7738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z6002,Z910,Z910⟩,⟨Z1925,Z7083,Z1925,Z1925⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z336 7),Z4986,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z6366,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2080,(R Z7279 u108 108),Z2080,Z2080⟩,Z3373⟩,⟨⟨Z493,Z5379,Z493,Z493⟩,⟨(R u27 Z1355 27),Z6715,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2347 u125 125),(R Z7563 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3689⟩,⟨⟨(R u7 Z707 7),Z5740,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z6887,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4274⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4821,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1008 84),Z6078,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u118 118),(R Z7128 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨Z1191,(R Z6486 u116 116),Z1191,Z1191⟩,⟨Z2151,(R Z7384 u108 108),Z2151,Z2151⟩,Z3424⟩,⟨⟨Z564,Z5410,Z564,Z564⟩,⟨Z1447,Z6753,Z1447,Z1447⟩,⟨(R (R Z2426 u43 43) u63 63),Z7635,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3795⟩,⟨⟨(R Z754 u80 80),Z5776,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1740 100),Z6905,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2659,(R Z7837 u108 108),Z2659,Z2659⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4467 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,(R (R Z5782 u63 63) u127 127),Z774,Z774⟩,⟨(R u100 Z1749 100),(R Z6922 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2664 u116 116),(R (R Z7849 u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4836,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6114,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z7143 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z6510,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,(R Z7402 u80 80),Z2171,Z2171⟩,Z3443⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5514,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6762 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),(R (R Z7648 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4627,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R Z5842 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6995 u28 28),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2825⟩,⟨⟨Z293,Z4887,Z293,Z293⟩,⟨(R u117 Z1064 117),Z6190,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),(R (R Z7192 u28 28) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z457,(R (R Z5276 u63 63) u127 127),Z457,Z457⟩,⟨Z1228,Z6574,Z1228,Z1228⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7454 u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3505⟩,⟨⟨Z641,(R (R Z5576 u63 63) u127 127),Z641,Z641⟩,⟨Z1582,(R Z6814 u108 108),Z1582,Z1582⟩,⟨(R Z2501 u108 108),(R Z7701 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4706 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z5954,Z895,Z895⟩,⟨Z1871,(R Z7043 u28 28),Z1871,Z1871⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),(R (R Z4936 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6314 u80 80),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2064,(R Z7234 u108 108),Z2064,Z2064⟩,Z3322⟩,⟨⟨Z482,(R (R Z5339 u63 63) u127 127),Z482,Z482⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6670,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7501,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3637⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5644,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6852 u108 108),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4774,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z6026,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7091 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),Z5015,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z6390,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z7298 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R Z540 u91 91),(R (R Z5396 u63 63) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),(R Z6721 u28 28),(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R u126 Z2386 126),(R Z7589 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R (R Z5746 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6892,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z7783 u108 108),Z2620,Z2620⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4551 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,Z5818,Z780,Z780⟩,⟨(R u100 Z1753 100),(R Z6937 u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2677⟩,⟨⟨Z268,Z4854,Z268,Z268⟩,⟨Z1023,Z6134,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z7158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5056 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z6526 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2186 u108 108),(R Z7418 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3469⟩,⟨⟨Z599,Z5540,Z599,Z599⟩,⟨Z1490,(R Z6781 u80 80),Z1490,Z1490⟩,⟨(R Z2451 u127 127),(R Z7658 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z5850,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),(R Z7005 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z297 u69 69),Z4892,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1077,Z6206,Z1077,Z1077⟩,⟨Z2030,(R (R Z7200 u80 80) u116 116),Z2030,Z2030⟩,(R u126 Z3205 126)⟩,⟨⟨Z466,(R (R Z5297 u63 63) u127 127),Z466,Z466⟩,⟨(R u57 Z1242 57),(R Z6594 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R (R Z7459 u80 80) u116 116),Z2254,Z2254⟩,Z3521⟩,⟨⟨(R Z649 u69 69),Z5606,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1603 u127 127),Z6820,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7719 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4727 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z5974,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1903 117),(R Z7058 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2914⟩,⟨⟨(R u71 Z329 71),Z4949,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z6330 u80 80),Z1129,Z1129⟩,⟨Z2070,(R (R Z7255 u28 28) u116 116),Z2070,Z2070⟩,Z3351⟩,⟨⟨Z486,Z5350,Z486,Z486⟩,⟨Z1322,Z6686,Z1322,Z1322⟩,⟨Z2334,(R (R Z7527 u28 28) u108 108),Z2334,Z2334⟩,Z3645⟩,⟨⟨Z696,Z5715,Z696,Z696⟩,⟨Z1659,Z6868,Z1659,Z1659⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7753 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4231⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4783 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z6042 u80 80),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1952,Z7107,Z1952,Z1952⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5020 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z6410 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7339 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3390⟩,⟨⟨Z550,Z5401,Z550,Z550⟩,⟨(R u84 Z1434 84),Z6739,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2393 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3729⟩,⟨⟨(R u7 Z725 7),(R (R Z5767 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z6896,Z1717,Z1717⟩,⟨Z2632,(R (R Z7792 u108 108) u116 116),Z2632,Z2632⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z784,(R (R Z5827 u63 63) u127 127),Z784,Z784⟩,⟨Z1763,(R Z6961 u28 28),Z1763,Z1763⟩,(R u117 Z2758 117)⟩,⟨⟨Z284,Z4863,Z284,Z284⟩,⟨(R Z1047 u53 53),Z6150,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),(R Z7165 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R u65 Z430 65),(R (R Z5207 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R Z6542 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2228 107),(R (R Z7430 u80 80) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3475⟩,⟨⟨Z625,Z5549,Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z6789 u80 80) u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,(R Z7678 u108 108),Z2463,Z2463⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R (R Z5856 u63 63) u127 127),Z869,Z869⟩,⟨(R u100 Z1851 100),(R Z7018 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z306 7),(R (R Z4897 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6226 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2053 u36 36),(R Z7205 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3303 126)⟩,⟨⟨Z472,Z5305,Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z6622 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2264 u36 36) u43 43),(R (R Z7475 u80 80) u108 108),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3548⟩,⟨⟨Z653,Z5632,Z653,Z653⟩,⟨Z1614,(R Z6835 u108 108),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R Z7734 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R Z5990 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1914 117),(R Z7077 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4976,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),Z6350,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2074 100),(R Z7274 u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3357⟩,⟨⟨Z490,(R (R Z5372 u63 63) u127 127),Z490,Z490⟩,⟨(R Z1339 u94 94),(R Z6702 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2344 u125 125),(R Z7553 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3661⟩,⟨⟨(R Z703 u94 94),Z5736,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1677 1),Z6884,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,(R (R Z7757 u28 28) u116 116),Z2596,Z2596⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4797,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z6062 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1963,(R Z7114 u108 108),Z1963,Z1963⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z367 71),Z5039,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z6458,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2138,(R Z7355 u28 28),Z2138,Z2138⟩,Z3417⟩,⟨⟨Z557,Z5406,Z557,Z557⟩,⟨Z1439,(R Z6749 u80 80),Z1439,Z1439⟩,⟨Z2403,(R Z7623 u108 108),Z2403,Z2403⟩,Z3754⟩,⟨⟨(R u71 Z748 71),Z5772,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u36 36),Z6900,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2656,(R Z7823 u108 108),Z2656,Z2656⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4583,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5837 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6978 u108 108),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z289,(R (R Z4882 u63 63) u127 127),Z289,Z289⟩,⟨Z1054,(R Z6174 u80 80),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z7173 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,(R (R Z5267 u63 63) u127 127),Z450,Z450⟩,⟨Z1224,(R Z6558 u28 28),Z1224,Z1224⟩,⟨(R u107 Z2234 107),(R (R Z7446 u28 28) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3498⟩,⟨⟨Z632,Z5569,Z632,Z632⟩,⟨Z1555,Z6795,Z1555,Z1555⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7690 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4690 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z5866,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z7032 u108 108) u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2884⟩,⟨⟨(R u7 Z316 7),Z4921,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R Z6294 u80 80),Z1105,Z1105⟩,⟨Z2058,Z7220,Z2058,Z2058⟩,(R Z3315 u127 127)⟩,⟨⟨Z478,(R (R Z5312 u63 63) u127 127),Z478,Z478⟩,⟨(R Z1282 u91 91),Z6642,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,(R (R Z7485 u80 80) u108 108),Z2295,Z2295⟩,Z3613⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5638,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1637,(R Z6845 u28 28),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7739 u28 28) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4748,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z6006,Z915,Z915⟩,⟨Z1928,Z7084,Z1928,Z1928⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z337 7),Z4988,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z6370,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z7283 u108 108),Z2083,Z2083⟩,Z3375⟩,⟨⟨(R Z515 u43 43),Z5380,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u27 Z1358 27),(R Z6716 u80 80),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2377 126),(R Z7568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3690⟩,⟨⟨(R u7 Z710 7),Z5741,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6888,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7765 u28 28) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4290⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4824,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1010 84),(R Z6086 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u118 118),(R Z7132 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z389 1),Z5044,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z6494 u28 28),Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7388 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z574,(R (R Z5411 u63 63) u127 127),Z574,Z574⟩,⟨Z1461,(R Z6754 u28 28),Z1461,Z1461⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7639 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3799⟩,⟨⟨Z768,Z5777,Z768,Z768⟩,⟨(R u100 Z1741 100),Z6906,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2660 u116 116),(R Z7839 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4459⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32266 ok32266)
