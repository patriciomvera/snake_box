import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 7969741119849947774998) (lf 57349)) (node (lf 123705863954589) (lf 837755296490422296) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369609413) (lf 1026915279752085548) (lf 15369609413) (lf 15369609413)) (node (lf 13355929156955920744490) (lf 1130507970409906202) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 9740061023700435124228) (lf 9328869400) (lf 1071984265401319456) (lf 9740061023700435124228)) (node (lf 1400875) (lf 123151745499160) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 864791191127326774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991351) (lf 1130534361642156102) (lf 991351) (lf 991351))) (node (node (lf 10805715081) (lf 837764092583575559) (lf 1071975470918910040) (lf 10805715081)) (node (lf 12282388627) (lf 9150503880653881835548) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 1026926274868363328) (lf 5839151175) (lf 5839151175)) (node (lf 3227913) (lf 7969759126551875895304) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 105559156588551) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592287) (lf 1026932871938015272) (lf 4362592287) (lf 4362592287)) (node (lf 6778806339) (lf 138001997799494) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 7453340366678639755276) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204357) (lf 3457393) (lf 1044943975268007958) (lf 1204357)) (node (lf 11208532131) (lf 94561490010136) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 918836583665713204) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 1130522264463933472) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 837755301926486044) (lf 7969849213937586257956) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 918820090991149084) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465223) (lf 1116992771199811638) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 5534689829625983565832) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 1071984269159415896) (lf 12013723795)) (node (lf 101717107957911) (lf 94561490010152) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 1026932871938129996) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 8781587002582412951560) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521691) (lf 112159515033676) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592289) (lf 1035951066443415592) (lf 4362592289) (lf 4362592289)) (node (lf 107598678076771388835266596) (lf 138004279656456) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 8781325800401094754324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 828753601236353050) (lf 1409359877)) (node (lf 55528894308389) (lf 7113965592) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335753) (lf 112157300195380) (lf 14564335753) (lf 14564335753)) (node (lf 1958094) (lf 1130511269750145062) (lf 1958094) (lf 1958094))) (node (node (lf 385041) (lf 94560953106443) (lf 1071957877524906022) (lf 385041)) (node (lf 516143) (lf 864776894657495068) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 918836584605384762) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 6272568599774962565128) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 136347495333899) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 6040223784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 136347495645270) (lf 794715) (lf 794715)) (node (lf 3293467) (lf 1044916486805815308) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413228692) (lf 136347495612423) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033730115) (lf 819749695953223724) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 1130485979774369812) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 936849887495585812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 9060024344) (lf 882806692772347936) (lf 11074183301)) (node (lf 56628540203047) (lf 918839882200645656) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 1117015860944044084) (lf 113813212455107) (lf 113813212455107)) (node (lf 13651122103079349665842) (lf 138001461477438) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695903) (lf 123151745089543) (lf 972881985465417790) (lf 1695903)) (node (lf 368657) (lf 837755298638151708) (lf 368657) (lf 368657)) (node (lf 6107586627) (lf 1008908578226700346) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7674566185375712411656) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 102260353220619) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 102260621656104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510223393) (lf 125351439925338) (lf 6510223393) (lf 6510223393)) (node (lf 3408169) (lf 6125039685380314759180) (lf 3408169) (lf 3408169))) (node (node (lf 10805829783) (lf 1026943867054456839) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 8486367059599694495788) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 1130496975025029142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 7969687076654419230742) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548869) (lf 3424615) (lf 855785094336987158) (lf 548869)) (node (lf 123708011454621) (lf 85769020735512) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1008900881645305900) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1130517866014703642) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 7113736199) (lf 7674593222366639472676) (lf 106507)) (node (lf 90068884478223274941366282) (lf 136347495645208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 918834386655871030) (lf 130305886871693) (lf 130305886871693)) (node (lf 974951) (lf 1130534362313244752) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 864785690750451723) (lf 1071984267414585406) (lf 1204243)) (node (lf 29140480991253) (lf 1035913683047989276) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 972878683709308936) (lf 3178765) (lf 3178765))) (node (node (lf 87421711769747) (lf 1026926274868150279) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 6040502312) (lf 4228341807) (lf 4228341807)) (node (lf 7181459491) (lf 1130488177992351752) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 7969930265536739541004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3424627) (lf 7969930271034297679894) (lf 1204359)) (node (lf 11476983971) (lf 94564040146968) (lf 11476983971) (lf 11476983971)) (node (lf 15638077639) (lf 918839882200645684) (lf 15638077639) (lf 15638077639)) (node (lf 909415) (lf 1130496975964553252) (lf 909415) (lf 909415))) (node (node (lf 112710479126669) (lf 85767946993675) (lf 1044949473765752868) (lf 112710479126669)) (node (lf 130303739125925) (lf 1026906483658653724) (lf 130303739125925) (lf 130303739125925)) (node (lf 647243) (lf 9150593966940080570422) (lf 647243) (lf 647243)) (node (lf 141303956185305) (lf 6124985639985762959368) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 102263909990452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 918828887084204072) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586635) (lf 8412724216084984234060) (lf 6107586635) (lf 6107586635)) (node (lf 3326229) (lf 5682263784414951669772) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 9060434006) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691389089) (lf 125351439925288) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307766132901) (lf 1130485979237498892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 6125039689778361270292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 936849887898239002) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 918834384642424856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 972891882010476680) (lf 125351037157428) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 909393) (lf 1130522264866586662) (lf 909393) (lf 909393))) (node (node (lf 385055) (lf 100059182333963) (lf 7674755353052736733222) (lf 385055)) (node (lf 7449468971) (lf 1008892084880834588) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 102260621885498) (lf 14027448525) (lf 14027448525)) (node (lf 2105533) (lf 7969669054559328321544) (lf 2105533) (lf 2105533))) (node (node (lf 84022336846697872777953286) (lf 864791193073483830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513974) (lf 837769590141796392) (lf 16644513974) (lf 16644513974)) (node (lf 794655) (lf 1117015860944044118) (lf 794655) (lf 794655)) (node (lf 3178785) (lf 7231799293808627335180) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 123151745499143) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 819749697295401004) (lf 6644392003) (lf 6644392003)) (node (lf 128108608643239) (lf 1130494775867523092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260747) (lf 7674737328758622568468) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 94560952975371) (lf 127555698163744) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1026926274868150296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163810721930) (lf 7527109351664846848054) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 16846225592) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 125353386082344) (lf 127556503666756) (lf 2214731789)) (node (lf 532497) (lf 7527136358968959959068) (lf 532497) (lf 532497)) (node (lf 14564352197) (lf 918839882871832640) (lf 14564352197) (lf 14564352197)) (node (lf 3252619) (lf 6272631650169745866760) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 102263910252602) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 102261695397928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441489) (lf 136347495776346) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195179) (lf 1044925282898968588) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 123152416636939) (lf 12819095703) (lf 12819095703)) (node (lf 1459221259950268420) (lf 918828888023990316) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7010483406417541988374) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 127555698081814) (lf 286731)) (node (lf 8265006124671624773776) (lf 102258474024984) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736550504854511622) (lf 1035922479409578028) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 892973) (lf 1130493677161185312) (lf 892973) (lf 892973))) (node (node (lf 1155211) (lf 85770966990876) (lf 7969759141945038684196) (lf 1155211)) (node (lf 102266125508746) (lf 1035953265466703896) (lf 102266125508746) (lf 102266125508746)) (node (lf 130305886822541) (lf 1026920777310191670) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 5682227753418909384712) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1008900883591462956) (lf 1044949476047454278) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1026906483659063324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769369) (lf 1116998268758081600) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 7969849198544423469064) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 112159246434380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 7114244136) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130496974085505032) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 6124994653782087483412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1071984264730230806) (lf 1335435)) (node (lf 15235113123) (lf 1116987273641295896) (lf 15235113123) (lf 15235113123)) (node (lf 15637995657) (lf 1026926274868150324) (lf 15637995657) (lf 15637995657)) (node (lf 7449960551) (lf 1130512369127571492) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552835717) (lf 1026906486276390940) (lf 7674611237864660615206) (lf 112711552835717)) (node (lf 846771849111306380) (lf 6862963500321660567580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 909391) (lf 7527136375461634375738) (lf 909391) (lf 909391)) (node (lf 1153058410315186392) (lf 7674512142180183867400) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 29139004497941) (lf 5771788299) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 1026915279751708712) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869901) (lf 1026932872340865100) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 6272559594774731063308) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 123151745466379) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305118368) (lf 864785690750517292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1062977070778040484) (lf 1130494775330652172) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227973) (lf 6125057704176870785044) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 7453223284083444187168) (lf 4630814725)) (node (lf 125355869642914) (lf 1026920777309929496) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874766004360) (lf 123151745499188) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 958563) (lf 1130507971483648042) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 102263909990440) (lf 1044953871946547238) (lf 1187979)) (node (lf 3154485289) (lf 819740899860201500) (lf 3154485289) (lf 3154485289)) (node (lf 14027432081) (lf 102261695627322) (lf 14027432081) (lf 14027432081)) (node (lf 974911) (lf 6125012661583527231496) (lf 974911) (lf 974911))) (node (node (lf 100615985488019) (lf 100064886997046) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115755) (lf 100061598367784) (lf 34638576115755) (lf 34638576115755)) (node (lf 745503) (lf 126450951569494) (lf 745503) (lf 745503)) (node (lf 3195173) (lf 6051225687487578062860) (lf 3195173) (lf 3195173))) (node (node (lf 270367) (lf 125351037190155) (lf 270367) (lf 270367)) (node (lf 15235326147) (lf 837764094731173932) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 1130512368053829652) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 1044949472692011028) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 100064886702104) (lf 7969885240535582031904) (lf 581639)) (node (lf 1035927981061849222) (lf 1026932871938015256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140427) (lf 8486340043499488362550) (lf 51132727140427) (lf 51132727140427)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 139273) (lf 9060565032) (lf 972886383511928902) (lf 139273)) (node (lf 3959857203) (lf 8412580074508629049372) (lf 3959857203) (lf 3959857203)) (node (lf 14497235140) (lf 918839884214009920) (lf 14497235140) (lf 14497235140)) (node (lf 3350935) (lf 7969732104954111623176) (lf 3350935) (lf 3350935))) (node (node (lf 10330320810210796666888) (lf 1026922976333217799) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953559213) (lf 105559156588584) (lf 12953559213) (lf 12953559213)) (node (lf 140752589619408) (lf 1117015860944126048) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375405) (lf 7010528436916257636364) (lf 3375405) (lf 3375405))) (node (node (lf 53328528777241) (lf 126453166194790) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931139) (lf 9150503889449974857772) (lf 13758931139) (lf 13758931139)) (node (lf 16712016101) (lf 138004279771158) (lf 16712016101) (lf 16712016101)) (node (lf 3277149) (lf 8781370837496880168982) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 7453367393773962166294) (lf 548899)) (node (lf 2617548835) (lf 123151745089560) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 100061329932340) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 1130507970812559392) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 85770967089180) (lf 936849888569327652) (lf 1155085)) (node (lf 3020251173) (lf 774704900767809564) (lf 3020251173) (lf 3020251173)) (node (lf 1062962225558880396) (lf 1008906378532306998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781943) (lf 6272523563778688778248) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1035922481355735084) (lf 7969930299621600002122) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1008892085552283676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248956297240) (lf 1035940071327055948) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3244303) (lf 1044943974328483848) (lf 3244303) (lf 3244303))) (node (node (lf 837756402512576650) (lf 1008918476045942860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565935583390) (lf 126450683035688) (lf 105565935583390) (lf 105565935583390)) (node (lf 55531981545509) (lf 1130512367248523272) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 7453160227091591118868) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7674566195271317061658) (lf 1597603)) (node (lf 55528088969251) (lf 5771788312) (lf 55528088969251) (lf 55528088969251)) (node (lf 15638143173) (lf 112156226453556) (lf 15638143173) (lf 15638143173)) (node (lf 7449927727) (lf 1130496976098770982) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 1116978477548142603) (lf 909828290939273254) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 8412580091001303466042) (lf 13893198023) (lf 13893198023)) (node (lf 1153058409375531192) (lf 5682272789415183171592) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10182836931262867980292) (lf 123154362794036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 100059182432296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 123151745499222) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 7305577262904345001996) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638229) (lf 126450683002891) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 1008900880973856812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 1130512367516958732) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7969741118750436147220) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 828753601639006240) (lf 13221568645)) (node (lf 125355869642884) (lf 102260353220632) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 136347495645236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1130517867088445482) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 112159246352424) (lf 972878685991010346) (lf 1302667)) (node (lf 4362444841) (lf 819740901202378780) (lf 4362444841) (lf 4362444841)) (node (lf 1728595) (lf 102261695660090) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 7969687068957837836296) (lf 17249018049) (lf 17249018049))) (node (node (lf 100066162565254) (lf 100064887128118) (lf 100066162565254) (lf 100066162565254)) (node (lf 1414164371814629402) (lf 100062672109608) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510321753) (lf 1035951066443415642) (lf 6510321753) (lf 6510321753)) (node (lf 3227943) (lf 7010456379322219577356) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 9329000538) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 864785692227010604) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1130488178931875862) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260753) (lf 6125012669280108625942) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 9060401176) (lf 1044949473497317408) (lf 1630343)) (node (lf 22542605918217) (lf 125351037157400) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 864791190053584950) (lf 51132727140421) (lf 51132727140421)) (node (lf 991349) (lf 1130534361507938372) (lf 991349) (lf 991349))) (node (node (lf 663569) (lf 94561490010119) (lf 127556906319946) (lf 663569)) (node (lf 3691405347) (lf 918820091930968092) (lf 3691405347) (lf 3691405347)) (node (lf 14497120404) (lf 1026926274868330560) (lf 14497120404) (lf 14497120404)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 1116994970222805003) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 1116998268757737512) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214162190496) (lf 137998776573974) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3260721) (lf 1044928581433901068) (lf 3260721) (lf 3260721))) (node (node (lf 87046200935750735069642768) (lf 85764591550488) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931077) (lf 1035922479141011500) (lf 13758931077) (lf 13758931077)) (node (lf 58830516477995) (lf 1130494776270176282) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 7969732112650693017622) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 1044926383081701398) (lf 90117)) (node (lf 123708011454623) (lf 85767678558232) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931077) (lf 94565114265644) (lf 13758931077) (lf 13758931077)) (node (lf 1941613) (lf 1130511268944838682) (lf 1941613) (lf 1941613))) (node (node (lf 9740061028098951421958) (lf 125353386082328) (lf 828753601907441700) (lf 9740061028098951421958)) (node (lf 58827831877675) (lf 125351037190168) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 918834385313693750) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 837764097751072812) (lf 130857454469230) (lf 14026940553)) (node (lf 12550824099) (lf 85767947468828) (lf 12550824099) (lf 12550824099)) (node (lf 5839151127) (lf 1035933474257322048) (lf 5839151127) (lf 5839151127)) (node (lf 3260681) (lf 855785093397463048) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 105559156588555) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1035940071326973992) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806307) (lf 1130480481410842632) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 7453376395475658784780) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335429) (lf 3482023) (lf 8781541974282720559126) (lf 1335429)) (node (lf 11476967587) (lf 864785690750451736) (lf 11476967587) (lf 11476967587)) (node (lf 15637995717) (lf 102260621656116) (lf 15637995717) (lf 15637995717)) (node (lf 7449960551) (lf 138004279853088) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017446539126980612) (lf 918820090991050759) (lf 7969876235535350530084) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 85767678656540) (lf 3020201997) (lf 3020201997)) (node (lf 663631) (lf 8412724203990356328502) (lf 663631) (lf 663631)) (node (lf 1693419988264583256) (lf 5682263782215928414216) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 819749693805658152) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869899) (lf 1035940071327088716) (lf 6241869899) (lf 6241869899)) (node (lf 3195157) (lf 8781623031379431981064) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1117004865827602443) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 123152416636968) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604257418382180388) (lf 1130534357481406472) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375425) (lf 6051225691885624573972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 7969741122048971030554) (lf 2483101701)) (node (lf 55528894341157) (lf 136347495333912) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077577) (lf 1117004865827602484) (lf 15638077577) (lf 15638077577)) (node (lf 16040902862) (lf 1130512369261789222) (lf 16040902862) (lf 16040902862))) (node (node (lf 253963) (lf 9060122664) (lf 1044939578295173158) (lf 253963)) (node (lf 909359) (lf 918820090991247388) (lf 909359) (lf 909359)) (node (lf 6510223439) (lf 8265060181606887161914) (lf 6510223439) (lf 6510223439)) (node (lf 2056429) (lf 828744803935240200) (lf 2056429) (lf 2056429))) (node (node (lf 30238650343447) (lf 837769595309211702) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 123151745187880) (lf 136902151184567) (lf 136902151184567)) (node (lf 794711) (lf 1026943867054456918) (lf 794711) (lf 794711)) (node (lf 3440925) (lf 8781316788803793485836) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228684) (lf 136348502523990) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5570601027) (lf 819749696221659180) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219110) (lf 1130488178797658132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 972878684514615316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 2684551179) (lf 891813892027105312) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 105558888153112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 125351439925300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 138001998348358) (lf 2056439) (lf 2056439))) (node (node (lf 927828394321723526) (lf 123154362794024) (lf 1071961177267748926) (lf 927828394321723526)) (node (lf 4362412049) (lf 8264979100320919928860) (lf 4362412049) (lf 4362412049)) (node (lf 6107586579) (lf 9150593969139103825978) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 7969714090555602108424) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 102263910219834) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029082) (lf 1008908577555300392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 1117018059967332442) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457321) (lf 7453205258689818394636) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 1459208065340948484) (lf 864785693569187884) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 8781695141208057757862) (lf 138001058545686) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342681) (lf 1044919786011836438) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 909828289865531414) (lf 286727)) (node (lf 864779649745649808) (lf 94560953106456) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027664488512300269574) (lf 9150593961442522431532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742765) (lf 1130522264061280282) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 7113736203) (lf 7969741127546529169444) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1026943867054456856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 9150503894947532996662) (lf 130306155323589) (lf 130306155323589)) (node (lf 974935) (lf 1130534362850115672) (lf 974935) (lf 974935))) (node (node (lf 1543675923) (lf 94567328825388) (lf 7969930296323065118788) (lf 1543675923)) (node (lf 1387172460461703204) (lf 85769021210652) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769431) (lf 8486511185782886891584) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 127555697967112) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 1035933476472012864) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 123151745466408) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 1130491476527284232) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 5682272796012252938260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3473779) (lf 8781587010278994346006) (lf 1335431)) (node (lf 12013854883) (lf 1008900880973791256) (lf 12013854883) (lf 12013854883)) (node (lf 14027382921) (lf 105558888153140) (lf 14027382921) (lf 14027382921)) (node (lf 7449927759) (lf 138001058660388) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552868493) (lf 85771235835932) (lf 8781587017975575740452) (lf 112711552868493)) (node (lf 130303739125901) (lf 85769020833820) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 1026920777712959542) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 6272559592575707807752) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 105562176487476) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 94563771711528) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107521051) (lf 8486511192379956658252) (lf 6107521051) (lf 6107521051)) (node (lf 3162391) (lf 5903624713299868942348) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875818004) (lf 6040502283) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197744825) (lf 126450951569448) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474179749) (lf 1130488178260787212) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 972878684917268506) (lf 4630618117)) (node (lf 125905692565667) (lf 100061329932312) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476048404616) (lf 126450683002932) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 893009) (lf 138004279902246) (lf 893009) (lf 893009))) (node (node (lf 647199) (lf 102258474024967) (lf 7969930279830390702118) (lf 647199)) (node (lf 4228243495) (lf 1026906483658752028) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 1008908577555529786) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941693) (lf 1044917586049024008) (lf 1941693) (lf 1941693))) (node (node (lf 84023517438318590189256710) (lf 864791188308672523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136352328261814) (lf 864791188308672552) (lf 136352328261814) (lf 136352328261814)) (node (lf 745559) (lf 1035953265466703958) (lf 745559) (lf 745559)) (node (lf 3211553) (lf 7453160222693544607756) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 123151745499147) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 7084387488397454164012) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 1130496974890811412) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293515) (lf 7674755343157132083220) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 94567328481304) (lf 1044939577892519968) (lf 73735)) (node (lf 127005875298467) (lf 105560230330392) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263322349706) (lf 837769592020877366) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 138004682702958) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 126452897726504) (lf 1071964475802632260) (lf 139277)) (node (lf 11215908652483279650832) (lf 864776896133988380) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14564352149) (lf 918839883140268096) (lf 14564352149) (lf 14564352149)) (node (lf 3260675) (lf 828752500516749320) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233365) (lf 1008908577555300359) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559227) (lf 1116994970222805032) (lf 12953559227) (lf 12953559227)) (node (lf 123709622460577) (lf 8486529217773582450784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244331) (lf 828753600296828940) (lf 3244331) (lf 3244331))) (node (node (lf 855771900802187414) (lf 123154631311456) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13758931139) (lf 8265060173910305767468) (lf 13758931139) (lf 13758931139)) (node (lf 136904835916005) (lf 1130514567211335702) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473755) (lf 7674566193072293806102) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 1071957876451164182) (lf 548875)) (node (lf 1008911880453079184) (lf 105557411561496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 1116987273641803820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 1130494776672829472) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 85771235426332) (lf 1044928583044513828) (lf 1269899)) (node (lf 837764100167843978) (lf 125351439925272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062963875027697860) (lf 1035927976699150390) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986667575) (lf 5903588682303826657288) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 1008900880973791243) (lf 1044953874094030918) (lf 3422773267)) (node (lf 1499191) (lf 85769021243420) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977304) (lf 112156226535500) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3326221) (lf 1044939576281907208) (lf 3326221) (lf 3326221))) (node (node (lf 711654513434574986) (lf 112156226453511) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911309471) (lf 136347495612456) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 138001058430984) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 6272568606372032331796) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3408249) (lf 6051252716781923729434) (lf 1597579)) (node (lf 8338730055520019054755) (lf 102258474123288) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335813) (lf 1035933474257109044) (lf 14564335813) (lf 14564335813)) (node (lf 61030076833839) (lf 1130514568150859812) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552966797) (lf 1035913685531148316) (lf 855785095410728998) (lf 112711552966797)) (node (lf 1062952877763674276) (lf 7527046286976412385308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448523) (lf 864793388808405050) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315186360) (lf 7969660047360073564168) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29139004465157) (lf 9328836660) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 1035922479140667432) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 9150611993433217990732) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 828743704692031500) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 123154631229526) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231151800) (lf 918828887084269612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1044961022799544484) (lf 1130496974353940492) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3293509) (lf 7010501419716539875348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 7674584212968361459744) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1035927976698888216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 125351037190196) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 1130511270018580522) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 105562176487464) (lf 8781623047872106397734) (lf 1187975)) (node (lf 4362461225) (lf 819740900128636956) (lf 4362461225) (lf 4362461225)) (node (lf 123709085556881) (lf 1116994970223034426) (lf 123709085556881) (lf 123709085556881)) (node (lf 909375) (lf 7010456377123196321800) (lf 909375) (lf 909375))) (node (node (lf 819742003734659206) (lf 1008906381149601846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 1008906378532012072) (lf 34638576050203) (lf 34638576050203)) (node (lf 712783) (lf 1117019159478976598) (lf 712783) (lf 712783)) (node (lf 3227941) (lf 6125012663782550487052) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 125353654517850) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8264979109117012951084) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1130514567077117972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 8781623037976501747732) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 102263909990424) (lf 7674755349754201849888) (lf 1122439)) (node (lf 126456052375686) (lf 112157300195352) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921869) (lf 837769593363054646) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 1130517868430622782) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 9329000488) (lf 127556637884486) (lf 5435957257)) (node (lf 3557187619) (lf 864776897476165660) (lf 3557187619) (lf 3557187619)) (node (lf 14497235092) (lf 9150503900445091135552) (lf 14497235092) (lf 14497235092)) (node (lf 3416479) (lf 1044925282630533128) (lf 3416479) (lf 3416479))) (node (node (lf 10330573015638421454868) (lf 1035930178205564986) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953559197) (lf 1008911876090232872) (lf 12953559197) (lf 12953559197)) (node (lf 123709555343520) (lf 1035953265735155812) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178801) (lf 7305676342096147333132) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 1117019160485757030) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 94564040491052) (lf 15369543875) (lf 15369543875)) (node (lf 136355080093924) (lf 1130534358420930582) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277151) (lf 6125057705276382412822) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7674728322658879438870) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 125351036780568) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 100061598367796) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676909) (lf 1130512368859136032) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 85771235524636) (lf 972878685588357156) (lf 24740957921293)) (node (lf 3020251149) (lf 85765396955164) (lf 3020251149) (lf 3020251149)) (node (lf 1062963875027648652) (lf 1026920777310224438) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136356019617974) (lf 7231754255613330292744) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013707411) (lf 1035922481624170540) (lf 1044953874765119568) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 9150593952646429409308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843417) (lf 112157300277324) (lf 1843417) (lf 1843417)) (node (lf 3260687) (lf 7674755336560062316552) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 1026932871938015239) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 7114276904) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134604257418382426180) (lf 1130514566271811592) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 7674521155976508391444) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 6272631660065350516762) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 6040223768) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564237449) (lf 1008918473160097844) (lf 14564237449) (lf 14564237449)) (node (lf 16040902862) (lf 101166210785318) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046286980976582794) (lf 1116978478823964700) (lf 936849888703545382) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 8412490002516081475612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 8486367067296275890234) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 5903633718300100444168) (lf 2056379) (lf 2056379))) (node (node (lf 10537312403) (lf 123154631229492) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 105557411659816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839366271999406604316) (lf 125351037190230) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3195163) (lf 7453151215494289850380) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 126453166162006) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620096901280) (lf 94565113954348) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 56631493189671) (lf 1130514566540247052) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 1044926382947483668) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 7674593220167616217120) (lf 10000375941)) (node (lf 1368103) (lf 102260621656088) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1026943867054456884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1130522265135022122) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 112155286634507) (lf 127555698245674) (lf 1695883)) (node (lf 3020234769) (lf 9150404801462079504412) (lf 3020234769) (lf 3020234769)) (node (lf 6107619411) (lf 1116994970223067194) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 6051252706886319079432) (lf 17248821441) (lf 17248821441))) (node (node (lf 819742003734659206) (lf 1116992772206690358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814563866) (lf 1116992771199516712) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510321745) (lf 123152416637018) (lf 6510321745) (lf 6510321745)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711))) (node (node (lf 253975) (lf 136347495645191) (lf 253975) (lf 253975)) (node (lf 15235375299) (lf 864785692495446060) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1130491477466808342) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 828747003898052630) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 9328836632) (lf 8781587015776552484896) (lf 1122313)) (node (lf 2751782921) (lf 126450683002904) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 8265006136212335362102) (lf 59928820162629) (lf 59928820162629)) (node (lf 958565) (lf 1130514570432561222) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 94567060111404) (lf 972891881070067792) (lf 9731940489)) (node (lf 3691405331) (lf 8265060165114212745244) (lf 3691405331) (lf 3691405331)) (node (lf 5973401671) (lf 1035933474257289280) (lf 5973401671) (lf 5973401671)) (node (lf 3383707) (lf 7969741112153366380552) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 112155958018088) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 137999045009434) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 891813890684928012) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 774704900767711256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1876165) (lf 94565114232876) (lf 1876165) (lf 1876165)) (node (lf 13355938164705535475786) (lf 765696606900404250) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375461) (lf 1044925283570057238) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 828755799991205910) (lf 155653)) (node (lf 106113677893777) (lf 85767946993688) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311429) (lf 1116987273641672748) (lf 125907840311429) (lf 125907840311429)) (node (lf 893035) (lf 1130512368456482842) (lf 893035) (lf 893035))) (node (node (lf 79174032212100) (lf 126452897726488) (lf 7010510435711887654948) (lf 79174032212100)) (node (lf 58827831894059) (lf 126450683035672) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 918834385582129206) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 1130534361910591562) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 837764092583575563) (lf 7969885257028256448574) (lf 14027071633)) (node (lf 12550824083) (lf 1008892084881113116) (lf 12550824083) (lf 12550824083)) (node (lf 7986667591) (lf 105560230543424) (lf 7986667591) (lf 7986667591)) (node (lf 3293449) (lf 891813890416492552) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 1008911878707740736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148511) (lf 112157300195368) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 1130484879457419272) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 1044946173620207628) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597573) (lf 3359091) (lf 7674755344256643710998) (lf 1597573)) (node (lf 12013838499) (lf 918828887084204056) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 1008908577555300404) (lf 13356277897) (lf 13356277897)) (node (lf 909419) (lf 1130534359092019232) (lf 909419) (lf 909419))) (node (node (lf 81000834017453136398098442) (lf 85767678558219) (lf 7969885242734605287460) (lf 81000834017453136398098442)) (node (lf 11068532857727317475340) (lf 85767947091996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 8486511180285328752694) (lf 7449747535) (lf 7449747535)) (node (lf 206716307144792) (lf 5903624711100845686792) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013756563) (lf 100064618266676) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 837764092583575592) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869851) (lf 112157300310092) (lf 6241869851) (lf 6241869851)) (node (lf 3227925) (lf 1071984263790706696) (lf 3227925) (lf 3227925))) (node (node (lf 51129237069845) (lf 1117004867103031372) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691421881) (lf 1117015860944044072) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307766132963) (lf 666609718516678668) (lf 130307766132963) (lf 130307766132963)) (node (lf 3408193) (lf 6125012668180596998164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 828755800259641370) (lf 4630585349)) (node (lf 55528894275589) (lf 837769590141796376) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638143113) (lf 6040502324) (lf 15638143113) (lf 15638143113)) (node (lf 16040902862) (lf 1130514568285077542) (lf 16040902862) (lf 16040902862))) (node (node (lf 385035) (lf 9328558120) (lf 7674728331454972461094) (lf 385035)) (node (lf 3154468903) (lf 85767678754844) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 8412634134196832010298) (lf 6510223437) (lf 6510223437)) (node (lf 2056381) (lf 7010438362724686807048) (lf 2056381) (lf 2056381))) (node (node (lf 47830836387863) (lf 837769595577647158) (lf 47830836387863) (lf 47830836387863)) (node (lf 12886417590) (lf 125351036878888) (lf 12886417590) (lf 12886417590)) (node (lf 6510272543) (lf 1035951066443415638) (lf 6510272543) (lf 6510272543)) (node (lf 3490077) (lf 6051207673089068548108) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 136347495612427) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033746499) (lf 8264961094718503436332) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 1130491477332590612) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 1071957876316946452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 9328459800) (lf 936849888300892192) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 105559156588568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 1117018059967332404) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 123151745089547) (lf 891820490707484740) (lf 1187857)) (node (lf 532521) (lf 8412553052910864777244) (lf 532521) (lf 532521)) (node (lf 1728707) (lf 1026922976736215098) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 1044923083607244808) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233367) (lf 102263641817146) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150619963546) (lf 1026922976333217832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 126450951569498) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522857) (lf 7674566187574735667212) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 9150449846254446313516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076843046387410583718) (lf 1130507970141470742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 6051252714582900473878) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3359083) (lf 936849887629803542) (lf 548871)) (node (lf 1008894837821505680) (lf 3489988632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 8486529189186280128556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893029) (lf 138004279803930) (lf 893029) (lf 893029))) (node (node (lf 352267) (lf 9329000472) (lf 1044926384021225508) (lf 352267)) (node (lf 102815948431523) (lf 123152416636952) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 100061598629942) (lf 114912724033677) (lf 114912724033677)) (node (lf 974903) (lf 138004683096174) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 94564040146951) (lf 1044949475913236548) (lf 1812111379)) (node (lf 1387172460461703188) (lf 1116978477548617756) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348761) (lf 1008911876761583680) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 1071957875511640072) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 1116998269764829248) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 125351037157416) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 1130493675550572552) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 5903633724897170210836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3539315) (lf 1044953870872805398) (lf 1597575)) (node (lf 15235080355) (lf 1026915279751708696) (lf 15235080355) (lf 15235080355)) (node (lf 15638143175) (lf 105559156588596) (lf 15638143175) (lf 15638143175)) (node (lf 7449927727) (lf 1130507971080994852) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293049477) (lf 1026906483658555399) (lf 8781623046772594769956) (lf 95118293049477)) (node (lf 103915460010125) (lf 774704901304713244) (lf 103915460010125) (lf 103915460010125)) (node (lf 647239) (lf 1035927976967716918) (lf 647239) (lf 647239)) (node (lf 141303956054201) (lf 828743704423596040) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29138736029715) (lf 105557411659787) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669463) (lf 94564040146984) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765561280206010400794) (lf 1008918473831350348) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211543) (lf 6051198665889813790732) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875817996) (lf 9328869462) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744801) (lf 819749693805723692) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497435301) (lf 1130491476795719692) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 7969714097152671875092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 8781559990880253329434) (lf 2483200005)) (node (lf 125905692565637) (lf 100061598367768) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874094915720) (lf 7114244148) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 202317522370640) (lf 1130534359494672422) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 647215) (lf 102263641554984) (lf 1044949473899970598) (lf 647215)) (node (lf 7449468967) (lf 7084369465202851627036) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 1026922976333447226) (lf 15101206735) (lf 15101206735)) (node (lf 140754267504828) (lf 8781325793804024987656) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 84023517546408279848181766) (lf 100064618528822) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644571321) (lf 918834384642424872) (lf 16644571321) (lf 16644571321)) (node (lf 6107619359) (lf 125351439925334) (lf 6107619359) (lf 6107619359)) (node (lf 3244321) (lf 7674521151578461880332) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 123154631229530) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7527109346167288709164) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 138001058529300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342667) (lf 7969903248337021779988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 9328558104) (lf 7674728328156437577760) (lf 188423)) (node (lf 100066766635142) (lf 112155958018072) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 837769592289312822) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 1130511271360757822) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 126450682626059) (lf 909835988728627270) (lf 5435957261)) (node (lf 1466419) (lf 864776896402423836) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 8265060184905422045248) (lf 14161584277) (lf 14161584277)) (node (lf 3285391) (lf 7305649318299359805448) (lf 3285391) (lf 3285391))) (node (node (lf 48929945329673) (lf 1008908577555300363) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 918839882200645672) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441441) (lf 1026943867457142880) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260715) (lf 7674593209172499939340) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 8412634126500250615852) (lf 1614019) (lf 1614019)) (node (lf 15638257893) (lf 1130517865746268182) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 7969714098252183502870) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 7305766419586253045782) (lf 286739)) (node (lf 1008911880453062800) (lf 5771690008) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893165251) (lf 864791188308672564) (lf 13893165251) (lf 13893165251)) (node (lf 7315693613) (lf 1130496975696117792) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 774704906874748956) (lf 855785095276511268) (lf 1400971)) (node (lf 102266058326154) (lf 126450951569432) (lf 102266058326154) (lf 102266058326154)) (node (lf 936861435992506508) (lf 100062672371766) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130791) (lf 6051162634893771505672) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 1008900883859898412) (lf 8781623065464292442182) (lf 5570256915)) (node (lf 34638307581975) (lf 1116978477548650524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486510616) (lf 1008918473160179788) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 837756402579759242) (lf 112156226453515) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299327646) (lf 123151745499176) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1035953273856082082) (lf 1130507969201946632) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 828744804740546580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3424633) (lf 6125039693076896153626) (lf 1335443)) (node (lf 1351717) (lf 105557411659800) (lf 1351717) (lf 1351717)) (node (lf 15638077637) (lf 105560230330420) (lf 15638077637) (lf 15638077637)) (node (lf 7449960527) (lf 1130517866685792292) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 85771235967004) (lf 882806693175001126) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 774704903586414620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 864793389076840506) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410315055288) (lf 1044916486537379848) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182728842672787832836) (lf 6040223755) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015642742935) (lf 94565113888808) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321741) (lf 1035940071595622476) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 125353386082390) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 94563771777068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1062975421309026468) (lf 138001058463756) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 7969732111551181389844) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 7969732118148251156512) (lf 10000343173)) (node (lf 125355399856260) (lf 100062672109592) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 126450683035700) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1130512369530224682) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 105557411561483) (lf 855785095679164458) (lf 1302673)) (node (lf 385065) (lf 8264961085922410414108) (lf 385065) (lf 385065)) (node (lf 15101206673) (lf 1008908577555562554) (lf 15101206673) (lf 15101206673)) (node (lf 210014640652350) (lf 7305604282303086018568) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 86871553228934) (lf 1008906378532012043) (lf 86871553228934) (lf 86871553228934)) (node (lf 32439015923739) (lf 1026920777309929512) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153246644708950046) (lf 136347495776342) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 126450683035659) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8412553061706957799468) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 1130517865612050452) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 5903651740395191353366) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 105562176487448) (lf 7969903254934091546656) (lf 1237127)) (node (lf 1035927981061849222) (lf 6040502296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688581) (lf 7527136373262611120182) (lf 51132458688581) (lf 51132458688581)) (node (lf 1728691) (lf 138004280098878) (lf 1728691) (lf 1728691))) (node (node (lf 270353) (lf 136348502523944) (lf 1071965575314260038) (lf 270353)) (node (lf 3557187603) (lf 9150449837458353291292) (lf 3557187603) (lf 3557187603)) (node (lf 118761350267028) (lf 105559156768832) (lf 118761350267028) (lf 118761350267028)) (node (lf 3449251) (lf 828753600028393480) (lf 3449251) (lf 3449251))) (node (node (lf 10330573015638421438472) (lf 102263910383674) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12684992669) (lf 1026926274868150312) (lf 12684992669) (lf 12684992669)) (node (lf 140752589619360) (lf 1117018059967381604) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293657) (lf 136347495776267) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679557) (lf 1008900880974135340) (lf 1679557) (lf 1679557)) (node (lf 59930564976683) (lf 1130491477735243802) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 7969876227838769135638) (lf 1106053)) (node (lf 2886000675) (lf 7113867288) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1008906378532012084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 1130514567882424352) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 819740903148535836) (lf 127555698196516) (lf 42334217805837)) (node (lf 7315234859) (lf 819740897712603164) (lf 7315234859) (lf 7315234859)) (node (lf 1695823) (lf 1035927976699183158) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 94567328989228) (lf 8781623070961850581072) (lf 14161191059)) (node (lf 105015777091763) (lf 1026906484061798428) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 1117004865827684428) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 7969930263337716285448) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 112157300195335) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192414) (lf 136347495645224) (lf 105015844192414) (lf 105015844192414)) (node (lf 13134604257418382426148) (lf 1130517864806744072) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309887) (lf 7969669061156398088212) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3539321) (lf 828752501724708890) (lf 1089541)) (node (lf 29140078370853) (lf 123151745187864) (lf 29140078370853) (lf 29140078370853)) (node (lf 15637979273) (lf 1026932871938015284) (lf 15637979273) (lf 15637979273)) (node (lf 1958118) (lf 138001058676774) (lf 1958118) (lf 1958118))) (node (node (lf 7527046286980775231620) (lf 94560953106439) (lf 972878685722574886) (lf 7527046286980775231620)) (node (lf 385067) (lf 774704904928591900) (lf 385067) (lf 385067)) (node (lf 16040714439) (lf 864793390150582330) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 6051207670890045292552) (lf 893021) (lf 893021))) (node (node (lf 10537312389) (lf 126453166161972) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 112155286732840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510305367) (lf 126450683035734) (lf 6510305367) (lf 6510305367)) (node (lf 3244315) (lf 7674512144379207122956) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 7114244107) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 1130517865075179532) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7969759133148945661972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 9060024331) (lf 1044926383752790048) (lf 11074117765)) (node (lf 56628003282983) (lf 1008908577555300376) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 1035951066443415604) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 138004279935018) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 9060401192) (lf 891817192172601406) (lf 1302663)) (node (lf 368681) (lf 7527109337371195686940) (lf 368681) (lf 368681)) (node (lf 5839151171) (lf 8412724206189379584058) (lf 5839151171) (lf 5839151171)) (node (lf 141303889002688) (lf 6125039683181291503624) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143619768341) (lf 1116992771199516683) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 864793387331960872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288977) (lf 1117015860944044122) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 8781343810401557757964) (lf 3309863) (lf 3309863))) (node (node (lf 516127) (lf 136347495645195) (lf 516127) (lf 516127)) (node (lf 8338874188302428700867) (lf 8265006130714777223212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 1130493676490096662) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 7010456384819777716246) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79790579942186610048679940) (lf 6039994375) (lf 1044953871543894048) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 7114244120) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 8412580088802280210486) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 1130517868967493702) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 94567328546860) (lf 127557308973136) (lf 10805715085)) (node (lf 12550856883) (lf 8412634117704157593628) (lf 12550856883) (lf 12550856883)) (node (lf 5973401623) (lf 1116998268757917760) (lf 5973401623) (lf 5973401623)) (node (lf 3178761) (lf 1044926382142177288) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 105562176667712) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592311) (lf 112156226453544) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 137999850315814) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 936849886958714892) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 85765396856856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613957) (lf 1116987273641639980) (lf 1613957) (lf 1613957)) (node (lf 13355938164705535475754) (lf 1130496975293464602) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391845) (lf 828753600967917590) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 7969759134248457289750) (lf 286725)) (node (lf 123705863938193) (lf 1026906483658555416) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369543813) (lf 8412724198492798189612) (lf 15369543813) (lf 15369543813)) (node (lf 7315742821) (lf 1130514567479771162) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 126453166161944) (lf 7305658340891777351716) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 7114276888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 8265060179407863906358) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 138004280246352) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155217544) (lf 837764098019508268) (lf 1044943977952362558) (lf 936836693155217544)) (node (lf 837769598262853778) (lf 1026906483659030556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839052823) (lf 1116998268757950528) (lf 5839052823) (lf 5839052823)) (node (lf 3326217) (lf 936849886690279432) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 1117004865827602472) (lf 4228341815) (lf 4228341815)) (node (lf 7181459523) (lf 1130485978969063432) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 8781559983183671934988) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3391859) (lf 7969903249436533407766) (lf 1138823)) (node (lf 15235063971) (lf 94563771711512) (lf 15235063971) (lf 15235063971)) (node (lf 14564335815) (lf 1026922976333217844) (lf 14564335815) (lf 14564335815)) (node (lf 7449960527) (lf 1130494776941264932) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 85771235803164) (lf 7969930278730879074340) (lf 95118293082253)) (node (lf 95119232770189) (lf 1008892084880736284) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1008906379203444790) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 6051198663690790535176) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 100064886702132) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 864785690750451752) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 1117004865827717196) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277077) (lf 5534689831825006821388) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 6040502279) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 1035953265466703912) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425541) (lf 1130484879725854732) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 6051252713483388846100) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 891813891624452122) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 864791188308672536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874766020804) (lf 123151745466420) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 909421) (lf 1130517866820010022) (lf 909421) (lf 909421))) (node (node (lf 253959) (lf 100064618266664) (lf 7674737338654227218470) (lf 253959)) (node (lf 4228243499) (lf 85767947190300) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 918836585679126586) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105581) (lf 7674521149379438624776) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 864791188308672519) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 126450682724392) (lf 136352328261814) (lf 136352328261814)) (node (lf 794703) (lf 123152416637014) (lf 794703) (lf 794703)) (node (lf 3522845) (lf 6272568601973985820684) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413179532) (lf 136348770959446) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5570650179) (lf 8412535047308448284716) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777123) (lf 1130493676355878932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 7969849205141493235732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 94567060045848) (lf 972878685319921696) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 1008911876090232856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263389532298) (lf 7084387493895012302902) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 138002669437008) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 123154631229480) (lf 936856486981271620) (lf 1140957193)) (node (lf 335889) (lf 9150422815860589019164) (lf 335889) (lf 335889)) (node (lf 1728659) (lf 1035930175990972474) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 8781370829800298774536) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 102260621656075) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224218816401005428890) (lf 1035930175722176552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944727638820388896) (lf 1117019159478976602) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162411) (lf 7969732107153134878732) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 123154362876000) (lf 12819095707) (lf 12819095707)) (node (lf 1459221259480481796) (lf 918828887755554860) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 1130511268676403222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 828750302432985110) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 972878684648833046) (lf 155659)) (node (lf 1008911880453079196) (lf 100059182333976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736550504384708614) (lf 1026915280154820652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893005) (lf 1130534358689366042) (lf 893005) (lf 893005))) (node (node (lf 614411) (lf 136348502523928) (lf 7453250307880231714852) (lf 614411)) (node (lf 94569476931722) (lf 1117015860944044056) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 1008906378532274230) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 5460866824533992112136) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 94567328858156) (lf 7969930297422576746566) (lf 5570207763)) (node (lf 11363716796102272647188) (lf 1008892084881145884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882073) (lf 1026926275271098432) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 7674701293364533772296) (lf 3260685) (lf 3260685))) (node (node (lf 102815008776339) (lf 1116998270033264704) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405495) (lf 126450683002920) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 6051207677487115059220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3252619) (lf 8781623039076013375510) (lf 1204363)) (node (lf 12013887651) (lf 94565113888792) (lf 12013887651) (lf 12013887651)) (node (lf 14564253833) (lf 1008911876090232884) (lf 14564253833) (lf 14564253833)) (node (lf 909391) (lf 1130511269615927332) (lf 909391) (lf 909391))) (node (node (lf 112710479093893) (lf 1026906486007955484) (lf 828755801064947750) (lf 112710479093893)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 9150620988537844842550) (lf 7449731143) (lf 7449731143)) (node (lf 136904835801273) (lf 7010429355525432049672) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139004465171) (lf 5771788295) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642841255) (lf 1008900880973791272) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 9150593979034708475980) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 6124985642184786214924) (lf 3227927) (lf 3227927))) (node (node (lf 10478164980977407000588) (lf 123154362794070) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171361) (lf 837764092583641132) (lf 106115557171361) (lf 106115557171361)) (node (lf 1062977070778040516) (lf 1130493675819008012) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 1044923084412551188) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 6125057710773940551712) (lf 4630683653)) (node (lf 94569074278532) (lf 1008906378532012056) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874766020744) (lf 136347495612468) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 974965) (lf 138001058709546) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 102258474024971) (lf 8781587019075087368230) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 7527091322972686172188) (lf 7449600047) (lf 7449600047)) (node (lf 15101206733) (lf 1035930175722405946) (lf 15101206733) (lf 15101206733)) (node (lf 974959) (lf 5903651732698609958920) (lf 974959) (lf 974959))) (node (node (lf 84023517546408279781031942) (lf 100064886964278) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 100061329932328) (lf 1531963) (lf 1531963)) (node (lf 745551) (lf 1117018059967332438) (lf 745551) (lf 745551)) (node (lf 3277089) (lf 7969669056758351577100) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 125351037190151) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 837764094462738476) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 1130507970007253012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 7969930269934786052116) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 100064618266648) (lf 7674737335355692335136) (lf 319495)) (node (lf 126455045701766) (lf 112156226453528) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 8264979114614571089974) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 1130512370872401982) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 126453166161960) (lf 936857586492899398) (lf 2214731785)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 14564237461) (lf 8412634137495366893632) (lf 14564237461) (lf 14564237461)) (node (lf 3318163) (lf 7674584199774221926408) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 1008908580441292858) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107357) (lf 105558888153128) (lf 12685107357) (lf 12685107357)) (node (lf 141302345375905) (lf 1035951066711900256) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309867) (lf 828755799320117260) (lf 3309867) (lf 3309867))) (node (node (lf 35736342732825) (lf 1117018059967332363) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543875) (lf 918828889097732140) (lf 15369543875) (lf 15369543875)) (node (lf 16712016103) (lf 1130522263792844822) (lf 16712016103) (lf 16712016103)) (node (lf 3178845) (lf 1044923084546768918) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 7969849206241004863510) (lf 548883)) (node (lf 1335331) (lf 6040125464) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 918834384642424884) (lf 15503777987) (lf 15503777987)) (node (lf 7315497005) (lf 138001058627616) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 774704907143184412) (lf 891813892295540772) (lf 1663115)) (node (lf 1417261) (lf 136347495776280) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1116992771199778870) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1026915282100977708) (lf 1071984267951456326) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8412724189696705167388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498008) (lf 1026932871938097228) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3211535) (lf 7674728314962298044424) (lf 3211535) (lf 3211535))) (node (node (lf 837755303000948874) (lf 112159514902604) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105565935583414) (lf 125351037190184) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 7010438369321756573716) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7010483408616565243930) (lf 1597587)) (node (lf 29139809902627) (lf 112155286732824) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027366537) (lf 112155958018100) (lf 14027366537) (lf 14027366537)) (node (lf 7449927759) (lf 1130534359360454692) (lf 7449927759) (lf 7449927759))) (node (node (lf 7526974222789667537028) (lf 1116978478555529244) (lf 891813892429758502) (lf 7526974222789667537028)) (node (lf 1062952877763674252) (lf 774704903854850076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730831) (lf 8265006138411358617658) (lf 16040730831) (lf 16040730831)) (node (lf 1121531562716496056) (lf 8781316786604770230280) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10182836929063844724740) (lf 9328869428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1116987273641295912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1117004865827848268) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 126452897726550) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 94564040212524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1062977070777794724) (lf 1130507969470382092) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162439) (lf 828753600833699860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1044925284241145888) (lf 11074084997)) (node (lf 1026915284114751620) (lf 864793387331960856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 7114276916) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 1130514568553513002) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 112155286634503) (lf 909828291207708714) (lf 1695889)) (node (lf 532527) (lf 8412535038512355262492) (lf 532527) (lf 532527)) (node (lf 1008921229322190992) (lf 1026922976333479994) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018081) (lf 7674539163777948139528) (lf 17249018081) (lf 17249018081))) (node (node (lf 100065692762246) (lf 1008906381418037302) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414164371814629418) (lf 1035927976698888232) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 1026943867054456922) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559))) (node (node (lf 253979) (lf 7114276875) (lf 253979) (lf 253979)) (node (lf 15235342531) (lf 837764095804915756) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 1130534358286712852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 6051225692985136201750) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 112159246352408) (lf 7969930276531855818784) (lf 1368199)) (node (lf 2751782949) (lf 123151745466392) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 864791189785149494) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126035161941164210) (lf 1130534361105285182) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436088337) (lf 136347495235595) (lf 972888582535184458) (lf 5436088337)) (node (lf 3959873587) (lf 918820091662532636) (lf 3959873587) (lf 3959873587)) (node (lf 14094467220) (lf 1008911876090413120) (lf 14094467220) (lf 14094467220)) (node (lf 3482023) (lf 7305658325498614562824) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 1116994971229945914) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 105560230330408) (lf 1564735) (lf 1564735)) (node (lf 140752589553824) (lf 137997837049864) (lf 140752589553824) (lf 140752589553824)) (node (lf 3244337) (lf 7969759128750899150860) (lf 3244337) (lf 3244337))) (node (node (lf 87045020344130017658339344) (lf 136348770959466) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369609413) (lf 1026915279752052780) (lf 15369609413) (lf 15369609413)) (node (lf 61030076604459) (lf 1130493676758532122) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 7674584207470803320854) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 7674737329858134196246) (lf 1138821)) (node (lf 3422904355) (lf 136347495235608) (lf 3422904355) (lf 3422904355)) (node (lf 14027382981) (lf 1026920777309929524) (lf 14027382981) (lf 14027382981)) (node (lf 130307430383788) (lf 1130517866417356832) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 1071957877390688292) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 864776894657396764) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 100062672404534) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583256) (lf 7674476113383164837896) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1116987274648551468) (lf 1071984268622544976) (lf 10403111059)) (node (lf 101717107957927) (lf 1035913683316555804) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040025) (lf 1008918473160212556) (lf 2040025) (lf 2040025)) (node (lf 3326223) (lf 1044949471886704648) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 112157300195339) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1026943867054456872) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 1130522262853320712) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3326271) (lf 1044917586854330388) (lf 3326271) (lf 3326271)))) (node (node (node (lf 872488965) (lf 3187075) (lf 7969732114849716273178) (lf 872488965)) (node (lf 55528357437477) (lf 125351036878872) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143185) (lf 1035940071326974004) (lf 15638143185) (lf 15638143185)) (node (lf 16040902862) (lf 1130507971215212582) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 94567060045864) (lf 127555698212902) (lf 253969)) (node (lf 385063) (lf 819740897712701468) (lf 385063) (lf 385063)) (node (lf 1071971074416656582) (lf 9150449853951027707962) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 208914994790492) (lf 6124994647185017716744) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 85771907383428) (lf 136348502523956) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 5771788328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510305359) (lf 7114276950) (lf 6510305359) (lf 6510305359)) (node (lf 3277083) (lf 7969660049559096819724) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 9329000534) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 7527091331768779194412) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 1130534357749841932) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 85771235328024) (lf 7674611234566125731872) (lf 13221601413)) (node (lf 56628540153895) (lf 102261695397912) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 123152416636980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 1130534359763107882) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 9328869416) (lf 936853188446388286) (lf 1695879)) (node (lf 532525) (lf 837755298369716252) (lf 532525) (lf 532525)) (node (lf 5839151123) (lf 8486511182484352008250) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 828750301493461000) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 864793387331960843) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 102260353220648) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288929) (lf 1035953265466703962) (lf 6510288929) (lf 6510288929)) (node (lf 3326247) (lf 6051252709085342334988) (lf 3326247) (lf 3326247))) (node (node (lf 10805829787) (lf 136348770959450) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 8412580083304722071596) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1130494776001740822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227993) (lf 7453178242589612261398) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9739988966106397196292) (lf 9060433944) (lf 8781623044573571514400) (lf 9739988966106397196292)) (node (lf 1333088032240467976) (lf 136347495612440) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 8486367065097252634678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 138004280164422) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 819749699509993516) (lf 127557845844056) (lf 14026940557)) (node (lf 12282388643) (lf 918820093004709916) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1008911876090445888) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 8781397851398063046664) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 105558888153099) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592303) (lf 1008918473160097832) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 138001460928574) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 127555697999884) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 819740897712504856) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 1008900880974168108) (lf 15369543813) (lf 15369543813)) (node (lf 13355938164705535279146) (lf 138001058578458) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424613) (lf 7674593214670058078230) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p39528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf040bc801a904320843aa5243a46e01749178214a47348dc02e922f2366393413d9238a36701dc11091b304d948560e98148a40f1aec1cc9215240d49060d99222a47f48dc02e8073012248bc33586630442038c13784190bbe484e2f68254a36348dc09c827b054e397c10e82bd0626484c8d8523d85d645b4131523b907e1d5290ac1ed246e04e41538e5f00ba48bc36286c10d760e641dd9215247308546d15237a46604e291ac8410e7548ce36286c30d760adc15d9231812a48c2917c1390d8a1b0c35d80d1245e0adc15d923184460a52917c1390d7603541cc839f23ae035c06882970d8a1b0405580ff01fa03ec2338e891c4a0eec6d18e8523e20c8c035808f1c9a0afc13d91e6a45b11b48ba8487090a3a0473c8e89077e48a2915c83f0f6d48a6250807103ae033c38a87190dc21ba43e987bb098e14f420552278e761bb64208716801b060c39d873f0dca1bb438b87c9019e003422c4139827239aa912c74903f1488e35d9221812606528f2d1e5033e02446df521f8d760e7290dc66f0cc601d403b833d23b904e69018e5f0272009c014807301a603748db8da3241e383c71291e5242904e609c920f8d76078c1d483988273480c72f8139053238dc14d8dbf00ba024415e86bb1c4a47c490d8da3242a066c05a80d523ae065418983250646383c6f98e4d02220874907521580d603d48f882bd011a48540f481e71be6383c8f08163243b044406787150e2e1c6437086e50dd21d2439d872f03f2060c29e814aa42b1aec1ce8399064a0c8c1cf8df31c9a058c90a521b80ba486607d8084a42f079c8db521584f603d48f8806f03ee1d3437487010105484e03782630eaa1b8437e80f123e2483c0b1800500f948460428da2a41f01bc0b1827b0292098c906c731241720643ad5209829201f48fdc72b104320fc37e474b8e960a164208722827339ac09c91db10421aec1288e3704ee3934191839c827347ec487890d0272480c72f80d503d2079c0f18df31c1e04441428e8522ea3a042838bf2a40f38941d48e6aa40b214c41252038d76480604a8290a3ff121423351fd8dde1d728fdc6c50d82035406c80e103ce078c7078e250a96150429591e51d0a119c55a8bf5038612142bb51f980a602128fbc855101f211c40751f5a3c247aa8f9c32502a547b63ae80cf0dde1c728d7c6bb23d904e68f88e250272383c0e98df3235e39aa128c251004609628d7c6bb064a0ea41cb4139a3e238940e480c3017e20848d786bb012606540cc81b1033606cc01080350212375c6df8047013e1c2c38686e50dd21dd439291f304a638dc1208138a3e7072406480bf0d760e641cf82eaa3e3072435d81cb039a383c6f991ef812647b2063c0c9018e476610e8262a36346c46f94821904247748ec51ed823e06628f5c2eb019e1dcc8f4c83f0e29479e07c82eb0ee61b8438a80cf093e12848ef42859c1e38948f291e101161b1435d852b18062f441428ab70306070c0e0873b0e7e016c05c86e50dda11b438b87c908b2033c1e080f71cf2123474451e5833606740cf8dd71b7e478e02d80b4a3c312b425491df9d0245d474251dd8d7603741ce51d99042475c8ec8da323b609ec13e8e4d23a238da8edcb2d0a962caa8ecd1cb0109475e35d91d581aa0e728e9c07723a3088413648219d1a20848df86af1cd5473e03b822104dd20868df8e8d239e11146d18e6b166e0c8c13d8e4c8def1bdc41051cfa37e14241bb91c8a39b0eec1cc51cb8d8619ac02b80590b69472634086d5225e1a7a8e3c0250072093a8e2c54b17f9470e36a86fb90a21bec8e0c8430d7d46fe33691baa37b040404251bb87f613c28dcc4c1092546de35d91b581260662898c681226146ce1918e6aa3630c9473551af9802152c5fb51ad8bde17828d5c0e1073146468c8878e845b08ac1168676a353147c8d3c5ef0d614696054849aa3471a0c34f51a182f606aa8cfc833233b211c3bf519b87ea13c28ccc6970db20d0c35a5197a2b200ea8cac22300ba094a3c4c1f507451e0642987888deb1e041d186f50f4d464e428919190a61df28c7c30d22b71afc8ad87809053051c18c47379052198237cc6f90e6d1f9642987e4a31b08242bc518ba30e19da3a1c743231320dc3c05187806a00dc2ca51858cd6450a8c1c6190802124a8c0c51d0dae1ac28bfc3e300361eb441f86dea2fb1a341be8316a2f70894111916aa2f345ac8bbc09504460a3a231c3d308c545d604b84b907a611aa8b9c117027d45c636b86b8a2df04fc01a8254a2db1d5441f877286cf1aec1b68366a2d71aec1b3516986e21b328b3c0d701c208328b2c7bd22c72064398516181b6037c01d515f8c1a19ec2d1915d8d7e1ffc8adc8371091456611282270ced455e08081e10415455634a86b6a2a704040f0820ca2a3040410ac0730109083e10a80d5041d453e29086b888c7025c25c8462a29b14ac6cd514b8db61b328a4c097079a120c25984628d471a1c28886a2a28f1874336914586ea1b328a1c3730d9945064298842a27f182422a85fea27b19e4350859d227720cc3fec8470ff944e633691378c3a1b3289ac53108aa14b2899c4cd09aa038a898c6a10daa44be418912d90a62142895c6790d0a143c35151298cf21a1c351512789ca139c01d512585ee0de41ab5123845209d234fc6790d3d) (ReplayFast.packedGroup 6 0x4a666fc8e070b7a45d470251418cc21afc8a08824a52f44b43fd52058cc248143fd529581fe017405a5293811a01bc10e927105121d5c948c8410ed1495e92b8758a51f08241dd528d80de49c2945c62518214a260e5819f019e0284943c715107e1c22942c09100a602d2673c6bb0c4a339a941c6c500a601540e251ff896647fa8e6c4ab095e39ea378c7c1019e1bc438f46ef8eaa1d7437086ef0dfa1efc8e652818dd249fe38c80cea4fb033c38a87190dc21ba437e87bb239b4734040527b819e103438c9279905e1eea93bc75d0fea1efa93ac06f00e2390a939c217052949c610e8264a3ff02448ff526f836e082a936c6c50d821aec3378663067a0eec1cb526b878a141c20952558b7a10328d7d1b71b6b00d414a4b33812646ba006c00d2466480c09c8b331b6a393a924c72f0291385e0848111242e37f26dac139001a2ccc03b86c50d821aec0468db507760e5c1cc8313066a03540e481e71bc6385c924925502ba021402a8dcca4d338148ba8e06a45f04449234db58272003459992330d76078c1cc839d06260cd49178db4a4c701f40028148a45f378c14d82c9011a01dc91781d30222498a933c08500aa015c6e3526380da03ac14d82c9011a498c93380e3093a033c38c86e90e5e053c3248e67096a141c7315267820a49963248e66a4c7025c48e85f71cc948be1cf80771bfe46dc9118021006a066c1028085049e38ac0758049245e498604f82eb0e16490e4208774a42701540425211812e2d9e25980e2966748cc90180770d760c8c907839723ae0e74136839f01b203840e481e7004600e410b822108d62ccc0368b67242248fc14c829b1b5d48460368e33248648425b3c6c5038636cc7148dfd1c2a395c151819f0a562ada599c1e901b2480c5b38de0801b01dc00682211666484a92fd259019d491e92380cea4bb20bc397525b8c4a2dda924c2c31bc6385c6ff806d022203d40a4924924b31cbc92bc82f0e3149566c9806d058603c470b8dff2492058c08892478e36458c0a45213801a088402e807704de39a41109212a47319246ce477b8dde1dea90ec6491c114736004840ca2c3022c0468dfc8de703e40788d9c801b02440bc807702721b1436186c10d7619bc33682b3001a1bcc1cc839d073e0c8c19a91cd0776038c920921d23c604a491c8e4f1bc637fc16481d301161274048866d0cd601b48f580f901e2399c6c98053096612d405c9161091a0f7291cd2391c55478e04881b723c548e614c8e4ea46f20fc395521d8d760e74191923900a648da379c00d0d8a1b0c0488179056604e406a81c903d2079c0f186f3011a0b2492380771bba37dc70880f50962495490e815d02c6371c6c6805b01094956048819b033a02d402d8dc6a4a717dc2958b9aa43b01b490e525180da010c0778163249f01f4926c0cf23d347a437e5247827202440bc800d0de6086c0f181e703d2072407086c50d860acc03b82991666491a925c507029d49266f1806d0962033a923c0910c92378c733806d247e47fc732520780ee2cce191826c8de701dc13683231c9d003636286c3012205e41598139004600d401c92170de648e406a80e10392078c05c80b508d611b40cd800d03d22cca006c035242e085c01186c50d8605e41598077011a0b24903806d24860032922c8190e7d490e13e8299247e02146cd523f8592023425585f718060a243b486e50e2e033c07a852b1be900366fb8e111c66044407a800ca47301dc35d839d0646473404292379c5648be13e8d92a40f1b14361817905661aec5b3839d06460cd46f14b67806a485c01c80e103d211ac6ee8dd91bd60a642fb852b18052cce9038de08de71b14361809102f20acc09c86f3064609ac4868b671666393a8e6c6c50d821aec06a80fd23992d9e3148baa96671aec141863116cd243659a863116651bce01a92170072008c36286c3012205e4159825b0d760ddc1cb91d7073a0e7c05c80b501c207240f481e308da066c23586f31bc2376c6ee8dd91bd60b0c04680f5096214ac14c890d23d51bce0369207242217dc3798b58a4230b240468e331c3a0a6407a84b123d51bce35d85f716d22e6c17b868d062e1e2c37987910a560d62903ce151bfa395c07a82c301160444006c4b10a5600320bcc6bb23e904e636286c30d7604e491b809102f246c415991f584520a528f8c5b9082546c60bc8e370cda39348d882791b463a348f3c43d088a13c28d8c1791c6e393410c806f02720a5c35d91b1017e03240e4839d073246ce189839f247945b68b682eaa36305e471b8e4d043248dc0488139052e1b1436186bb05660a5401a92171c1e022c8f086df01ea38949078e6a8dbf0afc03786bb019e47ac38c839f0dd20e5c3ac831304c505e691b922f02720a5c35d82a700ba397c04682bd02f203740e481e903c637cc71291e100da03d406787190dd21d648d98e4d0dbe47ac8ec839f06260e5a36fc27b242105e691b8139054e397c15e808d052e1aec903819b2446383c91c8179073a0e6419a839f1be648fc03681d31b4603c48fa4179a40e066c9178e6b02f238941d4820a82f348dc09c92431b4603c41538e5f1c9a08740379239240e066c9118e0f00ba48bc04880b7057a023414b86bb23e246c41cb839f05d6479c3b98e890dc2123424286df0ece39e47428287008a)) (q (ReplayFast.packedGroup 6 0x22f4320849d097612dc2a891eb01f23a0c2958e08a38b1aec725839d04b20ddc19a863d0bba173c6f186630d821acc3108641096e476c8e28c04a3b71b0473f8e872392141c284855d0ae22fd2725c25924061b1436086bb01c207240f381e903c619148b083bb24da17741cb83131c96398c8ed84ad05a60b8c6f18dff0a0e044495e4e4b97b6152c5ec4e17896e038a6bec2bd057e38e255ac06d1caa385c0ed924a84b3096472491af241e18841bb92cf25de2ad495f83231afa377c70992f11b1e09f40b18e271c96018495b52f180aa243295fc2591c921aec959839ca51712b425492be956b46bc90786c50d76070497880770646475c1ce826d01b2008c05a928b156e152c55a52f18d8a07046ef8e131bf237240ae819d13f546be35d91aea5df392435d81e7242e0e7401a8021064624346c7824f25d709f471352e581f64a12967c2591c924b3c596920f0d8212dc2bb8541165d4b3e12c92cd8c82392295ac119242d4abe110824ea5174a2c9578da7033a36aa957c1a7033e370a945cdc51bea068c6d647678cfa4a2a12cc2590ece19b4486805500b213da486c073010a1b7e06b864084b324343b3920f24061b1495582590042485c8b091f3256a1b7c13d92d11b16361c02e80610386360c6c281a702ba27ea12cd2af04b247ce03a81e923e5096690192af242e45843b3920f2556243495a86df04f64b446d082590bda18f295bc66d226228c435782590b5613c295acd911c2a378413d816314151b7e10e916d0dbd4abe3b392af2567038432052af806a1d9c90792ab121a0afc03786bb07320e7c12792d111824a9e8f5916d893a1902486d20f057e480c36286bb039202fc486839d07320c4c192839f1c5e024c8db8195006a00a40108119038e093c90c92d122da031a952c073064a475c042528b85e24aea3b3c6350ece15446014e2fa54e37640e58dda921b072470a81cb039a37f45998de08ecf189409c46e9829204440858dc28dcb0a2406786ed0ed11b8641f87668c6b04e4724806f058600343358663259a03d431a84b10dca023c06787150dc21c2494585e90dd200f4029805700b248cc901923f121a09dc6d78e2f08ee028a91fd2cf254a36ca374c00d0cc619ac96686350272392425886e500de03d4161808f019e4a2c2f487190dd21d6403981ed0d861aec04280d523ae03ec0818399062648cc1a19203256e17cc21e85b5049e00d410b921704d216f472a8db9053648fa945c139086210ac95b46e58c6a04e494586490dc94a2e0398e49001a04e4361866b0cc617a4957928b2566025c2358467004a0f3490c849aa5671924741528b80e61b0c35d80d701b60384042839d07320094029805700b2472c1a19233093617cc23492b525664a2a957c00d0cc619ac2f480730272040c042801f004a014c02b844324664ad494592b3096611aa372d17508563a0a31ad2cd0272392496586350dca12ac25792a28dcb04e472492cb259a18d407a806f058600349578d91011a033c97187170dca1da497282c305ba0874046866b0cc60a242fb8d9b254645d42de85e925154b9610e808d05860a5c91982890bee366c8ff9238a55f1aec04a8291052a0a5c91982a7006a085c96892170dbe022c6c4463581ea1aec13d8635012a0a5401a921709624b9c045886302c6376231ac27b01ea01bc97592e5093a129425584af25da4abc37086fd25de37ac0b1863514394bbe8ba92ad1bd200fc0b1807ca5db395c8ba8e54a5d7023443181631bc14b9613d80f500de0b0c06787150e321b8437486fd0eb24b8c6f0816300fa2874003863104c94b8e03782c3019e1c64374875925c54b367248139001a19ac33192cd241e4aac6c5827b25ca38748ba85e91c3616f4974c62517554b9603782c3011e12ac06787190dd21d649728e1525cf025435d8291052a0a5c10b86dea5cb01bc16192e38c5249c2970c467255a11b401f80a0a5bf08742de8268a5bb495c8ec52db905e1d6296ccde11b96364496bc15f02914b5607880eb1b054ace9598e32a5a7189459a52d184ee09ec6c652cf85460a6c71452cd80e64b340f183a90202082c0429283004246da966c073259a021408186491c3d4b36362802100a6015c02a9217246636b40e18e111b8a37d40d182a304ee2a62965c1e9064a4b02964c74d258f20bc38052c180ea0562957c06f05861c543aa80cf095612bc951827b0c6e49c2951cd9b22ea36628fcc06f04f64a8a724c6bb1c9246be0f483250739392600691af23f2377c0ed8e48a35f1aec043808b011a37e471c81e7235d47e607280f11b1e01cc8fc4e49801a377c036813925820b0c06787150e321b8437487490e5e39249078e129c934abc0b181651b1e39242228e4aa55f4abc03686bb0292052c1898397073e150c0fe52c58bee3912961c16303ed4b0625584af257f39148ba8e42a57b01b40679259029d47e607880eb1b1e47e46d852af8212044495752bb861646441ac52b990a61e3a95bc6491d0d4ad62de8e7ea5670a5c14c92031cad4ac607880eb0de647fc6c152afa42e37e2956c09722ea119c6dc84851cf94aae07a80f11b154aa633e830b233e1a82953c1cd03a637d2952c2991b5d32b63148caca547010403e52a18d7619bc33181e3241e0cf41ce529f9c8a16f473d529d90821c2a94dc31323b1) (q (ReplayFast.packedGroup 6 0x4cae25480cea653079c0ef8e1901de072407080d900d61aec8ed81191b6e065c044819b019e12a425184ad25c239c2376c01b019e1bb4371476f8fea1dba993c6d30c82383a991d3231c1d055e03a8156a64b11ac719532386a6397a988c075022e4c423d8c82f0f614c8612a931f84460ada98ec11723e54c6e03a931183c205523e0c7a10f814a1e94380cea603088c12752f98e2e033a913c353019e489c0c0524b81de039c709924b1b614bc6086810b1bf22ccc6ef52a5812a05e26aac15f1aa9499619183b6a40f08849034e21a622388290bc06b01ce485a6e6c15f1b99485e04f807f23af4b1c3864e2382220522705c353050d1e3e0468286832b08dc0ca878f03be49049194dc78cf2475a52fd1b70232071a0cac2371666297c7058ddd0f1e024c35d81df032a06c46e3815f046e077c95f8e2924ca28ba705c237238a2a5c1278b330cde198c01a8221242e0d0254bc0930d8a1aec010806100ba065c0cc81df038d297e13e92f891171b1436186bb052a0ae22a7c76910821c5c2a780ce8f1f08dc711888b0f1d1c4638e8711019e128c25484ad25c23872445c1e701c2222c70c86d314831904712488b83ce058c95d92fc8f1f08dc71181e703924714445878f06860e7c5998a8714822a5c9528a5f25fa15043698a8d260237ca52fc6bb14be19f4978810b1c154bc60778a8700d6471418981490e5620fc3a4854103f94a965438e190a821b4c54693011c49486e4238790a3eb01ac07781cd03ee0524715d25d0e99388e44582371af6290435d8a5f25f21b1436083b704fa0ddc3b34d7b8d8a024c35d8195236e04640e38099166635ea3c7c2371666024c8e286c50cde198c35d833b256a079c0ca81c701321e3c6bdce2b1b8235560b48dda8f1f19bc33182371666471419d921b067a485c01a826f0d760ddc3608a5f14820bc41ac878f10a620c46aa8a970bde1aca6aac67d23ad222e11b8b33238a19bc33186bb11160cec626c1e70731222e11b930516661ba603d93111c421ba44458e228dd3058c4458df0846f471497c86c50d8231346fa82371b1209ec6ff8df906460ca470083b71bb2058c3744237846e370c0398055010a040c9788e090c92383a626c2371b8631346c48cd180e601548de4c4d9bfe08dc7068d7b0d7647d435792a519a235547058c4ca54b4be47068dff23ea471413d8df90652376421685071c0947d697c827d1bee383411b8dc300c209ec6fc822104aa16ac33684f09c170bc418687870f5620f48eb488b8d5e0d32444c7db0f421c4a374c6bb0dd11dfe3b787f50e210e2e41a87a6846f08dc6ff838b06991ba652f837b14d50e2e095866d0a3e13ca11bd1c525f237fc1c58d89046e1ba45204237871636246ff91c525f208dc374c6e91bee09dc6fc8e0d065237640b084451c151ba61c58d891bfe04ac952877e846f0e2c6c486bb14be08dc6fc86e91bee1d9c1bb877e8dd309dc97c423791161aec52f888d11120e2c6c48dff238a04ac18992f906520c8c6ec8e0103b21ba41c4873110321db43bf8df7046e08f414491f51bf91dfe36286c1263645441db438ba38a37fc1a1812b1af64be435d931d14be222c5208a970716211c41991d687170bc40358d7b238a0c4c97c877f0f220c2c1ac835d046e08f413c838907160a246fc876b065220bc6ec872f0dd14c760af8dd9065209ec6fc531b825619b403284f6a5772ccc95d53198d424c5e35f8833108e211298ac4010b691d8e4118762a627033c8f4d1e900fd47760108053038e065a8e2d1c523ba4c4c1c38c94a6270e1c2a58c9ea6234c446ed816f1b0d4c460b381651b1538866f78e2102c6367a987c6af06914c3606a80dd24254c0e03a811702ad4c0636088bd0aed4aee07086d324cf19046f951c5a38a477635d8cd90a9633428e2d1c52605475e34086a0a38b4c0435d82f7238a08d48eb83971afe4aec61a51d7a3ae4774730521f83c6485c9208035004248cc12751dda43e079c6ff51d78d764c341ce930d23ba475c1d491c5046a079c0f48df51bb24c140ae816324ce3622986d1c51c02024c36286c10d861aec1db81df0332490401a8021049e0a5415b47e7908e1f9a8e2c68d05ee4be48e293090cfa0d643c7879310a620dc3be878d06160c5c120825f260e19ac361930d261635942a58d50a61b35842a58d4ca61717ac2d8530998ae152c62651c58d1a19e43508833108e1e448e252a59b860ea46fa815d02d237646c4805725494c1e6b4854b1aa94c16543854b14f94c0e64f854b19294c0617292f8906b20dc41a52ff8e3a033a97ece011666379297dcde3166637fa97ccb9b0a962e4297bc67d05e20c3297ac2951ca14bce35d8cd90a82338265ec6bb19794bbe35d8bd706f62f8a65eccbd070e0dec64052d3a4e218ee2dc863aa59f0bc418552bf81261aec14852b783ce0e72932c281248248fa925c1df24812cce0f28b32a3b7024c35d91daa3c7024c35d803f008236dc6e791db823206d40cb51c585ee0e1c1ac514d81fa478a715c16302be37149208da6917b12dc3204259917a04e412c92d2921b37f42fb8e0684b322f4006813904b238f413d8d931cd2110c93248bd84b2471445e8e3d04ee09ec7158d9300ae2432725d14d1b1122f69018e4b0cc619bc35d839d04b2471419e8b3322c235f41cc839f165a) (ReplayFast.packedGroup 6 0x39dc2de8e6f22ea39c4295818303364cfc0048080a67f035406c806b0036116401e803f08da02dc6db52639c2201ac99f82650eba1fd43df93451ce212a4931534581c203648ba846b1cde0ef428384ad08254cfe07085b90c8a39dc2de8e75085239ba99ec6af068d498e04581c900d61c7407880ce904f211c4138660a4170b349a64e21952e1c040a080e10d764a841cb83131c420b345204e2180d604449058e1d0952022c0a081c900f6498c3ae87f50e3a1ccc0678e23029e03cc71085071c3e109c70d520b8392038406c86bb22ea11ac70d80390a0e0a540a78e150e620b1490591d8a6532a5c0a0866f0cc60ddc1a09328a6730dec5a4532d8fa6131a994c31526720dec978c6bb0a9631aa966c37d18d549b61be9338952f038454b93449be31aec63c83871969370e2a58cb2952f1c04709814125421cae3698e3e8e0337c454b870103da050407092cd24d91c06395874d105e1c0413d81630eef03bc041c06b01051cae0b180ef039201ac0fb819b0eee1cac398883f10321bf43b9871b0eb609ec03e803d0006001c01f81c901c2035406c82bf05d6033c13282970c5602d43208dbe8eef0724077816303ee066c0fe87770e2201ac9788df70a86052c084810b1b864bd6030813e8eef1aec0b180ef0e22072406c806b04f24a2c37e8701107e20bc395874d0eee07f497882bf05d60a5c14c82911bf94bc60e481110a86052a945c06b04f2010c03e524b86a60e328f8d2c70eed2a5e35d839f152e0c4c1cb8df0a3c749340414df18e2207b46f84e1181b21aec10b821d25e937c60a081ea952f058c0778711039201ac54b8df11bf2022c711872b0e6220fc40c86fd0e364a2c0678e111c4e010c13e807c9c2303bc06a80d900d60b4c03e803d007e36c405a82a71af92a5e54b8df182c603bc0e4827b057e48226e2c06b00fd2a5e36281ed0e22070c0cd816301de072407080d900d637e404581111c461cac397883f105e1bf439e81830a56391423384871c82011403f47118392038406c86bb03ce077c3888df123e22a5c71f8e13267a38e495f8295052e00d401c819708d6066c722808f0742058c9a0924b03ee47d43a792f11032372438791db013e36c254bcdf103be03849528d5526522a5a6aac6c1011a02240478e151b66395c97691ff0a0e15dc72c856113612a5e95281df03ce07240358a971ca238540778dc51aaa033a6e2d2a501c20b3c3208e5e9aab37c40ef92a51c2a03bc0f38e5123e21c5438c883f105e1d2439783a126592a5e6f881df03ce2ccc0e480d900d61aec99f91e31aaa058c70c93491b8a0b1c01f8119019e065c38a819b107e1c2404f8297053e2a5c70851e3a67e47c46f881e7039201ac9a5800523c60524163925ea6974cfc8f88df103ce072407080dd01b201ac35d934b032e00d401b810908d6052439888190e361ef406782c7059209bc7388e770b7217749358e6ea67f039c99f534b83be01ec95582bd0336072403580cf26960a6c90b534d8c8239da9a5d1f11be2077c0e4806b0e2a1c6441f882f0e921cbc0a4814d02164d242a181f8a69336b48ed8dc4a67f05dc0ca81df01c203bc0798e1f1b5a47fc99f8e1c952f088454b824ea68f177432251f18e22077c0f381c901c2036403586bb23e2492c71f8e1325164cf471c92bf052a0a5c01c822308d6389c722808f07420b0413e91eaa67b1c4494581e71c7e492c0bb819503920384035808d058e033c38c882f0f764cf472285f7268b19047265341807e01046d891db1b914cf6388928b1be2038406c806b22ea11ac99b8e42a3e303848f89329896219048f051f1a54a37c40f391f10f6e1eec3de883f105e206438487190e624cf47289329059239dc95d8e74a67b47c43dd882f0e324a940ef81c900d64d0470a80ef267a397404792bb019e4d0e1678e5ea68347c43dd882f0e3205dc0ca81df03920384035808d058e033c077933d267f17dc5205337877a141c2054e29a54a474471451f1a66e4cf213ac0e101ba0364738917508d639bc01c83bd0a0e47c413a533da54a0c4c6f881df03ce072407080dd01b201ac35d826d006a00e40cb846b033638747388e5701de058c04682c7019e1c5441f874906fa07da99bd2a5062637c40bb819501ba01ac99b85f704e639742dc85d324d639528e8c0dd23a14cde1898df101ba01ac13985b924d64cdc74085d31d194cde2ee92bb1cfd4cbe2dc826e9be32ccc0f38de50e22377c6f886d31be64aee07092738b9e1912388d2bb03be01ec955827b265e077c59981c901c2036403586bb266e0b2c9048d5502c637148ed81191b5a065c044819b24c61d743fa8710a4c7036435d91d904c649cc70a520980d6498c3fa875d04c600540039208a4c701ac382873324c54cee25891e0a4af495c1335337a65e079c0ef81c901b201ac35d91e31c3203bc0b1807d0dfa1c0441f882f0e561d340a4814d0212150c99b53398d760dec6365337832e066c0fc53358da6397a999c8190f354cb60e480d900d61aec0b1814903ee0424996532fa57609ec99752bb9666079c95d8de4a66312a42568deb22ea37a2997c1df03ce01ac18a91e31c3203bc0b1807d0dfa1bfc41f88410e2a1cac38582bf26514cb60cd8196a653079c0ef8e1902c603bc0e4806b2652373c085814b0a0e39bc8ba8e71011e)))) (q (q (ReplayFast.packedGroup 6 0x1ac35d8e571d0602540bc80f3267d48a645e84ad0a56022c36186bb2686025c25d846708d611b401c83bd079a126c04c82c124520a549785229811603cc914534380d61aec70e8e5701de02540bc933f852a391411182cb266338cc6bcc0cf04f2010c6bc53298a0e37ca993c6d3264b36fc8ff8e88a61f1b4c74252639ce636dc2959262a5e336cc72c852b23fe395a970c507199109d60788274a4fb37cc93e8e76a51337a472a8e6f24fb04441a98186a4d301ac004807ea4b74cd4728471f8e3e033a92ac52b1bd548be388922ea49314ac976522f9ca20b2473b51f588da119a8f2c15f00fd478623684c69cd7057c0a54e2980d6058c0a54e238a0e37aa6f2c195121b2434707472b8bee117a388c2c726851c06189826c8d9f11ac72b462fa58e1f5a1e4c2c706a6005c00c818708ae0a2a13ac0e10c8209d214ec06b24f909d638092a5001a3a2c317871122c2072407080d900d609d414e8e0f1c4a4c8c0f08df30222478406787170e322104417873b0f76061c2958e8522ea11ac99b8e80853b01ac38887010c5e00349528e8b0da609d69529161039238647008d7f1cee39440f0872b1bca033c088871710821cec3b487c504ea17dc295845f078e060c22e8019030e0f2429c86cf05120d5414e914084eb072439580cf0e3220bc3dd8e7104ea45d41898e6f197b141c95e462f8e024a9407080d90d8a1b0436181ed0c8200341db8e8b23ca18bc1d082e51cee39447308e75197a00e4110846b056639c42fb8b34997b1c043888e01254a45840e480dd00d609bc13685d306260ca47378de5095e058c917462f8e020384320800d0d821b140f683b723ca4a9474587110d861aec711862f1c1e397c92a82b304421c0495287112646383c0e480dd00d609b4735831306520e346f9879902c60444374c82f249118be3888701254a45840e480e101ba0364035862f23d609f4374826d1c5232f401c82210bee4c92374c7110e024a948b081c900d618bc067871b10321e6c38a883f0e9207b4189838d0c4a08dc682835302f6393c0fb83290dd1388e3888701254a45840e4806b1c0239dc31780cf1c4647aa8f2c0e10c820b7c16e91e524b639da8f2c2dd05be1aec5ae82dd05be038432087110e024a9492d9322a3a3058c8fa4e2384fa1c6471691e5105e47446f2872f0626058c71151cda39a3a042538e84a4cf1c540675263a3fe39c292ac3a106a62f2a8f2ce2d1cc20ca48e84e8b857a0b04728470181c219043804e11a2c237f410e8de6952f12a425692688e5712a42568e7122ea39ba380c70103d21cac520ca41059a0b3c71f4a419c9a0b2c73b472b81e21c040f081e90e22072406c806b0d761cac7268e0f1c4a39dc8f0808b019e1c5438c883f105e1bf43ac8a411cbe0a5410b82231c6e09e4945826302de0c4c7358e8b261e3a32520c7111c1e022c0e4806b23c2033c38b88410ed21cec07080d501b20d4c10e8287052e47940c08185002e00142958e8522ea119c740846d251236fc8ff92291d111cae078870103d2290454b872b1c2209ec92a4e1183d21b4c708525589620724035808b03d2379c2de86d30b72038406e80d90d7639bc72882950072107254bc70103d21c443698e00948312c438881c9011a2a5c6fc821d04f629028f6c7bb081939060678d798e2a20fc37e8080952f12c407881c900d6022c0678719105e1eec38b88410f8a1da439d8715107e1c2438081e103d2038406c8a9722ea119c235846d077a35e41e684c123fe47b472092551b72067c9704e41811639046d88045033e028292ac06b24a947b603591ec9af30364070870103d2078425881c900d6022c067871710821cec3b487c5152e11ac1de91750e3220bc3dd8d7923db384c92a8e1a9af31c040f080d901c207a425881c900d6022c067871710821cec3b487c5152e119c2368715107e1f4c3698e730ac2131a54bc08b0962072435d8a970da638fc7088d7f1ce214ac2fb8cd90512117422f83550d9e498a54bc6bb1c3238741a985f70a563362380c7010e22072406c806b0d7637646ef808b152e4cc46bc8de1052a00e41118ddd04f24acc6f982cd23da03c46f351ed81c203742dc85bd083a37a26f3d1ed04c935e638080e124ce1c046ef82c526622a5c3888dd9011635e40e4806b0d76379c6f5852b0bee336436786d306aa37949508ddb01de033c38b88410e761da43e2828908ba117c931c617002e0f1c1e491410342060a6f3c0e101b201ac8ba846708d637a423683bd079a16f46f38045081a38863db883f0f5a0f8a54bc0d90d76085c10e82951bc11c06337866302822a5c710870106ee0d0413d92f106ee050438881eb02220c5416580e101b201ac35d926306a64c9c13382630b72085c322829526694c9e0e4875d0fea1ccc0a785430a9637c41018c98a5e31c440709326a4c71aec9788c6c8e032a5c13d8701152e498c9598e76a4c71c44700808b1c2207242588a40a41717dc7284a41859a01ac07880cf0e3220bc3ac862904c91c060a08701152e4a8413d87111bea022c0e480e101e2290425892e725c63852710c70102821c449948e211c024a846fa4e21952e09ec994839f152e0384710920b1c22044404581c901c201ac9318e7301e6128c06787150e2e1c6441f8841105e1bf4371873b0f8a1d6413285b90c8a) (q (ReplayFast.packedGroup 6 0x4d86045806b019e1c5c420873b0e2a20fc37e817d02ee09ec9a980810b7a001473b9323030d498e52082c32361492636186c501b61aec26087b724920a4414a8223057600e4204808b00d6033c38a883f0dfa12fc23484870c9239e2924d2631cbd1ede0eb87b69af3036c35d82950522085c14b923c8f6f1edc1408d7d0f6e09d435d8d79073a0c4c25d808b00d6033c38c882f0eb24bc49248e44a5e3022c0359361019d1ede35d8d790976036c045806b26e60a541119379057e3914713804304fa020437e883f0f6e4bc29bcc0db0d7609d41cc839f26e60a4414b84bb00d6033c38c882f0f7618f48f585b904f648a472253739c720afc9b9537586a62d826bcc4bb01b6022c03586bb26f24dd414a822326f638fc71682bf1af14dee045806b1c9f0b0472753798976022c0359377857a393e72780cea6eb022c7288e3905824dce13d91ed26a53a0674086d31ce612d47374e81a6e23a2425a8e80a6e312dc25e8e7ca6df033c9ab87169cc712f47314e2b9c5607f29b6c3c50e554dae2058017078a053c6f553699ab64d9e2a18d3ea6cb1aec66a93638a8633229b0c719105e1eec9784e4fa3da1c6441787bb0e2e210439d9229241e393c7385257a4ae033a9afc2c523b14d7629c9140a417025490589d8a6b71b4c7445359830a061c22c85f50bf21b4429c8115022645029abc8410f894d5604a80e288cf025c233532780d64c9a9a9c06b019e1c5441f86fd0102001c6f3535188e245029a7c6d31c994d2671f93251ced05fe04b817ea64f10242058411077a0f14940929f1d094c962de86251ac94bc68f692289c9f07540be808b002e0f140c383531c9d4bb63208e76a5c7033c92c814aa503025c2354daf83aa022c6d752638c923962916c315241147d603586bb1c86395404a829504f6085c1324e4f917a4bc26d7c111163f0c5495e417d82fa4bb458f8e4f1b5e47d407380f3001a498a8facb1f02fa4bb47278daf1cee0b2404b933b03ae022c03580cf0e2a20fc384800d0c9239cc8fa9262a35f0a6c8d751e18c463a0e04b806b23c136be0eb808b1d061b4c6d751e1a41e10441de853d23c211a26d7d33b058e01ac0678719105e1eec38a883f0fa61c248ba8e811b5e025c9928e8923eb0a6c25991afa3ea36e2741c0e701e64c9a727c0f1163e05f47278e7705924bb48ba933b03ae022c03580cf0e2a1c6441f882f0fa63a0c9164e499c9238f2741c7590f76025c6d791af096611ac1de86291d0548b673b92e31c8546be164827500d61aec7238e73043a16f41ce831304d1393e0be92ed163e075c04583530da6393c07380f32649393e726821d058e025c99d806b019e1c5438b883f10821bf43b482871cf20a6c1e68dbf090e11a20bfc17f08d536be03580970a96150420584c7077a11b42344b1f82fa48b458f92a5001a394258fce4f02fa48b473b92ed01e20b0c04b86bb052a00e4234846d04460a4414b866322ea19ac2f4933b03ae022c03580cf0e2a20fc3848db91b5e02cc312862919ce05ec58f4e77827239da727d22d25da45d40be933b03ae022c0358e5f1c72394416680f125021cbc13a86bb073a0c4c55a8de1235e393a73cc06b1c9a39e413d9343808a0202916c17d01e248b4998d2a5266948b60be837714824bb499d81d7011601ac0678715107e1c24369922c9b7300fc0514daf9b6236e46d785bd04f20a72916c09701161aec72f8291052a0a5c01c822308d238dc236922d0086028c6df52ed82fa14ac742933b03ae022c03592ed1cae0b243698e7101e2033c38c882f0eb20034998415986260562976c17d0a563a1499d81d7011603c497652e384f64b8a998c2c904ea1aec72286d31ce20e741899248a5db01ac35d809502f20a547228223059a4cc2924c06b04f64762914c49f00d60f14206520f80d610328f6c5b90c793a0e03591ec8d9f09ec6f3417d917a19040be86cf0a56075c04582750d76127425e84bb1cf639c49248e83073a495407983130222141c15e92bc8d9f14ac0eb864101161aec06d849d097639c47418e5701e605e414a8e45044638cc13c92e682fb22f49a286cf058e4d0c29581d702fa022c03592551d06044407984a3019e1c5438b8719107e210441787d30e761da43dd81810c823a0c25180f301b6037c06b84bd1cf64bb491482868d9f14ac0eb808b0d9e483c04b84bb005a11aa9a1c8bd00ea05f490782c7268a1904045852b1d0603cc0eb806b0946033c38c882f0f761c5c42087690e761c5441f87d300ea09d406d80d7097a39ec976828724520604997c10902a94bb6035821700320874206932f1c8948a60cd86c3052e48a405a80bb00be124a914ce83094636ec04e8541098d483e29581d701161b3c9a692ed268648a2367ce8309464bc20bfc02d01c505f69a2817d0a564d240bf817b04ea1aec92a8e71073a0e64189839f23a238749078e6482fb14ac35d835302fa00ac013802d01be0a54367534980ea05f42959249268b12ec32052499ce246bc732417d8a5605f404586bb06a64d14924809502f20a5410b8223269a39ec9a484b50c814d3635d934b812a0a5401c84bb08d54d260358e7b1d06391471984bd01e6128c16582790c8a16e46f3534586a605f491488bd268712b4295808b04ea1b0c97880970976119c23583cd09364cfe07e80e2a5e3) (ReplayFast.packedGroup 6 0x12fe5998663081219ac2f486bb01b609d40cc8035052a1c4408480372446066c07984c1093a04540ca806b03ba12fc234846d163e496c04680cf0e2a20fc38487d3098e155c2b093650506029472486231cc738949208dbe9c93150c69e4b1f8e2203cc08a819500d63924731808d019e1c5438c883f105e1f4c3dd84c723c214f46f98b1f1c99398e72f85bd1c71392638880f300d64cd40468e489cbb141428091409c9f04543698e0e9c93033c38a8719107e20bc3e987bb1d0538d62838e6a9be325946dec11504ea03bc07380f31c3e36f49208e0888af141c7358dd480ff04546fe8b331bc21aec0498275033204646e5815f0082065403584bb097a36046f884570a0e01fc2058e27a4561bf2711c11504ea1aec7008e511af3024c6bc4df1822a09d435d8e051af239526c0c11504ea1aec7038e571af336d40cc4965a3da1c76035808f0de248a208ac0f1022911761d08cb482fb0a6c5e84159a4da37c208ac115267645b408ac17d02b2045409c800d1c4618945cd417980d609ec6bc411582b2045413a86bb073a05e415e845d117a0c4c0458e47066a19046f693710222074c65e445d82f20af413a81590d760e74189808b00d609ec8ec875d0fea1c746c04179822a056445e82750d760e741898399073e01ac72c809502f2480c14a8e47052e085c13d82bf2479056608a817d011601ac0eb8159254a3a2c067871710821cec3b487c512ca389c7248e351ce639dc73791751ce2482c2fb872b08ba005c00c846d03060a240cd8297053636dc07f80ba9c6b3a2c0eb808b1c6939267138965022a075c045806b02b24a9474580cf0e2e21043e28715107e1c240be8e491ce639dc9b68e71012e47fc25991af1b6d39267138965022a075c045806b02b24a9474580cf0e2e21043b4873b02fa38d635d835312d2061c0c28015021a066c143829705360a6471a86d31bae36fc71b80611c9138d635d8cd90c4a3a22713c159254a394499a8965822a075c045806b02b24a9474580cf0e2e21043b4873b12ca389c73984b70c8a173c73a4e27822a05f404586bb06a625a40c38185002a04340cd8287052e0a6c14c88bd1baa36f471a864100c2035c05a4965a54a396425b86450b9e39720acc11503ae05f4045806b02b2290406787170e322104417873b0ed21f143ac8e271c9e25947398e6f1cee45d4738872b0782107c736496582fa04547408a4103ae022c35d835319b2061c00a828705364ab44b292c51c9925960eb808b02fa0d4c0c381090d76259413a806b04f6476493883130c52054c93e4e4f9c4e04540eb808b00d6056452080cf0e2a20fc37e8e4f1ce639bc71f827b083e4d0c7364e4f82b24d3c71381d7011601ac0ac8a4102fa09ec72780950ee618a413d808b00d6033c38a883f0dfa398c8ef4e4f82b24cd23b9c095019e1c5441f87730d76495c6f38313042e49b4149829705d5392607f80b49c4f198c0ac866b081217a40be934902b24d3c0ac81d71482198c33584090bd205f4992817d022a389c045806b019e1c5441f86fd1cf210d47464e278cc619ac20485e91c8e4c94744415983ae39240ac82bd02fa022c03586bb019e1c5c420873b0ed2393c71f835312d2061c0c2801503360a1c14b829b053236c494a8e269c9f1c644178759096e01ac13d92d282b304540be86bb1c8e05647394e49917a045435d8e471cb239cc1658095052a0a440ea8217052e393a08ac4a302291ede1a9831518d9056613d9374822b04543db81589c4709ec7244d8183ae033a0acc649022a0564952922f011601ac92481d5019e1c5c42087690e761c5441f86fd02ee36020acc1d7022a49243248e23012a0454520808b00d6033c38a883f0dfa05648ef8e4d04f6398e040808b00d6033c38b88410f8a1cec0be803d00120014003803f08b2060c7278dbf08da066c14b80bc9c4704545208e229c9f022c03580cf0e3220bc3ac817d04f647ac131831324d9388e045806b019e1c5c42087690e761c5441f86fd022a05dc3248d819cbe4c8c727411582b209d435d8115073a360432083231cc5360632082750d760e74189808b00d612f4721827b057e075c97380cf25ba395208ac15902fa022c03586bb1c464a943208e8b097612f40eb8d811cf639bc72a80cf06a61c5c66c88410bea17e4368873b0ed21f141e4818708b2045408993509c470564320808b00d612f40eb8e431cde0b2c13d80cf0e3220bc3ac91ed1c8601ac93891f4956b12f43204159956a05643dbc00d0c9246c20acc1d7156a05649528e2282b32ad43db808b00d629040ac92f1019d056652087150e3220fc41786fd0f761d649938649265201d413a806b1c9a4ca413d8081000e05641314ab58c821ede55a87b725e3075492447b78f6e4a9455a800d1c4748bc045806b019e1c5438b883f10821bf439d87691c46393c1a992498c9239da727c17d011601ac0c38005002a020416e82869c47192472f4ab583ae12ec3db92a504ea01ac35d8e4f073a0c4c19a8ab5057a022c03580cf0e3220bc3dd872f26d64bc47114ab58812395c6f083c5156a141c39a87c10815393e25d808b00d64ddc25d87b7254a022c0358e4f1ca11ede0eb87b724c6022c13a806b0d76033c9248719105e1d649b0839d23620c4c96f8e48a6c31edc93192490502498c9b0934f1c7d))) (q (ReplayFast.packedGroup 6 0x285a398c2bd1bc11c4608a82bd1bf91ba6133819504ea1aec1ce8323073201dc03586c50d821ba4049922303324ad408483bb040a038c24e8711019e02340478d808e23099c13a86bb073a0c8c189806b0e3220bc39787111b9a0522388c26704ea1aec1ce8323022a4bea374c267032a115e13a86bb073a0c8c08a8dfe832b03c413a86bb032a115c0498199006a0a546be4457822a0afc6fc419588ae099c08a81950dd2189c09c46e9a2da115e22b84bf8d76024c13a8199021200d4911819b1666099c0358399073a4a8414a839f062635ec8d8808d019e1c5438c883f105e1d2439781f70292376a22bc26706ee04547038df908ae127425592ec88af09ec08a8e07011e099c13a806b0d76033c97387191bfa20bc3ac929b0739099e08a827500d61aec1338e0125fa024c599819901e200d401b8109023212fc738917508d639bc24e84bb0966388c14a922f1cee02340ed8457019d12fe08a826725fa380435d809304ea066408c8dcf02be0424014803501e2065404784bf1c7e4a947288e8b0bee39dc38081db00d61ba40674701893a129c9a38e6e8dd301ac37444bf822a099c97e81db04ce045497e8e010d76024c13a81990232373c0af80f123f21bf441f8715057e023c035932a84cf099c25f8077254a3a2c9a281dd22ea025c229811504ea1aec38091df1c0a066401b846b0966192473e4701812e09d403586bb0e221c040cc80f1006e042408c846b093a12cc3988457019e02340448de11b6649046aa445780d61c64417872f0c92115c6f6473180d6397c6f98e831bad1c0608a806b1bb2458470780f1095e033c38c882f0f761c0499b92808e2309d45998701250200dc0aa4701822a383c259921c897f0774160826722ea025c08a82750d7612fc7028e4301e22ccc0cc827b023236f225fc26705821b3c04b82750d761c040cc803708d612fc259935a8e030b043678453022a01ac7078df9253212bc078827b26a61bbc00882648d9f045413a806b09764d349408037079a46dc7018df91bfa0114078827b01021bf441f875525a5099e08a81950e02099c9528de516663a043808267254a379435d809304ea066408c80f116661c4403586cf1bd6374c72b804102be0234398933b019d1cc603591e88d9f1c0413392a51bca1aec0498275033204640788b330e2201ac047932b022a06549528ce700d61c5441f86fd0d9e17dc6f88dca8d9f1c5441f86fd00d637c46eb426783ba1c043678a4112ca1aec0498275033204640788b331baa1c0452086cf12ca2ccc337866306821cc425492bf052e023c35d809304ea066408c81092446066c0788b3300d6033c38a8719107e20bc38486fd0e5e2c7c13393411bbe372404f815f1b6201f415392ea84cf023c03580cf0e3220bc3ac8715107e1c2414b8115032a09ec8f5862324da379c1338455000e086418a80a31bba0a9c6d447318e62398a4b2c1151c1e37947038e051bf2023c25581dd04f603c408a819500d625946ec83150c46495a4b2c0950d7636d413a807902a91b3e3808115032a1b3c9528de5166603c474087111bca1aec0498275033204640848b330812473408a819500d6259404780cf0e3220bc3978ce71b8217dc9948e6b1bad37060358e351b95339e73c8df292cb01ac72b8deb1ba602340af850725c51b3e0ee87011482393c0498b3301e21aec13a81990212046420491cd00d6339c0678719105e1cbc6e087011482393c5998ce701e210248e686cf257e0a5c4b24ce78cc6102433585e9011e3a146f5929f0a0e26e24b2c27b0812198c33585e900d647848f585bd19ce0de492b46cf9c9e03c420491cd00d6259499a8e63011a087494f86ce9ba32c9c1bd8b249b7b37a46de8dd09cf714a429191409bab39146f58dd304f636f618a815f241125961e284a7011e0b0435d809304ea066408c8109166601ac06787150e2e1c6441f8841105e1bf4371872f0eb225946de8dc19bbe38d46e44dbd8d76024c13a819902320424599806b043a006c0208dc104f60c548ec49658d76024c13a819902322ccc6e58de123ea38e2380c64104ea01ac35d80db01be127425b84bd1b7a07744b28b33033200d40848119052a3a2c6ea8e7b1bd23744047815f019e1c5438c883f105e1bf439791f902921c047214dd58d76036c13a8965033200d414a8e8b02322ccc0ee84b701be375413785b90b9e3a347434df1808247926eac6bb01b609d44b28199006a0a5408c81091666077425b8dbd093a01ac16091af011a033c38a883f0dfa37546f88e451bd647d46e94dd59b7a391c6f68dd523eb057c8fc4df1893a0b040ee84b71be1259608a81dd096e36f425e849d1c0e382470282c112c91cc635d809304ea066408c8109166604540ca806b011e12ac2fb8e391b9637840af831502921cc440c871b019e03bc0738e15248236ca731c1dd0d76024c13a819902320424599806b1cbe2c7c046933b0e62206438d8e63019d478635d809304ea06640848b3303ba37cc9948e4d062a4af4731c0ef01ce398a6f2c1151bc946c66f091d11c291ba6136871906261ba258fc06b1be6375c58f8e4ca35f127406d806b00f6360471c8de1011e0c54067925925b13a36079849d01b601ac38e8d811bd6374c741c08d0082057c9894e8183b237cc6f58e798bee378258fc31525ad) (q (ReplayFast.packedGroup 6 0x2a5c03f8d8900e60e7c4868df704ee153c0658daa8343045470086c10d8a0edc6fa83a100fe36240d084431c1906866fa807f1b1201cc70382370d821b0c70485770ac233fc22a8ced0196125a08ac1151ce2068471f852b00fe36544868e2d04ee115c71686c50d86394415982991659068608a8e71034239d403f8d9508861cc673b86491ce5068671f81a10e4f01fc6ca84431ce9068670c81cb011603d403782bf0952033c38d88190fe61c5441f87ef0a5618843608d7f0d7639cc2bb828b0ac233542aa868b0daa214442a8853108e210c3c881a106ae0bc462841a18bea1afc0d084710a750b8e1bd8726852301fc91c4115822a4c3c1718291022a1b4c3984457820201cc04a86bb121a115c042473185820754045807f0cde198c6d18e4d00e601bc2958159121a0c4c1a08e3703c2455c10c82770336098c3ae87f50e824cbc0c142e38522045436982e28a9f0a8c07591ea85c70e7c16081d5011601fc6d18073121a4cec17180cb1b7d0b8e71b80eb05460b8a22bc02300a6222c14942e39c9a38dc037827723d50b6e35d8b1e852304549878115052231cc37442918d821b141db81c305221b4c712429187421b4c6df852b033e2bb208ad2b30d861b1408a80950d760a4414a822305760b6c07e802b00460b040ea808b22da038c25b84bd24ea486435d8095052a088c03f8d8f1c961bcc96891ed0ee50b6e08a86bb012a0a541118291052e0b040ea808b05b639147198e1d00de09dc1d080f5254d0b6e08a92b30d861b1404a86bb05220a5411182bb042e00d4015829722da1b0436283b70582075404582db01f6038c25b84bd0aee49d41718e470f6e384a171c6c10d8a0edc337866305c60d04295815885c7022c0ea82c112ca1c64417875923da09a4189815285b701fc6c78d8b25564b4403783a123d5045695982c103aa022c03f81151b36391472b806f043a0d4c16d8cad050f395c36286c30d760adc6dd829b01d62f442a7828685b7395c1a986c50d820edc70e83a102fb1aec6e18cb4822b1cc43aa8d5502fa32b41a982c103aa022c03f86bb1b1e115c725806f043a12a408a88410e2e1d5c3cb80cf05b6056465a831305c6476216dc07506a6075404586bb073e492c18981530212061c39f88190eda0a1c16d8b6082fb0d4c36286c3056e290403f86bb1c9605f46c14d558582075403f8d911c7201bc254852b195a01fc6c88105011636cc07580cf0e3620643f98d55041a155c2b585551cb613ec2158e549aab4a0c8a84ce78e36033a3aac6c10d8a0edc22e8c730d8a1b0c15b81c30eaa0d4c29586bb196a2f441d0829b1b591d566d98e15033e0e842958aec88bb01fc35d8d911b16392c1a9845c8e631cc43aa8e3906a6339c6568e391c8e1b1436186bb056e125c6d8847305362f32673c7551c720d4c36286c10d760edc70983a1163f14ac65a47558e621d5458f8cad80a64542639c05300e6486258fc6c3092e2c7c1a98a418d8a1b0c15b86bb0a5629045e84b1f8d8a1b0c15b8db31cb214ac2398be9148348fc486c05722a11d5639882c10d8a1b041db875501f601bc0ea808b11da0d4c10e89650e2e210439d8769050e0a5c942890d033606140c0811124a925964b28e1f01ea4caa4b2c49f01f2033a486c0fb00e61b1494281c1022e0552476c6c10aee385472c87b7874214ac2b08cfe8eab1b0436283b70d86125c0e186c50d860adc36086bb0aee1d541a9852b15c2330466a8cb517a202740f98dac8eab1b042bb8db31c2a396423983a10ac233b2398c2c103aa022c03f8d8f1b3a364403780f9093e0d4c10e80cf0e2e210439d8769050e0a5c14d82991b063634048805d0e62453407e8d85016a04340cd81808e630d4c39842678a561b4c13347318d8215dc03f86bb1c9636746c5856119a91c9e35d8c7318da115463447118c4632b2374c07f0da6368a368c02b00460212367d287014511ae36883511cf5115e3378663068201fc35d8d8f1b0e365472587b68517386436085771ce615846ad42678d82099a0cac19522ad099e2bb82671d1109d6486823684cf1aec1a986d319aa1584712417982f2054a0cad283237905e601091bc822b1f143b4873b0a5601fc6c78d951aee08741a983c926b20a2a066c07f1b1603dc6ce40cb80a64862063c52b1cc901fe133807f04ea1aec1ce832307324a9436286c1018e0eec920923304b2487c91f40c784ce115c03fc267019a031c04b807f017e0324133811504ea1aec6fc80cb1bfa0e641ce8295073e0c4c01c817908d5032e08a8df904f6031c8ba8e0508a601fc06580bf0192099c035934502724a643779270818f065406344bf90321c9a0cac267019b2ccc9508b3300fe076c0e88dda818f01fc05f80c904ce045413a806b0d7637e413d80c7012a480c14a829707320e7410b91b2818f09ec08a8e0700fe099c13a86bb1bca37f41ce8313018e1d74320863d0fea12dc25e85b90f7e38249148e0480ff099c03f80f1019a4d1400640cd80fe025c13a86bb019a066401b846b093a12ec93184be819b01fc8ba8267022a01ac33586631bf2381413d82bf0d9e04e42f484af0b7a384447692e680ff03c4133819504ea1aec1ce833506460e6495280770d8a1b0437480cd0e22024c91192b5001a0eec92082052466038c39882bd04b2372c03f82d102be) (ReplayFast.packedGroup 6 0x167633d859c901301d49094737906e1cda3ffc83710111e3641b878c8ff320dc3ff47f5908e1fd2373c82f0dcd1f7e41787de8ea720bc3a94725905e1c923e1c83f24cd1eae41f87c28f531eac3d447958f561e523c3c7ab0f0d1d963d587648e8f1eac3a347f78ff21fda3f6c7f90fd91f463fc87d08e8b1fe43a2480d9046204a405c8231015200641188008f9b214c3e6480590a620323f1c85310091e863d087e28fb71e843ed47b58f421ed2375c8190dd51f8640c87e08e9f20643a746e390821b8a3d7c8410f5d1d4642087508d7f213c35f4825909a1afa3fac8450d7d1fce42586be8fe3212435f4661905a19823f7c82b0cc11f3641286608a771fbc29d46eb8fe214ea00dc6eb00351b9e373801a8dc71b8c00d47c580de4d7a3ddc11100da4852385c1cb0e151ede33e92ce8f3b1a548d440bd812202f205cc091017109b603b826c88cb025c2324469812e11a2138c07704e109be03b826e84e701dc1394295812a0a52147c095051d0a4e04a829286c71aec1b1415b80ea056a05bc091016d02d604880b48177024405d415580ea05521b4c6bb06d10d9635d836486c31aec1b041938126064a0c8c0930321065e04981968f3701fc951479780ee448a3c8c07f1b451dce03f8d9e8ed301fc6ce475d80fe366a3acc07f1b311d5603f8d968e7f01fc6c8473980fe363a398c07f1b151cbe03f8d868e4f01fc6c1472380fe362238dc07f1b291c6637f88410e4604d238bc6190d990ec603a83b08e2b05bc0fc470b811604340ce81808a9f03f404880b7016a082c2a7861d06e20aca380c20d0792082a374c1e12581153e07e8091016e02d4106820b0c3a0ab48a5446b8c3a0aca22ec2c101ea0e84175417980ea07840bc441da4861da21e4c6db07730dc489b43b180a646f2171c61d09250b6e03c841c84eb49743cc41998fea1e720cac3b90d920ec20acc54317e5033e3d087cc818f20fc39c4085819e399404280cf1cc102160638b33019e02140ef866f0cc60cec0ac86bb012606640bec029006a09b20acc0c702ee19bc3318b33019e0cec8e286c10d8a0ecc042815903be4904361819502fa125c21b8498810b031c06780850515099e04480eb0546012404f40cf818e024c03f86bb019e077c0cc8029004246f46cd8d9502b3023c0ef92230362066c9208b3300fe361c96a8d831b0a0b0403681d9008e056404f870b10821c5c995415980fe0a5c14d92bf1b21033e063807f05b6031c03f827504ce4a9474586c10d8a0edc0638085011e2ccc03f92ab1b0e362c03681d907420b8c6c2810b02ba12a406787150e3220fc41787490e5e07f40a4814b062614f40ac42e380fe36446bb86c50d861aec8ed8d83056e0a6c9778bdb179617d42fc846a85b702146ca4275810a366a133c0c7166619bc33183410d821b141db8344810b0b6c13a80730d8a021490c80d504cd0b6e08c930d236d05f60be8158832b06546f1428b80fe364a13ac05501261b1435d91dc84cf071c911417d88aa05f20cac3151c7905f61718c7482a7090489e40cb80da01bc6ef40c781964a9406382750c7a173c70640c7818e032c0be807f1b2a04049528e511ce201dc36286c3121a021471682b300aa014c94180590532373c6db82671cd9031e0be80cb00ee0b6c0a9828b032a19bc331833b018e0562145c1010cc61b040429283041e0d3429086b1050f110c2b8415382fa0b6c080828b06a6032c9528e8b03aa458403b86c50d821b0c35d839f0766243404282b30046008402a805325060a1c0a9845d0626492c3ce87f50e820f246e98dbb247e068c558445d80ee19ac33186c1069209c42f786b1085e177a1e4c1d50a561b4c93e415380ee07841948152850f0b6c065807702fa040436086c5076602148e5805300461b0c952890d05660e7c14583531d1607548b0811504de09b42a785b906260ca492587990f3a1e6c41787f510321eec3a0876d079238cc10d8286879307541e484a90a56103494442db85160d4c06592a500fe1b1436186bb0dd211742aa8b61196a0b645e88d930566088416d455580fe392a22ec0cb0d8a1b041d992a500fe1b1436186bb05b608846c682b30532392c5e842db80fe04546cc80770d7609b41948d871c964b82145c17d01964a9403b807f1b22040472b86c50d86243404282b300aa014c94180591b9636cc91f8e5304cf12640d18477156506860f080e282fb05f4393817d1ce2032c95291610e6222f43808e19039603d49528e8b022a39bc03880cf0e3620643f9871710821f141e28e511afe1b0435d8e730aee14ac2b0828b08b233542aa85f50bf211c41aa8e5c82fb1b0436283b701964a940d08e1d1cae0e841a9817c8343032c36086c5076e0684133933108ba110416d473b8442095216dc6c106a60b6c2ba92f30bee0e84712426781961b0436283b7254a068413388ec834322f406581150d821b141db81d5254a3a2c8b088ed0342259438b8719108220bc39d87690f760f2431e92a5022a06842dc85cf0e7e103473f445da54a117239fc4a7093e39f22a7c6bb00e2232c4b88901047e38c222bc07f1b41068636085770d7601c472a8e7d1c360d4c2b0896a822b12f49a340cb83420454703808f1c0237e416080cb00fe362436286c30d76243422b8df71bfa0acc13b82991ba1032e70081dd00de))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c18c4f8b9f163c9c0cf8f8ca4ab48f4018826d24960bdc04a809324aa0c343be92511f26051c18a89ad02f63e927c9cf9306a63e2a92ac093126e24cc0bd81471f15494617b878125720d640bd89ad10531a4c414524b85ee024c4368881061a05ec3be8f8b1f4a4ae418a8358a49314d43f852438a5e1afa920c0910126070a81dc091012a024c7a8829b207548fe0488095056148f606c802f02b5171e2e38676a473024404990351f4a069c7a94dfb8fe61bdc3264d99812a024c1ae8dfb1b3148be3f988010b35489e40685fca44b0e1c4a85223803e00c412a521f9c1617f290bc787242d48763058958a1b30bc48c7504b812a024c82590d906a6438290cc6791bed485e41e86a0a42b1bc42055213845209ba907d1fb0291482e02f80b8a3f3182c14191c125720d5a117c22f046219da8fac08d057a4bfa8f6c0d509ad47a62de8410a3cb044474151e1811e12a43e151df82ce053283ac55d0ac241d28eec1e706be06428ecc6890da9475e0f180e2a39b088c14951cb8c1a397a889d12121a216f488951bd8afe44f28d9c5a3236344ec35051af8afe16828d4c47308de3cda8c2cdff0bf93f4e37b88389baf375c2054fa19b963e840af816d205e17dc8034fa19fa6059c7c985f71f413f4e7de85f71fa545be79f81671e4d452e36b914aa2c31e84383514b868a1ad2891c10501fa3cf2813c52b08b13f3614d809f0efe1e3a7ccc5f708b53a360e9811103013a2e3fb88249d13013c09a4e87821604447944e858dc61bfa741c06d25c53a0603285ab04a939fe032803a9cfb164473dc6990ced39e61b8861d01560ada20ec2bd05d610743c74e77857a086c14c82889ceb079408f815a9ce7073492f814c9ce3079c1af83949cdf0d7c1494e6d8bfa39ae1bb828106c11e9e8c487a69ccb0acc15b890d03660ab4391873f06a61c6a731c38f05fa0d82730c0b3038d397e2be859c9cbb170c72dc7e30ff5396636c86cc9caf189436a4e5587ea13e2729c60d2381394633885ae9c9f03fc26b4e4d8e8e06ba725c59b1c8f1fe44084e458cfa1fca721c0ff017138fe1778787061538e60f685749c6f20cc6e34e018c0e3802712c6051c490d6e1bd835a9c6b371c41a86791c67183c3f845ffa38220142ff4e3187f613e2716c6db0ae138a6177837d063127563f9880d0c0126e64ea854b13711e4e3c9918925ed389631285fe8f9f20143e74e2387be13c270fc3f7093538763d787d488ff1314307847e9c3704f427b4e198b1e163401d4df58a6e37d270ac08f011a18142ff4e138d3e38461c583a2840f081c10080e29c1b0db43664e0b901a1fca704c36b0d99380e178835c9c03023c0468df29bff20d44084df7a62e1a7a6fac08b011207cc0d64df38afe18026f8c35f256d37b603787bf24f247f493f801104c937ae048933e9bd300841274de78d96124a3f7c5c310161fba6f2c05f016d378e03082549bc310347138080907f01b4283883f22ca053a6efc1a7013d377616083a10719376e16083a125fe06641c64dd9808a10346ebce271b89375602980b69ba712dc31f4dd18c3a12626e7c1d9062a05226e6c4fd029d176e0f481548bab17542ed86769b97372c0af816d204d372e7cc81671f990f561eb83d50ced370e04682c7244d370641082649b7f45440f0802102a936f641082629b77128c3e14db980ea07a40714db7806a04fa6dac03f08fa37146d9d1d7014136be1cc839b06de36ba6d8c52f0fe1068603a81a09b5f0bf48b54dad877e102a6d5c62f098d36a696481f89b470bc41ab4da188fa02826cfc56503f136762e682da9b3703541cc42ad855e0ab43664d99a57247021d5c3ab0699365e1d586cc9b2b1f0c38f86fd0f8202046c9c00908153646283814e897f1f0c912401b897e006a1e5c3cb05b5363e015824e9b1b14e458f4d8ba2b2095a6c4d2c70101361e02b82149b0b0c4c1a24819877e1032170c2e11031360e1d48344856b078c10542b1856a1b2c1584d818c1a1fd26bfc3f70c3246142d74d7b8e3237126bbc1e9258135561a7839f072932b62d58250979703fc24680b8963f1afc1e8c7a907450f3e1e883cf0ced2ac602e82af092202e254bc1d70f85290603e91fb0f7525c618b87810ef9259629887f49203015410a48ed857e09dc44548cb822e4c340aa488b81d60124151884e90a7045c0aa454f82c61eea19fc05b036e153a19bc3370cd20cfa428d27708191db63b693330719213e04492608d9f0224367484d80de379a425c06f24ad1c76253871c8ddf01c43774849839a4942423c08d1c15211607984c68e57023c3954843859636ba420c07125bd20fe254926a906f022490b482f80c245ba416c1cd1c5120ae250920e904702246dc4819858a4a4a409c061049d0206035808080fb01ac03e459f8cf6167a2d0c67b0b410606045818084c701bc13140a38112028a144c08d0511060e0458182830f022c0c3440f80e2103a206c0710819027e044809e88b7023c22d440b80e2102a209c071082510460388410830b022c0c2426980de09a2132c06f04c9053e036814e829701b40a5414d80da05320a4c06d0291116604784588143022405040a581120292187c67d061d0c3633e830c862319f4188430b8cfa0c2a22fc08f08bd1a8633c86a08d4b19e435245a38cf6168a2cdc67b0b35) (ReplayFast.packedGroup 6 0x13bc22742e180e216f404785f7043a249c170884c924f0b74144929105ce4be2491c40700c216d248ece110d49246e0e181c7023246d248ac7f3101a17ea3f5c80d0fd5243e0aa834092170dac731490780ee09bc01880e291ff20cc3fe859a91fb1aec70448f38db645a2477c51f2335231632e830e917715fc2cd48b5916a20042ce86550cba1a848cf830e916b1e0c41c830f1163196435048ab83c64d52435c58b10d515a6363849b0ad213c2450c60d0c4a15fc72585fa913f188c2c285fa912f0dd430e80b3056d21ce1f783ff007518fe1be83a281b7017c05e409b81b61b6404d83710ece03641ce83b286af19f446240db81360dc4048809501b617cc30d82b681b71d9c1ab88ef01b623cc31f862322050d5e3b380db012e02541ab90db21f218fc4f885f722050d5e3b380db0c7e00c4136835710e6440a440c7f9103d21ce311895886af097c85f417b82560c3a04dc09b02f625ec4a286870d420d5c33c8907124e4c5a438c3fb08990d5e1ab896f110e228429989688a4f370404043578a5e25a2150d0db05363dfa0bdc09b02f60d5c4b1417b8a3a1d9c36c8963128a48f406d86b50d2a25cc32289750c62404c0a3887281371d9c15085270db6026c0bd851d0d6a247406d80d90d2a246c322839d0c620e1c871417b8ece221c06c809502f622d4141839d070e43520bdc76710e205ec44082830a9626fa440c09501264112438c767244a21c414189d890e3036404a839d21a921b628e86b48137149c150809b13be248c308888711760bdc0bd8533116227da435c5ed0b5d149e1ab89ad0a8226ca1c2c3851e9a11bc7a4438588e611dc80d43578a96150c4e642a1854225441c2895685431d9c4a88887113e05ec29388fe81371d9c435809b06ae0a8444f895102f6149e04a8093208a0a0c4ac42a1a47a1d9c435809b06ae1a1c29388710542184449b8097012222047eb849907be100443689d2910319e435f878712664bda150c6790122025401880930a6605ec17b90451eae3f6c15086bf0f2a0d6418a826d208121c6435809b247a1d9c1ab852705ee19e4048801f0126180c438853302f61afc6cc8f571fb61e5414f8359207a0c54957904090e31d9c435809b06ae149c4e688810a3621c4825850f135921c61bb89ad24a220c4895452791561a1c3b388710cf2025c04a8093116a0a0c350904521ae20cc29387f490db090c8d9486590661a8242fc4cf0af11a8e89686d486af221c4ab82f7110e0dcc0488093038a04ac49d92f70efa4ae44f58283070e0d5a04dc86b0136219433c886d1156217c29786a310661fd4438c60b116921b633c809101260dcc0e2812b112e14bc43886bf0fea1e1c41986a325ee21b2438c0970122180c30b904310e1225e33c8881126e423c35148658aae227c1b988648137026c4a883858a7a253a04dd23d0ece21ac34385370cf2025c0488087012a024c30887f510661a8c34f850b137e0bdc29b828323f241148028f6f21ae0e141c1809b09524792435c8ff0ece48f4487809310d623f444b817b1fb6051c48548fd8cf202440498373110e071448a812b0d4623f4847c833233a4bda821c3f5093140ee1868fe38f0e20f434f4fd98c061b327ebc5390a66265a7c9c61b0d993e2e30288929da7146c2784ed18b3a399640087829c9b0bbc4d0c131061924f6177830c910f0dcc0488093110d249e305897490cb19e490e892712ae219497b87870d7e14bc4a84933910204c449b49299f4e067c79648df8cf20e1c89848d19c9a1afa462d15b0f6d22ce419919d0f6d1d9e3b3834891630a0c6cc48a78d0e224e33c9318910f08240e148718c1626823b3c6d90ece0dcc92083a9041221c44438929118a224c16e88fc91270ea41b9809511263992443c09706e649041d4808504121b6404880930cfa1b340e286030256221c4498907121e245497b852f22b5224e00f8031247e186c12a48878c060bbc33e801f00620a5c127830d0f061e1c8c48801110e224c35f489b88aa17ea449c097012a14bc4b788e7047a40ec4f585270506423a443c6030cfa237c4e6823d0fe214d44cb861913a6276443dc57f0b3921c64a2892712ae19f41788865061a1e1c04b80850d9a2544301924290cb0244049812b03891d9e018826d0db248f446888930ece21c409889268ecf00bc00f813f01a2085436c80d9113621b44398865110205ec43d8887114e22c43b3851d041a48e2443c86501a2007c10a803101263f6475c825f04f2221c7eb8fe30bd60952458c0d1003e085404988a70ece13f48214767862a09e43b348a78122024c7688e91062a069c76983a91d9d226e0988929118a24dc0bd889b028e24ca44dc0931fb2097c3ce893c912700bc00f813f006209b444f885f1136224c28f88a7028e38c43ce88b104aa22cc120825f1fe52346017801f027e48f404a809311a2227c450885f11360bdc186877d0f02229c17b925691a300bc00f813f006209b491e8f8b11a2492c43948d19f1600bc00f813f006209b40688215247a3e4c4688963028e3e4413d8ea09f273e2c017801f027e49527c5c02f003e04fc0688215247a024404a8093128a21c44938f8b05e20c343c287451f2614cc4a84f93a4b23e4c0f8816312ae1474759525982ca3e4e0d5817b12a13e2e7c98f8b07523e5a92bc693028e)) (q (ReplayFast.packedGroup 6 0x4f263069294a78f04ac18653c585de0c3a9dec4d101c500b601693bca7871b5c3664df38c0e37ca9e0c68d06fa1b529dfc18b03854ef606f9280a7770f6c94048658b0a1a0c4138864a1b319f486c5343a5ee467c6e349d593aa194432986010fd614b24ead1c113aa1f949a153b98462088c2d853b7852a00e494052f38d064bcc6fe53b587ee21aa9d9c33b2763079408f8192a75f3b3c35253ad8dea24f29d5c3770da94ea63fa87f11066462492a86a0a73717ac2c5939aa74f152c6a353a58afa1834917527d8bd649f29d1c80f27432074326539f8afe47a29ced1cb04ee170a9cdc6950bbd4e663be830aa72f179c41953958a9635129c9c63123914e462bf8152a71f181c684538d804a09529c5c02b0529464670191910f6d4e2611185b4a70f133c2908570a70b44b49b853838c4a47229c0c06509354dfe1fc849aa4a34944894537d8f0e24f29bdce250c4a4de640688590da94dde7089128a6eb10147e2c24d0b693efe7df86d31f894dce8c4830ca6e318a48ec536d83be038a9b5c7f51c6d39ce0368e72a6cb183435f53618d02224a705ce250c0a382a9afc68122794d6e0f88a68a6b337fc71252dd8cf64b729a8c1f513f94cbe21f932ea69b08a414a532f884e178a96ec6070afe27526bac60d1ae94a5698b86a4a51b142c6fb4c638c1a1814631497381e625ca170c2bd05c1060616081809b8707546e1484f81d6213a378c4ad0de14a1607a9294a4e31a249384d9981e636624b4c3c112d122d630688b48e2b03bc38a483f83b620fa38ec0f30e3947a6306932ea35f0124942514f80de4a320c3c1d7030d37360ed8dcca26312bc8f44da181da36826efc0471bbd36d60768db4908f0b1c423472b89561caa420c2c91081383e33c91309c0f127c96e4e058c0e46ba4d9c11f136537f6302889e9047039c4114df98dae453a4dcc08b011e381c8ba8e05011a37f49528df9269a383c335866313714d3e35d8197006e4884070928103ce02122aac07300f215543ac5349879a13da9a3c5bd0ddd4d0e32d852ca683022c0468e02937316f42f489b8a67f04ac27b5337937a14f44eb53358a3615c22bbc2090aed4cc617e8338a65f09042ce532b8d8e4ca627886670d694c9e312864ca64b146c36384cf0ae14c8e4028e24a63308fc30a8e5ea62708fc30a876184fe397c3fe8760a61f00d40108254a5fb088413852fb8c1a166a979cdff0d3d4bc607886eea5df19d419e51fba3f63712207c3bf081d02ee07f80baa5db12ec32246ef9bc21bba86dd0f9220617dc86d52eb8c0a183c3068d30a5cf1a642c585dea5c7049c8da4dd581f63752970c0ed094a1b3a8d0c53323414b7e2c9803aa5bb0f042378458a5b308a4147508784f6421a937c1e101fa49ba8f9c11f23e54b5e96b92d9155a090455d52d9847a08fc56552d795322aa41218a9aa5ab18a436a88570f1a1ffc18b865d0b8539762be91cb0c523972969c22d04dd388623e804b09420efc9698e211b594b4e23e804b01da143470ec3e31c3a131a967c08b0222074c37646f1811601c427d81d70de236b2962c20d11e6082a47fc6830afa23fc35052bf85de45024bac5bd12e94a560d39294a56f037c32052b5836602da959c60d0c9927c610c89f0a55f1d5c13152ad8eae0992745ce8b0acd4a9e0e680f51d0547d63c7876f23e94a8e1898e70a54304ac27c529f8cce19d41a0529b83b64a66283814aa52b0a8c04f529383761b326c7c01d1b1d4a36046821d0dc54a2e35892898cce13ca943c5af236f19c427b455581be037403a8073005a00a43979281236e141c2aa89a89fa71a947e9864ca50b0a8c051527d8b1616ba93bc8390d4949c631485c0a4db1a1434f526b8d42467c18652698a0e26ba933c21d1099498673285a2a4bf0b14946525b85be234a3bac7510ee927c613b89f09d3f3c6c23b8e9ea4b33f8c97b5257848224e292ac65906194946419919d1279492e34f87cd1061490e3de927922c649fc007814aa47b15fc303859ca473162c2d8522584ee3bf290ec57d0b354836165922c8bcf467418845e38bce19942f1508f8c3a02cc24d4ecf90663a8e8ce830a9d27423c3524e919d223a94747819f1d453a467488e9303463b3a748c1a7033a3a428fcc2430c2a168a8f2c6f525ed378600c80071bc145a67c98254a2b74a2c37e82610f85435e27f8ff29bb30efc6ec508784fa421a86ac241209541ae1728948a097472c822ce650615410e1df83e2a07b01dc03a8073207a3afc0b68f90a07b01dc039816702c23aa2802c1671fe53f6e37f87af07c53f5e34a91a69f9b254c4f2825f11c53dbe78481651d85053e134920d029d383635d8e0c9eaf1ea442d4e6186ea39827a4c31520d5398e1b583b69c9708f412089169c13186c2db4ddd803a00ac12a4dc1842a008c1364d998e061ef4934840a9b13073c6ee49f1857e2132377c6ef04c927ae33886750465276617e89d386da0d8a4d9c1e502a926b6583850b162d25d6166826492e7131c6c487d692d3127c237896388b20f8c3e3c7b10f8d25662e991ce92af038406b821292a3035c3214945879a11923a0c22d04d906061a9829b0e820604002801512891d063a092450ede1c3c4238007013d253e1b786cc830f14ac0c34945857a3f3249dc3a9075e0d8249bc3db0ced24ce011813e924f) (q (ReplayFast.packedGroup 6 0x41346fd51799c9218f2826c5230a4a4132354c4f909ee1aa472845ff8c0a17fc200836f0c0a19f48bc86250cfa2fac9b58dc71c1e20cc92a83770532467414094230615382e22a85311c161fcc8e08281101a44b4a478360a3ef136427845ff805a17fc8fb867d26d61a041b785312692321c17786a10c4a1a04419883124aa46748968281061a1b54095837709ee19d41b053498d02242c14086a124ab20cc40785231c4947de340918309821a8441c86f7264d17fe340869d0cfa0dbc36e889f23ee2fac31284550a6217fc8e09255050244b433a93aaa3ef0b7ca4451798a624daa767c6290c99392630c93b4913f18644a7402d805a3b3c1ecc54102b100b6767917528ee19f4229860b005a0f6423384bb273615048bc85350fe6203444f8e48a2f3150c68943d986de1aec30c840127a21b342d786a9090613c427c849b036a45e2016d4771d9e47dc305867d08a600b43f986bf101a1e1c2a086251c164d242fd84690cba0f641e684f702560a64187402d805a14d4297934908d234bc6428039004a0f641e6868105de4f7c27b8509025640ea9a4c36f269252649c4c5431a814d262a18c8ca3ef182c33e8453269252341bb934523ee1fcc8e0880d290947de29791752736182c22991f71c914d269c482fd0c160dbc35d84530dba1b3430c846900720f6414793eb06c20ddc8fb85411c913b3ea4a9477292e4e243058ecf26914fce34386a0a69319f48e087e5225a1afc3c387f3101a0dbc229949105de4fcc9a453c7a78e13da9f9c2ef0c3210049e893f30b695246a488c989d9f525c016836f0d763b3c72c861908d200e4012851f27bd521e64c8531190d4aa611a92a89d9f521c11e8ecf1729521ea4b93891d9e357464c8d3905de0c2c3c3883d22562a02767c5311d9e50862a58d149d9f525c9c4836f290e4f447678d48a713242c9c4942108d1526676793d18ce24f429c4c4010c324e244855497a91652565ff94938a962fd2a48c6251c4a520c2fd828106ee196c1b281770a594d26186846902560f649a4548f86ee520aa45c2df2915523634b82fd28bb0dbca2e548b99fe52262a58cf6a90f152c6475485a25a520e31285fb0caa1b52a40c23d28094fb634393eca8ff1844609545d86c60d840c5818d28b945e6338867507b245e423486190b6951f612193af8d024ebaa3dc3cd08d151e6307861117dd51de9d3854126cd4e9e9d38d5aa8eb18443068c0ea8e7341416f8c02a7a3100427b8619005a19cc2c783db28a64a0408c80e109664f440c953af9b8e44f44198ea38cba3a8a8d9cc091ada090c30888b5025646cc1ef93aea367090c30891b323f2196482253af89f214246a393af0d0a197489e547180b602d2767c2ef0c324c5411a8ecea8df4e5c352546d8a6a14bc692546b980614f45fd53d3a7a63582a34c5370a5e2c4aa33c1f1035551962a093d4a8c714d42978d20a8c3090c1208b2ea75b04c40f793ac9a5f5184298852f1a5d51866ae85351a4d517e8c488c4a8bb4b64487545b890e13e2a2cc6990b2619daa2bc24304822cda6a4c54b0a82352258dd4571aba14cc58d54578a5e14dc58a5455987614c4628533f8ce2199c99f537f815e4dfa9e8c09727a200ec1e6849b036a13daa29c28f22d55146a288ac90a663142a28c52f0a6e2b1a9b9c67926e5513e85d827b1e0d5136a268ced0a6233faa26c52f0a6a33aaa25cd290a62355aa24c2431659511e2978aa495df2bb42978aeea67f09ac2f452558cf21fc48c484f109ee1424095925527d916868c487f9061e4cfc2d0544587be46c2a21d13b0d3d510611f8b3ca87f04ac49e5373a7da1fc432c9372a87b08f45cf543ba82a3812a1cc23f16854cfe1ef933e9da33b441885433a86614d429b8afca86f50dc676853915dd50de29a853715d150d629c8aa6a86734a429c8b168c7f07cc31f5431a86230ec29c8ac8a86314d429b8ac2a85f019403084f69c7f19f471f51f78c62227c8fb91d8a85b1aec17e86970ced4e269c4828ea363181c8d888baa85718543fa4b278486090459353898b1e4e22a12c7872849492e177924aa853152c6a15427847e44f2a12c6590615508e1768360a84300e4147541f81fa02d2a0ec8330262179aa0dc2fd12160e3c34b834325b20ce2a0cc7e31061505e17786910f9950567328310a8270bf4a08c6990679503e12193e5a7ca44a24a7c6bb129d4eae9d58360a81b39ac36a540b83e607bc51e54098d061a82a03c243280b0bbc185493787b224da9fdc60727f5500e3058609176538fe71f86bea8031e1c18753ff86d60bf41c78362a7fb4ff430a861317dd4ff660786171a614fee305860917d94fe602e80b6a7ef07cc58f53ad86fa4eb29fac0ff016d4fce11a830aa7e319942d753ef8966119247fc61311fd4fb633e8df6a7d71aec17e8e7ca7d3111c02c844e9d9f3b3c6e343d187a2216a9f3c57f0c0e45768ae859ca7cb0bbc76749158afe181c48a4483890612cc27884e525014f8e06b9280a7c307cc0f78a8aa7bf025c89384f109e60f3409d803aa33f467c35253dda50212cc24d535ba6b62bc29edc0e107354f660f98a08a7af00dc94053d58a8634ea9e9c53d1a994f462018e1aa79f0dc472c53cd823204fa632c6790cf631929bbc37926ed4a36342928ca79700d414a53b781c24eda701c1771c05) (ReplayFast.packedGroup 6 0x4b7c5c394db02562fc40da848b233613942768e6c89171b1c2454bf186de0d8c8b58377050252825c3c54b189d1f9662c8e0b1885095ea6d94752786538c5f882570cea0bb427984f129be04ac1ef92df2876463c2988b8684af00b41b794db28ea4f0ca718bf10cf6537c96f94570fca0d1c2b9825709f2071c07f920a84af426c095813d0622095c3c380390d7e11a429190f68fcb0dbc10094ab02ee06c427984d90fca524aa75d0fb0c924402a71c02d29c6133c2b954e989ca539e1f884f0a9c7538c33a919aa9c70dbc016820129c652aa9e1c02d06de1aec9e1861f270f1b5c9c354e383623952a6fcc4f0a963162a6dc51b0059180622986009a2303541cd4bf198260b7c688448b891606c42ba4b87970e2fc2a4bc57f0bf505fe25d817ea927152c68e53c9a792341a245c4f9091615c2a07cc3517c6503c6405429828e403a6fbc5311bed4e8634c85e0a39318948e486a506ee20cca148360970f08fc5c353898ffa4e8296fd3dd1a0d4a36345868d192d3d5e7ab86d4a3674d5c3ea51a78d2a1b5c29091a690bf1b5c290885e89a70df437d9370899748148e543c789a6132c071402d878e00b48d986eaa37b2a2c2878d428fd71fac89a51b3878e536a6b8c50b0a2229e2630c679251916862988d2c878f16849c48c61078e35c401691b28fcb14c43f24c6198c216849c486070afe1a040a98b2f18c21a042d082430c0e46f28fbc59125bd31869c483c71a92357262fc60729bd311e1ef91f68b431684a468c608b434e2462f8c6127122ee462386850b4152461f884f698c34e241e38c60a71315049c44a278a22142c513543982564f9aa14c281101e534aa13c57f0c0e509a8a0d1410b39506e16080f923d54e269c494910d0250a460186070afe506aa14d491048618549d79388a837054c59653898a824e229f3c3df09f14e261e393888f93181c3e453c98a9633f2628c62518a149de44484c6a49703e420e51f58f561c228a0c80124ed314630a867b23824f9c402829929a52fce10e890f857a47d22d0c6070b421f2243dc6872495206e33d93c88f931a7c89d887a8dd750a46ab43c797e600b41e386eb1aad1a8e351881a8dd70f1c5f9802d28510f1e5f983c7274d16861219438878f15fc303867b17e6525ca0d83c70dd6152c5fa8c8f188e3454121868d05de14c43f885a122811bae2bf867b18a22ffc69c8c9904861a2c177830b0f061df440087cd1c0a13641ef890e878f525ca0d8bf308da0f1ca498bf3292e506c2bf86eb191e311c177824306161e0c40091e917151bae5f99497283611b42a583c78afe181c33d819b18a22ffc69c8c9904861a2c177862529ce1baca7187c9102217ec18585530efa11641e387cca9cf19eca7187f0a9cb18c46ac549797e6525aa03cb7f0a622e529b3c0af038d2fce016946529b25244a03852f26ce5364a4894070a5e506c2bf854317e6323412182ef06161e0c40091e91711538e177867b29c6168626c85a0a80f150433d86d911fa180c3f891892836150c5f99407191951261209448a9c70bbc3498736a9c305dc0e054dfa52e21eaa6ec5411a013a2e2628e8aa9b700b4a3254d987b20b7ca6a5193a3265012a6bc5410a8629d2a6ac54120994de69bc94d2a9431894a5094d38afe17f2a50c811101a462442c94a10619534631285fca99b0904a6654758c0a51d2a67c23f14195336a028e6510f5532e1219045a08a21ea989c25f2625489e3f9857f244d1e9e3d3830ca99316143488623298f097c2e153fd897624dc94053bd89924ef2825c24105de412a9fdd3fb27f90f561ea82daa98b19ec9f354c38246055aa60c1050426038426b51b988a646e2a5fc2df05ba2dc2a5ec4b308cd52ee22983df092552e614287b8a96f0b9459654b5a95252ce02f81c4a96318949e054afa5b252b61918360a9570e6c1b14bdd97ba0b94597476b84361b9c3b5878ea8ff162c2d95403a80651fc5dd54a98382071407e80b89cf7162c73d54a78d7e1e1c18586591bed46168c286a0880b186401280af080a39b296ac68d25a952963128e0ea9470bbc3438316a943196436a40278126009c1b2507da236158483e549f860a0d82a4ec6dd113d526e09d84f6a933161431185fc9ca313c43638e50805b00b4a47d48f2923150c2a08c44a91f31442a58c46a91b523451e850f188d5236288850b147124ee49d81c6a9130dbc9ef8363290b078c0e052958cf24a52a3fc617188151e629a852f18710d961b18365012a0c12518ca310a1a2ff2a11c093012a0d929f5c0d101b2084c920430586060c1401d518f8cfa463a9efc1c1038a03f410953dd85be30129e8c5350a5e3212736d3dd09311f968e087e5226918c62c286311cda47629e3c6050c22300a9dac60528fd00b69da802d0a862fcc16e8b88a76b150401653ab8bd61ada9cdc6d90f394d263029478a55308141db517989b2197c9e3504d8a8633d2354c2ef0d0e4aa2016c02d0d5113a633384e90d61243e28f84f08d5317fc5ff465b871e0bf448745ff85ba2e52016c02d08024e9c302867d06de196c200904c805b4e9c2ff802d0d52181433e836f209a196e3f991c1101a44b43f294210c4a115489f94830bf60a041bb865b06ca05dc89a504d8a625082354c67d2306186424c91790982227c3028625209a06d43548d48a09b)))) (q (q (ReplayFast.packedGroup 6 0x1c7c10f80cf10ca4dac294847108b1087e1a8821f0eda1e3aa95c0f9094647aa1a1c57f100220341a1859ca407189490183b6a7474e8c2fd552980ca53ba727c4851c9d489e33d9226aa4f16f487952f1857e4bc2a92c6050c1e2e125b3c1df012604145b34e4180d63902a91c22d04e15486020810d033a03bca81c1832a063712a71c1db09fa538aa8fc4ad1b59547625084ff1b59546e25383c508151c562af81d10e2935ee0208d7a874f0eb41d386cc9b23076c6c85519816e00942324eff9dfe1e92a8ac1631ff150fe85e831521c14e760788080a0e301e403a8fed0a0e41c2964c3fb0c3621aa934c5350fe9495e4be837d1299445e87185bd21b9408e1b783629f9b12bc10c95149dff486c1ac4ee5a87e13d24dac8ff13690d6617883589d0b03bc0fb8e5da59237124d4c0690a8615044d449ed86260d224f3c55501ba00a447e86cd06e606424f2c15f02ba3b924f1c07700ea19cc332833c935f0bc43e64985a33a0bc48bc87cc92733bd42de8f04922318a481148e39d0a0202034c06911c50d0e9ba823504730a041594069a56e261403489ed04722794314807900ea0d0c4f185f1206249a488b434384722794344862912224dc41bb83431f9a495c72e434380ee01d41a18336922315f442a88570ffa1ffc9ce423980f201dc2f785e280d308e44f286830d4220c489688390dee202c419880f233a4dc40ee82dd122201a449c92f70f6e04ac11a824113c6254e1fd88df8c3646dc2da406980d2279c31486830c0a37f42c285fd1d9e12a42e1821d2a3108e603c807700d2178c2f689e31dfe17a44d7869912a6279c6e38831225a20e437b8833101e1ff4340860d0afe189472b9427247a17f432688df03ba154c11c951981f2243a77fc68100ee01e42f185ed13c61834039857b227a279c312827d04ee3bfa4c2c2e51309545e1fd886a9cbb1a2472e5285808e4a12a69c0b31ba1525e3039496a6eb181ca6945778db615da98ac61d26e922ee30388baa35f186498a40eb81d646ba6efc0e91bbd319633e8c64a57f19f495f515b80de456a923c06d248d376e0e78ddaa48701b492155158b7a21444ba4dd7808a37126ccc75b0e0601f40038264905b058c6cc9163105a005c0028dd6aa27015c8cb542b8cf650aaa88c67b0fe9543e29887f0a343146c2ba4e17820a385a3a1d1a10e864bda708ce110d4154361ef8ed2aa170bc4098903a8f4f1e9ca4455098c0a183c69b4fc39f863c240af900eaa0f0a5415c44998122025c24c50e78126024406880d921cd009e1b78093012a03646d78026a8f303ec05c5455a8f25152a82c58d07e616ba0dfc1bf01aa02e20c0c0eb0301540e91a86fe948b0dec52255018d3217927e3c3051f8e00ea9dcd3b905294b860ef91b4981700ec0c683649463012c97047279462302a12cc2590e4d53ce17894f2a9ff0fcc27284f6a9fb53ec66a8531198553ee2978535198153e63699094a9ef024c04a916aa9eb1b240e354ef812e53ba7bbd4f505320a8c7bb54f59ece0a6c84854f386f60d6252fc6cd14be070a901c3771c1d0966901825905361cfa6d0c04b1b4153c60f391b49bd300d46f454ef879a00ea7d6c4690b1a0f342da4eb3a9be3eb475981631f3953b62af86d30aba41eaa71c10b0295537e7718ec902d23fb2771c15d02be3b8aa6dd2810109176e19e85db0671535e33885b4a94b35246a0cd410a86357237ac6f506150626784827b217904a60c481c103c204a2714c68d1c5152261bd83a294230d4c5085457a1c21b4c8804fc782760634a444f119e223f1a99cc69928ba19da5aecb5d26722d2a775d4571dd609ec84154a1847a1edaa49c33d28e7048c33b545d85fe517261ac07718692f2e02f8bcaa8bb0c0401d4b5d86fa0e1c5ae545784fa09dc77a540f9e164fa613d90bea7bb449c01d813b09e54f260598496a78719d419c52cd86f64b329b9ca3b0a9628e2788d01702be3c4296fd4d7251b2a042a58a76a3f31e3442b411b8236047433b51c98d024a328c9c1e3073143de17882ef18dd439e10981be9c1722cc6e34e05a3264f026fbc6af21cd315e1bd937098831b741564c3580ea03741cc83368c0318046164bef84ae142461a4bbba25a395a4b2c37d294922d6930830a84af095c016851b005a1f9636d82090ae9095e12b87e50cea536c27884f312ca0bf41fa93fb0256381445a496584ae1f9433a94db09e20fd49fd83df0cf61a9441987fd0b3622ec32a8964970f113c9f4821492cb315c6fb8c408fcb095c33d947529b62eec5c38e0b0fca13e435283df10661ff445d91f928e625945f747e582561f9445ac8b526e6090c5f785311805382e01694db17e12e1e12b94db177651d47029473170e503a702c57f0cf61a948a0883304861ff445d83df09e2136443d8bc30a962f023f2c6a510661ff445d83df0fca13c261ac02d17e30fd426784f90ae21b1c24d81b70ae52eee5f88c3505be2eea5f8d47504ae0dbc8e44b8785be152c5fd47e58cce51741bb93828c03152c615448b8502180212bd3c3260e095c17e848b278651d4a6d867b06de1f94a2b8bf109f20f7c7028801170e1fca5f8c36f278651d4245825705fa19ec3f2945702562fc2621c66709e12fc633d83110f0e1afc5c3d3c927ba14c4a49448ba7864c1ca6d8e55005a51d49e1825705fa) (q (ReplayFast.packedGroup 6 0x51ca410c821010135560b1815a8f1f0af414c95731aaa1e3ab03c50702b55816af187972c07173c7a056019e7a57fe2148f40abfb0d3c0cd8190abf70234163927eabf3448c250849f094a3ce479d8f430f2654da73fc2791e660ca479743cf879e39faafbcf3306523c9aafac6431e8557ce79395f193663ca2aadc2bd057e0b0c7988f2f2ab63d0a22ec1db03ae117479355ef8202448c747827d259f010caf3415b82b63c9a3a8c4311e8107ee9a38f2f057e01c4222843d1e7e3cdc1df8f33121a4544796803d0886086413b8f3d094203e4a8e92cf0f721efc79492910ea247f41318313062a3cd40fd83a91ce23cc29a3d3471e86173c137802322a157b63248f42abd7141c6df8f26abd3111479f55e781e60202af2c3291e65578e1918f32abc30f141e08f39084a3cda933c08d24cd577e046808f1e623cec2599354abbb110c7a055db84f63d0474793478c9248b62218f3c8a4f000c00885268f2717347a045cb9e4e45bc916445d9cea3ca2123c1c9258107ee10d8299048e1e3c3c98358839f11741d081cf03f5171e2e585c698e34d1c1be837b18e157668338edf02ce3f9aae6cc7b070e32da7c6c16702da05bc7c652c381de4b0a760c36d2b993aae75581611d813d1614c829b1e893f2eaec8fcb08ee3cf2aecc47d08de3cea3e3c46f0f8d575e0e684ff029921463ea935708b5210625788410b7a2142aeac4bd05b5574e74192432ba3005c20555cd86ce079c1b04a45948a291a60ecc1d178a090c65149f9ab9a27e27a4cfef1e924172ae7c37b06fa31baae6d5cd03ea07c454f55cd96e607bc55349f99432284c0f989f8ab972cec5938b749d17107c2d748258a6a3a2a3a2c1ef035720943a281aaab930244049955cab8f146c7184999ab8e26642978996ab8f14c429a89ccab8b1a741a655c38122025436386c9057153de1b594f6ab8314c44ef49158cf62452adfc61d228956f630289f6a7ef14dc9fb4fa3807e213a3d3c2f10f4d24a64948fa29ebf3d7c81981a31f4d56ee30d88f2ab7318641fb84989ec3025404982fd06cd3a660d18f609d2b3a6414d82991d2956de068801f04293ba61be8f029d333a641518ee8ab6b147c72a55b3a72e371aad8c6190b5d46de20091b7235d56be30485390fe9533630394cc95832b048f48a9ea887510c45d55ad8d7a5602450c8a119aa14dc57048a18a6614bc57144978936125c1ef845311412bbe57785370a6633faad5c8ef07ea139473655a98d763362a36c5350a722b8a2d0d46d0b42356a7e2c61b080e3f12ad3c58f049646baa34d469163214cc6ad55058c361004059908f29a6120c736843f2a09569630292189eaf0dec7ab9488861b0bd4097830cab4714dc3fa4eff9dfe522289dd13b2395568630993aea42f1a1c90b9404ab3f2d0c62d823f177150f6a30943d180d567632e830aab3748ac3ee55998c1a4ebaacbd2050b35565625084c68f5b48ac3d6558d889a113cac6848d891a3792ac9c57d245d56460798dd6ab1f088ca944e118d0e3842ac6c0ff01f6113aac5c04f2085562634c834086bb0bc4141835c98bf317c72b55878482382aa63c691298d46162c28623230956163f1877ca92708fc91e510b8256442a8cfc339067a07a4a498154a2174bdc284919e9bef37dc885432f8cee17a4116832eab070a341b3432f865e09b2ac0c241275d55fe2c5957d8c3255ee20085aea44b186c2d8508d880213c2356c6ad244a3bca356c27b04fa42321d5c6ad07551dd607882bd0436010c14c827d05d61dd4123557980d603c415e8ce6aaef1b2c0e1549f807200c4015802306de527aabac2211bc555ce3bc827d23e11f1e1e0845b0f8e0f92a3cc05328f1390e02e8e42aae3536c1e68084aadf1a048d8556d80c613c2a41c6190b6d385e04a8e169ea7069c0ce8f52a787199c9e1534799760e1c63f46fb895e4d1a328c0e70101193e302864f101a17eca4186510df5193e42c87f30c9e1b52ab5c571020a15d27d2cf2f1f4a067c7d44c1faad6307c11e8bc6aad7090411f8bac8ef3010c6e241fb83f61d3c3bc4f6f9ede05bc0b1900eaa2b55ac0b79514aad73bc40b28ebcaad309cc137832b04594986930830eaacf00fc04f55658222052aab1c11b027d55868ac8de2aabf04440c1555d86e6070a8d0c6db23413a160e681631d09556e11485cf04dd47c68f882eaaa9f553c76c81631fc13f760e78fdcaab34d3c391555789fe144aaaac3c5094e1032aa9d21725ed554601f8dc4aa9f05bc0b28eb8aa9b146c2bc4f55811a022c7aa441d84360a6420e514f858a453a715c1cd1c560522aa5c08d057a0a648f55549886e15e2aa3d0b7062a4372389c7b50e25551602b8255049e550e30d85aeaa8304040f08212aa7f1b5c2bc4d9f81ee367a985c58b261554f6114826caa774f7c0f081c0aa730404109553789720f4c16d5535802600644264a03aa6a07d40f98a02aa6b298c0f88aeaa55b01b4037831aa29f453c956487b8cfa21eaa3ec61128f954ce3129389247954b6a968eceaa6333741c38ca2aa5f383ca96c3770765506e89384f0a6d7154c673529789460774a0d4ecfa6e24a5c8e54e158a661fd2432c6790a724daa3b6c6250d0219e42c28dc71c1e0b74419883903ba0b9416a82e7101e202c37b8e151bfa17f42e085c31d9e12a403883c504be) (ReplayFast.packedGroup 6 0x3a3c00a8f3503d2079c7938e870ac200240a68f3f09fa39cc0a5414d859a1592004c0091e7205942e540159b323cf412e8151059a3a3c00a82611e56002479c814d1e5e01bc0e482cb19ce1d3c2b083a103fa10bc37840c582ca3cfa00acd991e7a09740048f39029a3cbc04580c51e5207940f38f271e6a005427e85cb885e3cfa166c2611e56366479e825d029a3cbc166808b0006003c79481e503ce3c9c79a816323f6373a166cf4104c23cac6cc8f3d04ba002479c814d1e5e0b347a185cd08463cdc2e582cb1e6a3a049768dd71f9615846d545cb80123ce42118f371b323cf412e814d1e5e01bc0e4927f258e375c2169616859b366479e825d00123ce40a68f2f00de0724b0882cd24fe4b1c6eb84231e6d09866cc8f3d04ba05440a68f2f039207ec0ef81e31d1e3ca479a808b059609ec9a9425d81e603dc2e8415180123ce40a887511d1d05462e5814d1e5e0b2c130825d1e6a3a0450881508b97002479c882d0b9644c679b884388463d022e5d617029a3cbc03781c9008a375c2e586fd04be48dc3e1808b001e3ca40a481e51e4d20b60048f39045710b47a040099b323cf40a68f2f00de072407084a104563c9c0f481e503c23cd47948f2b0596022c07b927f24f220b427d8f3f00123d0c31d840d077e3d0421c8f368013366479e88431d1e0534797806f04563c9c0f08f2b01ee12840f28f29011607240f48f35059649fc96392792c2216f46e28009081920b60a68f2f04563c9c0f48f35059607240f28f290116366479e81e11e5603dc03784a124fe49e4070882c9087366479e84a104563c9c0f28f29011607240a68f2f00de078479580f703d23cd4165927f24f203844218f3f09f620b6208913123bd08ae283822a8acb210c747422b9b323cf42b28f2b094203dc4168e8f04564a4679f8843888a3d022b2cd991e7a12840a68f2f03f6077c0f18e8f1e523cd40798507108508ae6cc8f3d0942053479784ff04563cac0fd81df03c63a3c7948f3501e6210a115c4ff1b323cf42b28165045639ce39a87a10a2536666cc8f40845705940a68f2f2bae08ac7394d999b32110c7474d999e82366479a81e303d2079c7408f2b1e4e3a1c077843508523cdc79c804523f64a6a907c4ad22cb10a479c4d99a41e459479381e11e5603bc7a0814d1e5e072413d83a11b3207f42af8dc1887e3cfa6ccd20f22ca3c9c0f08f2b01de0794794808b029a3cbc165806f03921d243a787c31b3212b42dc8dc11e71483e9078f40a2cb3d048b2920f887e585a8b2c14d1e5e09ec8b251df8b7257d28b2c14d1e5e0724078920c9d03078c0f48f2b02c63c9a2e5d617029a3cbc03781c9249e022c79481e503ce172a73fc22f0529172e2e58f349ce70c5479a4dc1895254dc79d46d181ea03c42e8cf2b03f63a3a115c1c903d2079c7938e87253105460f181e903ce3cacb068f26829b05349a38f32829b053479392bb1e86054474785d12c22583c11541519e4e07ec7958f410da20542199d5e31e690546199831302a23c9a520c5d304dd174695d8f431e4e05340e48e8f2c2208ac0778a411e7e17448ef8a11a2c61c0c041422b9e56078c79a822b2c06053a115cf2b03c63cd40ef8f29029a08ac1148a111e6129067398e8f02c6585452080431d023cb2520c163029a583c07781c9148201f4007920e94835844035814d039203bcb078a41249e3ca416781e71e69174627e8f3e866703546e0414d81aa17440a68dc1066657da2e8c3331e4e035473f8e8f042a008caf2826c866717441998e8f1cfe05322e8c0d504da008c2e882151d1e39feb088e73a5763d0a2e8c26d0046035410a814c86670ccc2dc81fb1e563d042e785d31e863ce42e886d182ca57a22e8c43d1e6e0c4c0fd8f2b245a12bc1df80f71ce6103479a87bd03ce458c7438d9086670354368826e82a307ec7958445087a10c42218f3f1e6e3ce479e95d722ca54720a6ce8f029a473cb0c414d9e823a3c03581c90b72173c2e985d11e863ce4257814d1e4e07a40f281e11e6a3ca479582cf011603bc6ec92f91e6e4a440a8826d2a7a085c79882dd108d054606e80d91b4e09ac73f833302a20f3c796414d9e82173c7a185d31e7212bc0a6961b9d1e09b4110961984fa3cb20a6cf390a0e16e40e48313029a1cd4b09c7c12c25580eb01826e881f103c79b4a1186d2284295dd2bb1e811bc679f80d52c2e3a3c0fd8f2b042a05940118f271e661bc4797832904d91bc679f96171d1e07ec79581651e4e079479482cb1e8205bc747843d1e6e10c42218f391e7a03dc3785611ac22585e79f916f02de07847955611ac223d029a3c329268d585625784a51e72109c79e56138a0e1042b08c649087e3cf2b07c3132a7a3cc4164808d04da0884796802304e6035410a8e8f10923d0425785d31e7139ce0e482cf095e141c9218e73011a004c79884130b72484a740cf411d1e03bc1108959239e3ce42dc85cf1e8612bc6ec8e811e6d58362a78f28ac1754f40468f30ac130c4c13655eb81e639029a3c26d006a055a3dfc49f0782116a0fdcf4108623ce40fd84a1245907ee21e8f37268e3cbcaad95eb1b5a07ec3df8f2723fa05e4189890d1e5a09a610c827704c5053e3698f42802b07640368315029e49fc95e92db002a09a20a7c00f0022053aab9cf27066b0cd479a54738242))) (q (ReplayFast.packedGroup 6 0x3cbc13d920f25e1031625b8f410012031413a4187a3ba3ca2062cf411b823d040d084431d1e0afc03781871e561b4425b800902de10d479b804510c2038c062809303963ca2062c4b70012038caef80c5249d068625b800903423cbc13d95dd1d1d061e25b800903f60414747818704f609d679781a18b9e241a0c3c43f1e7e1b4425b818704ea3cc437e81a124e63cba13ac1fb1d1e00640048509010605548b741a1a47618ec92f418783f63a3c08284b70012025470b81a100f23c9c79c843f1e7e45bc27f80831c4e546c79d92ed0b724524207414f80321592092c1d123c1031604b8f3b1e82129c8b24019818a3ce42568018819f16fc2228e8e803300d40928f2f2c120494797814f019e3c9c0ed80c51e72141c00c8f29066604240c392bd011a3cc4115c35f2699061e01a8186829f049479780350456053c0c3c5bb0b7209ba0a7cf35018a3ce408480cf1e4e08ac0ed850706664af40c3814e845704941aa8f2e830f00dc1154125819e3c9c0ed80c51e72141c19981090da2049474781fb1e56061c74181652521061e01a808d1e620a5400c8f29018a3ce40678f2702120d3c1af8f35062a364413a8d88824b1b440678f2703b6031479c8507066600dc13d81250b7a3d0c7a081870457023c79d84bb2501061e0678f270666076c79980c51e72141c0848e83257a058c8b78313062a3cac79a83a9267904966f69535082500660628f39019e3c9c03683330116074c00c86d10b7212b4b09871e803300647a180cf1e4e074c04580c51e7201b419986d1030e1c7c3e0812509763cec1e285070815049600480191e8600bc0148124830f00647a18029005e002424e812592a2038a00cc6d1018a3ce4257822b1e5e16f40678f2703a6022c036833325fe1c7c8fe87c1024a576c0c389751d1e00640038413028e493a2ddc0c51e72033c7938109005200bc00480e504ba038c79e84b3107e3cea115c03504de1b447a085cf1e860d54092c0c51e7212bc0628f39019e3c9c04581d302120ccc65e40c5819e3c9c0ed822b1e5e1d447478125018a16e419986d104f6149c9a9422b818a174c7a04125818a57fc79e84a50f263d0a062c03705b6033c79383330212127425c84b51e763cf40ed808f04ba049474180c51e4d049625a8f3d04ba033c793806d093a076c19984b91e76023c3e186fd024a051c27e8f3f084210bc79b8dd71d1d04960678f2706660424092849d097212d479d8f3d03b6023c12e92bd09fa08ac79f4125819e04948b187030ea23a3c2dd86d11bae44c22dfc5bf0101171e13d82cd0b7f001c1314125819e3c9c2df81d31e5204940939601006e369c16d85d52bd916fe0678f2702120524062c0c51d1e16ee115916e818b07ec21780c51e550d5601a9608848f57fc79c41878c9248b47a0418383ae3ca20becf3b0b7254da067c0cf02fa4f5c79d417d86aa3ce40c18f430956061c01780290012033c07180e51b323cd40be8f2f023e3ca41998109006e0b6c2dc824686ab060c7a1817d1e5e16f40c3802f0052002406780e301ca366479a817d1e5e047c7948333094e0d540e58f2b03f61bbc74743558116212c1898d76848f01bc04581d71096339c18992451d020e720c3c17d1e5e060caed8f428307033c7a081230242369c2e38642819f05f4797806f023e3ca404583330212369424e8851048e3cc4426872b1e72576c7a184bb1e76075c29583c519ce49fc38f924524f2033c0c381831d0e546c22f845906aa16ec2df85f48e5721340be8f2f10a2091c798849d00de047c794808b066612e425e8f3b1e86075c295871f019e1cacaf08dab84f63a3a426c851048e3cc408f8f29109a3ce425c84bd1e76494c7a1484d82fa3cbc42882471e62087424e806f023e3ca40458333021236946d58f4309763cec0eb852b078a339c93f871f109a491493c80cf0b7616fc0c381832a36117c22c83550beb14042fa935c9b57127408f8f29066616f40eb926690a305f4797811f1b563d0caed885101e23a3a428cf2904ba3cf42598f3b0a5612d47a188510886178a428cf2f04ba3cf425a8f390b7a2e62123cd991e6a21447998325048d214624e817d1e5e01bc08f8f2901160ccc67392ff24fe49148fe92791b9e3d0c42884b91e7216f474380192bb625d2743c49d0819214608f8f2901160ccc24e817d1e5e01bc6739245021200d44284e81869e061a6e7c109006a12ec428cf3b10a2061a6ccc11f1e520484084803506ee053c6e792451d0212ec79d818706a63662740c14f024604846d38e810b8e3d02740c643029d373e0a7811f1e520754045833302fa3cbc0378dab19ce128c25696011e7136ae014802f0012039412e80e3096e3cf26cccf3114230a544e9828e82fb57940be4851869e0a52199c851006a09b44288a111e860b3c1994a1190a200d4b014851857e3cba416c1db03ae57ca378c1551e4d116e01c82db2a6e575424e8f3b1e86116c79782291e6217dc7a0842d0862108c79f8e8f1e6e46a42ae83c110a2211222dc49d1e8210b421884231e7e3a3c79b91a90aba0f04022884512e61f5413c93571e5a116c11185f71e61174617f933f28b1172e0ec8f2703aa57c22b2c00902a90b3613d939c84c31734a9b415181de05360b78dc4802b490c20540099b323cf42518d991e7a07241308f2b059a) (q (ReplayFast.packedGroup 6 0x295a061c373076d0066151829b2125004607b8dba80130f047cc4007800e0b0479a82bd1e620b0c7a182bf2c0a3cba003c0c5000e57e400381fb018a041c2568246800f05240038f2f0012578c0fd961a8013001c7978149029e3c9c0fd8e8f0012058c7998f2b0646360a004c14f1e4e00240ad80c52246031432486df1e8500260a480071e5e00240a78f27018a03940fd8e8f00d6493c0028043248e3cb418991d2801302340458f3104563ca2003c149029e3c9c06280e503f63a3c00c800902fa001c7968219019e1bf438186e124761d3c13183131e6600443c78f3101860e7c1d48f2b039a4b0c424819b0116061a061c1fb1d1e00240038f2d04320314072814902fa033c37e923b04c60c4c00886e10f1e3cc4132814f1e4e030c738915b03a63ca2008c14f1e4e001c796821902fa033c37e923b04c63ccc0a480c501ca07ec747806b02c6050c79587c307520042067c0071e5a07ec747804302fa053c79380c501ca01f40b18f2b2bce448a003c17d029e3c9c06280d303f63a3c00c81a102c63cac891829d0dfa060c79b80070ebe4b6c3e080cf011a023c798958f1e75033e0fd8e8f018a053c79381631e56448c0c18f3722de0394035927f019e108479c8d932bcd001e0be80c5029e3c9c0fd8e8f0342058c7959123053a1bf400381491e660ea48b7826306264cf47a0400783f63a3c00395e6853b05240fd8e8f029e3c9c0d08f3302c63cac1d4817d018a0394035923b00221f0c0a181d30f8a3ca4798835f1b350046046808b00223cc479492a304c506860be8149029e3c9c06280e503f63a3c0358da503420e7c14e86fd0e061c14166874f0ef63cac17581cd258607f430887c30a6e022c468429d82fa0a72166c3a91e6506860be8149029e3c9c06181db03410a7606280e503f6020c74741a182fa068406240c3829e3c9c06280e503f63a3c046808b01863cc479492a32411068607281fb1d1e01ac8f1417d83f636aa0a4c14903f63a3c0be827d04f60b3479682211e5d05f606280e503f63a3c035814f1e4e3cd40ec817d24fe4b6c3e186fd03423cbc18a85c6834305240fd8e8f0342010c8e98f2c834305240a78f271e6a07640fd8e8f00d60314072817d0f861bf400c8009249e355479591d303423cb20bec1491e6a053c79380c501a60064046808f000600447988f3b02fa3cb411195291e6e0b3414e86fd24760cac8e98f2e86570c5413142cd83f63a3c13d826d1e5d0a7606280e503f63a3c00c8009030601f4891835482fb05240a78f271e6a07ec747827d02fa3cbc18a88c882fb582c0a4cf3502fa052479741a1abde03120a4c29d01163ca40468f31001e0c4c0a78f2703b203140fd8e8f0032002416691231e56058c1d0814923a21ccc0cd819903410b367a0833524250a76189814f1e4e076406280e503f63a3c03587c324fe1bf43a4927924ba0b3414e8f37030609f47a08f2d12b2473c79c85b906a10b360a78f2703b2031407281fb1d1e01ac00c800922463cac2a783a11bb63ca4afe92c2853b053c79381d903f63a3c03580c501ca1f0c37e80d301a200646d384c1020e3ccc18f832b04ea57bc796427584420f3a0bec14f1e4e3cd40ec80c501ca07ec747817d04f648320bec313029e3c9c79a81d9018a03940fd8e8f22de058c795912304f605f479b84211e720a7400180111b7a0b320bec0450306390437e80112476098a0a2c5b9082103164168145018a3ce413a8f2f057e07ec747827b0da20ccc79b80451c82149c047817c866703144218f3883070114af3415b839a3caa0a2c0c51e7201e400484a309523cf49088f3a82870c4c00c80090286056a067c0190012051437840c5819e3cf40c180c51e85060e0fd8e8f04ea3cbc15f827b0da21bea067c40904ea3cbc15f81fb1d1e09ec3688009019e12840c18f31012a038c03a8f2703b6217414ec06b0f8649fc7208d950dfa4b6c0038083028e098a0c1c2751e5e07ec747827b0812033c14e8f350666076c7938db90126060a199c2751e5e087404684a103f63a3c15f827b0da201ac00c80090f8649fc6ca86fd25b6020c13181470de10a7613a8f2f043a023425081fb1d1e0afc13d86d100d6006400485cb24fe4b6c209826284eb01dc36881fb1d1e01ac00482751e7a484479d808f06663ce414e84a7078a09f40628f2d1e663d0c8e7920723a60ca416185b91e6a3c9c0ec927a866709d4b00429d894e023c13a8f3d0da207ec74780c51e860b0c199829d1c8216e402191cf1e5909d67a08275066b173caf6427584ea3ce4004864904de0cd448342758ba609d2209c313062a056a207d53d23a60ae21aacd551e55097602c821483f707ec7a041a1834206420fdc1fb08623ce20fdd55b08863cf412e81fb1e56053c79395e9094207340b284ff06aa004cae9435582ca073427f801486a3128440c40cf9e723cbc15f807104ba127400c80090c923d0c25d8f3b011e0f1441692ff0f8649fc8fe86fd24f23d04205960709f60c4c0678f3e866b3d0c25d8f3b078a023c10b807104ba127400c80091b4a096c11082291e5a3cc415e829906664bfc93f890f0ede49e473b840b081a17e4b0385050a02141c3f78f2706a20cd2199c45d03b60774ab942759e82116c52041a1869e3622062cdd31e82173479c85b9018a040c74784b724e6) (ReplayFast.packedGroup 6 0x24aea02892aa22b445443a807700e6503c4695115803a00ac2f688d304aa21d4889c07700e63baa488c07900ee444a0d0c605034121d64d4887512220d324bec27d1df5175e2eb90169223037c03c8075234e14844c586430c5225f488a8507205d21d606f807900ea25f443a898d234e262c32184fb09fa244243ac97d0a1e21d291cc063296548ce341868716ad489e30c8401250d39462f883fb0a3e394435851c78c4611ee23d864ca377199c28f91baa347046c2768f268b1b16348e383f30b69391e45d8e47292d3d46a1e959e92533d444945105961e152c5824f5f81264db27a8cf5f034e06747a85025801a536a00ad5d3002600527adc089011e3d6a327c6250c9d22261b683608147127c23984c71112028a42ec51b09f1176689384f6895f0efc25745d78a0e13f488244af80e212bc93d4385870a21748128f4a8b9f473c91382210bb2173c2eb95448bb3468c21885d8a347474c02b91cf0442468a812c47d2049468e8d182548bb3473c91382210bb25512916c61d06692cde59b82df16f1489e02b822107f60952330c67d04825004330520f8d4220cc40782990bf948363fe880f0fea22ec23a8dfca30b1a0c8c2503780ba09527f4c53528690a2610e82c505113f760b3907e9fab3f540e981cd03b240da7eacfd5039607547f44fd59fba3f528d1c5ed25cd44a625d8464952f022c54b45fb89fa3c5a2cfc57d0482167a23dc47b08de17ea459c8b30d3d37fe894912f278107ee8d18dff03f541f690690790aba41f2906c55f20f948268819527217d437e1cb90dea3f7023415e927e9ee702340448f7287a30f449b851ef89f613f480a46a389821a8a8f6c4e7027d42368468671235d3bfe0bb8efe9b0319ec6c051e38d0e49aa8f0c6792751477e2f69238a3bb0dec1c54f97a13609dc85e4eaf9d5e059c7cb4ea182ca3a821c5c3a30716371a8e8c605261146b6017813ea35318148c751978c1a29028b7c57503c245ba745c4291d1520fe078883ea32b07540e99016a2df55ac1058574a2cb330c29b8adc9fdf18a42fc4faf9f5e27947f7515b8ce635528a7c2f12263090479c51238562484c35650938c1a2e02827d38f1a194116058813ea04f18343028a92a03318345384e7785960b1c8574b199cee343458c81ef15193fd60ce94889f970f7c4c24fc3a99a2e722b2c3010ac923460e588d09f330dcc9544f958c0a53427bcc08d2af1387e30c8e1e97df165c5f742578b2e095a5f8c51b17e106060ea81808f7f11bc3df4f69894236b27b2c2a72329096691982589eab039caa84651807e1942727c4b31c9d3d160b094e29e8713eca8f40278066009a382c1b70e091c7e0d8871e9e8302247aa4ab583ca47ba2f2c6630cd618f455a85e4891b03fc2464f3f80e6544a605c36f18153cf61b895069e77181c9bc4f398c0e411279bc67d294d3cd634a91ac9e67182ca6542e1895e0b82771c1611dc5009e00f802688ff14d423f4f3185fe5162797c36b06c93cb607e8de49e5719e433e8c589e5303f495a4f2780c2465a78bc1d32ac93c56254846f0ac2381c8d988449da30a6cab34ead83ce4d52747c66725dd3a1e28e8e838dae15c2740c13d027647da73bce7703e207d45794e77a7b229aa738c3791b9d39960168e338c3a253a70bc6291bf537b631486a29bb711441e5844e8bf3183c2fc4dd784d608ca6e7c2f71051370609594e09b7b162c8d74dbb8c52383a6d5c5311125369e30e8e0c9b4b15f4a634d998c221fc26cac50f2851364ea019218861f1674732830e9b231834312938911751a8e351864c84eb18a413a4d8d83720ebc10746e5811a1b92428c8511e8a3d1a187c2f1061d3626a0a8e5e9b0750548e54d7b848250548f44d55a5a60cf265ed0591ffa058c77a4a57843a453a522d3850ff51fae22a87eb0bf52906120893292eb207c3ff94c68e27012c1f18713014124ce33e87f30d7e20043c3893292b3185412187fd233a24ceace859c923b142c9364907839a07e2468c1692a4123262048595230e24ca330c57d0d1e198245ac2f1116923161fb9482801312ac00448819e2e11cc78a485d870a4062428c0991e8a0a8c7fa484d8db623f2425c62526e92126256855f09f6102cacd85129087118c9f78448907f0d4c20e474b82d6367c3a58e88905b04346bd48198952409a3e2c0e123d91e4e030805d03891e3e06880d904211dee2d7858d1cd91d4608c81928e67016c9fa472ba0e611dc7b2471f8232077c0c9470581fa1bc602d80b68ddf090476846e1a59a31da368c6d104fa09dc76e46d19db609ec82745f9898a19322fac7fd233a23142ce45d38c1e21922e5c6130c0e34922dfc607244d16ee5cd857f172d15969ff890b071e047c90983408a9f07bc6c645278a721afa282c1ef123911761ba81c088b714e471944138c1a5602208d2d92b11102601b8025027d006600c8f6905323de21aac6c70d960eca19ac4cf09350cce8068fc102be3c1a195c60f0c1a3482175cd3d0a863562166cfc3059a3e540b68ec2859b059c0b08eac853b199c33a833a84eb18342be864d1102166a123c07704e908ae7b795d883f71814a4c41a18c4619320c3c61b0b6905f633391ba82b70f7c22994d2829f1874016414981fe02d20a1c61d2791041e33986650671033e25181dd0f850316522837d070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22666d38bee912b25a4326488f83de04c48f24883846a48f2265c57d0d1e132a440c281112d21fe30e93ce90ef09042be82ef282e4e62437c61d01660ae21a1c60d0685218622a8e46908f016c27b44c3898657aa3bfd2e1038d15560ef81b104151136191953c88270014048803b224e539a14fc705036e04fc08e919a83230d7c910404980920a7c10d809f0efe211a03cc69905b501a613593a0805351cc0aa401d91023a6a002c943135201a400e802900f226a44a184f9000a064421a8e86832300144a180690db21ac433389a90052007427980798fca04fa03bc3bf1f9901d61778073825649aa002c00500d201d40398029003a01dc4308943059a08ac0c8813e80ef1554209800511ea0d244a188c300f201cc22683df1352133c46c83fb11d223fc03b88ea8aab104c21f855513521f940344555882600a400e813f086a13e2209c005118601e403984131286113a209c005082621dc034855510de186c47989a890df21bc0028413118e001447485f300ef1a6403b88cd0cf21a0449288f090ef22fc4a1807900e61124a3e83fb11d121be209800500f201cc4a1844907f601cc03c844907be1a1c35088330ffa23a445d88f090cf43c485e85bd22012146309950e8827001447a43c98db60dcc9474191841226a2069c609113501de034807700ea0bf41c78340800b00144d4402b84be4b52002c0d3000a0b744334005800a034c0158413116d00ae0c8812b0056225444c947d2b8e22ba015c12b0056007412780690412146c4284191882600ac00e824f0052225409f8899047a2442069c0690aaa23cc03486db03220f2420980d290a301dc03986d100ea545475982772079104e03480dd8a361f92069c61b00ee01cc35685f30d32187403480dd01a600a400e80b70562196c9c543c980d20dc42aa801d005645a20c8c877000a2274034820900ea01cc1a4886f0a3608aa002c41306920014428887f003a01a40cd855501a606441e480b6832301a4014819b01ba01dc03a80731106064417e838f2b12256a441c06900564ffc14a82b090ff0074014819b1319214600e8029033604fc01595c704a9104e88980050056007403485552b760952002c07700e6363c775800508260b7448f441385ba23ec2098916800b01dc03980d31b1e21fc00e819b016a21dc03486db0aae155403a802b23be1b3447e89e7075e0e9414986d11faa0014441891e800b01a41cf807500e63a5442888dd01de38ac0fe80051cb9220e47d891912061a0c1788867026249aa43fc603033600a400e802b10fe093c09f8977122204c444795c72b02220a4bbc01d10fe00a40cd813f2b8e392a488c07700e63ec413d8ea690ff0b7447d487793da146c4bb891127e620d44c8867900d21b6c2bc84cf10ee183ca87887e932301a403b8073041226446ee8eea932300a400e898d827e571a4bbc88f122301a400e807500e60b34014822b041204fa46ec07500e621440b18e9491233afc13b8ebc90eb1b440b781652a2a09dc75f48719d2a3ddc0b388508df7460428e928880d301a417288748d47128420545e3811e022c7ef40df8c364512034c9a912ee01a429088f480d3037c03488eb12ee17bc47a40df81be01e403b92b70bc5037e475806990e223a403486fb0d46037c46e889081bf16e406f864301ba034c34b91810c52084c84048dd80d216e406f864300ee01d448888dd131a400c2de9030931b03741cd807302ce13fc92b8f1291bb01e403a80731e32059c810489181ba0e6c2dc80df0c8621d4437862906fa4422351c06910ea01e4039844f0d1218a430683a10d451bee4bb88f480d325dc47a86fb10ea155406e80d30d56218492d88bf131a56fc105889110be07bc03488dd0a1a41c24c6c8d910e223a4478860d0cf601e40398623241a207432684c108920f7c9d284711c8d21c64bb88710be223d2438c07900e621c24c5c299224925deae286fa92b717cc356494d8ffa4674ace91e8924b15fc35091b110663f2c41848d385de478a442c375016621e630e82ba8df71bec03c8073124a223c4d4851b10f21a144428449099e21fc43b860f1b55221637d8925111e0f7c1fd83f5110621dc47f8885124a26a443c851b00ee01d4469886f282630d24a4c613112524fe0e881f8924b1bec43a807500e6249449f8943059a3dbc09587a712ee25244ad88d31385252603b8075066e504c1bb83d113e5234e43a80dd06260df41cd88d2924b01d403989250456250e28d89a8924b0374069807700ea084c28d892506260e6c4a1943f201d250e06e892506260e6c43a807500e63ba41be81672011249606e80d3041601d403982130a360b340d881b9025607b443a8949124a1a043d3894329560bb481d850f1299252606e80d300ea084c28d81ed00ee0cdc7478c3506ee13c48cd941307be0fec34089490a1e26dc4da89909293384c43a48d380ea234c80484ff21c11bee03b80750df63a3c4f1942d1869234e03c807700ea234a495c6950d691bee37d906b118d1bee43a89490bde03741cd80df0c860df403c807700e6438c86e8f0321660b9416b82e90df5234eaa3901490eb21d403b8073003a00ac495898d129217c446982551dd525266fc89a8925744544c5887500ee01d403988d328123bac4198831046a4674896892b12920cdc91dc37726e1) (ReplayFast.packedGroup 6 0x48f434e834b10f609043ab8c2a90f71a1c34f88330ffa22ec1ef857f167621ec3e4c4d91da508e634e834b047228443e49027135a56044fe8a39147926b65038a3915151f2611c86870f9227b44d68f8a93db1a741a58a110d0e1a7c41987fd0c0e48f4ac089ec9423083c4fc906920ce17cc222843f087210b42dc8edf20ca418483181831c4e0d423e4c6870d3e20cc8ce87fd14222a7c302857f158228e43e442399bfe08e2132ca69273e28d211cc2390d0e1a7c41987fd0f924674593826529b91f26684939f185d08e6343869f10661ff48ce8b2710721bdc4078831142623545ba8b3b0c0a15fc91e88bb0f9209145b691c704712a7e5098b3b1c9a2a7a63fc13d027623d246cd08f11b2050a4f6c69d0696083c929906926ee419c2228edf13da31fc96b8f51147314dc94a49ed947228f44f689fc98ff494c63f827d167d31fe0a38fe702ae39d46bb812113a6308c29e8c24964f2c9c5ba8bdf290230c2593d23d13532c9cae5823f17610996343869f1066203c41a87c9135108e62bf87810d0e19e4177887b02a64ab41328b6e83f731fc11c81faa52f4a5c32652a98c4617e2578d4310fe911c66fe8471034128466188e4d15e11f2630387c90afe510c245c23507be122a1b4ca1106d126a63038679135241c43f85253a816494a951c60b2b454a666248b071c9a29e2948c89d051a27aa094c15725820484094528f8a6628ea943c609156547de8fb8af8a4af495c9f0935b1a11063e017818ea50719f4ad749af8cfa26ba768c0e71da1461630291848edb18143b6518d8db64632034c59300d106460f38190a4f7183490e4f5b81163d6a939c4e5292149b69418021269e1b1435d805300aa1dfa4c2c67d1309238e03588e2a4cf18149d147eb8c121faa3bdc6190ef520b60b6882c8b8f0afc2e3401183a200420e7c0f5039d0b1e33e9416843f0b1c10f525f8c1a54ca12bc6a510621e04a3e825717c539c630686051955122e437848b29a5095e517825717922fec7388bd6a4b70de45eb525795e2281c0fa8b16a4a74d4456449a98d4a20cc8ce87fd0afe26a445d524fa7ce22ea923c5331871490e01280b100c639b2917d4632895489e6e383431071019e057806689bf14cc449426589be0992910c533114d47e68fc8b130a622bfa8fcc5330a723492723c6790fe2224c3fc86550d0a1a1c2cd8c909b2b391c01d4d71921a0eea3abc51b23be365226ed1f91cad0b2e6b891bc84cb1e040a388290636086416582650eae1b8c2c384dd0f9948461c38e569bff18946ff520d8d8e1b2415951df82ae4c0c27384f295fb2bf4892c539224926b64d6943295432b5c8ef8aa0a3ef14bc57d51df8a622a9256bc5390a662df24d6c9ad159614dc62d49ad95ae47dc72a812b24a2477c4d651f795ae14248eb9251151604c458b4ad7994614dc56b51e5955214e45c051e39922143c52851df8a6e14cc6ab51d78a5e14dc588504587ea18748cd8e5509ca139c8228e6ca35340240b38f02a06b0fd424d4fa587fa018427c4f53827e00ec1f685d88dd75194375418f86da00dc0108365031e038a74ccfa51ea63a6481a51a38ce2526c47a42eb85d615049ca48ab915614dc29c8c869fd33fa45bf8537154145a6665850f14b922ae567853515a9036e5c28539155502ee05d80da875b0dd40c688e9038a0d9c0e080a70ada0eb44ab88aaa2b314c429a8d58a07740ec159513381fa0ada893c5390a66321257ecb110a622bf2892c5331a41445634086d4a22708240165071985e14d46144f5f8db6450a6cbc2fd0c613556ad89227020f1994339866b0ce2355408b815503d2041a2d9cf5f0b650e961d28d96a0d709640424ddb81ae376a083c58f04de041a81ed537092940ee9fc82b681b7036ca3c8450a0430fb44664253807200941295015a9422e5a807c29d25a53f9646495629fbf119401c82929fab51245a0441185fa0e3c01684109f9b0bf41c78411a7fe242c9d884109f97227447d4fc787fa114402a84f89ebf173c2254f2f8726038a793c3391b720cf278cc0b11cd93c4e338891f09e53ba680681631e0d3b6e1599037056d3ab6ab684f29d3f0bf41c793b327fd3a6e33a88c71c370ff470d4e958c1e543a740c9b30681392e13595009c8f04ec2ec48258c1e209271cc39101c538ae31285f89c330ddc6f54e139c722c7a6f5c6db0412030a6eec1a52685363e3069360868718941a14c61856e456481b4c35a7620d02605c67b245d2d9e29b889293e71fec402937493db14dc63049e789e6139c3bf49e3aa2a278c82a81671fc9278ea8a8eda93870bc4799401d803a3a7c237847d1d391dfe3bf81c4936f50144dac235110926a61ef917910f521be1ba886e932339d4a9d498da5c607024bbc1e7290925a617791a8800b00148d145d9800a17624adc0051ebd250e0028f26924b0014797491f800a3a0248cc0051d59245e00291f69223001490843cf800a0f3a481c0052a5123fe00291d691f7001499c48f5800a3862478c005283523ae0028b6691d3001460548dd800a3f1a46cc00529dd233600293dc878f00141e348c7800a5172461c00527790c16002830486cb00141b24873800a21ca455c005115522fe0029354916f00146f54207800a081a071c00501c522be00291328077001401d489d800a449a44dc80f100d)) (q (ReplayFast.packedGroup 6 0x1004ad3824d0bb1122e2bf91b1091648f2373c4c124cd180629c853115d9137e29a889287873804a4b8df305921daa1bccd570a662c5a1a3c535161d0c665618531158d0c3626d82c685f7186c36e914485f354dc22441fb86da07ea165c57f0b36311c3e642658c0a1fd20fdc303051a45ac7608750809b0e1c9c1401b83f6006c0268a550a1e3252026c01b260a07ec00d86870a121a748ef86a1106646742848347261224f4095816109f20b3421e90108037006c0268a4b0d0a2934302826509be27fa132c01b03f60134525850b149e1814526868517e236ac524404d809a07ec00d82650a22143c5688c8f2b8e04ac64685330c0a478460c4265809a07ec00d850f15a209942998c8c84cb478c12bc60726c101360fd85090036143c288804d191e30645f88e31190604ac3048c8d0a624782026c1fb0036143c2888c8f0a12478c60c860717e2320c026853119190136723943923c1006e13281fb009a006c12b82ca85ef182c3048a2485971a1c3508833233a20d428486790596182c4538e31025624f417c8a3b1d2a28da165c9fb145214cc17d425780360134132868703f619e416586a1106620d48ce95c717e204ac49e8a3b2806543c51b401b83f6099402682f70d0e1a84419919d0a12095c00d860b114e0be672a812b127a4a3c4fe42f7809a09940fd82cb17e2006e34386a1106a19e49fd801b14e2543c541401b8d0e1a8441a8679003628dca878a3a84af288400d8a2c809b07ec132850f0a22013412b82f705f21a1c3508833233a571c095893d05be2ed217cc68717ea332c305802d11262c142998d3884af01340fd85110a1e33dc34395c702561a84419919d127a30aa026c1fb0a12013428782f903361a741a38256809b18040fd401b8d0e1a84419919d127a485c02688310f020bbc956880f0cf215fc70091b10476006c413830d25060f0c8bf42fb8c0a229a17cc6870d4220cc8ce92990c0e46c41ef84f9025624f45629221188909964b28264803701343508833101e19e42bf8e01236208ec413810f0786006c74442cba91a1a1c3508833233a1ff4284893d025613e492783fb05950bde34386a110621e0417b837906320594708425797e21a1c3ab82f918920bdc12b42f9a5d61a1c35088330fce477c3ab8c49186e24bc498857f04ae46c489e865f05f60be41ef805107c23b4c37384e5188a1cf42348455226a3a3480547578d0e1a8441a867905de095c68b8e951a751806288850f0d0e1a84419919d0ffa1424a468d43127a04ac927426584ca28d4177868703f61d5c350883910161f24532854b0c011f2612b8a688eaf299c2858a628c031d5c5b742658c0207ec288850f0d0e0994350883910161d5e96494c919f5099634382650d0e30bc684904f272118060fd850f16dd099613282ef1855099667c82578d4220cc33c857f2362209c1ef87c883f707ec12b8b591902099416c8bc884cb07ec12b8a5516b23204352883b0df220cc8ce826515b207bc4a5930884cb07ec98481fb04ae1a9441a867904ca54146448e95193d09960fd825716b232ac738958084af07ec12b8a6b143a1a1c34f88310f0220cc8ce87572611095e300825703f61a1c34f88310f0220cc8ce93091c9a1d5c555425784ca1804343869f10621e04419921b233a07ec9848257280a251c4f6948124b5251e59a898b16d1095e343869f106646740fd930904ae09944d6802c84af0994343869f106646740fd930904ae2ea4a408c0e84cb07ec1329308869718345d442658d0e1a7c419919d280a08d41a5826512790d2e343869f1066467430088310f020d2c3abc37d13d90d2e343869f106646744db869d069607ec9758b85252a14d45c8875717451806343869f106646740fd8b770c022f8ca4093088c0307ec343869f106646744a386012611251e5bb86870d3e20cc8ce8d0f261208e6120940483f708e40fd8a4705ca283a0fdc23903f6281c4a3494b8262252c1884947928e07ec11c8acd16962ef460a8131047a51ba4a3c1fb0472251c503c2e505be2c8a4a3c947169630545de823d0d4a51bc419812b233a528463395c70059251e4a386a510661ff45038c1f247a0b645e34a0796aa2c8ca3e8b38928f2d2c60a8a0718f907ee0fd89470472181494a82e5153a14cc5a84a118c3a0d0a4a5c27d02e907ee4a38239182a2d2c5668131140e31f430d86a528de3a4c419823518ce4a0c1b68c751b7a07ea4a3c6051296251c11c8a3d05ca284251ec9470d4a20d411c86792a1e28e61728b50942354145a6494b928e08e473882e516aa15fc8a08235103622145a6853116a1251e11c8b4b142231f435288390dee20cc8ce86051296251c60a8a392706189416081dd0c9a0b9c25192ff03320e3443d92f6947308e435288330cf231ec30287f50a5e31e2508cb4b182a281e2bf8607048245024f6d40504ee528a4a9c2dd17b108e66ff82388c03501449e823504cb04ac4a942398472099430086870d3e20cc8ce89ad927a21ee09595c684cb181411c86870d3e20e44058833233a0994a6495a510f630cc724907090f724f4a02812b046a46dca2642658d0e1a7c419919d16762dcc9f6893d280a14d40958235236e2db211ccdff04720994534869d06961d5c67c42658d0e1a7c41987fd10f60994509487b84721a1c34f88330ffa) (q (ReplayFast.packedGroup 6 0xd1c9a4801b06e6082436d9203252a22bc6928ac98a96346a457c5311735137e901930881bf10d421c857080eb22bc06f85090d0e01d471840df95920d1c45786870d3e20c43c084df0c363eb45dd80df2b860fec5dfc18718fe237a26fc6870d3e20d47f1867926922e9426f8be90a5e224a5d2cbff2a1e2faa22bc6db1ebe46345d2843508ad2eee3358085030e48941bb843d25a2528a524c60f198d22be9848a49177622bc9648c3e97771a1c1a3801b14921a8441c86f7155e4c249648e2b18b92a761fd8abe94931a1c5648a49153a14d416e8bb895930d1c06e801a955f4c241b986db0412480a52ac377177620c2524c2dd176525969438abc8d0718144b245b7869254ba1a3c3fb157e413c2db8683068e144455781870af629345298a491d962952557d04f0d0622ac9a493608d071a1c34183fb0b6e142482786a1106646745648aaf0d0e1a84419919d29024d244f6889295931a1ca188a9d9f164c22341c5b70a120fec55f904f24661a8441988390d061bdc5648a9d233a0fec8338aaf830e19c477245b787f62afc34e8aaf0c36061c2db86710cd61994a918f97177d31764578c5c977f0fec55f904f0d4a20cc41c86830dee2b245df8a9d969a2a749418b58977f0fec55f904f0d4a20cc34188390dee2b248ce8fe919124fb2564cb3d26124aa45a34aafa09e2abc343869f1066419c8ce934920c23cdc6d54abf8bda51fa557d3490cf21a94419919d21262b2455f8f3717922abc9418bbe957f2eb455f92a32611424e5918b53153a4a8c5ac4f97a1260d247cb5093888a0d247754ac9a33a19e45648f3718122ae49418bea95932b2461d9071ab5e4c22833c68726923fa4449468396862a9c8338b7e868f19e46438683194e1a843048346a0cf4a0c5d14fe38d0e3f8ca4046838d061a1c6524f37847a52044558f36a0c3500ca1892949e13426c13e8f08a09f0fecae38ed3025619c40c3868126921a84419919d1ff6224a644c6050c1e32221a3c8352a1e20ccad783470fe940662ad864c985f30bc3fa4c89a6122bfc6448e4d14e5402e33c87f4890314e42404ffb928e24f418c4c35986a274a517d21329590bde17b8a2e9feb1a046e3889310663fd4a15861316513fd6598861717013206a369164979b18443078bcc953f181454f4be58f261dfc02e8c80966f2f9459b4fe79186126a1a5c6050695289e33b823311391c9e51387269f5f31cc15b4ba580b24544aa44a1f9432287c5c9850d17493bde84382771ded2f961728be493e727cc91e4ec19d82064a3c9c79329513e7ea9e90009de722bc6704edf8c1e34a2723ce47280d2f3e5e9853d179d3b2e3118455098a499a5f2c2dd17c92c06307909287c30f8458a853116010f8629c85331a4d0f0e1f083c29d273a4c8b44eb5825627f2753ca990a6e2cba6fec57f0b0a2e9a44dcdfd11365322457d3f3283253222bcc8af0af13a4e288850b14b132be7498c970d1e32ba749c6910d26354a748d3492529289e5138a2b0a1e2fd250cca190a22142c50a4a199716143c50c4e7da0ae3fec0b18ef29c8f14bc29a8b7c998b33446628214951b351c2878a8c86f3475c1bc4e278c22183c5944e118afe1f326bac6051ae937fe6269193038537b622a89d48e671c143998578978f1bc439980d7178d0526736805b029202d424980d7277536ae4f6929495f72bec1b146558caa2f620d0c1a123724bca500c57d0b85262e32684c113150be617c849293f727ec2878a5b0a662802699d5cf2b99342633d9592964f0a3c0f3439ba2ee0d841cd81e786c2079c8b54929964e24a475a4cc589aa15e2655c4350af132560b68f02991f22ec90e8a9499031dfc05c80d5236917069b882ea8b3b15f42e08e5b0b3919ce33a86728dc31b841c392cd196531f68d490e098eb183c3068d3298db1b5c35a4c678c1e4062617c533182b14dc68f4bd98cf645725e3c2db08912ef63448dec87d70fac461844a96ef3c2c834816320210f7623083dc96e7433413b90a894d71b0c042957114d52cce0e581cd0e462ccc397427984f23a42593cfaf02d2058c7cf4b059d4e09dc75449e58b16041a494c9e51d9509e649482791d312bee4d9833695cb0a0c8c24acf8b1639ec36185ae951329fc2a58a8892571b644954acda17a059c7fe4ac1a1fa43a423e8f7e92fb25f413b827b1de125f64be908a956709ec7dc815f20010b860ed82e0953f18445174a6b8936119a523c041007e001a0fec0ef03f928f66a7854b1ac528ee8908649223519ce33983dc944b22f42b9497592ea17e250ed5b90802468a507cd130a662bda4fec9fd236d281e8ac8d230a5e34aa4ffc5350a6214e458749fdab72100430c94ff1cda01742ec95a7016a035c07f9281230527ee56f853319910c6618c8539248d27b64f685390a622ada4f6cab30a662fa24dbc9b70a7214c457049b7998214cc56e46018c0233ac2998ae8935b331429c8ae493171ff440788bb2976525a29dc5330a622bea22cc53b0f5611624b1caa70a662e5248bce7d122e23ea481cdf326ea0f0425589628287221444b908f0286088c04a8065079a240c47493ca92cb183c644494ba9e63fd497b4947a24e2b3c2988ad292631894933492faa6e124a453cad50a6632623f3c7b718d91f269e894868ed7025404882b68eaf08e4555473da36e) (ReplayFast.packedGroup 6 0x168e2d1812d046a56622d1c60d0b46305c343812d046a1cce89e857f2611185611a95a08b4704b411a86131b8e20cc3fe85a307be46749d7951110ba50c2096c12d030e2bf40c387328aa720cc41e919d24361ea44a5412d9262036c0c392eb26c204b42a98319275e09146e3883326c214cc41c86f7101e47e44cf86250c29228e9b095ad1651154e1a78dc7106244b4419880f0ffa1a045748aff1586228c91e947d0476395c42582e915ee07742a9890e825b4d846e3883d0f5220cc90d919d10621a040968533143226744a58cc0825b2bfc561812d15b928666148cb1268604c4530499d984228dc0f791dc9263267418c8931133f55bc8fc49318c264ebc23a84790b3224c48fc499d8c264d8242ec85d02563fea46fc60d11bd259627d927091bf183c61e48db93fe47da46bc593177514ee297853a915f46ec72848958802355243bc60b241d17d633d95968827016c20944cb8cf6132a14fc05b053d160e33e88768b030a0489f44df838e0464a7842f78482485a096c57f025a46c20a9c2ef05e22d22096c3df1309036e06d8dc710661ff434084df05ee0a5c1cf818725d61bac44a88af0482054c91e85a30bea16042c18a73133e2674027812d22fd22566e388390dee20cc4078681112a51da443d3d31ad9036e06e84df05ee0a5c1cf818725d6221c06d9581115f371c418912d10721bdc3408b8511b6235c72b8625252d036e6e388390dee20cc40786812b024d8406d88958afe11ec8d8488795fa1cce34092eb112519566f895768ba70e3c6f54579951a142c2888a7c89bf15e40c38dc7106620e43fe880f0dee137c9848c63117648f402885d3187618942a08615912a525a2e9cdc710661ff445d880f0afe20e437b847a89bf0bdc2bc84df1b8e20e437b88330ffa061c33c930918c615fc45d85d31586385461c45d3901e11ee312847a8af30bdc0c38dc710721bdc61e857909be316c715930889bf0dc436d820909bd15e60c38c3d0ba62b2a1a3c65511250bde4438187068e51f417b85790c2a2faa2bcc18705ee51f42bc8733165d15e60c3857905ee51f4ac3802d179e2f422bcc2f7115e4fec2bc461597d214f45f342f781ba51f430a8b2927f60bda30ad47d0c2618544328a988c2b184ca3e82f6868f221c46f89650c2a371c419867905ba0d1a4b2c0dd110e237c6e38a191065237e6e388350cf22ecc30988df24922ee246fc0dd1766184c17b8b20910f061c46f896501ba0b744434965830e237c34093fb11260b748f248df97da237c5f6851b27f61f944b248df980e14d446f4a19863250aa4b2c8651575237e9fd9360868f0d1c5a148af9fd23fd2443cb9f17021cce29a8ff48af34d84ac0943085ef56049b08aad0a722eca14ec37306920eca0c3ca9d00e9041e3128d3480eb041c17b8075030e0dd41fd93eb177d061e03a869d030e1c9c16e8a18830f01d4457810680eb041c17b80750d3a0fec28d95c71da646fc09e834d0cce19c433a919f030e16d496c86c70d9615e4399829d1b3602e46ff4733a62215d22bcc02703ce45ac0d8857888b3148c22c45a185fa3a041b140a381da028a083c679110e1ccc34086a11066041c44989ff0b41041e28482f700ea1a7430183fb0b6a19c427a834d020d1cce17b868111be0fec7698671030e224c39989ec91bf180c1fd94d71da5221e17b86a51066221c46f900b286e0b947f448df87f60bdc34e80750c064d242da834d13ca237a443c2f707f63b4c3388681030e4d2490c8dab0e670b7c30045a1985e47da1f9c6050c1e346a17bca9d05ee0fec2d0861b07e62efc01880911e79168617b80750b420e3c1c8888712ca1a74399496585ee01d41c8888706ee259474848878db608244438a078a3615e2457c02d0d024d2433c8e910d3e20d472394fd28aa115c457498d931a13da2d0c2f71bd600b434e85a10e671c9ca468e9308ae28622d0c2f71bd63a4472385a10eda281a2b2c67118fe13da17bc3fb00ea1ccc1c782f7187e159255fc6710cd6456a2b2c5651c6d1cce71b83fb157e01d4644836b15f61cca644c3fb05ee159461fc61b06e2322415945658cf21594a188c811fd2115c4f64afb87f62afc17e836b27fe28bc4d983410cce19942da86c7076e1c7c27b49fb92164ffc9098c3e8e670bf4485921315f515969a487f485ef01d436d82f70a1215941c883fb2b8e46fc7698abf0cce19c433a84e70e6515961fd8ed30ce2061c9a4866705ee571c0958abf00ea159434088930632554c4fd42f78db601d41fd851b2b8e46fc7698abf0cce19c433a84e705ee0e44399c13f0046007c13785790752467a17bc3fb1da619c40c384e70cce1b6c28d95c70e662afc03a8565027e008c14982f69957061c21c92249913061c2c782948acb1b6c1b593ff0aca0edc101819298bb008409e877e987f4ec419b4bbb85fe375a4b2c5a12726281a17bc6811eee27b4449940312ca2f34a8582f6974b3eb40424457847a382a203c43919550d1e9348b3c80eb0d1c00d807501ba1a0c3e4936087e7186c1b986bb228a570c5df83f3080e0eb414682b280eb01d422b86870cf21a844198e4717490eb618288cd007613bc1d64ba5aa4a1fd2524c605149122be5d285350a5e2fa222bc34708ae14243f2801a88af0d1c457861b003623cc3358187244a10e422b48af80ea)))) (q (q (ReplayFast.packedGroup 6 0x1e4400685f7095627dc39c40098c3616ac24c9505269e26e423680d501c20724748803729b64a046dc81e30926110c45e87550e7e1cc4397875d0f224094931800901ea01b499d936e9d23186c2d58499049619ac98a95051ea53a06067932c9b4705dc4ec464f8dba56fa22ac4550c9d2206740812b25ee1df495c88811b453a0605983751cc207140f68efe9acf07b41ac48d98c3a230c9bf88d89aa7354c2a58d669ce319f43fa45b58b6a1b0c33b4c3f987e25f22ebd1ef0bad39461e08477103247d40504db7804636da47ac8f52b6137fe09e889c9baf19e46eb4df38d2a4eaa6f8c28d0059375e35f942511252f9e34a8be69b8308d406d4743826207c43a14bdf85fa28bc2d04bd985fa222226ec68d09ba0c5a5bac4fb0a0e40b24f3c2e51715252e5ec894a848f17bc123494b96ea0b745ef42479296139c33a86710cda199c8c08957041e147c35884f90d8e1b244f38641005a3cd412382ba9297469c06c80d104251ea63d487870f2a252a6d5c3450d2e0d32523ca471b8912be07e93f88593023416484ae894f01c404784a724fd09a615f82689aab1b1c24d4d359ea207d44d4c9a92b9630c411e8bde81871b640614cb180ca017ca834bb38d025112451c8a328822eca451d47d1145322628d8e5498ff5324ac2893c8b8b15f42e24c6d908a46cc7034c63a35e061a422c49f08de2112256d2372456141c25695d125351e4e156879298b7055c960802101aa0852511c2dd05ca288a61fcc3f18b609dc77b84ff1d7d316e77684ff1d7930fe843827d04f6435a61dc9570c8530be0b6827b02ce3e42614ceb31f1a30a4771816b1d7530a67c68ea11d49299e527837d14cd280e5018a7690eb21d44be4c219f7a3c040af900692a7254c59582df16dd254e1728952982f3c44757816d02c23b1260acb53028e2e2a593cb270326514a5a5cb4b028e2dba604c69718d9301e03580711e09231636494f5038a077ca9c4067827a019a180c301231501d6462807497db46dc03a4ab98cce2ae25f5c4eb09da11225f4c4ad216d27de03782c4812b025486d89f697cf17ac3594bd985ca0b7c5984bcf93664c44abb4a13a0f219248404a0b94160b7c5094bc98b1e2eec76946e5851a235a162c21d058a1b925dfc51f2331106e2a0856687bb106c1ee458f8c36163c12585b4977719c47e2889c975f44cc81d486d8d2e21b22d3c5a70ac92eb633e8b44955b1a6455649fb871e27ec34c8e9e90db1b5c436415b9b22056c9334aff8d121a2c5c74ae9a61209045744afb9faa512411f8bb68bb7473c2ed4af78cea0bfc1808ead09e6295409f4ae9a612090c59a4add8d2e403c19b4ab7956e282c1208a2095b300a48c38154958710249394abd926e11a255dc13d247213da55cc6710cea467a522ca4524f527fea7488cd080604f427c418f9e5e063a46dc9ff11b5019e2018066956f090ca67450b965e142c59548db91b614ec60a43b58cf60ed2556d411022e176a4d4c59713512a663129308951b0a34a4f4a61815a31721fcc0b107f248b24c5c60d0c4a262a4b2d4c52611201e403896494ab4084478498da33647b472a49778d924f7a4b1d19d24360d6243bc04d00351cce0579380866b0fd419a472789a246921dac7f128be2f62184c39d0769013639983f5034a0c2410281ff0e660134a698911211d0c2639981a5009a371c41987fd06e657247308a55025604ec18483df07e222ec01d919d2612179c12092f7046a21bc1468b6886130694399804d1b8e20cca6984531cc204ac4078897110a0a0411a8df30bce4c22026c1a50e662fbc0d28977041201341ef8dc710661ff445d898c809b06944bb82091b8e20cc1cf872709ee136434087fd0cf601344c6857f247a209c184948e8e4f25dc0d2812b0412371c419839f009b165ca3a8727131a21dc4b1804d26862eb24bbc69d12ee06941a483c894ab04f49b3497792ee1a741a48194931b4c244ac946b181125de0d2873317de06941b9873314aa25dc1fa898c94ab1a04393869f106604ac52a8a608e4f1a7474985790e4e270ca464a61a612256492c8bd6946f040c8d24a198cc61b32508c5611ea11cce06d82352b32036c11a860d0d021cca4cfc03927190d6697b8dc106b1267698e91f30381229e21a843f09e11dbe12880da8eaf441c2de90c2834b069400d42898ede0a22339c4170ce5168e267933484730dc436d91391da506966e381a5114e0dc441c8a110b4506966e38833233a165c9848757034a267411c860d26c214dc5d1499d994e39c447cc53726c106969848757114e0dc42d18dc71066467436d860d26c214cc64f893d034a471489b475795b24c246e38833233a1d5a453c8a70b2e51d46e38831225a20e437b8833101e1ff4340839f133a0d3c43b899f0afe48f43128e571f2a193407c81dd0436128c20e890f273e23e24cfc8771b8e20cc8ce9309179208e459a499d8b2e51d46e38831225a20cc34093610a6621dc601857f23620f7c4b19211130a2eb24b1cdc710661ff491e857f10721bdc4078baf0c4a4e7c7ca823b2496193243bcdc710661ff4a3e93090afe48f4340862510ed229e6e388330ffa165c96b923d261251f455e483d914e14dc41e493192c614dca23485d90ba14bc2998ab890bb2ffc29b8ab6907b14bc56945678a862c0a288c5110acd) (q (ReplayFast.packedGroup 6 0x744077806b00f6088c14d840d02261bfc77580808227088c8418217077e42cc0458e3b0f5e1b8c1f381130b321b4c3f742a3a16e0efc02290b303a203bc035807b1b5a0a8c28d87b90f82073ca4787af0e0e088c1f380810482420a0a6c07b03da11aa07ec07b03da26cc65e404980f607b40b790bd02d23edc65e80ef0cea19a40a68f6b007e0e8419882fd05fe42cc27790b5009242dc5f4871b03a203bc0cf90b300d603f414a8185a15e39dc0c24049822e38f40aa89b301b241040cf8e5121720f4c4a19083052a012485743a180f607b40b48fb7260632f207ec0fd05a342cc044806b1b5a0a6e93c82c124fd053603d81ed02d23edc65e80ef00d6053414d9302854742dc8578dc32bf6005c93c840a85370794820808b03d242cc02d809103a2045c17e82ff118e04fc1de819b039e42bc73b8353030a332429590b907a642dc5f49214830b152c1a9808b030a49149b541cfa16607b41498297054e065477583a1039e2dc429e8b6e83ef11b44a2418388fa49dc6d0414d997a04840aa4101885e42da07dcacd02be0fda075c49f2171028e21c90be802307dc85d80110aba42f405180cfa16e02ae21690be814707dc85d84c501aa035c0fb90bb0ac2416445b8f6b01460a5c151875c8147035406b81f72176158482c88b71ed6040477a803f00d6157485e84a301ca208c3869279258e27dc32882d50d9e15147b48439216900460fb90bb0946053485b80ab1ed6004482c81011dea00fc07590b908e6033c05182d112e503ae0808ef5007e07dc85d84a301ca03ac26389730faa3bac94e8823052e0a6c37940eb83ee42ec06b846d08fa1efa052d3111ff90046044807103ee42ec25180e501ae029400887d30799029607d81f72176128c16082bd216642bc31d87d70faa49e49ab929d014a42e41e284732a36206428390411ffa0d7c55a40a583ee42ec072818301d6420c1119177052a0a5c1af88ff0149060e236847d030518ee0fb90bb01ca035c1e6c4c708da11cc23390b8830742d41e6912881fb13bc85a40fba18207dc32490ba8157053485b81f7217602ac07d8649218103ee85c80fd20b2074407d8ef503ee42ec31d90af057a060c38e463ba17203ec77a81f7217618ec41582a722ed20ae77a8eeb259e420a31dc1f721761bf49158183245102ae0fb90bb0946039405586fd0e0e48ac3ed863b098e19241de846d22524302055c1f72176128c07280d70156131c23684668f7f251485a463b83ee42ec32490c101f63bd441581838b722542055c0fd20b203ec77a807103ee42ec25180e50fae1f4c93c88bd01f63bd40fb90bb01ae0b0c86080ab08ca0ef431d882a81570af485780fb1dea07dc85d80ab090e45dc85a8eeb030505360a687bf22ea42e254bcda91ea923fe0cf90408f7f07dc85d84a311fe1f5c3ea92c70f624d5c94e81f721760b0416182bd216642bc3df8f6b152e42d421189f71667109477a4a979c0e3684295819b032241024fbd3e90ca11efe07d8ef5217e07dc85d8423216a0114237818307821efc1f2827d13e523fe0fb90bb01ca131c23781db8e1642d20a6c1f7217605347b580fb01fa3bd447f81db217e42e42118845216923fe77a806b20b207dc85d84a301ca1f4c45ec261152e1c6c65e426180d61f5c3e992c70022000c6e241db83ee42ec32490c104c242fa0a6c1f72176128c0728089029a3ff403681db0f861f4c263846d08e61d4623190b88d8b108485e414d83ee42ec25180e5029a41640808ef500d61b1454b871b93664102385c423217d1b1601f81f72176039437e87d30102131c9f4847d084642d2067cef5007e01ac04481f72176128c07284730146131c4b9829705361f4c77590af152e033c8e6904106be42ca0a6c08903ee42ec251814d002201ac77a85f7886242fa0a6c1f72176039437e87d3098e11f485a8421217a109477a803f029907de07280ff02063dac77a803f0d8a371408290590bee1c0c3a786ff253a1bf406386c502063bd4082905901fe3dac072871b1f6e069c9428ddf03ee3b448418297074242bc8e6822321660d3c737870b20811c6e37f929d02063bd407f8f6b007e041482c80e501aa1d4404f82670e351d460cd819f0ea241023e5c0eb052e1d7614d86f321051c6e7689083052e1bce8bb90ae8d8b040c77a810520b20354235466fa17a19ae21f90be88d732f40b4846a8bef072c0e685b5a08212ae4d98ffc88d7214c7db43f789de3eda148c67b1ca5056e2bf80b3092e13040ad42898db217c46bf41d58d7a189480c417f838a0a04701413990aa07b44b1400d8c4a181490f40098cd6186cabd86bb001200341258294801b19bc33586630cda0fdc2da40098d8a11ac362861b056e16aca82846d052e00248ff8443010a1d54aac873f0eba22f400683c1103204e439c87cb0bee0a22004c0090156541430d85ab093219ac98a829709260a444fb821522ea49d422995590e7e1da43cd86f30e721e44250821d097623fc38d835303aa243a004c0ab0cd64c5400482150e610026a82861b0cd64c5400480ab052e12ac0bf85ab092645d4229829113ee49d410a95590e7e1c6c3b480cd0f361ce41a984a117e527de9a285cf0f2105fe2d5849302fe0a4409c473196661cc2148c66d23ce0a42255d1ff08860214aac873f0e621d7445e81cb01ea) (ReplayFast.packedGroup 6 0xfd437840a180e242f4050829b1ed5028600b848d2176004437881c90aae03cc05240718a36072200bc1c90aae01240cd80a11ed6016c0db81b520b241040e58017216a01c485d80f703f21d349639591033e3bd2038c017216a02847b581b720b206d482081cb0392066c2ab804901723bd402280ef1cba07e200bc0a11ed606dc82c81b52082072c0cd81c9002e107c03880eb886e3bd2038c557009203bc0fc874d0e9e4b1c0388779210501c65e582a7215e2fa47bc401781423dac0db9059036a41040e5808b033607242ab8049217603dc0fc874d258e03ac85b8071094212fc00b8ef505aa1dda00bd0bb01d642dc25080a11ed606dc82c81c90aae01240cd80f7002210ec00b90bc81d72ccc0508f6b036e41640da9041039607242ab8049033642ec07b81f90e9a4b1c03d87770846503a052c46d090e03ac26340a1814a416407d8ef5014242d40c184ef2179060e0cd80491eaa1c0c3a78714814b03ec05090b5033607240d8820104124104052804903a6060c2b590bd0bf61cb491a955f0a56452485c41839dea039c0358089217642fc0fe81830942108c85b41fd9dea012437e8f548307074c0249237018e1f0c3dd8e8d07060c4c1a78395216503ee07d81fd2176072405090b50306004421d90bd0336155c0248425216e128400bc01710123ff200bc1cd120e13fc00b874883fb028421b90b4830703b421b90ba8143028407380e901f63bd2050c19b0392155c05090bd04c23ff40fe8441085e42ec85b84a1030507f60cd855700923bd46da90bb0ad641640fe890684c3028485e81c90336155c024801110123bd46da90bb0ad641640e88a9683fb1d349638f54814302847fe819b03fa11b423e8477217652f485c41fd80960124008814b10123bd2050c4fd0096066c0fe87bd0e1e3d0c05090b708da11dc3a841fd833607242ab804922c61d3c78b8907208206c482c414b9eaa039c6d94017a45648dc20580170295020e0e880f700921f5c3ec8261258e1d3c04182d303f90a6e27d80491eaa1c0c3f082038aba144a0efd59108de0f047ed41c980924b7a0a2d0b7017f10a485f40aba94a21dc37540498092416405f8ef5053602ac33590ba81fb107c85b40bf815642ec22080be81f7334482c40bf8092416405f8cd11f6d032609f811d09e102fe05590bb086e4a8205cc443217d02ae05c80fb009241640088e3d01fa077c0a28ef50392004405c804920b203f40ef820b015602fc06486db073e38f407d8145052e0ab477591f11055077e07d8c73009241640f08ef50a362b32055c0fd017203ec0249059002238f410181451dea02ac0e4d14d283e3edc010815f02aa3ff2055ce3d0022012482c80fb017203f410181451dea03cc36d839f015642dc2508071055a4b141519082828b375438092e481fb03ec63980ab216e012482c8011017208340f08ffd0a0e077c820808b03c642cc0e49167094201c477a80f30c920b04860927f0c8649e40a240b9815642dc250807101f6012482c80111c7a066c0db81b31f6e410408680fd1dea057c0208ffd03c202e410981d706724b0455c84f686730e7c77a80f3011638f419c83a72166370c16090af2bd6503c77585ab1ec90ce60088ab10922420c90582a385563bacaa590ae817303ec0249059036e3edc07e8ef502da42f407981b3208206ec05590b7094201c40088e3d0ada1b340eb82a3216a017c5588491017220ac15592c723f642ba151c0fb009241640d99041036e3edc07e8ef502da42f40eb856d0aae057c7fe81e1008202ac086808b216e0a8c19c90b90a5631b219cce3d0092416407d81bb0d9a03f40db81b309121e4c77542a3877e03cc2508e4112e6238c2378de1116e42e411cc4bb0c5a430207ecc7301f502ae07d8c7301f6012482c82a31f6e45340db87051dea03f400880ab03c249bc11c820c81573bd40558acc85473bd40b680ab217903f607d804920b2004471e80fd1f6e05b436240fd8e0a06dc8a68491258a07842778acc81f70ce41518ffd01fa42d407d8ef4867303f4198d0b505a3004412e42a385a20a8c77a42d1809241640f081550042067a151c04920b24c447db80fd216a05b405190bc853742f4566816d26223eda07ec0fd1dea3dac15187b101fa3bd47b5829b054711f438687cb10450a6e77a847d0096012482c92c70ca227dc775829b1f6e410c85b9311085a2b3214dc04920b205b40af90bd1ffa0a6c21690b685370efc1f28597261e4c6a07ecf6b01fa42fa0e7d31b1ff903f62228431217a388485b40498022012477a80fd1ffa05744808fb6833f004410a40fd9366012477a80fd1f6e05ac0c2d0bd029b10ec85a90411f6e0674220842f21762fa407b85610306044e6398f6a81fb012477a8011101101260f6807b02d205bc65e8fb7217a045c02480fd02ae05544d98aad01c241041e59537216a42e4213852b1e2a42ea07ec04900f607b40b790bd02d23edc65e811701de42dc07e9041029a044c27790b5008a0efc09f840900b63dac0cf8e510e2611f485c846d27de42ea089c1e92046045c27790b502ae0ce433f90b7077e01140cd81e9216603848208be903a203bc03581ed02263dac0e182d11ca21c4c1ba8185217211b47ef4113833607a485990b703a203bc035807b054614040c281cf077e01140f490b30116))) (q (ReplayFast.packedGroup 6 0x42ec2b080f703a2017c85c804900220f1403890b5014642f427d86a30f7a49e43a787d70106367a038c05f21720f1404990bb0ac203dc254804908de01c42638ef50fae028493c86a28127074402f90b9002e3edc0248093216a013c05280b70882109c77a90b701de371496384a6816f42f402f90b9011e024c85a84a903a2029403c8ef5078201242158849216d028600b84fb01420612052c0a5017e42dc27d866e814b03040528ef5002e3edc04990b5009e017c85c84a90092371437e870324561f846d690b7084e42f42af8512814b017c85c8093216a0f04024842b088242dc42490bc8127029405b90410126033c0f280eb00be42e425481d1002e3edc024801100d601040778dc50dfa1c0c91587ab024a1d3c0fc80e3096e12d486090b7078a546caaa853d0c66117a067c0171f6e01247fe84371dea01040778dc50dfa12b407e40b780be42e400b8fb70a56234407540a5802e3edc0cd81a7091a3daa04cc7b50e51020e0cd80a51bc901e603580ef249a03ea023c0171f6e069c023405f81063dac04c9059002e3edc0d3804700be42d402780790092067c236844102963bd2041c0b7090a42ec04c90590ac2128c06790b701ee11b403c84c7085e020c77a40cf816e121485d84a10132416407b846d002e3edc02480cf03a215840fc84c7033606743e99041095a4ec47fe40b78132416402f90b5009202dc85d80f701d2127425c84bb216e033c86081d10ac207e40cd8dd51dea18a46ec40e98132416405b90bb01ee012400881d10ac2033c0fc819b2a31033e02f90b500f201243a692c72b223bd4080804900be42d43a692c72b223bd493c809920b201e400b8f690142053205bc09920b2067c03c409980f2004404c8f6b016e12cc24281ca816f01e485d80cf0092017c85a80b71dea564437e922b258e03cc035835101d23ff403e81e12082022c0eb84a1012e004493f823901c503a605c804900be42d405b8ef52b221bf491b929a8173005c7db81090216073a05bc1130133005c03c805f1f6e026482081a3008e110477a90b5009e01240a5846d03f90266475807d1ffa005c7db810b00be42d402480112176026485b84b912b50266250929b0a0e1cd43e08dac80bf01e400b8fb70092017c7b58421216e051485d804701da069c0d19059208210ec77a8a470dfa01f42568ffc80fb047c98d405f80f2005c7db80490022121c02f80b7033601f477a8041086642ec0798dc50dfe0a1414d407d887601e604c8f6b01d201e485a848708c501e609a819b01d20f4c25c807d00f241040eb80171f6e043404c8f6b217a01247448721246e3d147fe8465090a42ec3a580b881d302647b5807d00a642f400b8fb7002242dc27d80e9016e11b42428487217642d47b487ad2b1503a685e90b700fa005c7db807920820434024819b02a20cc203ec4531dea03c403e40b98762416203cc0e9217602647b590bd002e3edc024855d00f204d40d9905903a203dc0fc874d24ba3d147fe81e501ee157402481d103f21d343ef809708a6004405c80e2826b02647b5845301d242ec09a801728b6375203cc0991ed6114c07490bb026a014c85e855d0946025c00b8fb7009200440cd8dd508da121c85a804f0306131c3eb92790f621f7c7a183e307d2146485b83bd034a12e403c88c71e4d060e07480f9217504d677a80f300f903a604c91ff1ed5026604c80e920b1026609a8453013104d68ba8017026a452427c4135a16e42f400b8fb7009242ec02380ed033606a409a8ffd0aba13fc25084ad0fa61f742638e350a2d04d68ab8e2d22a503a62298099002e3edc85e804901d207440d3855f008e07e48a4874d216a49e47a1818281333bd4073807da17a42e400b8fb71dea0104024807d217615742518dc50dfa1c0c383922b0fc21f6c263846d0172026485a8f4308c642da05cc55d2172012425c80b9216d026685e807d2176157477a84a30092005c7db80411b8a1c1c3ed81f7098d01f685e80171f6e3bd40208049026a01f437e922b028a026485a4145886a42fa09acef5026a10d4a074135a17a005c7db8041009242d46e286fd245602667a18144808f005c7db8261002e3edc023804901323bd438c8f5481330a8c21290bb013242f400b8fb7008e012485b81350e521e8427d820281330b4477a90bb01da005c7db80470132012438c8a4685a310ec151d0bb002e3edc0238049216a36843868725053704d400b8fb704c3042c08685b483fb005c7db904103463bd40738049002242d46da882d217642f425981cb8ad6135a0cfc19f08823bd20cfc4b3002e3edc00880ef033e1c0c3a781cb0336069ca8c8f6a839712cc00884d70092155c49f419f81de005c7db8041009237120c1c42b216d05467a194b91d11028628384aa80e356443178844802f072403880171ffa02849888572814302840a24017802e410403890bd0392155c02484fd1ce617ea00bc71f00e242f427e80a1216e005c85a81c90aae012482c857308563bd407d87030fc2144a07dc04502a1028603890bd0392155c02480a11ffa555c25687dc8143005c03890b5077e42f402493111092416200bc0a1217610dc77a8017091a3dac38590b700923d5438187e100e242f40e48557009202e627d851281431c2c85b8017009200441688ef501421f5c9638f551ed6) (q (ReplayFast.packedGroup 6 0x407a248d48b165d12367738fdd1fe112163688c3f140511f682b827720b911ee457847d19450ed628f88af19461214306847b190e12341ef84f902561f241da448d88da1f248af4471891a321c306879d194a397c3fd87fd100a207465384711265123673290f71e72329a245c7b7030511ee43b8ca908f60fd428f84878c3a02cca748e6c890b523c33d8a4f15aa04c424283110f0e183441e86be890b523c1208b5288fb11eca478a4f009a32a436c8b530f3a0904652847d15aa04c46c1447d809a32a436c8ca7247a1fec40188050f0e1edc0c18e33190e188c0698c9888f7523c2cb8a4f178a307423d804d19521b645a9879d194a4c64401878729420c440c18131005a2b5223dcc7b05be2f12239c12b05ed11ae3128d6e88bf0bbc4b8893c8867475410a442b8a421b5c2f886b11b561ae2206c40113fa0434846440b94b2152c52d43f7a9260ec21f7c0c909f10fa61f4937287d7462441a88b106150fa612083b087c742340c341fd8c0a371c340862526c220e45b38e0f058214e437b81fd0c990f762a58b50833b3c74814815f03390f1636b879d078a2df45c188af170215f43148b850a461b9c74343c58a622a845c48b9b0a6218941ee85850b760f145cc43dd8d1614c428e86d70fca3a1c2ba8b71098207b47ab8b61129e0b7c9338b2d08ea186c6c88b96879b19ec28e82ca83ef1fd442a87a50fe21e341be83a305d207da006c57f00190f1634a85eb23010ee6332957c876328542a58a16874f01c43db414b8dae052a1d0c59107b90e561fd8bc887070dd453043518cca2afa19cc5931c950cc60e9955e85ef56e439e42f38d0232ba165c60705950b4e302847a85a355fc44a42a380aa331214dc4991fcd0a1601983ea84c30c7c5174243826214dca33423f8c0e122a11cc7b7135e08d42bd8c6284070dcc72c41fd81f2128c74041f980120ee20fbc2ef278238fc8be84b103a227c20f2cca506fa342a069c58501a507166ff81c483bf2ee416e8b4283b70fbc43541cf922a37ec2378c0a8397183476f41c9a95e16820d4c3f5099e146c2d18d55229a15ca0cfca23141505460a88b6283072d8c0cf818319b9067e0ad88af19c5056e0bf815b1849060e0bf818319c605349cd8150830b18341209260830705fc63782f7184905fe0bf8ce303062efc65b418385ca2d8a0bfcc2512d625b434e817f196e060c0c2819f08da332c34286a124d620cc32e82f305ea1ff48ce880f062208d40d38cdd28fa183412292fb17a647848bf888507822b8c2998ce114ba3a4ca4b89030a0a0ba431381dd121d069e8d7834d13c9067e0c18c251986183ca7e91e0830b30940c291e119961a143508833233a0c4411a94fd236e22840d38cdc830b25bc30686110c1e061466e41838306067a0d3cc2528fa4ebc4da8bd2833f30940cf8ae282ff30940c18ae302fe067e0988a5c82ff05fc1fd8c2519961a1435088331072467437b8311046a2a7463180db19be01d467085a51d2606820c1cb6314ba3094665912b106620d43fe818319ba47a41208ea28307060c66a415b82b62d8a0cecfc10d5e3f3a0c2ccc30e7a2f4a0c1c6791d2a330ca8282dd17a505fe66e8c250d022d8c30695ad1125056e34e815b19be31bc2c586a918c5056e6718ef318dd05360a68b6282a30b9465b414d99be309487b90d482971b6469941458f06200464780b981722a2a09ad197173904a6094851f14fe146c2a18a8e8253146c94685090a8629f4340869f10721bdc0ea95a48173150c53c40a18d3a183498480a10afe02e49af8371046a489c30e80da8143290c51a93090afe181c43b80b91b8e20cc418880f225a189405040b994861a0405c8a20824b369472d921c823f0db46cb411387f6571c28d810d80c20322085c6e91aee0eda080c6670cea139c2ed40fd8c164d8207dc2fd186903de29c86170fe103ce13d8f0281df307c59c8b2304862d52038cab700e103b6312861d02b503ae98194c309ed03a698194c30251038eabe84012b721592067c17706ee2762060c6050c4a3f4a05fc05b023206d409f40b9a612509c50640a1a22a02842fe837714660a045ec40b786ea02cc0bf886e814b09ec78640a392723c32050c37b1c1d026e4298155024613d2049cb371296024ca3e82df05ba2cea049cb3712961834049809b05ca4ebc5d8409ba75e2c82049c9a905be2cdc4a582e516562bec049850f156d024e59b86a5106a024c7a8894b0c1a3194a87881b114614cc5f892d6812726a417282df12962cdc2ab8b2b0a16247441988310d0a155c16f82e50126510c574409396420f7c2cc881b1d4e26140168b2480fb2cfc11f8bb480e328b451f823d1435017e4998964809f2ea45b28b3115ca2e9a024c8fb0e81011ea7b809a802f18a497440118022076c00b8fb7008e3bd4020801100be42e402481df017e42ea023c5f70023024c038804720b2013c0f080110a360832038c04720b2013c02f90b9002e3edc024819b00e23bd40208093017201f482081c90ad642ec0eb852b01e6540a049c04720b2013c0f080171c7a4b04041cab909e501c602390591b7e013e85b8ffd0a0e017c85c90b71ffa546c00b8fb7021601243de91632535011e04990bb0ac203dc02f90b90952005c7db8047216a013c1e0846f1c39011e023870b216d011e04980471ed6) (ReplayFast.packedGroup 6 0x466412d815f017622bc27a827906c6144c0988015160d0d8e28c824104e6324412f8fa91f7205947c84279a59639d498181570dd2316c01a8021006e09c4492827915be2b145688b09160e097c1208387210902f636c80bd0be20ee435840bd817a057c4178e54817b057c05e8e55052701544c6410b9832312c5da9313189102f605d80bd06e221e205ed19904e613d405e93030dd20e1205ed19904b602f40af80bb04e625f427a810b078621d4438919b07520ebc38f867506c60a4a085c0351b6e055c25540bd97f214145da40bb82be1b648cc8c73017609cc05e40bb8be21ac4ac686652afa02ec30d92251d16376c9fc40bd98e6057c8cc80bd105e4c3c0ab8e55095e15ca05ec15f017a395402d898c817b057c36c91990ad6055c085802106e202f22b5cc7302be46642b58f2d10ea13d22b5cc7302be46642b5897d095613d22b9cc2909eb4dcc52584f514f515ae2048bc68ab3059c13d8ff28a8b05b45594385870a1b4228ccfa71f6a05947c745179df605ac0b08edd0dd23afa289cc1902622b42287c6d91f2653246a6438592fa05ac1c243c3895625f20bec20910bd057e0af86d902fa3f5c625417d82be05f428785f10bde352c12083c31a3203b46a8450f82fa057c36c86b10cc61a54adf8d19115e352c12083c39aa2497c3f284c51a8905f60af83c30bde05f21e1c15f0db21ac434a817d85ba2fe20afc3c32332057c0be85f103b30b74282417d8db21ac4333817d03b2386c8a84505978200545fb417d8db21ac40af85b9233205f4277c2730d5905f60be825083b3057c8cc81d91202040c061918d005a47520ecc6d92515057e36c815f03b21ac433384f30db21ac4331919918e60dcc4808cd11f32040c1bb918d08e2450c11a861b1d9e1baa238c2bb0caa0ac20ecc15f0db217c4187812b120207647cc831786ee00aa187c43d09f10b3ea11876682bf13bc2f883c30db246640af8c9104821f9423885411919057e1e184ef0be200540af85851a99076631483c30db24664648857d0c1a09042f3830f0fca11c440e8c6b1cca17e4641415f878618a436c802b002a0e1c6668e331a2e1f94282401584be0bbc348857d048247a43fd88030f021f8c3b28787062e0c6c2e185c504fe4f140ec82cf0c560b9c0af80148a0b25d46a144ef878616e41b9919909de186c074863d0c5240c4792912102ce292c27ad04b14f113be36c86b10cc6450a0e0c373233208248c681c1088639d46144475a1a609dc13d90ad121a3c8a206d0d1200605840b381651f763bf46688f4887871f94a47425b84b611d21d9c54b1681096e20683c309ea0f7c12d850f04b613d420686d912561ae48cc85f109de2e342a180df173d096e20684f50db21ae48cc85f10a0a096c2a180df1945096e8cc86d9081a1ae42f8850509ea10f431483df0d6a19fc2be860d24f61fec3fe912d0fc6201c9b88a0124e20ddc12d85010bea06241d9836b02a5143e93d937d1005142e887911d0b7a432a282cb4f19220b741208bc106e254b227ac6d9265113be12f827300211036495840d05d511d6a47840d8db21ae435a866701be13c21fbd19923bd0f0e36c86b502564a221aec67b17590bd621b84f08143375c9844051814201443029360814315e417a80a10a120f8c028835d0a1e22341ca8a9f26c10d7611a89bf072a2fec98486111bad0bd60288d8e814335342878a9280a313bc17a80510a62142435e80a10a1e346c2bf8bb309f204ac61b86ef16f502865398a6d0afe1a148d883df09f204ac05086ef07610bd61ae840d17e20144298850905ea0f8c7188235025656cc27a8c3685eb0144298854b1a2d01461ae840d17e21414340850b23621a8441987fd247a01441ef86790a1220c4165857f101e0f0c2878c451a26269ca3e82f487871ff491e805107be15fc40783f726e621f453782f5930a0bd423a83c28a1734fc2878a868a0b141469d850f1505141634086a11066467428483e3046a38c40958311188a13d6287937289df10345f8835c881b10340d2859706ba142434e867909de143c34286a1106620c43fe84f5141246c4165923d07be0bb411a812d09e2139c336866709f2133c0d482e3245a45d49fe8413088e17442f944f58a1e14cc54385330d0a1a84419880f0a1e380443e81fc89df13bc27a8533134e26ac0fe44f5881a2b14ad68aa2881b142427a850516062c1c298840d141d141629c85331a26103469d44f589ea142428786850a1614cc282840d139e27440fe4505825a1414892450b8a962812282c2351c6204ac18c93970d4113d6277850f150e14cc50444ef961614cc69f44bfab024c2225cd2f703050d762ac84b906ba142425f899909de1bac1f1824b049a2952277c69d291e56b450f44bf86ba1564284950501661874a7484ef237a39b45d98d4686bb38dc2ac9495097e00b40c1921b09de34e46a3852506ba523a277c50f25bd12fe2ac84b9a8d2441429989cb139207f2259c679097221743528833096612fa26bcac3029112fe88285330bfd12e633c86a5106612cca4a92950c164e9a259c41b0a8615041ec92a31a7d12b61728a6886a712b46178eab06a63b5427f8eb8895b308455983531db112ae1c28c2f02c222421c2cb0504fa09ec7d8401d870a059c00e44a785ba0b945f144a193f2284a24fcfff0b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x35aa069c2ef0d26097c33085850636051c54940c3847a090460f8c0f18fe3032053c0a7214502f66398cd1261a4b8c0e140a784b646649818ff9033601f41cf8ef1008a3a1482a83a9036e06c4850897d1ece40fca9e818121210276457919b0cda21fc8cc8e55260604ac36c879d052636dc13880a7013902ee2868a511b06294a053d1991b6e09c405380070a1a4b7a053c25112fa01f204ec8af04a201f400391991ea20ed49e287850df2029ca8a8147013a05ca053c2dd1455027603e80072a2a051c2ac817080fb001c1d99199000e1b641d8879d013a22bc1ae807d014e0bbc05d8131127a1e0c3be8801017a2e9c5cc8bab09b6384205ec007115e1b643ce80bd172e2ea46fe830c817b001c45786d90f3a0d748cc809d05de15f418682cb173502ee2a58aa4814f46641ee800680fb001c1d8807d0a1a1b648cc88af0f3a0d7404e80a709e6395427c84d907be13a40e08b01173e2d4ca478ba10afa166c1779204814f466400383b100fa1b643ce809d115e0d742868373014e31cc668930d0546297c5cf8b53291e2e8430182ef0179029e09580a72332001c1b980e9076201f436c879d0a1a1cbc8a1860301762d1c5ab8ba105de05f41e2918e81771b648cc825b000e0dcc09e812b076201f43ce88af0a1a02ec06183a9041206c41678b9f291e2954177803906ca053497b877d0f020e1c41440c381761b640539199000e0dcc074872f22860ec403e879d013a22bc286924104e61f94a4780c309b62e52061cb9f0c060bbc2be813d0256030c71185f481870bbc2be84d9058e132c3be823528c24bdc9488182817b15f440387fd104e311c90e40bb800e0ec403e850d2332034a053c007076201f428691990fca305203ec8af00f90276347869316ad01f68cc91df017602f404e837303360ec40039199073e3fb4061837701ea01f40538ff9024a31cc764810b0556401c20e87751b9e258c3c540a7873e466405e80a7052e066c8e98d8720023b2408582bf055e03ba053c2970336029c7a781251ff2474c80082bf109e012c01f901d1d9210f481641259e9e08d44768f9f056101f605e82511ff2001c03e85431ea101f605e8def00fa187c7af40c3813a030a085c0bd1bde080a05dc0bd2332477c04e80bb16a628945ac8625205d034e3f28b52817b001c1d8814723320f7205dc543000d027612d835d00fa0ec400386d923320e7c0f683a90dd2081410480bb013a0a5c0cd8def202e0b0405e8ff9121a3b2406980ef9f463d3a069c2af252502f61608def03360ec44458f4f18e606dc0d9929305563b247f0883f184102ee37481ed03360ec412880bb1ff2405c160888b1e9e06dc90584f881770d7404ec147182a20945a6407d86e6096c1d880070db246641cf80e9051201f4adf8e5901760ea41049113013a051c59c8b5516b22d244e18b22813b09440cd83b11ff2405c7a882c111163d3c63981b70366123c2448ec9013a3f8481485e30082465426140bb8db20a2403e95bf06ba09441b99199000e03a41d880bb017a48040698693028e3fe4803829916422cc459a8153127a1e0c3be88010595034e1288b5916922c8c0778283212102f636c817d1cc902ee09594df18e6071a04ec2511f3a3ed40a380ee80fb1b0c331877324da1ac421e8a370429001e0038b3f23322d3c17786d90f3a22bc5c78b8d0d2201f45bd8b910afa19f4311809d09e20f7c4308b88813b136439b8b891022034a03ec007115e2e3436c807d167e46645a782ef23362e448a38f33165501f60038b3f23322d3c55183b1026224f43be8783100219f43c3807d17160bbc8d388af171e2e3434883cd172101f629b88af26ca2e32003c007002b1b647eb4007802a46640af80bd115e001c11a809d04be01f4987815725fa20bc05d810b0a8a145a085c8af233213d205dc0152332057c05e88af000e08d404e825f00fa4c3c0ab92fd105e3aa47dc8f9102ce13d204ecc191496144c6418c910c26362203ec23500f613d4975807d1832144c6c18c9080fb097c3b08c49160e35340988c7e802b22bc003815f105e46645848c4b14f6324c6a5813105de13e41ef8184800f46640038c93189622bc6a594cd1aa1001e003812b115e02f48cc801500fa320c64886130482362203ec0152332001c09588af0db21a4412f807d19a207641b883b706ee117a03ec015233222bc0ec80bb04b646640af80071b6e09c412f8739002a04ac45791230d4e232408d813f1d5a13642c18c7f1a99005612d919902be001c6db8271017602f445784f504f2306461b8c4904be184c00a827d00fa3a5c9848623113611dc092407d84b602ec8cc88af02be09e427a80071b6e09c460c825f00fa0dc436c8cd1062e0eda00ac0150ec101f6624807d02160056802908a800f466412d815f017622bc27a827903220ea418a80071832097c8cc827307860c3c2064007a332096c0af80bb017a22bc13c84f503220ea418a83af002a2c1c6488d170262097c72680070f0602744058bf704e63724287401586c6005456843638afa04c46bd43159612312c6498d4b026209047c78fb3062a09cc7d84191a332096c0af80bb115e13d413c81911612312c6a58131048214620c8c25b02be0d8c56280bb2332306412f88af09ea09e4614807b021609cc74c83710db20ac40c883b686c7) (q (ReplayFast.packedGroup 6 0x389404cc9d70a9626f2044c0871152152c45240138026021c2a088a8802714dc0098df50e8e150449a867d0d7e18144eb401380ca15044c1400f8cf64d92001c6050026003c001808b011e022404685390902391496e81af035a07bc1f38099026d067630289d483030674043c087030227720cbc51b14a90606043854b1389021e03280870301063634b8bde83030604016818d0302022c046819706b60dec90d87a52912077c16c891303ea21a20efc8e50f12218a0cbc181120a0b64467418d830224244af808b011a24b48c8823d11a906060cb8205031a3d6c044808f011a3dd40c081df1f02366c48c41df811e06340448205040e0814044808f031a06047ad8c4d1f02065c55a8f4b0466141c7c186450112023c2e68f84832f0604102818d0112023c7ad8ab51e9631347c081df097a065c7c141df811e0224103418d830208140c68f41011202346268f71112e02340448f41156a3d1c2318f73032f141c119418d83024d2c0c6839903be08140458089032d06369db8181840a06040a795aa830306340c08202831b08140c08375031a255c0e3418d840a02240478f5b011a3dd41af825b1f010606102808f011202340c08f751eb60d7c7c0818d04b702240478641040f1b4c7c3418d840a3d6c0c6818b01ae023c0448f5b0e3e3d8c0aa8f4b25be058c4808e9c83031aec0c08206846725fc1bd8960840b02cc0c88181840a060499b4203a8f6080a103c08b011e02344c389e91c4a205c406879510b20d6ca58818312aa1a5c17e8abc840b15044ca420389ee07c6272846883bf4edc6bc40878a421b5c7418575099a021c10341979eb21b4c7ae4065832e01940ecc51d000d07369a789b880cb01940cec8b90116023c4ee8533039a1fb40ce852c839b27d4047808d102a38920e0c6bb11e501964fa894103820ddc047808d00ca27bc70088170f2a4d044bc838f12ba1a349bd4065839a022c047808d2a0a01944ee89a30a6227520e6c92113ea23dc4a0860b0112023411e81cd0ee20a920e6c08f011a4c8a0e0cdeb032d067626d89c4832f06440c2854113b906464d8854b1395061628f80068303023c044808d08fe1f3c712417d8b2e1a740494173a8fa0a5c0ef8dc710721bdc98481d518a1007e00f91ac82e34dcc97b840a82bf12e4a474153a20640447bf906921d22b0487e806d039a0b0c518414da64222120a3cc610565051630e924281df4c7c15d402f806200bc04e40d386224742068c03b060a560a061c241215102f613783ab0681029e9f5878e813b00ec9f5813e80fb2a3401640659aea5424a8293b4805749941dd401d8db6281a00ac221206d001e06192df0db200ac05384f10cce1ac400384e509f204f405e915100ca01f48cc837301d202740618015115e09cc61f842912fa210ca47870509b2143400e847b1a56160c69440bd8db23f5c032802b014e13c427c813d06e64904478919904e627ac0618df100ca00ac05384f109f204f41b9924111e2466436c827313d619b48a19201055611c41db40a7a332029c36c8146814f029c21e806500564664003837301d2034c03e40a780ca00ac1b986d923321ac427486690cca1a5450c84f31d5a029c639825d19a20fb40688f992aee09cc466843306be08ca053d19900fa019436c86b10d2a13ba032c02b06e61b6403280a709e216b42d58a190d61029e032802b0db2199c33686b10b52450a032c23500ca030c36c8fd709f204ac175948f1b061baa032c25b2446267c128930f00564664003837301d21b6403282550446089411380a70d4e10f421180bd000a0ab449d877e814f1b647eb802b046a4664003837301d2030c03e86b109d2198c33f84f31fb204ac1ef82eb16ea523c37581850b3a0bbc388402b8db200ac0538057115e20bc1f784f3087a13a2053c02b046a096c061807d000e1b648cc80ef07be01940a685ab105e4c3c128825502ae0dc411182211fae108c21a80a71cb2180c0a98197028a30a41d48c170c7a0d4c0c1850d033a192423a414581864dcc20581450f6d054e11282231d8245ea0a6c02b01de1b6435884e90cc613cc6db882f102616b49e740ef805622bc41784f88057030c96f802b09f200ac07788af02a64664981807d029a278c12080c30dd5054e6db8409000e466498180c300fa1b648b3826d1fae0b6c61f414d8186523a0a3cfd704e500ae36c802b1fae4664139402b87ee00ac03e80070d5a034e2118c3e805701f436c919918b6109421b843d00b209747eb88af09d2454406a827308fa051c731837709e604ac069907d018601f48cc948f08f609040158d6a81a701f423e80c3000e4664069855f291e11ec9e282ef0efa1e0441492de828f466406180070db20e741db85d706e20494069855f03060e1c23d41259ea201c40f892d6821713e4077c05507dd034e7fc85072149030e36c8575115e034c10491990db2001c06191a700fa0a8c6db882f04e230fc35684291c59034e36c84f901be1bea04ec09d291e133c716409d8db2168c04e40c38dd215d205ec7730e5e13fc3ac40bb885240f2053c77309fa1cba04ec07d000e1b648cc88af0f3a39541fa919b02561364336887f04a202741b98e65017a030c05380d301760ed2069c67d0d260bbc9e287830efa20043c087cd01a603bc91e8d6f0a1a2a52077ca910a1a) (ReplayFast.packedGroup 6 0x371c418912d0d02395c6ad43cd9ab201246ab43b9848225321adc10d011e1a040ef823506b604b21c2c10d011e371c4198f2b0ace568c0d2c5430c0a34fa086cbbf00e5023e6a0808f19b604dc1b88b1518b23cac544813125ee1e0c3c383851a4e18740bd8d63068635a2047c137011e01cc1c78d6905fa222414086bb0c4a16fc6b195bb2949023e1f08b1b0c3a2132039c073030a023c6b18ca118b23f0c6b4408f830a01cc09b818500e60434693860f07c2186c6508f2b0fe21ffc5ce8d692992023a086c473030a01cc0bd8b1b194231644b48d6880e701cc08681a50d020ee4adc82f7080205ecad38bbb025613c428492190c0a523c4698c9e877304b411a88930c1e30e490b8c8480e704340d283b9063201cc4a343b985ee05ec095945111a620f2086c1a5021a0ee4039948e8787150c62243b98d022b4c64c8bc30c222d9a086c1a52b8e0fec28d810d07c506960d28c9b18a62c44469813115050ed6096888323f106a60d48c8887670c4c00d43af81da2fba1d5c4bd1b390b3e1ab818284f318946b9415d86f62c7a087c67b0d7e1e1c3fa88550f161a242be92bf278224f41be8e29163e043c31c863702ba140c13c408b8c521a2404540f58afa18a435e91d907a22ef442a885710b203d416785630ffa1ffc3af921d24e21f6c23c9594874f315c3d4885a81170dec0458c56839f15fc0e7439d8cb2189412089f305ca317c0ee821e872353e484f43598c4a0c3a0f6d1dd03da0dec1ac43878cfa134c00143858c1e149a187c81110ae503442542039066467441a8679061e3a541014365a3a21edc5244363893e40aa1adc6191b7a318c5f6840109ad0d4e1b984df2ab90ce67a883378916523a18dd13715f90c5e33c81311c2a2a0a18ac3f509290c3ea0287b718d10c362eb80750eae442217fc41b22090bbe8ce87b715e10546a4787b702a101d65c7807505ca33ea11ec6970be2460203ac0751a8a150469e407583b2312c03a8d4b047a354c03a8d4b1b8e20cc3fe82ee80eb354c625807517f20bfc6a28d3d02f6061c11a8d190c1e14c46eb430589ee53fc1d642ff85fe352c6a983050d02371c41c86f713760c3468c84012b4e54145dd8b0909e214dc28495a51aa10c367158d50860b2fe403a8c4a85ff354c6258dc710661ff45c7824105df48f46a8423d84822e3a03ac29713760bfc6e3823d1066467403a82350f6e00b4667407580ea169c631407385de1a1c90b8235030e01cc8db42ff961219f46e3823d106635149518d50847b371c419919d047a0b4e43d8310847b08f45c74123a36215fc16940f981f2128c09142cf8d1218a42be88011016472c13485c285970ddc1ac42c78b0a1faa155cd9311662f3494a424fa6e60e9c20541c984961b920bdc0092b75025633a82ed02f613da024c2ab0b16371c419919d1c92318c96495170c0601240e480950cea0bfc70d824e812b545c36583fb0bda392456784e717ca04f404a41c998c608d43db89b71bad012634c80492592571417e838f06d60722155c58b2592318c04a8fa50a36523a04ac5ed049e0ce404a8068854b0b945a042a39b3629aa150c25102590a6614b8de90c2208d46eb8dc710664674188812b0526174c1b98be485270b74550426d846a18446eb829705ba08d41f5881f126200b47058b6903aa056a0fbc26d255d000e00181f683fb000c0fe4079800601e2144c0030dd90a0e001952a84f3000c953426d80061b8a12fc00319cd097600187c284b7000c93f412380064bfa08dc00323d5012654e85ed0236012409184b70b16096a091c58b0bda046ca8085cf07f6112a08dc049012b1064320404984ba17b4724858b0d321784973806908c60124213841f22aa51fcaa18e4325b20a8486d8c12809317b487e84170b1617847248463012a10842128048812b17b487c8e490b16550c2d790e925b21b1c23790db17ce34da024c58b0bda1784734915508a20ffc04a804910e6048c08d82cd1511097612f825d0c42162c2f68e492a0201441fd95430b664d242608fd284bb17b412f8e490832105c2ee825d002243f40288597062643fc210842f21d23c2c232804521f20f0423783e50f661ed48fe87070b8d097e2c58c630bda39242cb86992206178497385cf0832105c12e8f0b21fa129402890ff0842550c87492d908ca011486d87c721f10976213805121fd096e34c86410bbd08ce307867d0a6a13146fd42078c4a470a102c61b00122e92101d4050fcd069e0d391b683bf1a84419919d06223ad40e6c6a1106646743db8ae119b24a0c66041afab022e6a0d6cd5f234e355a0ced4bf296e2f6a0c8c187080a2874631418187a60f6c2f441399a9a14f46b64137973a0b7460240998722473c19b408faa2e354a046c12b016d022e09c8f56811304a472a4087891a05940b78ecc80cb55dc24c40038132000c047808d26b2371a009cbbb1cf5000e032801311aa000c16e890880270b7c00182e51181000e009819103021b5c044808b011e023409b88170f2a026400180870a660672043c0650116023c046898313a20d6c96e89670a72369c4ca40038112060436b8137102a02643e888170f2a1d1c4068087039a0194045808d035a260c1ad800312ce26541b68716835b022409b88150fda0264402808b011e14cc29686530c0a470209bc08f011a))) (q (ReplayFast.packedGroup 6 0x61c11a81371c1604d40938b7d02262e5209bc0731b8e20c48968681001a4c2472b8e19291d049e039861b001a049c09ac3730db608247af92032b51049e0398dc7106244b40069505030e0934125861b0d0204d466089971a4a1db472b81271a4504d60398dc7106244b40069505030e0934125861b0d02044c4e68d5b02b61db472b8d59024f0ddc0ed88e8822701cc6e388390dee38ac9b440f780e600341b980f70db608249018d6081ef03dc66b800d005a355c03986810d4220e441886f7225a01cc340800d1ac218147158e57264e3484087c3770982050a07bcc53172e01cc07b8457180103de039800d1b8e4d0c7058833025608d490d80b7245e0cac73840cf8306075466c407398b2033c6b1813500e60034697851b0fca03da067c137001a033c30d86bb01ee3d7c6a040f79a0e0b945ce40cf80e6349c307813700e6277c06783951a5d033e66d8d69173a316479581370c3600341ba80731a4e47043f883572572462411a82e51a0e18941198d5d11e60824165820480e701cc6b1800d2a0a04da039c0cf001a03dc0398cdb180a31641788f331ad101ce40e800d00e602cc5f74073821e01cc36384971ad1043e30684c1264e35a207dc36f03fe4efa07bc0ed1ad1033e62c83b9173901ce0068899113e358a006c00d00e6299417283b0801f0b7c514400d801a003c07b80cf025a08d40898b1118a650746e340f7801a033c07b800f0d020c644a48c3881ef003c00680f7019e04b430a8af881ef003c6e38833233a00340988311046a04b4067c1270351003e0ef80f7001e01cc00691a70a42033c6168c5503de1a2431483d11eae0ddc1be8c2318360db434b8c0904c203ea067c073001a10ac36b8557021e06b40678d01074e183c66b8da71a41033e039800d021e10ac098867d0dae05640f793ad0f4e326c66b86bb06da0c6c067415980e60562087c60d001a04c48d3810f034a07bc3d38132834b01cc681857d1af62dc2087c67d001a469c36b80731b4e043c681860119d6341431481ce821f003436b8da706da04c433e91a7275a043c148918f019e44b440282ed193a18c464f410f85ca2b5a07bc00d01ee043c093c3f90a362632067c1ef163e033c3a2410f81ee06a400640f798b201cc6838b15026207bc3d38cdb275a328479583e11a4e183c2a7874505be0ddc6d18c048007043c001408f87c6442c8db400d811e03dc04783c3001a023c2b3812703e614dc33e82df034a4d8c0ae860f06f6154c3d381ab071630142398d268357371c6b141a583e60694301860519b2150c178837b074e223c37a82351a764c2c54241a58cfa07cc29b815d02670b945b0412783e614dc33e860d02ba465c5b0400d801a023e5ca807305ca33fa006c00f001a523c04780f780e64132047c5370c7e0e1c3d1912d0c8e4f02006c00d00e628e463c400d801a003e0398aed05ca2a92006c073011e03dca47867d001e341c5778bdb001a0ddc682867d00e6181431291c30d1633d2006c2fd00e622240938d0505020034680400f801e04be1728b9480270724009400fa91e19f404780f705fa14dc0f9800f03be06941bb838106fe274c44481770502049c4ed8d690c0a189490f81ab0b0e1624099812f05d2151c144412785fa222414689d32762186c7b0836d0d761a5c07d833b04c24c2c73d927d024e0f3a0d2c1a527ed077e039819c801f14dc0078c01232e2cb2007c1f30a6e19f417e81cd0c1a0a440078b1f100a1d1c1bb89d3111205dc140824310962a1a0e6c2e5172d03dea47807301ee0b7c57740f780e6077c07b81cc83bf0b7c68341cd80e60b7c0acc8af1a0103de039919705be2dc2047cdc7106a20cc0398679011e03dc0ac8aef05be21720accd811b32300207bc0730d3a371c41986dd011e19e407b810d9b0209946b040f79b4e236a047c0730d3a1b7435d808f06da3e4a047c08f02b22ffa047c073011e0b7c576408f811e371c41986790c22568a047c2df19fd01ce039810d1e56023c6e38833106220d4340919d101e44b41c281df046e07345878bff28fa03dc6ab8d1f0c2210048bc823902fe0bf41b5841129ca356a0e6c1cd046e077c1ad8342839b073418b86db03be01cc086808f1b8e20c48968833101e1aec17e836b12163f3442687170502180c42586311abd073611b81df00e604340478dc710664674340812d046a0c2c0e682ed06d6242c1c4c2231bd22c9a18bc31703be04340478dc7106a3cac6018b1301ee349218bc3170c32213411b81df06b50c5e11b81df021a0c5c0474343846e077c086808f1b8e20cc8ce83431802405466b4343846e077c086808f15f6566218bcc0328fa358211bc1df176e0b745a041df86861b6c0ef8da700e6077c1a1890b0d760434047812d055223ca0efc343021a023c6e388351e5608dc0bd81df158e116c61c41df821a023c1a1817b025a08d434081de846f08dc086808f1b8e20cc6298cd716224d0c0989027062d08de1a1810d011e371c41c86f710661ff46c083b50c3a262c4799309162633649a78ddd046d0d0e14b8385021a023c6e388390dee20cc8ce88351e560e7ca478b0f1392116c68f83d303ba1b4c1a1818302be0e2409582f71aae0ee414192b286870e14587810d1e5601cc0478dc7106a116c68f861d06e220e44858d5b050246141a183cc87a7) (q (ReplayFast.packedGroup 6 0x432012c5f30d8e1b0c27b914d28e22ddc0a795690126094435694a51cfa013c9018ae8803b006405d83f509ca00740708461082a0e8414291830be5007600e86190b190076939801d229a139400c80bb01ea0fd4012849308a645d41ed844b0be616e434c818125b200cc18f83290cee476c717873f0eaa1e4406682c90f3500ce34c828b065e0654049402584a649cc00e914d29d204a427280250066006405d81a907ea1b0c24481130be6112c1eb80a9025e42748348a1121f904be1968e7d001a049e2a08f5081531b2c36386c3229a024cab180a91c720eda089c025006e00cc3398916803b139401280370066006405d80f507ea40d470f84950d8645d41ed844b0be61a642f4832f122e0c7c1aa8092803302ec07a81a907ea31cc81a8e1f092a180c3658113250200e4129828f07ea31cc24a928124e6232c66884e523ce00640a9801d2949044e63980d7042a008c14780931216317407640bb87ea56d447784e501760154639821527c6125205dc8ef09ca2efc457851f2b6a06a41fa8451089217bc05d82db229a038401092df04a2278ca6c8f5081eb0fd407a88ef0a3e1a5c336867527fa124c3638fd70c7903b606a80ec81eb03d40d4863d1c9231942089475001a04360868dc7294904364198835233a36c419c40f58c7a392404940eda6c2529206ac93116365144ad6837880ef19d442388c680cb313c0988b0c80b30fd4213892e80a7019c48f8fca80570244032402190a6055427384f6803b57140288dc710761be4419919d18e6016406d83f50042085406a829b0dbe1b2c1fa8c73042a035414d86c30206355470f91512b6e0074076807b00560edc18e8327071e48045138339049e19c48cd84f723ce10bc09581750ac24444866910d223e2dcc03b90a8804331cc02c80db07ea03b402880230042009402a805309f2322427b91b7088210bc22286670ce219d418a93fd2502177c0708ad904de0d0432d83a906a612ca076c3f518e618746e890350882120a02cd5b700ae173c02c838f12160dac9808223055209545dd85a107f6479c9f84059921a361c06a95b7003a523c4868d8701aa56dc00e8057046a01446e38833233a1edc0c180590876111407682511bd223d434094fb055503b66c3805718e60dc4076861b27723eba076c3711b8e20cc8ce82350f6e095411180ef1cf2180ca7d8dd680b324346c380d50206015c639805120fa10f4006852f00b20dc448d83ee80b308d412885a90d0240d415540538d860094936805900a639b409640e9801a0bfca4785331bad033e9f2868111561a0c4494073a85e362a007c6970d65003603988af00e603a42908007001e30b48d38d03019e00346048b71209631e2006c07301d21484003800f19ea033c5b880730a42001c0078c2d234e340c2be868b001a09041a2860d0c520b748f4859d17b61fec3fc850106ea26bc09a40e980e606140078cf50a8633fa067c00f00e60614680400f85ca003c5a040038cfa000a007c2df001e04bc17285431711003e007839f0339003e039800f0a4230248d3800d06ea033c1bb837b031a04ca067c0730dae003c06793870b96148433e8e1300e6003c06791a7062603a407a8d65073a2e62074c073234e033c18980f51aca44c45cc400f801a0dd4039839f01da19a400680e90a42003c1a28df9021a110c26a8f6f059a08ac095855504021e9ca558132821b3a0c03940ed8a42452a007c00f150e00340868a6f2a0a03b4541410d94ea2a1c2a18a81021a01cc23682e50789043631286090cfa0e1c52681cf019f01cc0e6823d019e4f546ab40cf915e01ca05bc02d29f901ce06780731a0a0b945cd40738c0a049c05b8073001a54140c38235019e0dd400d8dc7106244b441c86f71066203c8ce83130d02395c993810d0f6e04dc08982e505fa18c40248b98826f0b040ee898102470e340cc80f8821b033c1528c2c816f033c05b81cd1a0102de0398681016e371c41c86f71066203c0868137024630e209bc0b7261104360398681016e049c6e38833101e1ff4006823f261102de0398dc7106619e408680730d7a02dc0d78d60816f033c039801b1b8e20d4006812706ea1a0405b81350d7a0b941748b97024e003403986811b8e20c48968e5706ee20e437b93270982050c0ee84a3052e20cc40793af0476048c4258993121d04d66808d05196a189417e830e816f01cc34080cf001a049c1ba8dc710721bdc419880f243646743db92f703da08d40958d011a0a02dc0918cea824f033c0ce411380e6371c419919d001a54140c3823505ca2d043db8b6081fb386c0cb40f7a276371a067c073019e03dc07e8b2d28fa2d0207ec073019e00345cd8dc710661ff491e80ed1b8103de07b813700e6033c6e388330ffa4e7cac38cd881ef01cc067804d1b8e20cc407800d12160e3c140884b1bd64da2067c0f7019e01cc6e38833233a044c006837301fa1b6c10492031736300ca50930881fb01cc00680fd1c1608d40c840fda61201cc6e388390dee044c0938b95165a075407e412782260b745db40cf81ee044c00680cf024e00b45b082dd17a1049e0398aaf0019033e07b80731b8e20e437b8833233a20d4089800d06e619e49e387f1019e1b6c1048135240618645cd8c03030e520414c8c9e819f003401680ce822701cc00695050c36) (ReplayFast.packedGroup 6 0x37414b837307520d4c903899d0e620a9c39c8d7d0e7e18d4955821d01960e7c320849d02360b1448786eb229e523a039d50500e602141d492070e6218d431e85ed0bc901ce36186bb08a652f4233846328f611a425d879b089621ac1de87912462473c2f883490e7e1ce4189884080cf18146a7867900a20304352855b262d016e2a5800c80b3100c1d640339776186c182894e80273d8417e86bb00250096614819e80330064615803300b633dc02c91a70049016e29a8c2b00b233e48cb8b6e80b322bc019c03319f9014e3db92f7046a0232019c00919d2371c41a867900573a54006402596de33e41208075004a03dc67e40258dae01d467c82410a3a009409584f909e60f7c26c86670b3e160c35a87fb100631dc89687870f6e298c659813115d60dbc91d818c804b33e4120860d19f2362403a401999d2002600493870031002600c851f000e00241a280190a3e001c004802500560e5c1fa80eb2b6a04f4477866726561adc39385ef042a0be421492df045631f461d86e11a6631c4139850d10cd00ae00c95b5027a147c00388ef09ca016401388dc804b006428f800700120fd401283452655009600c95b511de139c28f8db7082656aa00cc009001a009400c802b006619e402d8e4900a60bcc284869f106620d48ce89fd0256057c29e8db123a2494492c8c6a80b7002401580aa80a7186400c83f509e239541f78671124500cea52802ba64a322419a805b0a36263400ccbf100120fd40758025001a006427c84f701121424338802b1c92038c8d782f30692111421f823506665294a4786790d3e22cc32588351b62060a00cc00901560064018812b00120fd40758025001a392430c8565235e0bcc34d87270692361c112828b0cee13ac17c84c1294a1a84419883b233a1fdc0b8815f1ede14bc288401987ea0064019849913fe40d421f877b005500ce30c802b801202aa00cc025027602446ff8009060e0fd400c8053006500660de8025036e06d4048800907ea03ac00c86c1005619dc029c565015500ae004802a803307ac00c801b294900ce0488025027637fc0de81b700120c1c1cb803306920eea019c0090d8219dc015c69b1c9202aa012c025005600cc1fa814f24e6014a019c025005600cc01283f50056053c24c80590276399401688d901f61b7202cc3f5029e00e4029ce6d006702cc016402b97e200961fa80250a3632240d48ed3245a07ec2738412804b002401286030c32529443b805106f24a52012d4a50012009447e801a804b002434088770dba014434f8831225a1bac72489fd07ea2b0c736805b017e24941bb85c0803b07f458b401986920c22004c01d0032002401984d107ea00ac0498ac32b6a147ca3880251fae1b1c73640258056002400e84cf0982009200ec033003900ae019802b003b22bc1a6801c805700640048033099e134404982512b6a23bc28f812b027604f4272821525be00ac14f81b92622084c04e81e3253e08a4438805307b23d42015c0190012133c01983f509a2024cada88ef0a3e4b7c09e821502560944006812713c626cc015889d00a70944049800d0dd6523c33d8d830622183417591890bde09ac6d886ad0921013e819852b20a100ce00c8009099e2efc019804f005a0034a528dc7106646742a08338806700241fa8053006601747d2843f0ef5014e1fa908d087e520a019c0091c922efc00c84cf07ea4c0448594a5046a18646e38051106620e48ce86f7291e0bac3db81a104da2f5a00ece4900120fd4168843f09e2040484640198012133c00c80330a12110428f843f069a0a2c327834d05a20072019c3f51caa121c0194025801a1bac17f82eb0cf614cc3068e1680330fd430e849906e2009400c8053016603bc4ff4053804a00648224033828a2632012c3f50c3a126400484c909a24ffc0c7890b051a230c0c58ac31e323d4a00cc01906e2187401280b307060532012c009099e2efc00c8509003b0354a52881b0dd5006600484cf177e18741fa84990b1e0bdca828bbb0256466c21f8e09046a52946e38833233a034c074400987ea006430e908f093240d463980b1003a0be402c851f0a36112c56180770be6163c17b8f53017e045c01293ff03f200240198cab0cca02f2019c5f300660bda004c00905ee0d448d782a701320cfc0ca94a506ee371c89785c0804b006400e861d07ea40d463982f90a3e016422585f30012146c62081a6803b392400c861d206a02c41fa82e30932423c561807707de147c63991752502112c07084bb0042014c27580bf004a00749ff834c80a713dc99f85d8804b13ac6db8295003a0d341b88eda803b0a2ca0885c911f5006600e80bb03520fd400c8e490c32387c8c1928101c2008401291cf00a613dc3368ab9253e0e941a64053a502035c02e80b5005a00ce11a800d0256529433c8dc7106620d48ce80d31b62057a012c6192b720fd48d791b70aca052200cc01d003202ec0d483f5004a025c8ba844b0be6024c1288411009e480403388d71b29009600e8019017606a41fa8493062a1b0c01280330122024c1288411009e02bc44e920111ad013ea3a80ec80671a641fa809128ea06a427b8f3100e6014c076402587ea124c6f3831528ea007400c80bb035200342f98451089604a416d80d701c2008401284eb12520834109911318ca)))) (q (q (ReplayFast.packedGroup 6 0x4ec41a086650712318a015c00b05fd0076019800b00021a741fd8009030e08d4015801d291e014434d8dc7106646740678073012a011c2c78565177619da00ec0010012061c11a800b003a00b402886a50406523a00ec681003900ae0008009030e545c36586c70d3a17b4019802b0692474c6b8940e80a7371c418912d10721bdc419880f0a960fcc03a811f1a363fbc6a340338d3a002c00086dd0066014c03380090c36061c11a8dc7106619e417787f51c1a3202033c61b0d3a1b746e38833233a20d433c9505001a061c11a894f1b620cda029c00b00a61814a6a8d0c80a70b94015404d830e08d41b24033806600249a440338d02002c6e38833233a20c40009361001200cc1fd84f709b2236c05b823928a900ce000800b26c200240c382351b8e20cc8ce812b0622515200dc0d70d760a8a005c6810016006c00ec0092692224c14989ec8037000430d801b0382000400d817b030e08d40058dc7106646741b2801d261247e46eb401d8002002c30d801b02f6061c11a8dc7106646741b28371001a1b6c9018baf050249549b0401b8016000400e801b1b8e20d4015867900660134054845b0012331a026c2e50eda012465d4033803600046e38833233a00ac01982e50eda02ac0248c328067371c419919d000202ac984401d8002006c7b0839480170004005861b06ea02c2005c02b05ba002400081870056002c25383c91bd60ddc90387e51c1e36ec3108c11265e15da005c0011b8e20c4896868100560b943b68e5706ee37ac00d804917c100060008033011100060008033009a2c74004812d25d634c411a853901410006033836d069e00742ab8dc7106244b441c86f70d020a5c019802b0d3a181499386251cae0b9417382d509460774000838d06260ecc36d85b68003371c41c8763106601343cc879f26661d4c3ed825f098e01bc0358001001622b4941805280cf00cc004812d046a4bac0268067135a375c6134067825a08d49758dc71066467402687b715960134432899b03f90076019804d003a18142a188f9160d014e124827e803b00cc02689e1003900ce015804d01060e7c3408dc7107220c437b912d00fa0c4c06e8033069e0034029854113c218149938e570aa20b540914053809a04e2019c03301060134033930900a63392033c033010601f406e804d0d3a523c029817f0a86019a029cdc71066486c8ce8e0b00a63702019c02b010603746e388390dee20cc8ce9475005a023419c8033009a4c24a508c0e80fb020c06e8083013a013403e888681231504006407d801a371c418912d10721bdc419880f0d02020c1b9804d0d3a150430293270c4a395c26083772a620a740a1807d0d8e34a42c08eda811b013416e8bd481071a74049802b010601341728c30810700ac0468dc71066486c8ce8053012202d434e808d0c3a253c36e801b0d762214730856d0ade0d34399873b010502d609589b50621023601582e50d024bac00d8dc7106244b441c86f7062601340158d0f13124c9c72b82d503ba03e40cc808d0719024602682e519710236026800d1b8e20cc90d88350cf21fd4a878cef011a30f2047c009025900ce0ea9360805700342a080090066371c4198679005641c459e402b805604b411a8dc7106646741888131076100ce019802b1b8e20cc8ce8a9b154e0024096823505a500ce026802b155202446e38833009a19e41328ba88057371c41a804d0d3a19e40478033012602d40158b80816b371c418912d10721bdc026868117520d2c72b810f264d00ce026808f00660dcc36d820924062ea2047c03301ba023c1ba80330c3602c63b58394811f00247138dc7106a19e4006950f16520b7c5b640339b8e20cc8ce804d0d3a523c5cf80b1006652740c18151046a023a019c033165e01345cf948f030e2dfc11a86171c8e375a019c0b111ce01345cf948f1b8e20cc8ce9505030e08d4125824d02a20c440958032816323846e38831225a20e437b839f0d022e8c05882970c0a395c99381dd05820a0a058c04d173e523c6e38833233a00b40c180ab8f6e08d40478186809b371c41a804d0cf22144006404d801a01346e388330ffa002406d8235247a2b22026c60d001201340968235068e4ebc18c404d8c1a00240588dc7016a4d842ab8833101e1ff402683750336014405588bb0c4a0304a4b84a30782116205ac833101e002405a8625292e095c291800c8163006c6e380bb009a0db417e8835016102ee0048dc710664c241dc8b84816b346c2a18d2c81631a041ac40af98e60aea055cdc71066486c8ce8cc7261207b4678405987e20162054caab05ca2bca04bd223247d01360be804d1b8e20c48968833101e0c4c1cf8679012e02a42bf86810c4a212c72b949703ba087c3e68529001902a63068097097e2cd204ec0090edd02663368ab8812f025c6e3883312b22a6204bcdc710721bdc16e92b3098205f40b985771b8e20cc4ac8a9b28560246299800c811b53cc292800c811300241504077a0ea4462039c0730d860dcc15d8c7300e61b0c1b982b3254a0aec05688850d820a5c1cf828b0e7201bc15f92d100ee1cc41db92ab0c6a45b408d4077873e0ea479480850e46119c95881d7093a046a039c0730d821aec1b9890d076e31cc1a94073851601cc0428009297a119c3b484bb0c921e42039c0730d76) (q (ReplayFast.packedGroup 6 0x15c01e805d00c23c1c7be80d3106d0226041800f095a0ec2020c089013a0104006409d90da0002044c083001e031486f406d801e0272020c04f001f00040508f07001e41940b780aa801f000404180b103c2028478389b3262205547e0816d21f61484107800f21de10b487e400f8002020c0508f071f8205b487d8521008201b40448977001d02260008109006a0284783806d062601ac2f785f1011209bc98783bf0022513c84c82bf043207da058c00101423c1c80681670157147c87d40a18142419405490fb02ca05ac80688cb1f8102a628f80008143000473380a90142020c0008cd118e6083ca9c9541118a078c00785ef15b902a666881791f8240340b090fb088a43f2036c07b0162419405480b31efa02ac03640b38106083c0db81bb13220cca058c07b02d23ba49818fc080db01b4374900c80db020c107803f01ce01ec0a08333036201b482440ab80f6513c13e91d3213101b604181d3041e066c0368c1516960b5c16f809f0e12031c12e853f066102a600080a18a3a000487d8c0901423f04981900d02ca059c7838cd120c902860b5816d02c24194783817920190276041819e812708bc4a182b0811f08c4158408d8d121a2c03a40898002142421c843f1bed020e0c2800080fb404c27e9100809f152c0274079a1e201e483140779d863c14051807389fe01d2032c5d712a5014e0d8820e809f150453b404d8cf619f41ae8c3f1891001e000800712a60004003804d0002001c16e853d17b9013629e8490804b0004003802480930ec40008007041e1212023cc0b11be072c5808241009e157c03b852b207d000e429929e800303340008047072a011c07b867d009a000c00095b9017602fc050808f019e0124345837b040d011e023804d00b60062023c00d05be02ca000c001009a0024006854b0092006404e837b01f10006000804700b602c2000c04d00ca000c00480db000219ec06a91c1225a01cc07b80530106000433d87a90d7d014e026800300a60224345837b017901ce026800301aa036c04680a901ee436409880e880cb024c026c00d0a96013403e82dd00e50136055867d019a01941b880dd009a012406d805321b2385472280b1231e215440680ec8197139427840bd9cae012204ac37b0d7e05743c387951acd020e8cb808280b33b6c110920c80a3152c03a4013841e1282001c01300020124065800305fa18942bf867b00b2036c1b68297069e03dc3f991c10fea1fc448a85bf101a44b43d29189050203bc44486590d160ddc1858019017a0e8c10d84a905d20252001c0490026032c00980010afe19ec02c80db0fe6200407b91e90005004e07b80590cfa036c1b6804901ea01443fa91c105fa004c42a88050c62038a07ac6050091014607b805901b619f43f89189238220143fa885500a20db402480ed134203a2028c0db00a20e1c04640ed8cba0bb432c80ee81a73df482481a31f81030601a830322f6088c0f38192816b14ac78d40ada0e614ac81c40a181a60302033c20f24ae1b440334047815a028402380590c3d028635d8f5f0141011e3638059008d02ce2a5807c815b016401640a180b2024a04ac1d1121d0166024805b021a000402c8377001a03e41d7809c80b302b4006818b02ee033406e8027021a000402c84db0c1a012404a82fd11120a0405080f50139025606680dd001a016426d80490c4a043400084d900321384271865f0cae02d41be82e501da3cec26e80f714ae09147024059819a0374056800d02ee009c086800106de03f41b0949f0cea0bb417e91c900b2012433d857f0e6e1fa442b9135012901660598da700b215a207ec0cd01ba02b4006818b02ee009c086800105020124065857f0142534440a87ed226a043a050c28d0c3a02cc6d383c700b2126a04ac625012a4f0405040ad819a0374013836f015a2aec08980d1007203f2089c03501f902b633a80cd01ba009c1b78367051a0714056889c819b0334006410f8a960272086c6bb021a0bec08680270729043600680dd019901968d0820903b203a402d80648203049492b948f28762c62043c087091a40bc0b18f2281f7008c65840f98a62115207bc00d0a9602aa07ac5311bd903be7ca8e6b1cad036e00480da81db543452240eb95fe470a037c01906fa2d3a033caa9168a286c5cf874316c9000e033800300dd00060008a3c80cb000403240e980022a22071c0011aa5036e00083e081ab000463a40d380025702067c0012b7903360008d48819700046ba40c18002269205fc001138d02f600089c0817700044c740b78002145205ac001192d02c60008cd28157000462740a9800232fa050c001191502760008d1c812b0004679408f800225ea046c00115e902260008ae6810700045b5407d80022ff2039c001172501be0008b7880cf00045ad405380022c32028c00115b50136000804d02f635d2026c0012a1101260009306808f00045f7889f147900ce1af8c4c805718a413c401d8d760bf433b400b85ba0b945f0400180020074024800d000200ac0c88235001600cc0048dc71066467419b88350cf20d946d84033800200ac00e800b005a5414029800c8057003400e800b005600cc0048052805700ac6e38833233a002c000808f046a0cdc47c804d1d6a034a019c01d0066000417e890b06d64ffc1c789fb295e) (ReplayFast.packedGroup 6 0x2c2e7920d00820372025c039031243fc020c44329d500e62a18ba0806b18f43149100805b0ddc364814502860d843cb92088037005ca9280ea800b00b404480a900120014668890100aa31cc1d880d7003600e408e84ed09ca11940208035027d0106020816520de41b427f872b16f501062238113221e3e2488c850708ee2dea01cc01b015202240028cd101fa00b41d884f1084a00e483b910f0a0e2e2c0fa80188073059483784ff01222e2a00dc00f011200144808c73003603940548cd101fa00b41d895b71196015403690291fd63d34086819b0276295409c8039006a407c020870d24f2012c79f809302a23fda025c4ed1e86406a020c2671fee0944ab0829709da027c025901a806b003c04480050142015405495b714aa240406b843100c200ce3208068800b002400280890066020c76340338152001478e802d0112003c08b80330082045479080350da63b84787809d00a611340f180ec8083022400787690152113c5f580cf01aa01ec116804104e100ce0548f1d00663b840b283b0806b13f42af8b8a80673be408b80a91e3a003c04e8d8d00a604f40778ed7014229540888313042e0afc131875b22c63732016c005011200d401681170012020c763803300ca3b82041c769001e4c0c1908853136604e40708ed7001a02d449b846480cb02a478e816525bd018616d83cb019500ce77c8769015201b40078d8d014e03c4050813915ee3c7c03d827707aa3bbc5f59560805b02a40048035011201b40078cd1120231cc46595b7014204e407e80d700362bdc0168de3105e0944ab0822306ea0adc00681f10d8e03a432183d50066416c7f5907b20e641bc170905e8067013c028850b02ca0d8a016c035001e022409c80a1119602a4adb8af7068224046398cd101fa0154036803301ee0dbc0164033815203f41f78061087a11f2016c1c300660ac4016406181520fbca47811f087a030a01ac00f0112020c4808c730036035c9868cd100da55d40548009119603f403080cd063e0c8c064921304de0f541588035007236dc006949f236a1194056864100ca013c0a886d3215503260448cd1015203f4004890101ae56dc02a957501d209ac36386c914aa02bc204813f019204641ef8465001a04040564083800a003c78f80d500f609cc020c00f06460ca490980a90ed20014044826f2ad200e46db949f001a2fac2b882db2a6e035c07080f1016a013c02092e32a9d019604180648203020c080406f810601ba033c08300cd006e041801a8017020c0054151810634d20a7c08322dd00060c68000829b020c8d5414b81060ad20a4c08312a500ce0418032814f020c0534145829600020a1c08303c905060008083048d04e60418daa826f020ca604135810630ea099c08314cd04c60418b5c825f020c1cd412d9be60002094cc090001049e04190e6824b020c9ed412381061b8208fc08324ad046e0418554822f3a1c00041139bee0002087c08318e1031604180c4821b020c4fc4109810654e207ed53f000103e68c08000804f020c01340f78106366a07ac0831a2103c6041895681df020c9f540ed810636ba074c79d0001039e8b8800081c7455400040dd8d72000206dc6b100010356355800081a71b5c00040cf8d4e0002066c6970001031e34a8000817f020c67640bd81060e6205dc083072d02de04182108163020c10940ab8106082a04ec083041d01fe0418a6880f717bc000406b8be20002021c6af000100f635b8000805f1ad4000401389da1142002c01304f6022400283b10002020c28f800f005e361401e402fa14e00bc0b393111fed00f613d80f100862084134402fa14e05bc82940058002020c28f88af002609ec03f807b0112003c6f19223133e4c3c1288227005e36ac4178943000a2fac22883ab0d5617bc15691450ae20b6c5e780b0805f004c13d83b0802702240098001115e003caba8de3044642c415e8251052e147c01790cb044e267c911800901e201fc035807b219a1a9c35585ef2ac2001400682ad17d643142318f6d05b601148648477093a00f42a686ce80270224009827d215242240558039013902ae00085ef001e1aac353807f25a60004041800f0a3e01ec0068beb0ae20b6c13980d701c20ca410989e3009d004e0788089002602ac05d84e5016d02ee000800f260617bc353851f00fe13c4a9184232112432c863802f1ffe010c27f803c816f000405585ef00f600345f583ab04e6433c059c62900a102ae00080830bde003c35586a70a3e01ec1d8802f065202ac27884490ae213941d582db0163255c00b8086815701fc27692d2805f432c0b7816720b64c447ff40138002020c28f807f00f60224228844f1f8e0fb427680610d2e460435883b10d9200bc57b86770156175448f80128157020c1e595d512ae28ec0b78a128143020c1a2409d800209f485490890bde09ba044cfd10002147c27c84231f9210f475885ef07be22bc0448075013a09d453c409d8002147c27984e71f9e059c02e931b1f350226000851f09f63f3a036c8af0001018604180608033020c00c4061868a003a029c08300a501760b7816d1f55010677089011f5500f66e29161016d003e01e89b30106003c80683b1015243ec27e82e5003100f6000800f26e60ec4020806d052e0db487e85f10112090484c917b04aa))) (q (ReplayFast.packedGroup 6 0xc9758013025603a4006918f0cbe007e016801f030500b629790d90a7a00ca00fd2f723120bc433e81cb2a1e2dfc68a8d2b0cc234a2009c035002a033405480db001203a4036800d09f213cc1ef800b07fa10f4273801f1852102c9b9801318ce01541ba807f01162a4200fc9b302aa11740df4003802a00d406680a901b60024074806d013a012c001800d09f213cc29d83df087a139c00f8c29007e05540708643005a01449758d08805b14ec04e811f00ce00b411a92eb005600bc2ae907e803f14ec9b983b118ce290405c40038096005404e8035019a02a406d800900da007c4178af700060f7c27683fd087a4f348b98053068203dc0a6800d1bca14ec4a2906b0cee019c2bd804680a700d46db80e904dd000e00a8db7081202a401a80e909e2042c00882db04de03840a68002809700d400a80cd0152036c00480e9114e10d43e2867509f2026c05e83411b6e09ba022c67d00322e2c1bd82d917ea22041ba8d151a8e14c430480948087553401ac05b0032034c04889e680274fec03880348017002c00483fd002601140788945026a003427986670cea004c02581e303c2454400a83412426013c05980431f42014a02ac3e90069012e279800d0012139c0098155021202cc00684f309b2004c027804300a2372c295804b058e014e2a585411a8d012e2a09420808b002c279866701a6037c07c40439d6e3b340b08f22806b4dcc20588b506ae14c4538400b87da004c00582db083e045c078400b99a200d2000c00100150106130800a807f0ca4005403d819e002a01dc043001500de192800a806b00d44938009006e00e60668014806f03e409b4035801600241f68705006a01b427680632622004c06780d525a600dc7f280a103720d043668e9b012e187a01bc00b2ac21c140098fe5014206e418e86cd0cee187c0478594806b1b04331846901b6021421e8258802701ec0548012806733348cb8b5e805f0b3ca4740138016028400980c701b61b24363876b01a6027478980f10d82002457b81370cee3f1c019889c8027031c06d80d30d921b04053809d1e2600540048af7026e00bc33b8cd1002500be27c84f3296a06cc0a0402da0ee0174770401d8c92021a00ac0a10015004600584490086112a007c629020d002e054800f0016034c073802f086a199c769400b8016004427d80350072003c25a8060802300440a4400f8072003c0698570801f003c00a806d003a018425e812504e60044016806b01ba00f436386c90cd219942d885af025e1094a078088805b002c0088251072215747a84015801e00440668129007a002c03582510c7a15747a88015213d00760088251001615747a88041212d0056314846a80230044070802d019a00f40358039005e1b0400a801d029a0bf456c833c803b00b4066802f007a01ac36486c10d8e005499893c31cfe051a008c02d019a00f401b801d085204a40088035801200fa008c02d002a0044094800b0072033401e8037003a10a421a8035007613ec7a1801900ea1f0403280a30e0e01141748080806f00b4066803d002a00dc74791e68077439402990ea806f00b4066803d087a232c27c40358072191200ec02d002a033401786c70d821b243b58039007a01ac01a844907da02640668301028e08bc2ca803b003a03ea01ac03900c100b601a802d01c24b02016c055006a39d40168015002200e40ab9303006e048416d89d30c86015c02594571f7e04c464a4057802203cc032810e80ab35dc01ac02d0072005401a812501ea02ec321836d00aa020c03c83b1117e02ac05882cd0362034c8b58669005d0156008818900aa0b6c13d8076806b00d401c863c80970ec406280f2806b00e401a804b00c10156a078eeb00d6267a025c035005a005406b80e1096a003ca2b80550162004403c822b009603ca02ac4b5022d00d60168015002200e401a80550da6029202ac01700fa01ba025c55d026500d6804911721ba01cc870402d805a034c143804a805b002c025843d086200b491f8039002a002427884f9007e232c02a9291017618f401a404b805a037436386c9015d00b6025803d0cce0bd401c804b01ba015c21280e7001600f43348015170e316c486895101ea0c34a76802c80af310c01e404b80ae01ac12a822300961b1c3648fae809710f4621802e802b024c02c953d0096031c096802f002a483201ac08900d22a6404f9095048200d204fc629021d01a687180692025022600b808880b3027c066802f0d921b1c01e806b00b1027e06680ad0079024e04980cd005e00f436386c9013e02b603d9212813f0ae403d91ce812709cc063802f0d8e1b2420740898262438a041c1e303d201e611583b080d313fc0914065802209ec05140538b7a13ec03a404ba42609cc8e780cd241a00ba01fc0390016014c00787c51ba643d425882c3009643b472789111ef603940818105180e3c14831803f03a205bc6e292c704b5012e87980390096374c87a82c30962110c21a8f0521ca1524032404b8096374c87a82c321e612a43e28443086a3c1487284771ef603fc03281d103ae418c82381b3016d019609b807880a7192487990f500f618f2025cb7f05ca02fa020c4fb0291002e005803980f6038a01ac06b0055002e31e803500ea00e4025800b239e3c22005c03500ea18f402592130072) (q (ReplayFast.packedGroup 4 0x101c1fe84f301d2000c4a7836f024e071c0208011055e32b2000c001006a001400186bb007a01b41fe80e91fc9000600186bb007a01b400284ed2ac200ec0058035080e10f4074836f002a000401b863d001a013c4f180870056005c120948e800b04ac005803501d200ec00184f1000a253c1b7813d002a4904000804106ee15d40088235001200d4074808d0daa21542f3948e80130034004803501d201b4975802b001e14c402f4011801201b400192910c3d001601d84f109ce4bd40028675007a002401a80e9000600546db810b089200441c987c504de053c1a040118076042c00a84f1001a19d4005803d001200d4074806d004215d429d826f009a0d041bb804910ea006a002c03b09e20034272812b001600d4074843108520b6c1d58043000a0384010801d009d002e01a80e90076002c27884f909ca334400980110ae203c416d40138076002c27884e509ce19c427c803d001201b400186bb006a041408d8013004600c4068861f129e558a009c03b001613e4082811b09e219d4001801302960da2009c003004e37fa001c06d006a03a400480a9000600342b884c125d60144009854b00320b945af4013977a0dec2a58018800700d4036800900064bac009812b01d2523c016800d0a5e007c0c184db008900b601a806d0012) (ReplayFast.packedGroup 2 0x202a401a803901b5000600186bb007600f4005800109f213cc21e8671002a001406c8f6100520092002c03b00020034005803509f2101c003803b000213e41fe84f3113a001400a803501d2000c1b6804125210016002803b000213e400180c106da32b2002c0150076002c01a800109f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39528 : (runProg 6 (evenMask 217) (s39528,get4 s39528 0) p39528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h47 h52 h56 h63 h64 h76 h84 h87 h90 h100 h106 h107 h109 h110 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,Z7223,(R u1 Z3 1)⟩,⟨Z788,(R Z4737 u76 76),Z788,Z788⟩,⟨(R u106 Z1755 106),(R Z5286 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2744 u61 61),Z6260,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4020 u76 76) u109 109),(R Z7488 u52 52),(R Z164 u36 36)⟩,⟨Z1023,(R (R Z4876 u76 76) u109 109),Z1023,Z1023⟩,⟨Z1949,(R Z5439 u117 117),Z1949,Z1949⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6652,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4197,(R Z7765 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5010,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2200 47),(R Z5626 u109 109),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3353,Z6825,Z3353,Z3353⟩⟩,⟨⟨Z620,(R Z4437 u109 109),Z620,Z620⟩,⟨(R u63 Z1563 63),(R Z5142 u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2515 57),Z5926,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7003,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7276 u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R Z4768 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),(R Z5329 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2825,Z6336,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4068,Z7535,Z269⟩,⟨Z1086,(R Z4910 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1984 7),(R Z5486 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6731,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R Z7851 u52 52),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5057 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u100 Z2285 100),(R Z5726 u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3412,Z6877,Z3412,Z3412⟩⟩,⟨⟨Z656,(R Z4540 u117 117),Z656,Z656⟩,⟨(R u24 Z1614 24),(R Z5173 u84 84),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2585,(R Z6024 u52 52),Z2585,Z2585⟩,⟨Z3613,Z7052,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨Z879,(R (R (R Z4795 u76 76) u90 90) u117 117),Z879,Z879⟩,⟨(R u100 Z1862 100),(R (R Z5369 u90 90) u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6420,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4123 u84 84),(R Z7596 u28 28),(R u7 Z305 7)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z4939 u90 90),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2030,(R Z5534 u109 109),Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6752,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z493,(R Z4307 u90 90),Z493,Z493⟩,⟨Z1393,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1393,Z1393⟩,⟨(R u63 (R u47 Z2404 47) 63),(R (R Z5794 u107 107) u109 109),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3447,(R Z6899 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z701 u110 110),(R Z4613 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5213 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z6104,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,(R Z7132 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3978 u76 76) u84 84),(R Z7445 u28 28),(R u65 Z69 65)⟩,⟨Z935,(R Z4827 u76 76),Z935,Z935⟩,⟨Z1898,(R Z5401 u90 90),Z1898,Z1898⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6536 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4161 u84 84),(R Z7737 u28 28),(R u71 Z331 71)⟩,⟨(R u56 (R u24 Z1198 24) 56),(R Z4971 u109 109),(R u56 (R u24 Z1198 24) 56),(R u56 (R u24 Z1198 24) 56)⟩,⟨(R u57 Z2100 57),(R Z5568 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z6788,Z3318,Z3318⟩⟩,⟨⟨Z550,(R Z4387 u107 107),Z550,Z550⟩,⟨Z1495,(R (R Z5107 u84 84) u109 109),Z1495,Z1495⟩,⟨(R u47 Z2463 47),(R (R Z5824 u109 109) u117 117),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3509,Z6933,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z736 71),Z4649,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,Z5242,Z1718,Z1718⟩,⟨Z2661,Z6188,Z2661,Z2661⟩,⟨Z3729,Z7184,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨Z800,(R (R Z4747 u76 76) u117 117),Z800,Z800⟩,⟨Z1765,(R Z5294 u117 117),Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z6276,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4033 u76 76) u117 117),Z7496,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R Z4881 u76 76) u109 109),Z1046,Z1046⟩,⟨Z1960,(R Z5460 u117 117),Z1960,Z1960⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6688,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z387,Z4203,(R Z7796 u52 52),Z387⟩,⟨Z1296,(R Z5024 u107 107),Z1296,Z1296⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨Z3372,(R Z6844 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z626,Z4445,Z626,Z626⟩,⟨(R u63 Z1568 63),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2525 57),Z5968,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,Z7027,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,Z7283,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4776 u76 76) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1850 100),(R Z5341 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6356,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z288,(R Z4091 u109 109),(R Z7559 u52 52),Z288⟩,⟨Z1109,(R Z4915 u84 84),Z1109,Z1109⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5492,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3114,Z6735,Z3114,Z3114⟩⟩,⟨⟨Z436,(R Z4260 u90 90),Z436,Z436⟩,⟨Z1375,(R Z5062 u84 84),Z1375,Z1375⟩,⟨(R u47 Z2306 47),Z5732,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3420,Z6885,Z3420,Z3420⟩⟩,⟨⟨Z670,(R (R Z4590 u107 107) u109 109),Z670,Z670⟩,⟨Z1638,(R (R Z5179 u84 84) u117 117),Z1638,Z1638⟩,⟨Z2599,Z6036,Z2599,Z2599⟩,⟨Z3619,Z7069,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7357 u28 28),(R u1 Z41 1)⟩,⟨Z889,(R Z4802 u76 76),Z889,Z889⟩,⟨(R u100 Z1866 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6436,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4131 u84 84),Z7618,(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z4945 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2057 100),(R (R Z5551 u107 107) u109 109),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3203 126),Z6760,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z514,Z4318,Z514,Z514⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5088 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z5800 u107 107),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3469,Z6909,Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4621 u109 109),Z705,Z705⟩,⟨(R u1 Z1678 1),(R Z5218 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2643,Z6120,Z2643,Z2643⟩,⟨Z3666,Z7153,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,(R Z3983 u76 76),(R (R Z7451 u28 28) u52 52),Z88⟩,⟨Z943,(R Z4832 u76 76),Z943,Z943⟩,⟨(R (R Z1922 u109 109) u117 117),Z5420,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z6564 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4166 u84 84),(R (R Z7746 u28 28) u52 52),(R u7 Z336 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z4980,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u106 Z2164 106),(R Z5599 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3322,Z6794,Z3322,Z3322⟩⟩,⟨⟨Z557,(R Z4392 u109 109),Z557,Z557⟩,⟨Z1499,(R (R Z5111 u84 84) u117 117),Z1499,Z1499⟩,⟨Z2497,(R (R Z5833 u109 109) u117 117),Z2497,Z2497⟩,⟨Z3519,(R Z6957 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z5260 u109 109),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2665,Z6208,Z2665,Z2665⟩,⟨Z3737,Z7193,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R (R Z7255 u28 28) u52 52),(R u1 Z13 1)⟩,⟨Z808,(R (R Z4754 u76 76) u84 84),Z808,Z808⟩,⟨(R Z1790 u36 36),(R Z5303 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6296,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4050 u84 84),Z7508,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z4889 u76 76),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1969,(R Z5475 u107 107),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z6715,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4226,(R Z7825 u52 52),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5030 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2261,(R Z5648 u117 117),Z2261,Z2261⟩,⟨Z3378,Z6852,Z3378,Z3378⟩⟩,⟨⟨Z646,(R Z4518 u107 107),Z646,Z646⟩,⟨Z1585,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z5984,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7040,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7292 u52 52),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4782 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1854 100),(R Z5346 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2836 63),Z6376,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z292,Z4100,Z7573,Z292⟩,⟨(R Z1123 u88 88),Z4923,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5510,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R Z3118 u122 122),Z6743,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z452,(R (R Z4279 u90 90) u107 107),Z452,Z452⟩,⟨Z1379,(R Z5067 u84 84),Z1379,Z1379⟩,⟨(R u62 Z2356 62),(R Z5739 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6889,Z3427,Z3427⟩⟩,⟨⟨Z679,(R Z4595 u107 107),Z679,Z679⟩,⟨(R Z1653 u88 88),(R Z5195 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2608 u122 122),Z6052,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3635,Z7082,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7405,(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4807 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1870 100),(R (R Z5390 u90 90) u109 109),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2935 57),Z6460,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4136 u84 84),(R Z7628 u52 52),(R u71 Z318 71)⟩,⟨(R u24 Z1183 24),(R Z4957 u107 107),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u100 Z2069 100),(R (R Z5555 u107 107) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6766,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨Z531,(R Z4340 u109 109),Z531,Z531⟩,⟨Z1458,(R (R Z5094 u84 84) u109 109),Z1458,Z1458⟩,⟨(R u63 (R u47 Z2417 47) 63),(R (R Z5807 u107 107) u117 117),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3489,Z6918,Z3489,Z3489⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4627 u109 109),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1695 65),(R Z5227 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z6144,Z2648,Z2648⟩,⟨Z3677,(R Z7165 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3992 u76 76),Z7470,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z4853 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1926,Z5426,Z1926,Z1926⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4174 u84 84) u117 117),(R Z7750 u28 28),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u57 Z1242 57),Z4985,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5604 u117 117),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3328,Z6802,Z3328,Z3328⟩⟩,⟨⟨(R Z567 u28 28),Z4397,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u126 Z1541 126),(R (R Z5119 u84 84) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5848 u117 117),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3527,Z6973,Z3527,Z3527⟩⟩,⟨⟨Z771,(R Z4696 u117 117),Z771,Z771⟩,⟨(R u106 Z1743 106),Z5266,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u100 Z2706 100),(R Z6228 u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3746,Z7201,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,Z7266,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4761 u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1797 100),(R (R Z5318 u90 90) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),Z6316,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,(R Z4058 u90 90),(R Z7526 u28 28),Z247⟩,⟨(R u24 Z1077 24),(R Z4904 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z1975 u110 110),(R Z5481 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3059 121),Z6719,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4234,Z7833,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5038 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5720 u107 107),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3385,(R Z6867 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u109 109),Z4528,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5167 u84 84) u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2570,Z6004,Z2570,Z2570⟩,⟨Z3609,Z7047,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7302,(R u65 Z33 65)⟩,⟨Z868,(R (R (R Z4790 u76 76) u90 90) u107 107),Z868,Z868⟩,⟨(R u100 Z1858 100),(R (R Z5365 u90 90) u109 109),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2843 63),Z6404,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z296,Z4115,(R Z7591 u28 28),Z296⟩,⟨Z1127,Z4930,Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z5515,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3123 u122 122),Z6748,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4286 u90 90),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1389,(R (R Z5073 u84 84) u90 90),Z1389,Z1389⟩,⟨(R u62 Z2368 62),(R (R Z5789 u107 107) u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z6894,Z3441,Z3441⟩⟩,⟨⟨Z690,(R Z4603 u107 107),Z690,Z690⟩,⟨(R Z1657 u88 88),(R Z5201 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2613,Z6076,Z2613,Z2613⟩,⟨Z3644,Z7103,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R Z7413 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4817 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5395 u90 90) u109 109),Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6476,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4146 u84 84),(R Z7648 u28 28),(R u71 Z324 71)⟩,⟨(R u24 Z1193 24),(R Z4962 u117 117),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2083,(R (R Z5562 u109 109) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3303 126),Z6775,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4356 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5098 u84 84) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u47 Z2455 47),(R Z5818 u109 109),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3501,Z6923,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4636 u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5238 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6172,Z2655,Z2655⟩,⟨Z3692,Z7175,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7481 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R (R Z4870 u76 76) u107 107),Z973,Z973⟩,⟨Z1935,(R Z5435 u109 109),Z1935,Z1935⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4189 u90 90),(R (R Z7757 u28 28) u52 52),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u57 Z1250 57),(R Z5004 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5619 u107 107),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩,⟨⟨Z605,Z4415,Z605,Z605⟩,⟨Z1554,(R Z5125 u84 84),Z1554,Z1554⟩,⟨(R Z2506 u110 110),Z5886,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3548,(R Z6980 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z780,(R (R Z4733 u76 76) u84 84),Z780,Z780⟩,⟨(R u100 Z1751 100),(R Z5280 u107 107),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2738,Z6244,Z2738,Z2738⟩,⟨Z3763,Z7211,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R Z7225 u52 52),(R u1 Z4 1)⟩,⟨Z794,(R (R Z4742 u76 76) u107 107),Z794,Z794⟩,⟨(R u106 Z1756 106),(R (R Z5288 u109 109) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2772,Z6264,Z2772,Z2772⟩⟩,⟨⟨(R Z166 u36 36),(R Z4026 u76 76),(R Z7491 u28 28),(R Z166 u36 36)⟩,⟨Z1032,(R (R Z4877 u76 76) u109 109),Z1032,Z1032⟩,⟨Z1951,(R Z5455 u107 107),Z1951,Z1951⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4198,(R (R Z7768 u28 28) u52 52),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R Z5021 u107 107) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2202 47),(R Z5627 u109 109),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3355,(R Z6839 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z4439 u109 109),Z621,Z621⟩,⟨Z1564,(R Z5143 u84 84),Z1564,Z1564⟩,⟨(R u57 Z2516 57),Z5956,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7016,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3830,Z7277,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4771 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1847 100),(R (R Z5332 u90 90) u109 109),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u56 Z2826 56),(R Z6344 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z270,Z4077,Z7542,Z270⟩,⟨(R u24 Z1088 24),(R (R Z4912 u84 84) u107 107),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z5488,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6732,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z5058 u84 84),Z1372,Z1372⟩,⟨(R u47 Z2297 47),(R Z5727 u109 109),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3413,Z6880,Z3413,Z3413⟩⟩,⟨⟨Z657,Z4547,Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5174 u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),Z6028,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7328,(R u1 Z38 1)⟩,⟨Z882,(R (R Z4797 u76 76) u90 90),Z882,Z882⟩,⟨(R u100 Z1863 100),(R Z5371 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6424,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4126 u84 84) u90 90),(R Z7603 u52 52),(R u7 Z308 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z4941 u90 90),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u56 Z2038 56),Z5535,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3197 126),(R Z6754 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z499,Z4314,Z499,Z499⟩,⟨Z1427,(R (R Z5081 u84 84) u90 90),Z1427,Z1427⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5796 u107 107),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3454,Z6900,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u110 110),(R Z4614 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1668 1),(R Z5214 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2635 u52 52),Z6108,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R Z7133 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3979 u76 76) u84 84),(R Z7446 u28 28),(R u65 Z70 65)⟩,⟨Z938,(R (R Z4829 u76 76) u107 107),Z938,Z938⟩,⟨(R Z1919 u109 109),(R (R Z5404 u90 90) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2954 121),(R Z6544 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4162 u84 84),(R Z7740 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u24 Z1199 24),Z4972,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u57 Z2102 57),Z5570,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z6789,Z3319,Z3319⟩⟩,⟨⟨Z551,(R Z4388 u107 107),Z551,Z551⟩,⟨Z1496,(R Z5108 u84 84),Z1496,Z1496⟩,⟨Z2469,(R Z5826 u109 109),Z2469,Z2469⟩,⟨Z3512,Z6940,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5243 u117 117),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2662,(R Z6196 u28 28),Z2662,Z2662⟩,⟨Z3732,(R Z7186 u52 52),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R Z7251 u28 28),(R u1 Z10 1)⟩,⟨(R Z805 u76 76),(R (R Z4751 u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1787 u36 36),Z5296,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2781 62),Z6280,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4035 u76 76) u117 117),Z7497,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4883 u76 76),Z1049,Z1049⟩,⟨Z1962,Z5462,Z1962,Z1962⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6700,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4220 u107 107),Z7808,(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5025 u107 107) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2248,Z5633,Z2248,Z2248⟩,⟨Z3373,(R (R Z6846 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z628,Z4450,Z628,Z628⟩,⟨(R u63 Z1569 63),(R (R Z5158 u84 84) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2535 121),Z5972,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7037,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,Z7286,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4777 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1851 100),(R (R Z5343 u90 90) u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2831 56),(R Z6364 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z289,(R Z4092 u109 109),Z7560,Z289⟩,⟨Z1112,(R (R Z4917 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R Z5495 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,Z6736,Z3115,Z3115⟩⟩,⟨⟨Z440,(R Z4262 u90 90),Z440,Z440⟩,⟨Z1376,(R (R Z5064 u84 84) u107 107),Z1376,Z1376⟩,⟨(R u47 Z2310 47),Z5733,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3422,Z6886,Z3422,Z3422⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4591 u107 107) u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1639,(R (R Z5183 u84 84) u117 117),Z1639,Z1639⟩,⟨Z2602,Z6040,Z2602,Z2602⟩,⟨Z3620,Z7077,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R Z7358 u28 28),(R u1 Z42 1)⟩,⟨Z897,(R (R Z4804 u76 76) u107 107),Z897,Z897⟩,⟨(R u100 Z1867 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 (R u24 Z2894 24) 56),(R Z6444 u52 52),(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4133 u84 84),Z7623,(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z4946 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R Z5552 u107 107),Z2058,Z2058⟩,⟨(R u126 Z3208 126),(R Z6762 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z515,Z4319,Z515,Z515⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5089 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z5802 u107 107),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3470,Z6911,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R Z4623 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5222,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,Z6124,Z2644,Z2644⟩,⟨Z3668,Z7158,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u76 76),(R Z7459 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R (R Z4834 u76 76) u117 117),Z958,Z958⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5422 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6568 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4170 u84 84),(R Z7747 u28 28),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u24 Z1203 24),(R Z4982 u107 107),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2166 106),(R Z5600 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3323,(R Z6796 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z559,Z4393,Z559,Z559⟩,⟨(R u126 Z1530 126),(R Z5113 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2498,Z5838,Z2498,Z2498⟩,⟨Z3521,(R Z6961 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z754 u111 111),(R Z4660 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u100 Z1739 100),Z5261,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2694,Z6212,Z2694,Z2694⟩,⟨Z3738,Z7197,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R Z7256 u28 28),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),(R (R Z4755 u76 76) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,(R Z5308 u117 117),Z1791,Z1791⟩,⟨(R u62 Z2789 62),Z6300,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4052 u84 84),(R Z7510 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u110 110),(R Z5476 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3034 57),Z6716,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4227,(R Z7828 u52 52),(R u1 Z404 1)⟩,⟨Z1341,(R (R Z5032 u109 109) u117 117),Z1341,Z1341⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5717 u107 107) u109 109),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3380,(R Z6854 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R Z647 u109 109),(R Z4521 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1591,(R (R Z5163 u84 84) u107 107),Z1591,Z1591⟩,⟨(R u121 Z2548 121),(R Z5992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z7041,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7293,(R u65 Z30 65)⟩,⟨Z859,(R (R Z4785 u76 76) u90 90),Z859,Z859⟩,⟨(R u100 Z1855 100),(R Z5347 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2838,Z6380,Z2838,Z2838⟩⟩,⟨⟨Z293,Z4104,(R Z7588 u28 28),Z293⟩,⟨(R Z1124 u88 88),Z4926,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2007 71),(R Z5512 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3119 u122 122),Z6744,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z457,(R (R Z4280 u90 90) u107 107),Z457,Z457⟩,⟨Z1381,(R Z5068 u84 84),Z1381,Z1381⟩,⟨(R u62 Z2358 62),Z5741,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,(R Z6891 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z4596 u107 107),Z680,Z680⟩,⟨(R Z1654 u88 88),(R Z5197 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2610 u122 122),Z6056,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3639,Z7086,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7406,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R Z4808 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R (R Z5391 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z6464,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),Z7629,(R u71 Z319 71)⟩,⟨(R u24 Z1187 24),(R Z4958 u109 109),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2071,(R Z5557 u107 107),Z2071,Z2071⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6770,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4342,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R Z5095 u84 84),Z1461,Z1461⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z5809 u107 107),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3491,Z6919,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4628 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5228,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6148,Z2649,Z2649⟩,⟨Z3689,Z7169,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3996 u76 76),Z7474,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4855 u76 76) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1928,(R Z5427 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6584,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4176 u84 84) u117 117),(R (R Z7752 u28 28) u52 52),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R Z4987 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5606,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3331,(R Z6804 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R Z569 u28 28),Z4404,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1542 126),(R Z5120 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5853 u117 117),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3545,Z6975,Z3545,Z3545⟩⟩,⟨⟨Z774,Z4702,Z774,Z774⟩,⟨(R u106 Z1746 106),(R (R Z5277 u107 107) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6232,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3754,Z7202,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7267,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z4762 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R (R Z5319 u90 90) u109 109),Z1803,Z1803⟩,⟨(R u126 Z2816 126),Z6324,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z261,(R Z4060 u90 90),(R Z7527 u28 28),Z261⟩,⟨(R u24 Z1079 24),(R (R Z4905 u84 84) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z1976 u110 110),(R Z5482 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6723,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R Z7844 u52 52),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 (R u100 Z2279 100) 106),(R (R Z5721 u107 107) u117 117),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3386,Z6869,Z3386,Z3386⟩⟩,⟨⟨Z652,Z4529,Z652,Z652⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2581 u52 52),Z6008,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,Z7048,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z7308,(R u65 Z34 65)⟩,⟨Z873,(R (R (R Z4791 u76 76) u90 90) u109 109),Z873,Z873⟩,⟨(R u100 Z1859 100),(R Z5366 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6409 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,Z4116,(R Z7592 u28 28),Z297⟩,⟨(R Z1128 u88 88),Z4931,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2019 71),Z5516,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6749,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4288 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1390,(R (R Z5075 u84 84) u90 90),Z1390,Z1390⟩,⟨(R Z2370 u42 42),(R (R Z5790 u107 107) u109 109),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3443,Z6895,Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z4604 u107 107),Z692,Z692⟩,⟨(R Z1658 u88 88),(R (R Z5204 u90 90) u117 117),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2629,Z6080,Z2629,Z2629⟩,⟨Z3645,(R Z7105 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7418,(R u65 Z66 65)⟩,⟨Z917,(R (R Z4818 u76 76) u109 109),Z917,Z917⟩,⟨Z1894,(R Z5397 u90 90),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6480,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4147 u84 84),(R (R Z7650 u28 28) u52 52),(R u71 Z326 71)⟩,⟨(R u24 Z1194 24),Z4964,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u57 Z2095 57),(R Z5564 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),Z6779,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4362,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5100 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u47 Z2456 47),(R (R Z5819 u109 109) u117 117),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z4641 u109 109),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u65 Z1704 65),(R Z5239 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6176,Z2656,Z2656⟩,⟨Z3696,(R Z7178 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u76 76) u107 107),Z7482,Z141⟩,⟨(R u24 Z976 24),(R (R Z4871 u76 76) u107 107),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1936,Z5436,Z1936,Z1936⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4190 u90 90),(R Z7759 u28 28),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),Z5005,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u47 Z2194 47),(R Z5620 u107 107),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3341,Z6814,Z3341,Z3341⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨(R u63 Z1557 63),(R (R Z5139 u84 84) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z5890,Z2507,Z2507⟩,⟨Z3550,(R Z6994 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z782,(R Z4734 u76 76),Z782,Z782⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5281 u107 107) u117 117),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R Z2740 u61 61),Z6245,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3775,(R Z7213 u52 52),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7228 u28 28),(R u1 Z5 1)⟩,⟨Z798,(R (R Z4743 u76 76) u109 109),Z798,Z798⟩,⟨Z1757,(R Z5290 u109 109),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6268,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4030 u76 76),Z7492,(R (R Z188 u76 76) u84 84)⟩,⟨Z1038,(R (R Z4878 u76 76) u109 109),Z1038,Z1038⟩,⟨Z1954,(R Z5456 u109 109),Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z6672,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4199,Z7778,(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5022 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2206 47),(R (R Z5628 u109 109) u117 117),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3357,(R Z6841 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z623,Z4442,Z623,Z623⟩,⟨Z1565,(R (R Z5144 u84 84) u117 117),Z1565,Z1565⟩,⟨(R u57 Z2518 57),Z5960,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7025 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3833,Z7278,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4773 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),(R Z5333 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6348,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z271,(R Z4087 u107 107),Z7548,Z271⟩,⟨(R Z1101 u30 30),(R (R Z4913 u84 84) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),Z5489,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6733,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4254 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5059 u84 84),Z1373,Z1373⟩,⟨(R u47 Z2299 47),(R (R Z5728 u109 109) u117 117),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3415,(R Z6883 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z659,Z4548,Z659,Z659⟩,⟨Z1633,(R Z5176 u84 84),Z1633,Z1633⟩,⟨Z2587,Z6029,Z2587,Z2587⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7333 u28 28),(R u1 Z39 1)⟩,⟨Z884,(R Z4799 u76 76),Z884,Z884⟩,⟨(R u100 Z1864 100),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6428,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4128 u84 84) u90 90),Z7607,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2044 56),Z5536,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3199 126),Z6755,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z500,Z4316,Z500,Z500⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2408 47),(R Z5797 u107 107),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3456,Z6903,Z3456,Z3456⟩⟩,⟨⟨(R Z703 u110 110),(R Z4615 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1672 1),Z5215,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z6112,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z7136 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3980 u76 76) u84 84),(R Z7448 u28 28),(R u65 Z71 65)⟩,⟨Z940,(R (R Z4830 u76 76) u109 109),Z940,Z940⟩,⟨(R Z1920 u117 117),(R Z5406 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4163 u84 84),(R Z7741 u28 28),Z334⟩,⟨(R u56 (R u24 Z1200 24) 56),Z4973,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5573 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3320,(R Z6791 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z553,(R Z4390 u109 109),Z553,Z553⟩,⟨Z1497,(R Z5109 u84 84),Z1497,Z1497⟩,⟨Z2472,(R (R Z5828 u109 109) u117 117),Z2472,Z2472⟩,⟨Z3515,Z6941,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),Z5245,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2663,Z6200,Z2663,Z2663⟩,⟨Z3733,Z7188,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3801,(R Z7252 u28 28),(R u1 Z11 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1788 u36 36),Z5298,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6288 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4036 u76 76) u117 117),(R Z7499 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z4885 u76 76) u117 117),Z1054,Z1054⟩,⟨Z1963,(R (R Z5473 u107 107) u109 109),Z1963,Z1963⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6712 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4221 u109 109),(R Z7810 u52 52),(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5027 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2249,(R Z5634 u117 117),Z2249,Z2249⟩,⟨Z3375,(R Z6847 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z631,Z4462,Z631,Z631⟩,⟨Z1574,(R (R Z5159 u84 84) u107 107),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z5976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7038,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R Z7288 u52 52),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4778 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1852 100),(R (R Z5344 u90 90) u109 109),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2832 56),Z6368,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z290,Z4097,Z7563,Z290⟩,⟨Z1119,(R Z4921 u90 90),Z1119,Z1119⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z5499 u117 117),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3116,(R Z6738 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z443,(R Z4263 u90 90),Z443,Z443⟩,⟨Z1377,(R (R Z5065 u84 84) u109 109),Z1377,Z1377⟩,⟨(R Z2320 u61 61),(R Z5734 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3424,Z6887,Z3424,Z3424⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4592 u107 107) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1642,(R Z5193 u90 90),Z1642,Z1642⟩,⟨Z2605,Z6044,Z2605,Z2605⟩,⟨Z3632,Z7078,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7387,(R u1 Z43 1)⟩,⟨Z909,(R (R Z4805 u76 76) u109 109),Z909,Z909⟩,⟨(R u100 Z1868 100),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6448,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4134 u84 84),(R Z7625 u52 52),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z4953,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2061 100),(R Z5553 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6763,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z518,(R Z4334 u107 107),Z518,Z518⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5091 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2414 47),(R (R Z5803 u107 107) u117 117),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3471,Z6912,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R Z4624 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z6132 u28 28),Z2645,Z2645⟩,⟨Z3670,Z7159,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3988 u76 76) u90 90),Z7463,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4850 u76 76) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1924,(R Z5423 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z6572,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4171 u84 84),(R Z7748 u28 28),(R u7 Z338 7)⟩,⟨Z1235,(R Z4983 u109 109),Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z5601,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3324,Z6799,Z3324,Z3324⟩⟩,⟨⟨Z561,Z4395,Z561,Z561⟩,⟨(R u126 Z1535 126),(R Z5116 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2499,(R Z5839 u117 117),Z2499,Z2499⟩,⟨Z3522,Z6966,Z3522,Z3522⟩⟩,⟨⟨Z758,Z4666,Z758,Z758⟩,⟨(R u106 (R u100 Z1740 100) 106),Z5262,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u100 Z2695 100),Z6216,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3739,Z7198,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,Z7258,(R u1 Z15 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1792 100),(R Z5314 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 Z2790 62),Z6304,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4054,(R Z7522 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z4894 u76 76) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1972 u110 110),(R (R Z5477 u107 107) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3046 121),Z6717,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4228,Z7829,(R u1 Z405 1)⟩,⟨Z1358,(R Z5034 u109 109),Z1358,Z1358⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5718 u107 107),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨(R Z649 u109 109),(R Z4523 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1600 u87 87),(R (R Z5165 u84 84) u109 109),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2556 u117 117),Z5996,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,(R Z7043 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7294,(R u65 Z31 65)⟩,⟨Z864,(R (R Z4786 u76 76) u90 90),Z864,Z864⟩,⟨(R u100 Z1856 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 Z2839 63),Z6384,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z294,(R Z4108 u117 117),(R Z7589 u28 28),Z294⟩,⟨(R Z1125 u88 88),(R Z4928 u107 107),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2010 71),(R Z5513 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3120 u122 122),(R Z6746 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4283 u90 90) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1384,(R (R Z5069 u84 84) u117 117),Z1384,Z1384⟩,⟨(R u62 Z2362 62),(R Z5743 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z4598 u107 107),Z683,Z683⟩,⟨Z1655,(R (R Z5199 u90 90) u107 107),Z1655,Z1655⟩,⟨(R Z2611 u122 122),(R Z6064 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,Z7091,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7407,(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4809 u76 76) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R (R Z5392 u90 90) u109 109),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6468,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R Z7643 u28 28),(R u71 Z320 71)⟩,⟨(R u56 (R u24 Z1189 24) 56),Z4959,(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R u100 Z2074 100),(R Z5559 u109 109),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6772,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4343,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1464,(R Z5096 u84 84),Z1464,Z1464⟩,⟨(R u47 Z2423 47),(R (R Z5812 u107 107) u117 117),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4631 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5229,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6152,Z2651,Z2651⟩,⟨Z3690,Z7173,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3998 u76 76),Z7475,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u87 87),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1929,Z5432,Z1929,Z1929⟩,⟨(R u121 Z2963 121),(R Z6596 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4182 u84 84),(R Z7753 u28 28),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u57 Z1245 57),Z4989,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5617 u107 107) u109 109),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3333,(R Z6808 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z572 u28 28),(R Z4408 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1546 126),(R Z5121 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z5858 u117 117),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨Z777,(R Z4715 u117 117),Z777,Z777⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5278 u107 107),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2729,Z6236,Z2729,Z2729⟩,⟨Z3756,Z7203,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7268,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5320 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z6328,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,Z4062,(R (R Z7529 u28 28) u52 52),Z267⟩,⟨(R u24 Z1080 24),(R Z4906 u84 84),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1977,(R Z5483 u109 109),Z1977,Z1977⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4240 u117 117),Z7845,(R u65 Z422 65)⟩,⟨Z1368,(R Z5043 u117 117),Z1368,Z1368⟩,⟨(R u106 Z2280 106),(R Z5723 u107 107),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3388,Z6874,Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4537 u117 117),Z653,Z653⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5170 u84 84) u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2582 u52 52),Z6012,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3611,Z7049,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7310 u28 28),Z35⟩,⟨Z875,(R (R Z4792 u76 76) u90 90),Z875,Z875⟩,⟨(R u100 Z1860 100),(R Z5367 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6412 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,(R Z4121 u84 84),(R Z7593 u28 28),Z298⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z4933 u117 117),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u71 Z2022 71),(R Z5517 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),Z6750,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4296 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1391,(R (R Z5077 u84 84) u90 90),Z1391,Z1391⟩,⟨(R u47 Z2402 47),(R (R Z5791 u107 107) u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3445,Z6896,Z3445,Z3445⟩⟩,⟨⟨Z695,(R (R Z4607 u107 107) u117 117),Z695,Z695⟩,⟨Z1659,Z5209,Z1659,Z1659⟩,⟨Z2632,Z6084,Z2632,Z2632⟩,⟨Z3647,Z7114,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3903 u84 84),(R Z7421 u52 52),(R u65 Z67 65)⟩,⟨Z924,(R Z4819 u76 76),Z924,Z924⟩,⟨Z1895,(R Z5398 u90 90),Z1895,Z1895⟩,⟨(R u57 Z2946 57),(R Z6488 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4154 u84 84) u107 107),(R Z7734 u28 28),(R u71 Z327 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),Z4968,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u57 Z2097 57),Z5566,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6780,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z547,Z4363,Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5102 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u47 Z2459 47),(R Z5821 u109 109),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4643 u109 109),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1706,Z5240,Z1706,Z1706⟩,⟨Z2658,Z6180,Z2658,Z2658⟩,⟨Z3725,Z7179,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4017 u76 76) u109 109),(R Z7484 u52 52),Z162⟩,⟨(R u24 Z982 24),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6636,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4192 u90 90),(R (R Z7761 u28 28) u52 52),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2196 47),(R Z5623 u107 107),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3351,(R Z6816 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z615,(R Z4434 u107 107),Z615,Z615⟩,⟨(R u63 Z1560 63),(R (R Z5140 u84 84) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z5902,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z6996 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z783,(R (R Z4735 u76 76) u90 90),Z783,Z783⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5283 u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2741 u61 61),Z6248,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3776,(R Z7217 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,Z7234,(R u1 Z6 1)⟩,⟨Z799,(R Z4745 u76 76),Z799,Z799⟩,⟨(R u106 Z1758 106),Z5292,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2777 62),Z6272,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,(R Z4032 u76 76),Z7494,Z194⟩,⟨Z1044,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1044,Z1044⟩,⟨Z1957,Z5457,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6684 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u88 88),Z4200,(R Z7780 u52 52),(R Z386 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5023 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u47 Z2207 47),(R Z5630 u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3359,(R Z6843 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z625,Z4443,Z625,Z625⟩,⟨(R u63 Z1566 63),(R Z5146 u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2524 57),Z5964,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,Z7026,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3835,Z7279,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4775 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1849 100),(R Z5334 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2828 56),Z6352,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z287,(R Z4088 u107 107),Z7557,Z287⟩,⟨Z1108,(R Z4914 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5490 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,Z6734,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z431 65),(R Z4256 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z5060 u84 84),Z1374,Z1374⟩,⟨Z2304,(R Z5730 u109 109),Z2304,Z2304⟩,⟨Z3417,Z6884,Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z4589 u107 107) u109 109),Z663,Z663⟩,⟨Z1635,(R Z5178 u84 84),Z1635,Z1635⟩,⟨Z2589,Z6032,Z2589,Z2589⟩,⟨Z3616,Z7068,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7355 u28 28),(R u1 Z40 1)⟩,⟨Z885,(R Z4800 u76 76),Z885,Z885⟩,⟨(R u100 Z1865 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6432,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4130 u84 84),Z7613,(R u7 Z311 7)⟩,⟨(R u7 Z1143 7),(R (R Z4944 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),(R Z5538 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3201 126),Z6759,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z503,Z4317,Z503,Z503⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R (R Z5798 u107 107) u117 117),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3458,Z6905,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u110 110),(R Z4616 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1677 1),Z5216,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2640,Z6116,Z2640,Z2640⟩,⟨Z3665,Z7141,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,(R Z3982 u76 76),(R Z7449 u28 28),Z87⟩,⟨Z942,(R Z4831 u76 76),Z942,Z942⟩,⟨(R (R Z1921 u109 109) u117 117),Z5418,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6552 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4164 u84 84),(R Z7743 u28 28),(R u7 Z335 7)⟩,⟨(R u56 (R u24 Z1201 24) 56),Z4977,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5577 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3321,Z6792,Z3321,Z3321⟩⟩,⟨⟨Z555,(R Z4391 u109 109),Z555,Z555⟩,⟨Z1498,(R Z5110 u84 84),Z1498,Z1498⟩,⟨(R Z2480 u64 64),(R Z5830 u109 109),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3517,Z6955,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R Z4658 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5259 u107 107),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2664,Z6204,Z2664,Z2664⟩,⟨Z3735,(R Z7192 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7253 u28 28),(R u1 Z12 1)⟩,⟨(R Z807 u76 76),(R (R Z4753 u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1789 u36 36),(R Z5299 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6292,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),Z7506,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4887 u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1966,(R Z5474 u107 107),Z1966,Z1966⟩,⟨(R u57 Z3032 57),Z6713,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4224 u109 109),Z7823,(R u1 Z396 1)⟩,⟨(R Z1312 u28 28),(R Z5029 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2252,(R Z5639 u117 117),Z2252,Z2252⟩,⟨Z3376,Z6851,Z3376,Z3376⟩⟩,⟨⟨Z637,Z4464,Z637,Z637⟩,⟨Z1580,(R (R Z5160 u84 84) u107 107),Z1580,Z1580⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7039,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7289,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4780 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1853 100),(R Z5345 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6372,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z291,Z4098,(R Z7568 u28 28),Z291⟩,⟨Z1121,Z4922,Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5501,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3117,Z6739,Z3117,Z3117⟩⟩,⟨⟨Z446,(R (R Z4277 u90 90) u107 107),Z446,Z446⟩,⟨Z1378,(R Z5066 u84 84),Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z5736,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u30 30),(R Z4594 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1644,(R Z5194 u90 90),Z1644,Z1644⟩,⟨(R Z2607 u122 122),Z6048,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,(R Z7080 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7398,(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4806 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1869 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2933 57),(R Z6456 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4135 u84 84),Z7626,(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z4955,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2067 100),(R Z5554 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6764,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨Z519,(R Z4336 u107 107),Z519,Z519⟩,⟨Z1447,(R (R Z5093 u84 84) u107 107),Z1447,Z1447⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z5805 u107 107),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3472,Z6913,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R Z4625 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5226 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6136,Z2646,Z2646⟩,⟨Z3671,Z7163,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3990 u76 76),Z7469,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4851 u76 76) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1925,Z5424,Z1925,Z1925⟩,⟨(R u121 Z2960 121),Z6576,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4172 u84 84),(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z4984,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2177 106),Z5602,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3326,Z6801,Z3326,Z3326⟩⟩,⟨⟨Z564,Z4396,Z564,Z564⟩,⟨(R u126 Z1536 126),(R (R Z5118 u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2500,(R Z5843 u117 117),Z2500,Z2500⟩,⟨Z3524,(R Z6972 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z770,Z4687,Z770,Z770⟩,⟨(R u100 Z1741 100),(R Z5264 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u100 Z2700 100),Z6220,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3742,(R Z7200 u52 52),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,Z7261,(R u1 Z16 1)⟩,⟨Z811,(R (R (R Z4760 u76 76) u84 84) u109 109),Z811,Z811⟩,⟨(R u100 Z1794 100),(R Z5316 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 Z2792 62),(R Z6312 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R Z7524 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z4899 u76 76) u117 117),Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z5479 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3048 121),Z6718,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R Z7832 u52 52),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5036,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u36 36),(R Z5719 u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3384,Z6858,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u109 109),(R Z4524 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5166 u84 84) u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2560,Z6000,Z2560,Z2560⟩,⟨Z3608,Z7044,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7298,(R u65 Z32 65)⟩,⟨Z866,(R (R Z4788 u76 76) u90 90),Z866,Z866⟩,⟨(R u100 Z1857 100),(R (R Z5364 u90 90) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 Z2842 63),Z6400,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z295,Z4114,(R Z7590 u28 28),Z295⟩,⟨(R Z1126 u88 88),(R Z4929 u109 109),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2013 71),Z5514,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3121 u122 122),Z6747,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4284 u90 90) u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1388,(R Z5071 u84 84),Z1388,Z1388⟩,⟨(R u62 Z2364 62),(R Z5748 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩,⟨⟨Z689,(R Z4602 u107 107),Z689,Z689⟩,⟨(R Z1656 u88 88),(R (R Z5200 u90 90) u109 109),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2612 u122 122),Z6068,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3642,(R Z7097 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7409 u52 52),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z4813 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1888,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6472,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4145 u84 84),(R Z7646 u28 28),(R u71 Z322 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z4960,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R Z2080 u120 120),(R Z5560 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3302 126),Z6774,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4344,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5097 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,(R Z5817 u109 109),Z2454,Z2454⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z4635 u109 109) u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1701 65),(R Z5231 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6168,Z2652,Z2652⟩,⟨Z3691,Z7174,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4006 u76 76),Z7479,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u24 Z971 24),(R (R Z4869 u76 76) u107 107),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1931,(R Z5434 u107 107),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u122 122),Z6600,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4183 u84 84),(R Z7755 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z5003 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5618 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3335,Z6811,Z3335,Z3335⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨Z1553,(R (R Z5123 u84 84) u117 117),Z1553,Z1553⟩,⟨(R (R Z2504 u110 110) u111 111),Z5874,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3547,Z6978,Z3547,Z3547⟩⟩,⟨⟨Z779,(R Z4716 u117 117),Z779,Z779⟩,⟨(R u100 Z1750 100),(R Z5279 u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2735,Z6240,Z2735,Z2735⟩,⟨Z3762,Z7210,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7273,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R (R Z4766 u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1845 100),(R Z5321 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6332,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z268,Z4064,(R Z7530 u28 28),Z268⟩,⟨Z1082,(R Z4908 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6726,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R Z7848 u52 52),(R u65 Z424 65)⟩,⟨Z1369,(R Z5047 u117 117),Z1369,Z1369⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z5725 u109 109),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3390,(R Z6876 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z4539 u117 117),Z654,Z654⟩,⟨Z1606,(R Z5172 u84 84),Z1606,Z1606⟩,⟨(R Z2584 u52 52),Z6016,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3612,(R Z7051 u52 52),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7316,(R u1 Z36 1)⟩,⟨Z877,(R (R Z4793 u76 76) u90 90),Z877,Z877⟩,⟨(R u100 Z1861 100),(R Z5368 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6416,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4122 u84 84),(R (R Z7595 u28 28) u52 52),(R u7 Z304 7)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z4937 u90 90),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2024 u111 111),Z5519,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6751,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4306 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1392,Z1392⟩,⟨(R u47 Z2403 47),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3446,Z6897,Z3446,Z3446⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4608 u107 107) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),Z5211,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z6100,Z2633,Z2633⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3976 u76 76),Z7429,(R u65 Z68 65)⟩,⟨Z926,(R (R Z4822 u76 76) u117 117),Z926,Z926⟩,⟨Z1897,(R (R Z5399 u90 90) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z6492,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4160 u84 84) u109 109),(R Z7736 u28 28),(R u71 Z329 71)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z4970 u107 107),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u57 Z2099 57),Z5567,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,(R Z6783 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z548,Z4371,Z548,Z548⟩,⟨Z1487,(R (R Z5106 u84 84) u107 107),Z1487,Z1487⟩,⟨(R u47 Z2461 47),(R Z5823 u109 109),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3506,Z6932,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z733 71),(R Z4644 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5241,Z1712,Z1712⟩,⟨Z2660,Z6184,Z2660,Z2660⟩,⟨Z3727,Z7182,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4018 u76 76) u109 109),Z7485,(R Z163 u36 36)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4874 u76 76) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1948,Z5438,Z1948,Z1948⟩,⟨Z3018,(R Z6648 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4196,(R (R Z7764 u28 28) u52 52),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5008 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z5625 u109 109),Z2198,Z2198⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4435 u107 107),Z618,Z618⟩,⟨(R u63 Z1562 63),(R Z5141 u84 84),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2512 57),Z5918,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R (R Z6999 u28 28) u52 52),Z3564,Z3564⟩⟩,⟨⟨Z787,(R Z4736 u76 76),Z787,Z787⟩,⟨(R u100 Z1754 100),(R Z5285 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2743 u61 61),(R Z6256 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3778,Z7222,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39528 ok39528)
