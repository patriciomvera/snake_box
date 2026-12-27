import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s29868 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9060401192) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 8634103132980131954716) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206673) (lf 8412697192288196706376) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 114362765934666) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 17046757502) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1144037459110920232) (lf 11879702699) (lf 11879702699)) (node (lf 122060489244826) (lf 9150593983432754987092) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211535) (lf 972865490508840982) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 139646432886808) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559213) (lf 8412724198492798189612) (lf 12953559213) (lf 12953559213)) (node (lf 8634112179769926238370) (lf 1507451) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473729) (lf 999917875672891430) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 1144000075715117084) (lf 14966579355) (lf 14966579355)) (node (lf 954873085387358340) (lf 1144039658134208566) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941739) (lf 114359276273686) (lf 1941739) (lf 1941739)) (lf 3408249))) (node (node (node (lf 1597587) (lf 1026915282100977708) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 105557411676200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 119860995244116) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130777) (lf 972862191302819852) (lf 16712130777) (lf 16712130777))) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681343016) (lf 1116987273641377836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 69825498701911) (lf 1144034160575987798) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 972891878788300822) (lf 3277083) (lf 3277083))) (node (node (lf 10404368998033136959498) (lf 1144024264971190296) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117039) (lf 1008911876090232886) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003074083391570215076) (lf 855775196920397862) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 909835988728627270) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972919787536) (lf 1026906483658768412) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 108862389141536) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 188423) (lf 139647037456438) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 109956934729768) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232641470487) (lf 126458467762266) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 828744804740546580) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 864776894657298456) (lf 10403094675) (lf 10403094675)) (node (lf 20669939748) (lf 8633977040986658373676) (lf 20669939748) (lf 20669939748)) (node (lf 1144037465621381278) (lf 9371954915616207143002) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247))) (node (node (lf 10478164982626875818004) (lf 119852807929880) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557171361) (lf 15301640246) (lf 106115557171361) (lf 106115557171361)) (node (lf 2040039) (lf 93467883945996) (lf 2040039) (lf 2040039)) (lf 3408225)) (node (node (lf 2617548835) (lf 900805693153017884) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212746) (lf 8486484164185122619456) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906513073) (lf 14496874534) (lf 15906513073) (lf 15906513073)) (lf 9060139032))) (node (node (node (lf 9887580933094851559428) (lf 1035937874518523976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486564) (lf 1053958868151468072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354476007624) (lf 136355146301546) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139))) (node (node (lf 5704491029) (lf 136347495235608) (lf 5704491029) (lf 5704491029)) (node (lf 12819341483) (lf 8634031084182186917932) (lf 12819341483) (lf 12819341483)) (node (lf 123709958062240) (lf 9371981940512506298464) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375413) (lf 8191210142822503530532) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413179532) (lf 1144040757645852696) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235326147) (lf 128649974693942) (lf 15235326147) (lf 15235326147)) (node (lf 109412288167125515646877738) (lf 111060607123476) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441003)) (node (node (lf 3020202019) (lf 8412670146501176623132) (lf 3020202019) (lf 3020202019)) (node (lf 13893198023) (lf 126457259802696) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 14899675230) (lf 2007251) (lf 2007251)) (lf 900805696441352220)))) (node (node (node (node (lf 1138821) (lf 123151745089547) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 9150638988642703196188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 9371927884122838220872) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 130855843250256) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1117019159478976552) (lf 11745452199) (lf 11745452199)) (node (lf 6510321755) (lf 9371972926716181774420) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 972867689532129302) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 981890277923356696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 9371954890327439704108) (lf 35738356211759) (lf 35738356211759)) (node (lf 59930162274341) (lf 13959651408) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 909828291610361904) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 1026937276696404100) (lf 1144050653250650166) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941677) (lf 90170288537626) (lf 1941677) (lf 1941677)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 119852807667752) (lf 15772000427) (lf 15772000427)) (node (lf 12544200348022960848916) (lf 128657088397396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1121531563521802424) (lf 7305631306099873546252) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879587985) (lf 1144037459715145824) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 864785692227010604) (lf 11879702701) (lf 11879702701)) (node (lf 105785658228184424395685918) (lf 1117015860944044118) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440925) (lf 7231844337501482516506) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 15301640216) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287591070) (lf 13422362678) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029808136231) (lf 1071947979034574886) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 1071965575314260038) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454623) (lf 105563585773596) (lf 123708011454623) (lf 123708011454623)) (node (lf 180325276262468) (lf 136352327729216) (lf 180325276262468) (lf 180325276262468)) (node (lf 140203773485287) (lf 122056528871456) (lf 140203773485287) (lf 140203773485287)) (lf 3506559))) (node (node (node (lf 1368199) (lf 12886040640) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 14227767336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12618104422856248672326) (lf 125359358771296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529086) (lf 828747003763834900) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 981870486713761816) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 119858310889516) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690051105) (lf 9371972930014716657754) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 7231916400593078714404) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 139646433148952) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305118368) (lf 17046683702) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876169) (lf 114358605185036) (lf 1876169) (lf 1876169)) (lf 3539297)) (node (node (lf 6644097059) (lf 8633977032190565351452) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 9371954901322555981888) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 108863060230186) (lf 974947) (lf 974947)) (lf 1105944))) (node (node (node (lf 702640716170477700) (lf 14227767307) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 123151745466408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133398278219) (lf 1008922871206690900) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 972867689397911572) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 11543085080) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819259563) (lf 1008900880974135340) (lf 12819259563) (lf 12819259563)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8191237164420267802660) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 774704900767809564) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1026940568519524406) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 130851816718356) (lf 131407411962059) (lf 131407411962059)) (lf 3244399)) (node (node (lf 6778331173) (lf 9371900838335818137628) (lf 6778331173) (lf 6778331173)) (node (lf 16040714439) (lf 8043735289215570313288) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 114361960628286) (lf 2023603) (lf 2023603)) (lf 85770967367708)))) (node (node (node (node (lf 1138823) (lf 136348502523944) (lf 1138823) (lf 1138823)) (node (lf 126455515504774) (lf 11543085096) (lf 126455515504774) (lf 126455515504774)) (node (lf 102157552558725185994768402) (lf 8634103157169387765832) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 7010429357724455305228) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 126452897726550) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 900814488306368556) (lf 16040452263) (lf 16040452263)) (node (lf 6510321693) (lf 9150639019429028773972) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 972868789043773462) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 1116998268757737496) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672815) (lf 9371972904725949218860) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134568224772871192612) (lf 738671711003901972) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3195211) (lf 882809992917844030) (lf 3195211) (lf 3195211))) (node (node (lf 35736342732825) (lf 8412490002516081475612) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 8043681241621995257920) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833839) (lf 114359544709146) (lf 61030076833839) (lf 61030076833839)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 116557292929078) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 136347495350312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 15033172054) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 7231862344203410636812) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8633941012189639344172) (lf 11879686289) (lf 11879686289)) (node (lf 140202833862863) (lf 1144039658134208598) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211553) (lf 118759605092378) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 17046683672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 1026930672914726966) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 122058139721822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391835) (lf 130856380727406) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454609) (lf 8265006121918684200988) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399365) (lf 8412670166292385923136) (lf 14027399365) (lf 14027399365)) (node (lf 9372022478413690945710) (lf 108862657576996) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9060024331))) (node (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 15301640232) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709622493385) (lf 139653010145376) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310388927) (lf 7674539170375017906196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 1116978477548142616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 128654404042796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12986944728738600452128) (lf 9371999951612480929882) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375405) (lf 891813892295540772) (lf 3375405) (lf 3375405))) (node (node (lf 88521223348365) (lf 1053962166686400536) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1035944469373550646) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 87970862596116) (lf 1925227) (lf 1925227)) (lf 3457381)) (node (node (lf 15235063971) (lf 119857237147676) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 9371981922920320254016) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 114361021104176) (lf 1007699) (lf 1007699)) (lf 123154362794008))) (node (node (node (lf 647179) (lf 15301640203) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 1008926169741606952) (lf 4228259887) (lf 4228259887)) (node (lf 104576584825608357357961290) (lf 8265123246295321624660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 891813891221798932) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1053936877918584856) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466222563498) (lf 1116987273641639980) (lf 104466222563498) (lf 104466222563498)) (node (lf 7181492323) (lf 9372063007504822370404) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 999917875538673700) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 954848888546983964) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 1144034160575987766) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071986469458690218) (lf 91269531746326) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023)) (node (node (lf 125905692565637) (lf 8265123215508996046876) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750412361) (lf 981894675970048072) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019663920054450) (lf 14497120324) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94560953106443)))) (node (node (node (node (lf 1204363) (lf 11543085067) (lf 1204363) (lf 1204363)) (node (lf 162730472685604) (lf 1008900880973791272) (lf 162730472685604) (lf 162730472685604)) (node (lf 14698569923) (lf 9371981927318366765128) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 7010456379322219577356) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 981879282806997036) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034767) (lf 1026940568519524438) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 999900282413105174) (lf 3490073) (lf 3490073))) (node (node (lf 153933775577108) (lf 1008916274136809496) (lf 153933775577108) (lf 153933775577108)) (node (lf 11732696719070564040734) (lf 9372062976718496792620) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906676933) (lf 747685507328426016) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 891820490707484740) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293657) (lf 10469425180) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486430125394151096454) (lf 9150485886046581620800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 91270202834976) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473789))) (node (node (node (lf 11074183301) (lf 125353386082358) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1116998268757737512) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 16643981398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 936849886958714892) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 1144050653854679160) (lf 1812127763) (lf 1812127763)) (node (lf 450611) (lf 8043681230626878980140) (lf 450611) (lf 450611)) (node (lf 1144037465621479630) (lf 8412724223781565628506) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211559) (lf 936849888300892192) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 1035944469373550616) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 14227767350) (lf 106115691421873) (lf 106115691421873)) (node (lf 15503777959) (lf 84671790792716) (lf 15503777959) (lf 15503777959)) (lf 3162463)) (node (node (lf 8265006124671624773776) (lf 9150449837458353291292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314800843) (lf 1035933474257289280) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958097) (lf 12349390886) (lf 1958097) (lf 1958097)) (lf 85770966892568))) (node (node (node (lf 1400971) (lf 981894675969933319) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 17046683688) (lf 130304007577741) (lf 130304007577741)) (node (lf 1117015867454554312) (lf 139653278580836) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204243271870) (lf 828750302298767380) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1946361877) (lf 327704) (lf 1946361877) (lf 1946361877)) (node (lf 16644571321) (lf 8043735273822407524396) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179297) (lf 9150612004428334268512) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 999900283352629284) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 1117015860944044056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570617411) (lf 119852807929910) (lf 5570617411) (lf 5570617411)) (node (lf 58830516477995) (lf 12349243412) (lf 58830516477995) (lf 58830516477995)) (lf 3424615)) (node (node (lf 12013887651) (lf 128653330300956) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 13422477384) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 13289062470) (lf 679987) (lf 679987)) (lf 136348502523928))) (node (node (node (lf 1187975) (lf 15704342535) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1117012562409111592) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 9150566961834990714964) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 8191237155624174780436) (lf 3260685) (lf 3260685))) (node (node (lf 30238247673875) (lf 119852807667736) (lf 30238247673875) (lf 30238247673875)) (node (lf 104465551409306) (lf 8486484153190006341676) (lf 104465551409306) (lf 104465551409306)) (node (lf 15369789635) (lf 16442900502) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1026906483658653724) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 1117015860944044086) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941613) (lf 104463671476246) (lf 1941613) (lf 1941613)) (lf 3506547)) (node (node (lf 125355399856260) (lf 8412724189696705167388) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448521) (lf 1053952271081717832) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 114362497499206) (lf 2023543) (lf 2023543)) (lf 109960223064104))))) (node (node (node (node (node (lf 548883) (lf 119855827861544) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 9150611967044938924060) (lf 56628540153895) (lf 56628540153895)) (node (lf 1008921229322158224) (lf 8486484168583169130568) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 14497169482) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 116557292945492) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1053967664244621352) (lf 11879702695) (lf 11879702695)) (node (lf 122060489179290) (lf 8486529211176512684116) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244303) (lf 828752501456273430) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 900825483422728216) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 8486511174787770613804) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 16443293766) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 828759099868315690) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 774704901438930972) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 1144040757645852726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 14496743446) (lf 15906726117) (lf 15906726117)) (lf 3424633))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 442408) (lf 11745468587) (lf 11745468587)) (node (lf 1531274456545771588) (lf 123159530176596) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712130745) (lf 828750301761896460) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805715085) (lf 1053965467167572064) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1144008871808253996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701855) (lf 1026943867054456918) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293467) (lf 999917874599149590) (lf 3293467) (lf 3293467))) (node (node (lf 87421711769747) (lf 14227767320) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117023) (lf 1026926274868150326) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 882796794684669990) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 936857586492899398) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972785569808) (lf 1053928081825644572) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 44535120453701) (lf 125357211287616) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 111061412429856) (lf 17114718439) (lf 17114718439)) (lf 3408255))) (node (node (node (lf 319495) (lf 139646432886795) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 981894675969933352) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 47834326425623) (lf 128657491050586) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975227999) (lf 972859992816402452) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013707411) (lf 900805692213133336) (lf 12013707411) (lf 12013707411)) (node (lf 20669939732) (lf 9371846803936382615596) (lf 20669939732) (lf 20669939732)) (node (lf 1144036915530023070) (lf 8486529214475047567450) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408169) (lf 828755800930730020) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875817996) (lf 123151745466392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557105825) (lf 15435874358) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892553) (lf 96766418878476) (lf 1892553) (lf 1892553)) (lf 3440993)) (node (node (lf 2885984291) (lf 8043681221830785957916) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173196812426) (lf 9150566950839874437184) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1712305) (lf 96768432144426) (lf 1712305) (lf 1712305)) (lf 3624075275))) (node (node (node (lf 9887652990688889487364) (lf 1117002667811340360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 1117009263874179112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1117015867454554312) (lf 139653681234026) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227907) (lf 972865490374623252) (lf 3227907) (lf 3227907))) (node (node (lf 5704425477) (lf 94561624227864) (lf 5704425477) (lf 5704425477)) (node (lf 12819341467) (lf 9150539918246993887276) (lf 12819341467) (lf 12819341467)) (node (lf 123709957996704) (lf 9150639026026098540640) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391797) (lf 7305793448880598712356) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 1117021358502264856) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 136347495612470) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176132714901618730) (lf 114359142055956) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457387)) (node (node (lf 6778298403) (lf 8486457122796149047324) (lf 6778298403) (lf 6778298403)) (node (lf 14966972619) (lf 128656283091016) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 15973417070) (lf 2007219) (lf 2007219)) (lf 10470088732)))) (node (node (node (node (lf 1204357) (lf 125353386082344) (lf 1204357) (lf 1204357)) (node (lf 95668720124038) (lf 9371999917527620468764) (lf 95668720124038) (lf 95668720124038)) (node (lf 6107619411) (lf 8412724213885960978504) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 14899937374) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 1144030862645379156) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1144040757645852712) (lf 12819226795) (lf 12819226795)) (node (lf 6241869909) (lf 8634112170965712289876) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 8191093041535610290198) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 1026926274868150296) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211743) (lf 8486529189186280128556) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603340847750594628) (lf 2007256) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408201) (lf 936849889374634032) (lf 3408201) (lf 3408201))) (node (node (lf 35736342749213) (lf 7822194192156302082076) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 109964048269376) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 12349292570) (lf 15906676909) (lf 15906676909)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 105562176487478) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 123151745204264) (lf 11745452195) (lf 11745452195)) (node (lf 1531274456545656852) (lf 136353669906516) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1040507) (lf 7674566187574735667212) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 1117018059967332359) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 8043645201829859950636) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195727) (lf 1144037459110920278) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 7305631313796454940698) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 15435874328) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 109956934729782) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 101166479269930) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473751) (lf 118760813297738) (lf 3473751) (lf 3473751))) (node (node (lf 106113677893777) (lf 7822284264148849655836) (lf 106113677893777) (lf 106113677893777)) (node (lf 119310502125765) (lf 139650862661696) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773485263) (lf 93469494558756) (lf 140203773485263) (lf 140203773485263)) (lf 3539327))) (node (node (node (lf 1630343) (lf 105562176667712) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 704552) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672278) (lf 126458870415456) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 7010456383720266088468) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 1026906483658555416) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 123156845821996) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 9150621008329054142554) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 972874287541518372) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 1008926169741606936) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194305052832) (lf 981901273039798326) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16711983305) (lf 14496661516) (lf 16711983305) (lf 16711983305)) (lf 3375461)) (node (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 8634103152771341254720) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 12349472816) (lf 974931) (lf 974931)) (lf 116557292929048))) (node (node (node (lf 774698310208405636) (lf 1106006) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 125351037157416) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 1026937269984608340) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 828753600833699860) (lf 3416479) (lf 3416479))) (node (node (lf 85771907383428) (lf 954857684640038936) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259547) (lf 1026915279752052780) (lf 12819259547) (lf 12819259547)) (node (lf 7181475939) (lf 9371981942711529554020) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8781532974780047196196) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 864776894657396764) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1035947767908483126) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 84672461881366) (lf 131407411962027) (lf 131407411962027)) (lf 3285391)) (node (node (lf 6778363941) (lf 981870486714236956) (lf 6778363941) (lf 6778363941)) (node (lf 16040845519) (lf 8265096218100487585864) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 14497071166) (lf 1859795) (lf 1859795)) (lf 1008892087498440732)))) (node (node (node (node (lf 1204359) (lf 136348770959400) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 954857684640038952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 9150611991234194735176) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 7305577262904345001996) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 11543167020) (lf 16040583343) (lf 16040583343)) (node (lf 6241820701) (lf 9371999948313946046548) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 972870988067061782) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527685140) (lf 1144019866924613656) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823216672799) (lf 9150620983040286703660) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603340847750348836) (lf 747680009770287126) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3178833) (lf 891817192172601406) (lf 3178833) (lf 3178833))) (node (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768226848774) (lf 8265042170506912530496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 14496776218) (lf 69826438324303) (lf 69826438324303)) (lf 3391869))) (node (node (node (lf 10000375941) (lf 9060401206) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 12885426216) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 15301640278) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007709) (lf 828755799320117260) (lf 1007709) (lf 1007709))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 9150449846254446313516) (lf 12953460881) (lf 12953460881)) (node (lf 140202833862815) (lf 1144040757645852758) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 828752502127362080) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 116554004594712) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 1035937872303685686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007335) (lf 118760007491646) (lf 15504007335) (lf 15504007335)) (node (lf 3440987) (lf 8781541996272953114686) (lf 3440987) (lf 3440987))) (node (node (lf 864779649745649808) (lf 8412580074508629049372) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 972891882211819716) (lf 8634031095177303195712) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958125) (lf 114360215797796) (lf 1958125) (lf 1958125)) (lf 9060139019))) (node (node (node (lf 614411) (lf 1144019867529101376) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 15435874344) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930389) (lf 126459138850916) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310257855) (lf 972862191839690772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 1144000075715018776) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457250336) (lf 9372063002007264231514) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391789) (lf 909828290805055524) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638229) (lf 1144034160575987736) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 1053958868151468086) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 90169885884436) (lf 61030076801099) (lf 61030076801099)) (lf 3539301)) (node (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 9150639008433912496192) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 14496956464) (lf 1007667) (lf 1007667)) (lf 125351036649479))) (node (node (node (lf 385055) (lf 15301959780) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 1026940568519524392) (lf 7449485359) (lf 7449485359)) (node (lf 104576584825608357357961242) (lf 8412697198885266473044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 118759605043220) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 105557411676184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222563482) (lf 1144008871808516140) (lf 104466222563482) (lf 104466222563482)) (node (lf 7181459523) (lf 9372063010803357253738) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 1071975469576732708) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 85767678656540) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1026943867054456886) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071986469458493610) (lf 93468555034646) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091)) (node (node (lf 94569074278532) (lf 8412697168098940895260) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750363153) (lf 1008916274136924232) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 122058944790596) (lf 2040053) (lf 2040053)) (lf 9060139048)))) (node (node (node (node (lf 1335435) (lf 94567060389932) (lf 1335435) (lf 1335435)) (node (lf 162730942472228) (lf 1053936877918584872) (lf 162730942472228) (lf 162730942472228)) (node (lf 14698569875) (lf 9150639012831959007304) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 7231817308207136849932) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957261) (lf 1144034161180262490) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 1008900880973873196) (lf 26941055115281) (lf 26941055115281)) (node (lf 69825498701915) (lf 1035947767908483158) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 972881983183503382) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 1026930672914726936) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 900825483422728246) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 118757994225696) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 118760410644548) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293649) (lf 85767678771228) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035937878814244998) (lf 116561118134336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 96767761055776) (lf 16040943847) (lf 16040943847)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 126452897726518) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1144019866924613672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098995421161226388) (lf 17046683734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007229) (lf 118759604977676) (lf 2007229) (lf 2007229))) (node (node (lf 3422740499) (lf 85764591550488) (lf 3422740499) (lf 3422740499)) (node (lf 417811) (lf 8265042159511796252716) (lf 417811) (lf 417811)) (node (lf 1008928926708908190) (lf 8486511200076538052698) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 118759605141536) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 1053958868151468056) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 704566) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 87970325725196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277151)) (node (node (lf 1008911880453079184) (lf 9371810766343270563868) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314768067) (lf 1116998268757917760) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958065) (lf 107763280150566) (lf 1958065) (lf 1958065)) (lf 9060024344))) (node (node (node (lf 1663115) (lf 981894675969933323) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 116554004594728) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159866671304) (lf 128658296356966) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204243140798) (lf 7010483405318030360596) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 46731190542357) (lf 116553870016536) (lf 46731190542357) (lf 46731190542357)) (node (lf 2031801) (lf 8265096202707324796972) (lf 2031801) (lf 2031801)) (node (lf 123710025113761) (lf 9371972933313251541088) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 1071957877390688292) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413228692) (lf 1144037459110920216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6644359235) (lf 123151745466422) (lf 6644359235) (lf 6644359235)) (node (lf 109412288176133265261609034) (lf 104463537258516) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457383)) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 119860189937736) (lf 14027448519) (lf 14027448519)) (node (lf 13651140118577370775602) (lf 13557497930) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 139647037456408))) (node (node (node (lf 1302673) (lf 15704342539) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1026943867054456872) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 9371927890719907987540) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 972886381095862292) (lf 3293453) (lf 3293453))) (node (node (lf 47830433718291) (lf 123151745204248) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581245) (lf 8634058105779951190060) (lf 1581245) (lf 1581245)) (node (lf 15369789603) (lf 10067337238) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 118759605190694) (lf 3375425) (lf 3375425))) (node (node (lf 14966595743) (lf 1035913683047612444) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 1035953265466703926) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742821) (lf 107762206408726) (lf 7315742821) (lf 7315742821)) (lf 3539315)) (node (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206735) (lf 1117002666804428872) (lf 15101206735) (lf 15101206735)) (node (lf 8523817079) (lf 14497136710) (lf 8523817079) (lf 8523817079)) (lf 1105960))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 119852807553035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 9371972895929856196636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 8634058121173113978952) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 14497218640) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 981901276059746388) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1117018059967332392) (lf 12819243183) (lf 12819243183)) (node (lf 120410617757850) (lf 8634103163766457532500) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260687) (lf 7010501420816051503126) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 12885426200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 8634085127377715462188) (lf 12684992669) (lf 12684992669)) (node (lf 59930162520101) (lf 13288562758) (lf 59930162520101) (lf 59930162520101)) (node (lf 3547567) (lf 118759605223466) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 7084324429206577840156) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 1117021358502264886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726061) (lf 122055857782806) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1053936877918584839) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 116553870131240) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531274456545771540) (lf 125358553464916) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 136905775325369) (lf 7010483400919983849484) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 1053965465221333003) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 7379562415175108132908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451415) (lf 1035951066443415638) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 828750302701420570) (lf 3326235) (lf 3326235))) (node (node (lf 10671595675) (lf 14630469656) (lf 10671595675) (lf 10671595675)) (node (lf 17114325167) (lf 1035933474257109046) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365607) (lf 891803993939427366) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359063) (lf 118760544862278) (lf 3359063) (lf 3359063))) (node (node (lf 106113677910173) (lf 1116978477548355612) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477224663142154308) (lf 126456722931776) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 17114718415) (lf 114359947362336) (lf 17114718415) (lf 17114718415)) (lf 3441023))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 1008916274136809512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 136354072559706) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 8191029990041315360788) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 10469212184) (lf 14161191059) (lf 14161191059)) (node (lf 169328146415636) (lf 116559775957036) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843297) (lf 8634103167064992415834) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 7231889378995314442276) (lf 3457321) (lf 3457321))) (node (node (lf 10478164980977407000588) (lf 128649974693912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288670369) (lf 15704342582) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711999689) (lf 12349177868) (lf 16711999689) (lf 16711999689)) (lf 3490145)) (node (node (lf 2886000675) (lf 8265042150715703230492) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 8486511185782886891584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857723101360) (lf 12349423658) (lf 130857723101360) (lf 130857723101360)) (lf 105562176487448))) (node (node (node (lf 95118293082253) (lf 1144024265575612488) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 1144030862041055272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794139) (lf 139654620758136) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 864785690750451736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685041819) (lf 9371900847131911159852) (lf 12685041819) (lf 12685041819)) (node (lf 123709555343520) (lf 9371999954911015813216) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424565) (lf 7674728330355460833316) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 1144042956669141016) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 139646433148982) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245291) (lf 14496727060) (lf 131407546245291) (lf 131407546245291)) (lf 3506539)) (node (node (lf 3020234789) (lf 8634031075386093895708) (lf 3020234789) (lf 3020234789)) (node (lf 16040714443) (lf 136352864600136) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 107764890763326) (lf 2023651) (lf 2023651)) (lf 10469212171)))) (node (node (node (node (lf 1335429) (lf 125351036780555) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 94561624227880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151171) (lf 8634085142770878251080) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 15973679214) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 119855827861590) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1144050653250650152) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 9150621005030519259220) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 10134634630) (lf 1035933474257109016) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956087) (lf 8634103141776224976940) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603340847750594596) (lf 16443490398) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457353) (lf 972886382974910512) (lf 3457353) (lf 3457353))) (node (node (lf 53328528793625) (lf 774704903586414620) (lf 53328528793625) (lf 53328528793625)) (node (lf 47834058006599) (lf 7822320312737077985344) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 108861986488346) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 109960223064118) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 125351036895272) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530437) (lf 139652204838996) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 972865489837752332) (lf 1007723) (lf 1007723))) (node (node (lf 14027202705) (lf 1117018060974129252) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862875) (lf 1053967664244621398) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 7674566195271317061658) (lf 3522845) (lf 3522845))) (node (node (lf 14698143899) (lf 15704342552) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 981894675969933366) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219142) (lf 104465953677374) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 118761215950928) (lf 3490135) (lf 3490135))) (node (node (lf 123705863938193) (lf 864776896133988380) (lf 123705863938193) (lf 123705863938193)) (node (lf 119311039013063) (lf 8043735284817523802176) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773485231) (lf 96768029491236) (lf 140203773485231) (lf 140203773485231)) (lf 9059893259))) (node (node (node (lf 106507) (lf 1008911878707740736) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 14630469672) (lf 103915728511147) (lf 103915728511147)) (node (lf 12618104419007622332438) (lf 128657893703776) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544365527102) (lf 7231817312605183361044) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 1035913683047514136) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 125355869110316) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348688) (lf 9371981937213971415130) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309867) (lf 855785095276511268) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 1026940568519524376) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194036617376) (lf 1008922871206674486) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040009) (lf 82473304375316) (lf 2040009) (lf 2040009)) (lf 3391845)) (node (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 9150611986836148224064) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 107763951239216) (lf 974899) (lf 974899)) (lf 9060401176))) (node (node (node (lf 774704907479523466) (lf 14630469643) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719403) (lf 126450683002920) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 1053958868151484500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 972868788909555732) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 1026915279751708696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819194011) (lf 1035922479141011500) (lf 12819194011) (lf 12819194011)) (node (lf 6778806339) (lf 9150639028225121796196) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 972886382169604132) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 900805692213231644) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1053962166686400566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 87970996813846) (lf 131407411765419) (lf 131407411765419)) (lf 3309935)) (node (node (lf 6778298373) (lf 1053928081825906716) (lf 6778298373) (lf 6778298373)) (node (lf 8781650092566125297862) (lf 8412670170690432434248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 111063828348996) (lf 1859763) (lf 1859763)) (lf 1116978478555529244)))) (node (node (node (node (lf 1335431) (lf 139647037456424) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 94563771711528) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 9371972920119112007752) (lf 14295916739) (lf 14295916739)) (node (lf 139654621749478) (lf 972858892767887372) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1187857) (lf 139647037456470) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 954857684640120876) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 9372062998708729348180) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 891813891356016662) (lf 3408153) (lf 3408153))) (node (node (lf 153933305790484) (lf 13422362648) (lf 153933305790484) (lf 153933305790484)) (node (lf 11732417495893667069982) (lf 9150638997438796218412) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789637) (lf 101165137092630) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 909831590682116158) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 122056126218266) (lf 69826438324271) (lf 69826438324271)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 119855827861558) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1008911876090232872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098997070630109380) (lf 15435874390) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 893021) (lf 828759097855049740) (lf 893021) (lf 893021))) (node (node (lf 3422724115) (lf 1117019160754192486) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 109962706092076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202699612367) (lf 1117021358502264918) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 981901273039798296) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 1053952271081603126) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 8781560015069509140550) (lf 3473755) (lf 3473755))) (node (node (lf 1008894837821505680) (lf 8486367050803601473564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1663051) (lf 1008911876090413120) (lf 1663051) (lf 1663051)) (node (lf 16040960209) (lf 14496858148) (lf 16040960209) (lf 16040960209)) (lf 9060401163))) (node (node (node (lf 1155211) (lf 954873081225707592) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 15704342568) (lf 103915728511141) (lf 103915728511141)) (node (lf 136903762026697) (lf 128658162139236) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203773386943) (lf 6051252713483388846100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1677893651) (lf 94560953106456) (lf 1677893651) (lf 1677893651)) (node (lf 1573049) (lf 139649520484396) (lf 1573049) (lf 1573049)) (node (lf 1585320401323032608) (lf 8486529217773582450784) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 936849888569327652) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638221) (lf 1026943867054456856) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570601027) (lf 1117009263874179126) (lf 5570601027) (lf 5570601027)) (node (lf 61030076801067) (lf 91269397528596) (lf 61030076801067) (lf 61030076801067)) (lf 3359079)) (node (node (lf 12013854883) (lf 125354795368476) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 9371999937318829768768) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 12752191550) (lf 811091) (lf 811091)) (lf 125353386082328))) (node (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1035947767908483112) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825608357357895706) (lf 8486484175180238897236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 999900282278887444) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747780) (lf 442392) (lf 116558702747780) (lf 116558702747780)) (node (lf 104466222497946) (lf 8265123224305089069100) (lf 104466222497946) (lf 104466222497946)) (node (lf 7181459491) (lf 16442884116) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 855785095410728998) (lf 3277119) (lf 3277119))) (node (node (lf 10805829787) (lf 981870486713860124) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 1035951066443415606) (lf 55531042021381) (lf 55531042021381)) (node (lf 1062978719843958954) (lf 96767089967126) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391859)) (node (node (lf 125355869642914) (lf 8634058096983858167836) (lf 125355869642914) (lf 125355869642914)) (node (lf 1513254010252492816) (lf 1026930672914841672) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007269) (lf 130855037943876) (lf 2007269) (lf 2007269)) (lf 3624206347)))) (node (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1116987273641295912) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 7305604284502109274124) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 1026943869403299936) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 1026915279751790636) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332690034719) (lf 1053962166686400598) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 972885281718435862) (lf 3195163) (lf 3195163))) (node (node (lf 10404098780955983101962) (lf 1053952271081603096) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575583) (lf 12885426230) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 134702523777060) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 999906881764573252) (lf 3424597) (lf 3424597))) (node (node (lf 87046200935750735069642768) (lf 981870486713974812) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177416278150) (lf 12885606464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718443) (lf 12349341728) (lf 17114718443) (lf 17114718443)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 136348502523958) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 13422362664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098997070629994644) (lf 123159932829786) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1941693) (lf 972886380558991372) (lf 1941693) (lf 1941693))) (node (node (lf 5570224147) (lf 774704900767711256) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 8412616112101741101100) (lf 1466531) (lf 1466531)) (node (lf 1144037465621479582) (lf 8634085152666482901082) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260711) (lf 999900283084193824) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521677) (lf 1117009263874179096) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691389089) (lf 14630469686) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 90169349013516) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 1008911880453062800) (lf 109961632350236) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941713) (lf 108862791794726) (lf 1941713) (lf 1941713)) (lf 2684551179))) (node (node (node (lf 1155085) (lf 981894679258415176) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 981901273039798312) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 136354877866086) (lf 136354476007636) (lf 136354476007636)) (node (lf 140203706269886) (lf 7231844334202947633172) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5704458261) (lf 123151745089560) (lf 5704458261) (lf 5704458261)) (node (lf 16644571321) (lf 8412670155297269645356) (lf 16644571321) (lf 16644571321)) (node (lf 123709622460577) (lf 8634112177562782056544) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 7305766427282834440228) (lf 3260721) (lf 3260721))) (node (node (lf 846764701413228684) (lf 1053967664244621336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13356277955) (lf 125351037157430) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609002) (lf 107762072190996) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 139648446742556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 123158724870216) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 13960151120) (lf 2023669) (lf 2023669)) (lf 774704900767711239))) (node (node (node (lf 1433745) (lf 16643981319) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1035951066443415592) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 999917874464931860) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 125351036895256) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548461) (lf 9150566939844758159404) (lf 1548461) (lf 1548461)) (node (lf 15772475619) (lf 16443031590) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 1053928081825529884) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1053967664244621366) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742765) (lf 108861718052886) (lf 7315742765) (lf 7315742765)) (lf 3252619)) (node (node (lf 125355869642884) (lf 9150593952646429409308) (lf 125355869642884) (lf 125355869642884)) (node (lf 15101206729) (lf 1144024264971305032) (lf 15101206729) (lf 15101206729)) (node (lf 8121147495) (lf 122059079008326) (lf 8121147495) (lf 8121147495)) (lf 327691))))) (node (node (node (node (node (lf 1106053) (lf 123154362794024) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 9150620974244193681436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 9150566955237920948296) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 122059750096976) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 1035944471588290644) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1144039658134208552) (lf 16040468655) (lf 16040468655)) (node (lf 999919527894007962) (lf 9150611997831264501844) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 7231862349700968775702) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 954868679756480536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 16443375696) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227975) (lf 999900283755282474) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1144042956669141046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941733) (lf 87971265249306) (lf 1941733) (lf 1941733)) (lf 3473785))) (node (node (node (lf 1409392645) (lf 1053936877918584843) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 5771804712) (lf 11611234467) (lf 11611234467)) (node (lf 1531270608053633044) (lf 126458065109076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16711884985) (lf 7231844329804901122060) (lf 16711884985) (lf 16711884985))) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 105564659515436) (lf 106114751783085) (lf 106114751783085)) (node (lf 105784551419033653416149022) (lf 1053965465221333078) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 7010483408616565243930) (lf 3391773) (lf 3391773))) (node (node (lf 10537361555) (lf 15033171992) (lf 10537361555) (lf 10537361555)) (node (lf 17114325151) (lf 1144019866924613686) (lf 17114325151) (lf 17114325151)) (node (lf 56631493189671) (lf 936839990213214246) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 999907981276201030) (lf 3408215) (lf 3408215))) (node (node (lf 123705863954589) (lf 7379562406379015110684) (lf 123705863954589) (lf 123705863954589)) (node (lf 180325276262470) (lf 128655746220096) (lf 180325276262470) (lf 180325276262470)) (node (lf 17114718383) (lf 14496825376) (lf 17114718383) (lf 17114718383)) (lf 3473791))) (node (node (node (lf 1237127) (lf 12885426187) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 1117002666804314152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65426780905495) (lf 139652607492186) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 6125012668180596998164) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111059) (lf 85767678558232) (lf 10403111059) (lf 10403111059)) (node (lf 20669825044) (lf 11543429164) (lf 20669825044) (lf 20669825044)) (node (lf 53332690051153) (lf 9150612001129799385178) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411))) (node (node (lf 10478164982626875768844) (lf 136347495612440) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118384) (lf 16643981366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2040037) (lf 108861046964236) (lf 2040037) (lf 2040037)) (lf 3514795)) (node (node (lf 3422871587) (lf 8412616103305648078876) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 107763548586026) (lf 1007735) (lf 1007735)) (lf 109960223064088))) (node (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 119852807929896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52233044189267) (lf 981901273039814740) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 900814488306286616) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684976283) (lf 981879282807259180) (lf 12684976283) (lf 12684976283)) (node (lf 1859683) (lf 9372063005305799114848) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 972885282657959972) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 1144050653250650136) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1008926169741606966) (lf 15235342531) (lf 15235342531)) (node (lf 130307900137643) (lf 122055723565076) (lf 130307900137643) (lf 130307900137643)) (lf 3211631)) (node (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972615) (lf 139651399532616) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 108864402407486) (lf 2023635) (lf 2023635)) (lf 954848891969896476)))) (node (node (node (node (lf 1597573) (lf 126452897726504) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 864785690750451752) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839151123) (lf 9371954905720602493000) (lf 5839151123) (lf 5839151123)) (node (lf 17114800375) (lf 828743704692031500) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 123154362794070) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 864785690750533676) (lf 12819226791) (lf 12819226791)) (node (lf 6510321749) (lf 9371981933915436531796) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543))) (node (node (lf 10604437638) (lf 1053947873035026456) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956079) (lf 9150611975841031946284) (lf 69823350956079) (lf 69823350956079)) (node (lf 1603336999258325028) (lf 1103472078591655956) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 1071975470382039088) (lf 3490121) (lf 3490121))) (node (node (lf 53330676293663) (lf 8043555121041219354652) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630151028807) (lf 900825484362317888) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324327) (lf 111061009776666) (lf 69826438324327) (lf 69826438324327)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 1105974) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 126450682740776) (lf 15771984035) (lf 15771984035)) (node (lf 119311307530389) (lf 14630469718) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 828752500785184780) (lf 1007707) (lf 1007707))) (node (node (lf 936845490254913676) (lf 1117018059967332363) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12953460909) (lf 8486367059599694495788) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195679) (lf 1117018059967332438) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 972865490777276442) (lf 3178785) (lf 3178785))) (node (node (lf 14698111123) (lf 16643981336) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 1008916274136809526) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 108864000188486) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 122060287705182) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454621) (lf 8043645193033766928412) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 8265096213702441074752) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203773452463) (lf 12349374500) (lf 140203773452463) (lf 140203773452463)) (lf 85770966892555))) (node (node (node (lf 221195) (lf 1035933476472012864) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 15033172008) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248573974) (lf 136354475212896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310388959) (lf 7305604288900155785236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 1053928081825431576) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 126455380754476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457348640) (lf 9150639022727563657306) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326251) (lf 882806693040783396) (lf 3326251) (lf 3326251))) (node (node (lf 103914386186381) (lf 1035947767908483096) (lf 103914386186381) (lf 103914386186381)) (node (lf 869298094524989600) (lf 1026937269984591926) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 136354878750920) (lf 84672327663636) (lf 136354878750920) (lf 136354878750920)) (lf 3424613)) (node (node (lf 12013838499) (lf 10469687324) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 8634112159970596012096) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 108863462883376) (lf 1007715) (lf 1007715)) (lf 119855827861528))) (node (node (node (lf 774704907278172292) (lf 15033491552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719399) (lf 136347495612456) (lf 3288719399) (lf 3288719399)) (node (lf 50033349713947) (lf 1117009263874195540) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 972874286467776532) (lf 3514795) (lf 3514795))) (node (node (lf 116558702747794) (lf 1035922479140667416) (lf 116558702747794) (lf 116558702747794)) (node (lf 12013887643) (lf 1053936877918928940) (lf 12013887643) (lf 12013887643)) (node (lf 6778806307) (lf 9371999957110039068772) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 8191246171619522560036) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 10469310492) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1117012562409111606) (lf 1613893) (lf 1613893)) (node (lf 1071986469458690250) (lf 90170020102166) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342703)) (node (node (lf 125905692565667) (lf 1116978477548617756) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 8634031099575349706824) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 114362363281476) (lf 1728691) (lf 1728691)) (lf 94567060045864)))) (node (node (node (node (lf 1597575) (lf 900814492534374444) (lf 1597575) (lf 1597575)) (node (lf 1333091880732508196) (lf 981879282806915112) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 9150620998433449492552) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 828747003226963980) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 1035947770123173978) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 94563771793452) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690034775) (lf 1008926169741606998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424537) (lf 118759605059606) (lf 3424537) (lf 3424537))) (node (node (lf 153933775577110) (lf 109956934729752) (lf 153933775577110) (lf 153933775577110)) (node (lf 11732696719620923834398) (lf 9371999926323713490988) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789605) (lf 118757323137046) (lf 15369789605) (lf 15369789605)) (node (lf 3277139) (lf 118760007991358) (lf 3277139) (lf 3277139))) (node (node (lf 53328528744465) (lf 864776894657511452) (lf 53328528744465) (lf 53328528744465)) (node (lf 927851487757353094) (lf 8633977051981774651456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503516619794991923246) (lf 90170691190816) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441021))) (node (node (node (lf 13221601413) (lf 123154362794038) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1026926274868150312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070630109332) (lf 15704342614) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 208915397443676) (lf 909828289194442764) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5570207763) (lf 1144040758250029158) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 900814489246040108) (lf 1466419) (lf 1466419)) (node (lf 140202699612319) (lf 1144050653250650198) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326241) (lf 909828290536620064) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 1026937269984591896) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 1117002666804314166) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040911015) (lf 82472767504396) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 8781650087062056714310) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453079196) (lf 8633941003393546321948) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175256455500754599946) (lf 1026926274868330560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960177) (lf 122056797306916) (lf 16040960177) (lf 16040960177)) (lf 126452897726475))) (node (node (node (lf 1269899) (lf 109960223178824) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 16643981352) (lf 103915728511117) (lf 103915728511117)) (node (lf 136904298930377) (lf 136354743648356) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204243271902) (lf 6125039689778361270292) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5704425491) (lf 105557411561496) (lf 5704425491) (lf 5704425491)) (node (lf 16644571321) (lf 954857684774584364) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179345) (lf 8634103170363527299168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 118759605174308) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 1035951066443415576) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1144030862041055286) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 96766955749396) (lf 61030076604459) (lf 61030076604459)) (lf 3408231)) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 116561655005256) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 13154844740) (lf 811059) (lf 811059)) (lf 126452897726488))) (node (node (node (lf 1187979) (lf 15435874315) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1053962166686400552) (lf 4228243499) (lf 4228243499)) (node (lf 104576584816600607743361050) (lf 8634058127770183745620) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 972881983049285652) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 5771804696) (lf 1237015) (lf 1237015)) (node (lf 103366039781530) (lf 8412697176895033917484) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772459235) (lf 9933119508) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 891813892429758502) (lf 3309887) (lf 3309887))) (node (node (lf 10805829783) (lf 1008892084880736284) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 1053965465221333046) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071985919098699946) (lf 12349259798) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627)) (node (node (lf 1026915284114751620) (lf 9150566931048665137180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1513262256791076880) (lf 1035937872303800392) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007253) (lf 111063962566726) (lf 2007253) (lf 2007253)) (lf 105562176487464)))) (node (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1144008871808172072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132995625029) (lf 14227783764) (lf 51132995625029) (lf 51132995625029)) (node (lf 3080313) (lf 7674539165976971395084) (lf 3080313) (lf 3080313))) (node (node (lf 5436088337) (lf 1026943867054456843) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 1053936877918666796) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332690001999) (lf 1117012562409111638) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 972886381230080022) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 1117002666804314136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341567) (lf 105558888153142) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 101166076616740) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 1071964475802632260) (lf 3473749) (lf 3473749))) (node (node (lf 87046201075363972919820304) (lf 1008892084880850972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 119859653066816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 107762877497376) (lf 16040943823) (lf 16040943823)) (lf 3359103))) (node (node (node (lf 1105927) (lf 136348770959414) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 954873077803057192) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641470535) (lf 125358956118106) (lf 52232641470535) (lf 52232641470535)) (node (lf 16376496316) (lf 5903633724897170210836) (lf 16376496316) (lf 16376496316))) (node (node (lf 10134659219) (lf 85765531074584) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 8486403088396713525292) (lf 1466515) (lf 1466515)) (node (lf 9371954918371161129118) (lf 9150593986731289870426) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 972886381901168672) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 1144030862041055256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171377) (lf 15033172022) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999717) (lf 91268860657676) (lf 16711999717) (lf 16711999717)) (lf 3375457)) (node (node (lf 1335331) (lf 7822320292945868685340) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 8412697187890150195264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941681) (lf 114360350015526) (lf 1941681) (lf 1941681)) (lf 94560952975371))) (node (node (node (lf 80999653353768227677749252) (lf 1008916276754251848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1008922871206674472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136354006204616) (lf 139653412798566) (lf 136354006204616) (lf 136354006204616)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 1946329093) (lf 125351036780568) (lf 1946329093) (lf 1946329093)) (node (lf 16644571321) (lf 8486457131592242069548) (lf 16644571321) (lf 16644571321)) (node (lf 123709958062288) (lf 9150621011627589025888) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309873) (lf 972881984123027492) (lf 3309873) (lf 3309873))) (node (node (lf 846763051944411276) (lf 1144039658134208536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 126450683002934) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261412394) (lf 108861583835156) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391851)) (node (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 125357748158536) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 1769656) (lf 2007267) (lf 2007267)) (lf 85770967105564))) (node (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1117015860944044072) (lf 7449600047) (lf 7449600047)) (node (lf 122060489244874) (lf 8634085149367948017748) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162383) (lf 828750302432985110) (lf 3162383) (lf 3162383))) (node (node (lf 47830836387863) (lf 126450682740760) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548445) (lf 9371927868729675431980) (lf 1548445) (lf 1548445)) (node (lf 15772442819) (lf 2007224) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 972886382303821862) (lf 3440961) (lf 3440961))) (node (node (lf 12819095707) (lf 1116978477548240924) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404162) (lf 1117018059967332406) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693613) (lf 111060741341206) (lf 7315693613) (lf 7315693613)) (lf 3375481)) (node (node (lf 30239321546787) (lf 8486529180390187106332) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399313) (lf 8265123239698251857992) (lf 14027399313) (lf 14027399313)) (node (lf 8121147479) (lf 130855172161606) (lf 8121147479) (lf 8121147479)) (lf 116553870016523))))))
set_option maxRecDepth 524288 in
private def p29868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199400246638cc60012330c6610009082e024820aa05318bc814464b8c56192a7c7c0591f1d3e1e02c8f869eeb00e47ba43bd80b60ef2037c05500dd0efe02d83be8787016c1e1420f8092083a106c0490419084602482108463016411844378bee10da1ccc04b0731019e02a806680db0154036410b808e042a290c5f50a4110f62fb843c887317dc21c44358bee10d221dc5f7087518a62f98628819f015c067413180ae04c21cdc04b07350e76025839c9ebf0d8c7af42138092084a836c6e70dab1dc436a506b86020982834c177021d01a602a80a300d11c4e38983f6a0cf05ec26c81b4873f012c1cf50658c4e1182831c4d902f61302830cf690981417e2ce865ca0bb1284573505b809a026411d802900bd416605881110209415e0108386815b015c0c080aca0ab07a47a5446f8c0e3d32235c46f08d63d32342c3dd0b8901d63428074815b02b4829c3dd01253fe67fc8062a0a304cc0d943c180b60f02827ccd1197a128464e47118f1e1c42158c2b10125413605481b48dbf01d436f8106878b016c1e2504782da013c823504b87ba130a824c3eb0985411e05c82cb021141162a98f4c8d0f18347a643c187b20f0233fc0750d0e1cf43b685988cbf01d432f867e9fcb3f9403a504380b60f941e046898d1201d218cc645063141062198462a07f01ec0408068a07b19fc03a41fd83fa081a3bac7950eea176a81dc03901d540e6157834a8deb1dac37a469f8d221a7a7f7c00500ea3fbc33046cd8e7a1b3281bc0bf20690436023810ca06b011c0c2810a8d4705b402786a28e13011c05f8708a06707341325031808e1c260bb810a8def1be438446a3862a047437b873d0d453fe67fc8074a05f07340f946818d0201d2816c61705b540ae30b82dea0531224205849708e5087e028821ea04f404410b86c50f0d409614c8334a04714f40fc50218c4e0b7a33ec7150df219f21cbc04b07b60d741cb501f8d9a1cf433d493b8f061bfa467c8cf01b203744f248cf92760384467420b8506082a80ec61b203718dc3c087950f25406637386c58ee21b1280bc047017e043280ac409091619ba809cf83099d40462fd861a8e631e54398500f9f0208541604fcd9f9a133a3c1c7850f0540363438074a0170ff427250098e5a1d1c3d4471b8f2a1c6a803c111058540160d7834a8c971814250864a8cd719ac31b479f8f421e7c7e9500388123d32363c78d0d8d1aee3be86ba8307060c087c047021d042602080750dbe0422800c0ab09ba06ea7ffc05b07811b6e16086779fa2186a035c05500d50a8e33b86db05453ff63c786768db31b641514f4d8bb618dc7a687728ce719cc3254fe78a1a176c7f3874a8d931e3c3644ffb835e0d3a7fcc67f0f1a19d2341c68300e91c1e3be8706853f017c14f86770db71e3c36d4ff780b60f6404946938d2601d2348c77d0d211b7e348877d0d051a4e3428693020919a633486de9feb0a3c7f9c04904151a863b586a09fe30154034469d8f1e1a727f7c78f0d013fb6357819c9fcb3f943434feb80f60ad27f4c6b10d171e3c3454fe78f421dca7f2c2050d7f19a435f4fe38f461d7e3ca875e83fb1afc03a86690d0d07d60fa800d03f93f8614f86d980ea1b643c6867e9fbf3d1430c4fdd80960d741cd4fdb801e008c0f946738f3e19cc3c8c7910c6d3d1e2fd8f468de7168c32c46718ce21bca7ecc1d503ae17c2748c2031d2119be21287210c3a19bc3c44fd78922064c2674fd58bfa18627e9c5fb1f693f463c086e38f2a1b8a7e7c7810c393f363a1866d8cda1e0c30c4fcb8f0619b437f832e9f930a54197465f8cbe1c4c1fa4fc78c120e442244fc5812213027e1c1cd1f8300d40fb4fbf8c0e192a7dec19906611bee37d86ed8f421bb27ddc5810c7d3ee638d87950e813ede0ca83309f6b18ac32546e58dca0cc433686fe9f671e7c3d086e09f630b0c7b0c6371ec21b927d7c10105a13eb615c8fab84060b3a3bbc7770bb51c763c2871c9f53183c32c4fa789623e427d2c10102251a6633786989f470cf431384e49f431c64397c7a10e5d3e7e05482b49f3b06bc2724f9b8cda1bc41684f998e321c963d087249f2f0bcc17a82bd04613e563c286e49f270d2c7c8c2b30556024a280c01f004214027c7c1db051a08c27c6c60d1f1704042254f89860618fa7c3c28904613e1630c84cd1f071e0c3c287429f03181c18682ce9eff101c2114f7d801600841c04f7b80760e227bcc2f305ee01640e6828b04613dde18f82f29eeb030c0754f5586c63d527b9c05b07c20d8c1e24f7181d6007c0fc4f6f85fa0bda7b6c07b00fe12ea7b5c3010c7d3da603f808f03693d9e02583968d271dac3494f65810a022c0124f638c6e1d3c7b0c7850f2d07460e781d10be13d7e02583e1072d3d7630784b89eb70fac0494f5982f612ea39cc78d0e7106f603c8087037106de0de807b036d3d5e2f9860f0c513d5602d83e1077912f602d835f1ea912e625e808f09713d561ec83bc9ea718dc19787930f2a1bf2335c7970cda1b943c9866b0f023cea7a8c3050c7d3d3e31b872f1e9b1e843c84f4b8c3614347a4c7810e9b1e543a64f478c3619247a2c77f1e871e843cf4f418bfe1872067c0cf02613cfe300861c9e7b105420b80249e7718742e682c08427074c14482129e7312243178497081611c21d2c3910749) (ReplayFast.packedGroup 6 0x1b9a72dc30100aa01641578e5aa31f0ae406c82c2a31b0ae416151858606015402b9184a317034c0af473d8e7a40320a2c1450c6d4626275850ca30f016c02b84ad090546160d7815ca30710242124f9b80b6015c7cd51818c1a3eba8bfc42522fb0b0c8bdc6eb0e45426602a805702b93e6e20984849cb716241324e1980b6016484c4e119c223862712c60122f538467088e5b02723892753cf9b0f49386670c8ea6a2f70b44338c61d0ce21e2a8bcc49b08e5387e09d81351c3d45de20490fba1f61dca88ed11d0845392e2ce85c49c33392c09d8e189c2304d409b8e109c5b04e471642418dc61d1c12082c683b307640ed85f0a2eb17c40ed82f6a2e71e641828ff0a2e302a41a282b4849f0294127806aa2df180c324516d815245ae0bc8092a2d3120425e5167815245960bd8092a2c70fa41ce51618b0215ba8afc3310dfa1bfc37187831e751e7e3cf877ea2bb13ac7a5515b9e92186a8acc4eb0a21455e8a5809300ae0bda8aad01b1e7d454e1de8576a2a30b54314501f846e407a8a7c03901e1407e02f901f043d05ae0b580b90239018e0148062a29b1d143c9514b80b20a2c04951498b1201aa36fc0410dbd1a7e0b5811d0d3e041a151c1c30472087a031c23b0546018a0bec17d018e042a895c3e12255451e2ae9145860e087417851438b92191a8a0c63d02b61364240513f9f2a1bfa7a2cf451f693bd61018ef4a27b13a4286513b880e109207ac40701e93f9e2748fe6a273133c89bc7450f5103d632584250e3a1e92077c0f5001603ba89ac3070c9544ce1458328a26312ac1df512f882610d2896c453223144ae1b18398828b1ab40a25129858a175c28851278b0e18fa892c5f322470c141c4c5890c7d0dfe1bf800f0711448615c911f8dd60b0288ec7210f25403e15c830d201e0cba88dc489099d44662098436a22f15ec86a5115882610ea889c12b02bd44460ef82c0a21f1e443ae855ea21b1284267510b85720c3416851098ef21d8c2b046d18eba1b42883c5d9058544161148f6ea20713dc2b751018bc618fa87fc30705e543f6095848088eb126c23a50fb8e3a109287cd0f90585432e24890caa1f3173430e50f7882611fa158c2a9056143d617e863ea1e743c432e50bf891642fa878c5a70b4a024c874840109c543be2d38092a1db1874875c93b066143a60d681a70125439e0708144a1cb0c1c19850e3845215c2870c6370b8e187286fc22905e1437618f90d6a1b70abc2e250d9860e435e2ce8658a1ab014c02890c0a1a71e0c3b050d18cda1aa2867c1890695433632982f2a197013c02690c9832a050a863d029218b19b439950c387ba100404950c189d6158285fc40908ed42f602a80a301250eae00581f286bb0d741d58f66a17700dc7f850b9807207e2829c17b0156414a85bc5f503f142d627e856ea167015c25884ad0126004c098447b88f6033a082c16f05960412858c03700d50d9e2db863e84af095c31f436586ce0d942f850af868618fa856c3db073142ae2d28656a1533d8416250a78ee2429600f80eaa1470cfc31f50a18b7e18fa84fc54705bd1bee37d832ea13b00cc03545ab8b56195a841c5812105426e2c090998b3a15ca84bc08d036542562e0863ea1270244201509182f206ca847c31d01253d6e0c38f5aa11b167c049508b807a0e02844c10b00423d9a843c0611ffa1ac27adc2931eb542161f3839ca10713dc2ba50818b0215d283fc3e71ecd41f67a78f38a0f7101c7b850798706008c0fc507787b63d9a83ac2c10dc61bf419750738b7a18fa12dc25d04b618fa838c1fb20df008c1c150598be618fa7f6c7051fd9411e00a81f2a07b00d47f84ff983a207ea7dfc3e906ba0e627b8c6670dc1098e381863684bf098c31e825e9e8f195414983288f43028c035472d803e07ea38bc72d0e2d1e7601a879b814e3fc23ccc0a700d51e5e2c282648f2b18dc381833082ab055431f429f84de085404c802904760a7a3c7c0ab08051e361d0906480d300cc0a88068853f013414f4785809a3fe20fec04303f919ce31586728efb09ec823477b80723dc23bbc16520b11dc601c81f28edf18ac7a3476d8c563efa2b1c62d0ac5157e316855e8ac318b42b0455d8c5a15722adc62d0ab511d6317847488e318bc238411d809e0472102c0430409018e026806284430144110411f809e047a090c04f0241017e026805e872b01141ca4393808a0e4a104c0430411081e0218206820f01040834105808204121dbc053076d018602680608c8f18ac32344778c5e11da239c62f08e5192631586488c9b18ac326476b8f0a1dda3acc7850eb11ca63c287288de31e1437846978f0a1a5a3a7c7850e9d1d1e3ca877a8da71e5436946a78f2a1a9a331c77d0cc51a363be868c8e0b1e3481e47038e0a1c0a375c7050dd51b5e38286d68d5b1c14356469b8e0a1a6a3a2c7470e891cde3a387368e5b1d1c39647218e8e1c82387c7470e1d1aae3a386aa8ec71dc43b1475b8ee21d6a386c7710e191d463b887508ccf1e84333475d8f421d723aac7a10ea91be637c876e8e2b1be438a473d8e7a1db2208c76b08211cee3b5873a8d6b1dac35a46618f1e198231bc79d0c6d1e4e3cd86368ef71e4c31b47798f3218da3b9c7970c6d176e3bd85da8e2f1de42ed46678ee6176a208c7170821001633380048ccb)) (q (ReplayFast.packedGroup 6 0x228c2bd850a80e30e840458079098a485c03884031ac501c626292170742012c03891db1bf1134e00980070c7e0c0c07544bf8406204210cc6e70d8a0862038d21700e20e840098007002a476c6838db301d607e43b8851b1ea10f462018e04875313ac2bd850c80e3485c314807109a61d0c3c186970232187c3ec40718742022c03c840300e10e3e1d4870f0f110a6e3f6819510a101c690b8e05242e381c6ee8d07074218a48208def06a200c414d80711ba203e62df863f067e0b7a038c0471b0205940248dbf0382342410a809d00e203e214dc04d009e1eb46a48d91032605343d740f984de00fc340900d23ae198435f852b0a4e02ec05e82050cce03e43bf86190fb101c60248dbf04de011c6c081650116021c01f807107aa0e3c1e88e09040e380435c86bd0cc21bd405c8d9108fa0a6c25f523183be0b1a917c4e90a1542e628e90b8a45b1b8c1634fc7810e01e40dd415782ae019a755c51d1f8d38a600b8007224e0e0a70ece1d1d5604e47144e1d827604d470e52298bb2173422451278bea449a90dc5fb0c8d485e02583f1243a37ea904c33d03750fc61d183a107e2486c6f84fe58116005c90b47b786ae0eda1f8c3a10c5248b422c8017000e0e8491683850a3a14f41f883f30c52382c6da87b72411221e044808724511ede0248dc1008e360c32092131fca195490588870f6e22cc33f861f02ca1e243a287d69fcb01246e081c1008e360c01f8deb0cb205bc165827b0b76374c10a87b11fc948b61d092210c52022c04385f7243a382c6ef84bb223248b431f467f8092370401f8e0d241609f433f522d8026001c915d22701d5484e0248dc1008e360c32786130ca6482c9098deaa4530cdc194522786060b62912c78124471b8c160487590d60e4443a4d3b9a76354469a81371a9d34ee9118d3b0272361a911c13b026a34e2910c017000e487e28c8382a43b0e8490dc62908c148660438079037647fa90bc581077d48563da86dea42309f41378de30b76372a903c74d0e4d47c638d87410faf123c26747d585fe47c2314c6290c4e03f4314804b000e00543eb84550a82151c3dd91e30faa07e40f48ed0a3bb0c04157834e8faf03f48ee854500921f5c6dc51dd81fa1f1c00b800723ba48446eb51dda3ba012c1d18dd89fdf012c6af83a31ab903f63148627009236e431480fd08aa481c4168fef10ad481e31486270096481c7f785411076468e1c88dd89fdf04043148627008e35da07ed1a30c5103e607e80f91fdd484e165883aa3db07e48efc58b0c7d217e2a287d68c5347b404380791c1618a48ef81bb1b4e153442f51df808e360c3f980491b82011c6c18007002a477c0fc8db5042a374c19d8deb059607a441c51ed8092011c00380151c1618a490491ed1b0637043f9854703f236d410a8dd3067616ec7d451ed8742012c6fd91ed0a82478a8f6c08700f206ec6d3804b1bf647b41c892130a822282909c1990a82213a83ac2b920e948462a38384a41f3dc416051df8a7e152c8ef520d842a374a8c8d1910581482e0258e0d0a5237ea904c08b010e13028f2c5c31ba547768f2804923ba3702900c08b010e4802407c215101d47768f28047000e00546c18e050fe6170c6e9821523ba36d23ebc7bb0fae1f02903c8011066080c2a08890a40b153442b5203912220cc10188008c53022c04386292403183c26051ff9b3a356402391fd822235da8fdc013000e03c28fcc08700f206ec18181b49f33123c7cc51f781ba220a8fac04b1e4d47ce186876d065e1eae38187aaa3e304ac0ad51ef8dc60b0a42fc85f0f8e066442251ed911e066442551e58c4e47923ebc2030fad47ae1838fa8a3d30c7c8f3c2fb06951f2e8e187ca904307940f48820a3cb15340458079080637728f1c7d70f8e0e443e647f38f76200408087f2a3c301246dc51df905a080c4304f1987220dcc78c4fc7800e00540fc472b8e1a1caa38bc6090e2e3f1a8eec54703f1476e045807908053e6620391d91f323e328ecc0dd2275475e13781fca3ab17ac2f781dca3a70bf4179501f801e005c00e80231e7a10e239ec3e907311b3e1af83bc824311b4090431982e609fc18c426d84da407a360c04102e2403218bc33d06820bc214dc6410caa37a419683168443011429480530aae071411082070e7a1b02110c29b04421b3c39ec6f90b2d0a6e14d873d0b2d47461be80390a41473e875861ea39b0f942b4836b077d472e3bc87630ab5472617d82f2a38f471c46580dd13c1471e06c80e1126d471680583828f971ee407087caa387036406e87e6901707ac0f2880aa3831e043a6850aa37f16cc7d451bd85f618fa8ddc5a30c26195a894c3732252109c2ea85d90a22464416151298e3e1c8c3a886eb225146e61b991b789d6142a8bfc5cb0b9a45fa802c63d200946d60bc914a81eb123c07a509d8c7a057484e815aa36713dc1128570a363122424d8470a0af002c82b51af861a0cc28d6c03700dd46ae3b98f950581134624a84d0a353182c2788f4c8de7184c3794e33847638ca8d3c0d3084946960808e98a29b453426751a38a9a116a8d0cf4f2051467e2ff901c9c33160470c401980aa00640048057233b03c40af4e4989761972707ce591c9204dc707519b8cee0b0a8ccc0550012016400d919783f2099a8cac6011e95464e28691918ea2) (ReplayFast.packedGroup 6 0x12c1d090651bf500061d0808b00f2000420183b7009601c4102cdd91bae0e8c6ee41578096054e6cf8da507463682038c2050f1a00061db82050002012c023803f098a1c1c0ab87ed19ea01c46d08d7d1abe13740a981711bf201a41e68d47009a026c2df8dcf04de1c4a038ccf5008e01c46ae8d7b1b3e05c426e8153114637ba038c35109ba01c42e18d9a80e3011c1a884dd1ada11146a88cf5072a18fc407807110350e5624a8cfc86a30d441d183d319ea00fc6838d091b4a05c4222815300d235242df8dd11a1a1bdc1ca85290b663822686c04d04de026434447ed82ae0edc102804b1bb2375c6ce83a309ba37720abc707076e0004025816902ae33fc6ec8dd707a60e8c1a88ddd0fda34340e38d449a1b00fc026809724221a22448c2ed1b151fb60258dd9008e35dc22283d30dee0e5429485b91bc5055e000804b19ea22446af87ed0312125483984e280e301c40ab4891800212540c48cfd112134260238d7b07463602448c20519ea0004448863e9a0f3fbc6b14cf58026001c2fb80f119e933f62de84e2915b011c67c8d7b074641cc6c04891808e22b46a688910c4e489a456c8ad0c7618f400380150c4e07cc7b582de915b111424a818909c601e400391730312138c40d85c30fda355a40dc8ad05fa206a456c2ff1122354c11d8d348e0f0edc02580490026001c6de8d551b760e8c6df8707009233f483948918026001c075415382a618fa407c627002a0b7c7b587708cef1e1c30f4443888a1f321dbc205076e189c1d08461000e005c1c084330886000424a80471a9a111433b880f09c52076023816902e235b212bc08900f2428c12b82b4901f06243e6889302321a6c3c5861e8f3f1c541fb4443840a110c0258d5e8d83021c00986bf85fe04c2269c6eb058d103e26e91da876f08142218d58840b000424a8049008e0054269840f1bbe35941ad83d31ba638146c18dc1014209bc1d184451be21ed485c86c11b6a1afc0e08215040a0b2c6f584df010e01e490483b6881f103c37cc3a123b5103e0008d65092a1be420790728df3054c2704677809235540258d5f002e001c2dc83831ad214f433b44d39aca000424a84d30df2137c0a983b706b51be624a83a1011601e40a984e1080519de294889089a7342c85043b7808e369c7028d830996111444740718026001c18280ea8007487c31f4001800201c4001804b076e37ec1d08e050746134c6f845518f3e4042269c4e51c52054e009800702a603aa1dbc07100060004705808b09b6021c0258049008e00fc00b8dfb1a16360c6e08da702ca071c6a5804d012e134c6f883510b8616e46e9920b1c1a09bc1ea86810d1219fc38886f90c82165c2a884c3077e11941db8e0289a70e840248dc1002e001c00a83832172170c2dc853d1b6a374c905880e83fb07840fe41c780f2001c0e3415780f2001c0ab4385842a475a110c677231902f600b80070bee17d41c2400180e2000c00084d71bc2343481085bd09a500060018001017a381c1d184431be502f6001807100020e8426c80bd07460882389c7050e25088640e82210886375a40ec049088636ea110c221081e004c003863f0c4e48aa110c3cb008e20746bd8d9f02ca0882451c3cb0443228c6e382750b663f942df8df51bda08846e648a3811200542c485810461207621983d0881f004c003840e8fdb004c0038706881f17dc07840bd808e36043e4886b020220ba000c04b1bf202f4000804b1bb2189c0238d7d081e1f64387c1011079103e2ff86190efe1c94224840b0f9e040441a40bd8002012c6ec86271bfa01246de80471afa022c04388330596379c261831f05b102ee24591828003012c6ec862700e237f426c8da1013e011c6be8165009236f4682803f095a1c3c2078893112a17ec80887810efe3d0c7da864704f60b2c1e781090d06000405d80bd0d761dd42928208881f012c0238d7d009236f46ec80711bfa13646d08165013e189c256840f020220f402580471afa01246de8dd900e237f426c8da102ca027c31384ad081e17fc30c87810efe1b8c39292290096011c8038d7c8e1f012c029804f1bee11f46c6440f807e1eb43ec87cd0fb617fc808877f1e861c947da8647089209ec16583cf081e1a4a383c2ff01d5110e21991fa87a3005c003838080e3487422180710c52229c0458087008e382c6c183d10e0e228444784c1088e484c30c804b00921e043a686bd0b4614ea383c391111d0f461d0808b00f237c41d183d08a570c1440e4443a43a0d6e0258dfa86b3173416141c98f021b8c8c640038096000c6af41c7a2e641ca001cd6700e20e84001862908c23592001c0491aaa011c6a68d59011600fc3f68d5102ca359426b8d631fde0f2c1d1809f0c4e000c1c88443088e071c1ac81c900a6013c6b08d4f08fa1b3a1acc0491aaa09f41378d690b76355a0e4c16500ea403435a86bf06b1071e6b28d590c4e33dc0248d55038207240e38d530e961dfc28e850f0c3222b21acc1650412040416e832b0341071e0e481c70ccd000e67b80491aaa011c6a6803f0f6a224c1ac835b04f60b2c34181090e0e000c05d80bd072a14ac293889c86b71c3c6b443598a5209f43418707072a000c1ad835902120b34164889d8c32199c3bf47ed89b23592387cd5b0ede195444a46bd86de139c28a84fd113a))) (q (q (ReplayFast.packedGroup 6 0x11b46bf4121808e01246b8803f0b8635d413786811ffa0e9c02f8d6f0466048207cc3a10c7a488445640bd8206011c0388d09017a3aac6b740bd808e040c6c083a101fa01c468480bd0c4e000407c8d7501420f2c0248d71007e00b40e082150f7620443d8880104de0e441c585ff23ae081c30c86b90efe1e2433087250d3202dc08b81690895040e1ad8103000203f403880d307e204440ab878c872b0e8c70341578c4e0e8422f85f70876104c1ca815709b211041d183f31be5110626c8e0707e7111443543958116005c26e84d71b52111444683950c7e1b046c3846d077a368a1f8c10301fa0fc431387d887e30d6c08180710002034c1d0804b0092185c3e691e308be1114223843b0c32179c2f5877f0a763d0c2c686470b461f6a1e8c48b0812108a1c6cfdf0c8d0e160e0838486b701c41d08017000e0e0c29e8874859b3f2c30f427d8f3e1ada13ac47d026106e60b2809d0dbd06760f985208297013c0268051020e34e41738d40820f01e40039172820b04ec09a8e20820701c40828103071a1f32081c1050002040c3d68da7009237040388107059637ac0a58da71c0a071c27287d0829705940248dc10162022c043803f0b86374c137809d00ea1b7c35a84451c16052c2dc84c10c8219fa0a5c089010e01e426281a1033a0cac0998135065242cc6c941078f5a0594058803f04fa1a4c04f809d23ca3812081c103020a1f02081c08701fa00040588105020e381403883cb04ea02240248dc1059637ac194810307420e8c6f884df24263d1c069804b23c614ec1e885eb086d040e07e8071020e09f400080b1020a38141e582750116021c03c803f037204cc0a582cd020601d436f86a1088a382c0b58f590256364a081c1071c0a0d6c0b88103242e223a1adc0fd00e2041c7028001016204141e58275059a0d6c04380790372052c17f827d0312342c0248dc1007e1a4c0b892170c52213445390a1100e374c10a915e84fb01246e0826f04fa374c2dd8e0c86b7021c03c82750372052c0248dc1007e09ec165816f0d260b361f9886e829701340278d4b0296364a13ac0491b8200fc1a2833d1ba637ac13780a1059605bc2204107820a01c41d0808b00f2100c26d84431c150416038800101a60e8404380790222369c0828df10746381408381bb09b610f4705844523ed041e06991db087a0d6a082c3a1000203f40888da71a16005c00381050682000a082c3a1000204446d3808700f206cc17f92211a1618fa07ecddf008e35dc00080d3020a47fc03883a110d611146f084d901fa1182082c3a10002011c6bb80b10e0e377403883cb0746375c13a8171088a0b346e581050d1e1a2c0838cff010e01e400b800707020e0c20e85190a3a42bc6d7802d20a20392166c0471aee01246dc826f0142485213ac10700e21c1c6ee83a31bae377c6f084d907e220dc31488a71bc2011c6bb80491b72012c16582cd1baa154430c88a90f021954329874d1bc614a445086bd0a75041608380710e0e37741d18dd71bbe00040238d77016201246dc804b020a375435d8de109b20fc431488a70aa222a432a86531bc614a4450853b0d7a1d4441b8787059a1862083c7071bba01c41e58001008e35dc05880491b7202240438079007e36743d68165013e071c3e882750d2204143bb81071baa11146f0870b00ea1ad40d0819d065604cc09a83292166362a385c0491b7208043dd4275808e35dc0b280491b7200fc3598683033a09ec13a81351baa22446e247078742022c03c8403008e35dc03887cd1bbe111426b8de08d7705c422281068a4b0bfc31f44418f661a4a1d3c23b00bd0d6e0d787ca859301e4003806a838f1314164414f85921faa033c079000e053c17e80668243001c8234109811201e485182b480e3012c00080471a0637646be80b1024204246d0811102ca041c34886b300e20d6c6fc83a7012e071a1d3c4c50096011c6be81650222340c0ce813b038f071c6a3435b898a012c0238d7d02ca02c408881070d221acc03c8007013e1c1a164c4cb242d082609d809700c104260258dfb008e35f405883a1011601e41648109080637e2084cfc70096011c6be833d1bce05bc0248dbd068a373c13782cb041202841ad81090efa01346c6814b1a8d0d6e8fc804b1a060f246fb83199fca18fa164c04b1bf6011c6be8627016208240d782de841301240258dbd008e35f4043807920ce06cc0da8dfd068a0cf426e81711b9e379c6fc826f01420b2c1e687b5021104860258dfb00960b246fc80710002011c6be80b11bb2340c3e48101022203fc6d084d91bfa189c1ad863f0b120f34024804b1b7a0e9c090826f04fa373c2db8dfe82431104024804b1b7a022401f801500ea1a0c35086f50d7608246e482310ace15946fb8dff02420c646c682ed1bcd1106044804b002a01440298dc91bee159c11843a780f2012c003809b00d6351a104c1c504ea0e8410485230b0e153a1adc34105bd0b26000804b008e35f4038880f1b420fbc26280491b7a34146ec8d030b8616e46e78dff0fda0b2416582cd1bce0d6c26b8627074e37f4839870b0e1a110444387750f0e46ec29286191165203e02584dd1bf51fb602580471afa01e401f80070222059404e87770d221acc383c19d026604ec7f88d46876f17ac21d43518afa4072038c04b1bb2) (ReplayFast.packedGroup 6 0x472c5d491e381c245cc5d551db8bf6475e316901ca397457c070819518ca2d1c6e4c30d1b910cce3568703032a0bf47b782f102360c1c864833300ba0a5413251c18af631228d9cba922da18b417e81950c6e038438186ad10ea051c08d805d05ea099418391c0a2db15ec62b515f85fa457c14a91b322d9470614a8332a37315ec4ea51b383be09828cbc58f2141460e198858d060e19728b9c5fb1039457e070917f22bd45b6070917f20a1443e869910ea2bf06543364d3987b234e28acc41b025e12028a4c31f1a9144ee2f486f888531ba437587210c6e17442144bcf80ce2f3a887c21d076a443c612881b1851443e17e9059221d44de0708c49186631640ca84a123e21df2887c21d1a060ed48879107903627640708c6121f345fc30e87810dc6441c87c510f843a340c1da9109a21203844ea510998ae45fc30e87811866101c87c510386c60f841df50f98e36109407089d90ebe38844ea4d038256340a33fc67f0cb535761b98d5ca1d70ae42058f4ca1ab2d2c1868c7aa1a717d487a50d1800e00548cb50c583d242e2860d0b3202142e631684eb0af63d8e7b1850ca1670ae491250a18c5a13ac2bd91caa0cb06cc27150519af61872823c5d70ac1410602d8f3d086a10dc1af80e70049409e2fb90f49b23163c6c850158c0a12943394ded94122f4c0ca8dec8e0f016c01280eb0e0d40360478328a00f128464c4fdf801e0d7c7ef4fef860241627efc43b1f8f03040754fa180022192431c00110c53e3e00088449f0f0c3467a4f8380423dde00780f09e8f034c1614f37880e1daa757c2b9058938a64b280dd1c513aae06e82c29c07005c7014e2d81ba4052714d17f202938862bd90c09c1307a453b4e078c0e0c343244e0381160f12700c2b10b89369631684f10bfa227267ccf4f217d1e168628d70861f0c3c3c247658c06163c2b187650ec60c1c67c4765881218b427886030ac61d843b2876b0e6e0adc6d290be903b18743c086e30e3620726ffc5d9084937de8bd842492770c1c49d861c9beb489430f4defa1a221d26f6c307170a3726372918c9b8f33cc667862b1b4136ce2fd82c89b531d1c3b987811f2a43e26d2c11b23a5368e0ca81469b433d3c6b84d9f8c4e36726c8c4a507223cda6c3c6e1058135fe0808d829783038406e88d297732f0479c8bb89af748b43c04d71881246c26b7c409236217ec8624d6d894a47ca6b4c60f2155357620490bf1f42108a6a3cd47215532962528ca49183038406e88c09ab70c9c6a4466d8cda0cd26a8c00f03f1352632d8d478bba18fa69cc3e50b8933f62038cfc9a6f0ab41344d0d857246a2131c2630665342e7c1861e8ac713c42c785628faf192c89b87d69a130dcc7bf4d0788ae137a682c3911cf524ee49d8fb69a0712042f090f499fb17fc337466d8cda1bfa0e4c1c91e7d33e63d3864899eb43ac79f49698c6e228437585d7058522b67ca82c2914f0ae43b58760914b05d404948a38ee63e548c648a18c5a442244fc5fb1e95224600087e0911f10ac443d17b058d2156000885490eb06540a0484d8406409a41bc60f0cb5206e316857b103520768838424903713ac884414581c20512407c62b100f17ec80e4801a036187a3f8c62d221d09b604c826c817b161405e47ed891e47623f5c57b23711f4605391488f770a148b6469f81721a7a23ac48908e91ece0ea820e84eb060413a4209804e08223d8c58523651eb62bd91588f3f0c343b6478d830e3d1a3bec48f22751dde05391728df30bec7bb45338b06440a038c53300e111ee0c0847a8ad715ac7c7440f8df20134028881f113e103c452406d8b121604386877700fe01b40358693001e0f0a3bbc5890b021c347ff83bf0d26003c037470d8d161b04035470b9ffe0efc209870786be10ea37cc81f03d6227a368cfff077e0da487e46c1801a003c35ec23101220efa35dc6570cba179c17684808d6f04ac24146938c7a1a46095868f890217bc17b468b80fa01fc1188023077d1a061f5828d01250d761f3835c8cff17a4178463b83d6091a2d1c45109bd14ae0d784e2888f04ac090444383963fca220c58710e216242bc804d00a220642c081eb10f6103e12386d121a90fce0f487f087e31d3c28643a7a18a3ce21c6c1e70afe44f2141c28304210e2e00f800b03f10d6e0e5820e8593434c30e4257868a03e20e3c03901e5053e245849313a104160828e2d1d5d052e1b98a3c8243104c24041098bf60e32083c5350e79040e0e98f8681fb03f40f281e9132103f64b481eb12f103e605481b322460ad205ec22904c101c62f285df0bd63f64141820c80cf17f427491c10c35000e15c8f4c8003040c00080471b050006023810300e20e8400b80070002019c67c8d6d081e000c68440678206011c67c8001017a01c437c8d091b02071c8508d75008e01246b883a1002e001c1c1851d1ade08544034001817a040c03883a1011601e4000836f08063422000c0bd23f2011c08183a1011601e46b68d7b0002100c6c040018206011c07e8001038e3aac6b780f91aea041c69b8067059235ac18281350fd5041e0e38001027608ec295814e81f318ec31e804704ae042469b830502761faa05ec0bd008e040c0388cf901f218fc083814b1a6e011c08180bd00e2137426b8d85103a0f4c6b68001004e025c09d812082af)) (q (ReplayFast.packedGroup 6 0x1d8c32b858d0ab5076e0a291cb0aaa05140ed82e5185a2b146149103184a07ac3488c2b0be641648de8b9b07e20efc011800f06d207ec2408c1f05c62ce40be830d1d0a3b842228edc8d2330940f584eb0c6a227a172d1cb0d22124c4ee89d90c6618d41da89d509d647dc4ed85f320b246f41f883bf06d20dac24089cf05ca101c30285f10c22266445391b2a3ef124c4ea85fb191b124c4c481eb09d618d47a545558aaa30a42aa8145076a18b48fb853d0a8e30b4562857d0e8e1de43c087630562404464651f78aaa05148fb521187de16342e2520b806a01ba8fbd1f723ca0ed435e862d0ef21d8c158920b22be321c2a08c82a4172b8c2a08adea3ef1fc48f251f1984a45fc59c51e595ca32248afc1eb217115560ed86910aaa27640a2915f239706741df85f5237a0fc28d9c9dd0562275a8afc1db0d2215548af91b288df0ae423751b38c5a46e43bc8763076a276c4ee82b10a82275a8afc69122bd46764ea899922ff07ac8b9c2b90581457e3169111a3722002348c2ff0d211556888915f0a8e15528afc14522220384807cad112fa403c62a44d389a618da888c1452222151c29e83b5031e457a589cb1905622c4a8afc62d15a6319462e857d226f1de43b182b0a22305148884d0787fa341a888c18f21f20384888512187e20efa888c62d0d7a1de43b186370dd60ed488382b11ab6443e62b854118a5441e31686bd1e0f18dc3758f06a1f318b435e87790ec60ed456a8ad3056215045674f0798b2356e0f582c68fe318b440386bd8af61fc20cec023001e06721f8c09100fe3522158c4f10b1e156a0edc145076a087415881db0d7a356c1f84db385621b043868f0687e318d46148ac5184a13ac71081eb07e21d826adc1450d7a356c24990f91b6643444ec4d5b8be646f46ad50f993b6434617f812b0902178431f4db3876a08740a2870d0d820ac40ed86bd092636cc71087610e1a1b041588f070f063e54249898903d63cea6d9cf0713a91af635e81450562076c614821d076a206c6124969a24218da35ec6bd21a225a40a282b103b636cc4ec50d1825646f4854c5e1090136ce10e83b5237a1784240812b1b6525a635e81450562076c0c7896905f641646304ded962e37b45c3502395a2403e6318b4503d618ac15c90a892d308741da89689bdb07ac75749698c5a038440d87f112d125f662a857f15a11fc62be8acc8d7b051415881db0206087488183b51ab61af46f68c6122da206c45087f11406139c278858d025625f46744f0785fe04ac8ce4ded8d7a05146ad82b103b61c3410e83b51e0e37b48838a009e0f0bfc095815f01a620726f6c3b5043a36ce40d89d492fb14ec2f384808d7b05146ad86bd1752051435e8d5b0562076c4be8c609ab71a2c6ad83bf06d2416417384809ab702446a4c2b51a7125f6099868b043a0ed4505905905ce12044be8369077e023c681c3d920c9282e40d8c5692fb0ed440d91368d7b0ed40a2821d0562076c09980e121f10ac600f80210d79076e36081db004606761b5835f0339076e1df8f6503b60734154c5210a920e020cdc001105905160a282fd1a06066c6a48d5b21ea0c942f0848105da0ac4130c261139a12446114261891e124c4e9419b9a060bf40a29059076a0aa40cd897d185230ac5cd89cd05fa18d42488c23185a43d42f185f505e2309418384eb04c240424bec2fd20b218d4247849313a627644ee89db135243d42fd85e30bea0bc44ea830709d61874130c7810f161d7c381855b065e163414a85c504c20994200903c8553340c0a283b5043a0bf482c82a9185230ac61690f50bea30946d98e2085530bf482c849313b227744ed90f50bf617d44ea82c91c41051617e9059028a0bf4681910f055225f433f9149060e0c9c1588c2b1736282c4e64bd385724442505cc231672065467a49a3832a1e524bec1451852051461590f50bea18b46168c250af6201a0a2c2fd1a06443c15481450cfe45241838327056225f450580e1141226dc4d18f3f05721e043c586e30e060b0419781df052a0982505c81d1bda338a4bec2fd221e340c15481450cfe0c9c1589149237618b44be8a0b137226d44cb84f10bfa0ae430e87810eea101c4d64a0b85fa443c68182a9028a19fc19382b112fa0c1c869862d237218dc3a387030dd61e044ed832f052a09840ef8f3a8563016c6a383bf002e024c158840104ca42f4271497d828a443c17e914921a618b4070818f22da46cc4518b78828b340c0a289d90aab038440e8c60831f038440e41459a06051431690f50bea46e440089da828b18b417e910f00b6063c87a868f0bea046c09680e1103a45b431b81450d5a01740a0826521a206242aa481da2fe20722aac4e307b20ac20c7c18f189e03848b98c50831f0bf4681910f0336063c2aa8a09141626dc4be85fb0c3a1e043bf878b0dc61bb4381900f1345155668182fd033615545e98bd501c245ca2aad15f18c1063e17e910f1a06066c8e5818f137626e42fd861d0efe265c16b82b90aaa26b2154c07d01220aa41df8265001e3fc22aacf430bf618b420384a10cce486c2aa8f0683370abc69c826104ca0efc01a80231fe201f405390db204616c20c7c9db13ba1f942fd861d0f021dfc3718f4313320ae41868f871c0e0b0c712864b031e066c0cc85950b26035c36f51cba21e) (ReplayFast.packedGroup 6 0x311424584090e6a35c423890a10f222de432182b90ccd1cd62bd862d1e9d1666663848b22110d4617d83b50bf60d4439a848b081216648af84eb0c5a2a6c3b3c2b911391cd62fd873515ea07ac90a8b668e6b123c8af8ac886a318b41a8848b081235bc580857d0f221cbc23884a519450d462fd862d19722bdc24783508b33102427585fb0c5a35c424d87330e6a1cdc3b587630f520adc71091451fa512766608c64893315ec204862d2142206c3b9879104f21e0c38e872f1faa109423890bf01ae126424e8599023a1a743b34cc1998218b435e924122be2b52920d15517013b768af8afe8e3f3b7438f8422a223070c8078145076a3ffc1e18091004608c4888924108123cec35e862d0f221cbc6b88471217e046c92284eb2142190c7a682b705ee0bfc4e95245901e4422920cf3b0d7a203c62251119ffe02440478f3b0d7a18b402d83b5188e1e443978c65217e444408d82ff0f0b0ca47cb41c3828a1e140e1523f860e0adc1784785876a3cec3c28c4f22da18b46d08c448f0b3cec3c291c1101d1e162fd8785187e47362bd880e9e77122c2478c3c838705140e14cc18916123c66041c3876a3ffc1e38c6518a2070c62c46c981ba20720e1c2330af6123c316881b0ee642847ca878304f23f542cc87670d92087c0e18f3aa22318b40a79110a01f05148e6900f21f306741e1500fa39a43e48074f61804608c26f6ccd119de2c5c6f6862f1ec1403e0708493201d37fe2bf81eb0ee63e5438e8dff058947de1f88ffea39b05147ff83d907ca436c87c8d6d98c634e414a8b45174e310c6b68c36a21f0874887517782360bd2783c0e10c5a124c8bb857d1e0d45de3168b1115fe15ec8bb51498c5a2c3c663857d22ed44263168cd9161e331c2be8da0a1f303843168493026605147ff83c30122023c0118021026244240ce82310d7a1dcc7ca87830e3a0fc417d82f7056e0b1421285cb0812186487c81eb03ca29ca884c14507860d7c1b580211ffe0f941ec808f0122124c09983b505fa436c6d9821d1036442469c824b0a42282c2a09121187e1d946295109876a04cc7ff83d907ca436c1e18021011e024417e8db3043a0d7c1b58d390496148430b8493103604cc884512190363162887c11b056e0bda6d9c1310d751b460ce83f107891aee19482f4828b1aec61481450b1236cc35d89cd028a1aec2c38c250da207ac275857916720ae449180d91ab7464c1614aa9a38e4632453c1eb22b91b462c48ac48d77051431c910f11c61a4c35d89d90d22318235dc145221e1a4c31c88e3114e2aa44ed91bb00da3f942bc805b1ab613ac0f591208d271a4c36883e50d7544864eb91491331356e2c3863d1ab62752554c58915a618b47f2805b237616242bc8989159e2a4c5549121091e2b2a6adc12b02be2aa406991f6955341ec34990f10d751a2e7f285890c7a016c32e867f07ca169c345809291c7183c41b8d690cae0efc8e6836909020bac2f848a7892618b40a2910f0b0e162431e8579076a03843c987730d563e54453889f9ab6227a453c0e1092646ec453881b214208742c6868f0cfe195c08d831f0c1e0504554918d0322238a887c1450b1236cc88789d90b0e16242bc849318aa0384811442ba2fa10aa91ec0fd0581443e91e81450b1236cc88783b5247e49042a089daa483161c4ea81eb13ba17ec2c389d509d615e47a5523f8b0e27542bc89d723661d843a7838d12dd443e91e81450b0e15e491f9241221d490e2038666a48307ac07084930c5a134a887c4930c5a0ed43bc87630562063c887523f8b0e16240708493220d48f60a285891b6615e44c480e1092618b43b98f952477463454952398b122b3c56a89890b1e124c85052358942191a6d9cdb30d253b262df8ec8a0f704b419384810bce196a557cb55152a2d3c5a8857d09d607ac91a4aa981c218b45598aaf151e2aa48c6860109e20ae483d523789d248d62fe8f4aa4670ae43058666a08f1b8c3af904705853f261838fc88abf15f42fd861d0f021e2c3af8703066a0a542e2858d0ab6157c2eb82351be948ae0f48a12a453128433952278e0640926fbc4071bee46323ebc4a10fad489605490970569487e5bc917f160d48760f590b3a1663cfa90bc1eb242b0ae436d52138c3a1e043a686e30f5a108416351f7903a123c0e48b729ec315fc7b04921858e44a4374892117fa1c848ec50cfa2fa4762688c11b05f1322e7c890ce8aab062419a42e58be646f20edc60f0cad05160a281db0aaa3b8468891bb05ca2b846458b5312fa32140f584e9232645ca8e5c2b9233b472c37382c085cb1af41da919d05ca30928e5c4eb0ea21432172c4eb158a2ce41728c2aa33b1af48dd8c2509d62b146138b3903d645263058f4aa243182c80e4ee1833a4482688c14503b63b8468889d9076a3b84646d1bb191a1af44ea84eb131226644ed82e583d60ae430782e5058132364ea9149191a17f44eb51498d7a18b43b98f95233a2622770c2ff1a8e1b42688c1db0aaa051477080e1092631544be8133168a2b448c681eb07e21bac1df86370046008400781fb01e63442770c14503b60ed43488e849dbb1d448db42e585ca1b9a742c6bd0c5a038424986370dd63a14850858d0cae183c8c68b469d0b038444f48a7a31a2a7244fd18d16811a4607084931039155617d914885cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1b42cc81450e3e053c2fa858721ea1b4238fc1450cd512661b9871e829f051424c83c100da3ffc1e1809100461ea4118814e878f10240e1c407193d053e1f2865d060e42ac2fc85e9076a053c31e84e305ee062408d81c309162cf45cf8cf51889070e35e862d078e070a0a7d0ab0bf21fc435e862d029e323480e8e848fe30bfc6a347a980da05147ff90ab0bba1cd62c490f48da3161c36846dfa1ea3b82335cd691ffd16660a2831f208619722b1c1eb03d2283a1e2c2fb063e197433f83e50b4e3d841e2449980da05141da8fff078602448558d69004617a42fc81710af218f42c4823105ee046c79d91d71e7618b467c8c44878f18b48af87470f02186456941c38f261d1c39b8781217e18746634171828a01b47ff83e50cba34e4855831f0bba01fc04890f5056901b60a28f73038615e431e8589088201b42c38fff0786024404783c707b20f940118021001e0d7c0fd82310932166468380f10216158c3358c55224205c40f58afb11e22bbc06e84a51cf105c67338ec51dd23b8c7188e871dca3bac06b80dd04f2026c0b884450dbd19ae88483b515aa31640f5866b0236057c5e089208cd7311c6ae8be68ac705140e184990b3218b41e1800f00423ffc1ec85411a0e162404880230462161c0fd835f011e01b431e8579076a158c3d4866b0a56053c3c8875d0562457c629466b81e236cc0af811b0fe21cd40f5848b17b624941b9866a8fe31fc444ec48b187d1fc631687930f221cdc3ae90bf0562330a3d4c3b5028a070c2bc863d0b1201b42c38fff0122023c1ec83c3004612642cc85410ac608c46d245638c5a44242b18c47113a2b542958bc11bfd16660e181450b120f0c0078587004201b431e8579076a1664714862b0f521fc40a788cf1bfe2b423f8c62b1c1203c4245815f023633e23d4ccc519da122c407466b81ba399a2ccc145038615e431e858900da161c24c8fff07b2138c2cc81890cd6122c0a78c450a562e7c7c38b3c8cd705140e185790c7a162403684991ffe0f6426f80910786008c118800f0042023c1da866b0e6a14ac22f915f0a8648e239ac62d1b6603c40af811b0e6a1e4c6ff873701ba42fc49247358c5a33e4564466b828a070c2bc863d0b1201b42c384991ffe0f642cc862d01220f0c0118231001e008404783b50f261cdc335852b238e203c8a4466b9b6603c40af811b217e30fa2ccc3b5221218b42b1862d15aa07ac3358c648ac7332424584090f261c8439b8425217e034c070811b02be281224cc1c3028a15e41da849918c618ac79d8c4d1b42310a24cc14503860f0c7ff84990a82162404880230462161c31e8579076a16643d48f3b0fe2158c3168f3b1b42312a2ccc5790c5a150479d8c4708122d246868c5e893305140e18f3b0b0e16242bc83b50932318c87c8d6f189912661da8145038615e42c4858709323cec2cc900f188a1cd46b88c4ea01f3cec8ed4f078652265617885e90c933fcc29d45998b323cec4074499876a3c1c3168f3b0c92311c628849918c919269208cf0838705148a283c10386403c32491f70a562762324c9950c9145163248547028a070c32483c306be15346318c4318aa44846f984a50936329a890c37317c519260a282630c91443e06e84249c132bec6628ccf03d617ec4a880dd20a119260a281c30c9238a47048409091605141e0910f09c606244b180dd084a1c8c34d8118a21f17ec716892c9c1338a46628ccf0bf6254406e861d0f021b8c70482c69c533344679848b1c5143e63158ab315f63314667857f100d371e5598cd1162e33cc317857f03d619aa6b7cd6f1b8d19260a281c30c912ace245848f197919261da8c43189a318c6b78c608387070c8078145076a2acc87c8649078247dc17d852b1ffe0f0c35e80910046150411880fd221e13ac286874b0eba46ca887ca0513e6158c4ff4649876a3ffc1e186bd1e7602441f880230a820bec118864922be2b546d2cac90ac62b3a324c2fb0f5231622b1c4090c5a13c42c786030562158c3b087a30ed648fc3244ab3838626562f990f48fe3465c62047a9987e3124629849b0c06158c3d18764838705140e18263a1a643e20e1c14503860f0480787a904c5157e4ca915f1405098e1da8fff0786024469c802304623694131848b029e138c5648c45031206bc2af8b9e84c70a546d287f104c614ac4ed42638d7a18b44ed82ff09c618fc0c485e305e20c1c1318bcd22be2aca3d4c1450f52443a888c4eb03d214323d4c3b51ffe024404783d907ca1ea431a848b188a293461f85fb03d245723d4d0db05fa4444622916d0c5a1e4c3d48a0aa22317ec407857b187e38b4494510f828a36966d291098916311a6d2cc6506a233063168800913b0d4431691210f261ea610e8737217e046c35d43518af631620e1c14503860d4487c46438afa1e4a2b1c4f1081218b4398875f0eea42fc887856286a3070c1a88643189e05141da853d188a35c424d87370f5231743b2c58f0c06191a321c89d028a0ed429e8c3d08120bf462587650b1e190c6d2489d85fa05141da8d6f07860dac1af853d0a42077c80887810ebe31046fa858f0ac6190e3b782b722890d460e1835118c91276204911c86a331441a883b50a7a317c7ea87810e623ce461d4351828a311a0e1c62d028a0ed40e19111093a0d442cc857b09d6) (ReplayFast.packedGroup 6 0x22842e4901c8d9746e44ee853d13ae1b2c7ea4e29955e17ec7434bc989d615ec5e485fb1c513b860f58a16994317fc6504ec5891225d2743c6350876034c30e90470f0139e617f843b01a6053430e82f70f020adc8f74e318236382618382f49ab7023c09843598ee63e5421d80d306b2407244fc1ed113d340e0478d02913f0f0c010813306d2003c0118e030e0e01b23acc3c300463ffc04882310042023c03f8db30c7a352215dc5ed05e107b60f6806d0576111c4ed42bb80da0aec0f687588ec31dcc288cf950e9e0b1471885108eb317dc8de85870b1215e462b8ad309d607ac49780d9168e0ae46ad430f8c0a13ac2c782b107221d843ac852c83db0aec0f6806d113e0c3a6b7d0551419227e31685f7237a15e4403430f8826120409685f7237a1a2c2c385890af23164275915f1546180482a8a1e83db01b42098481025a17dc8de868b0b0e11042c48579088e0ed4187889f0b4627742fd8d6f03da3f3a6b7c9a1057218743c086e3247933061af8c5f80760e0a44fc30f00da104c240812d0bee46f434585870af2111c6b88aaf0bf635ba187c06d0826120409685f7237a1a2c2c385890af2111c1878c5f0bf6227c5668a9320221fc43c0836f0dc610ec069918c913f104c44f835f077e0f6427181890c3a1e043c48699198207ac73c4cc192522d0461980d91f49227e21d80d30c3a1e04371889e98bf316456a8b4909d607ac8ca45a387fa168a187c491061e3142345c31f0d150c3e6b88491159607ac2fd8e791f9d0aee036830f0575259e2c38ee08abf14f44b387810c3a17ec2af49678a7a1b8c3af82c712ce0ac458181e514f9259e58481e5150122b62e688ac8fbb18740ef8d7a8d97163c3bf8f431c0e26622afc5fd19c10dc62fe8c5e861f161c7708587204d0aee0368413090204b48ac844705760c3c7338dfe861f01b42238e090576157c15d8ba900da104c2239159090204b4733830f05760ed4627857b0826120408d862d12ce06543a390a10dfa460a187cc57057738240368413090204b48ac8447061e33020f6c4eb08261d34371875f1cf238842ad81e303d607b413c87dd130e087c36591b706de0dc421d866301a60aec1614e79882639e2742c1e514f50c3e2098e67061e309e6b884eb184d39e63a686e30f5a38c41634c278c6a273c2ff8c26861f35c42488acb03d6249c61880d91af63d0206fc1950bf618743c087890f161a9c3a2870310ea432426784d51f6e037c1e684a301360c3a660ce090d7a3302733cd03077e008c00b800f0e0d340e03f8d029c630dbc069843a9c53415451a4e098b12409c0364dff93b612446274967a2da18b43a386fd0f261d14355819510ea03642678967094232bc850864506610e1618682b91e7e3e1c71287810efe1e2c0b286e30ebe1bb438191730ab63e041978593013a0e126d2c30d1e7e3e1c3bf84c91e861db26b8cc49092227526b7c4eb184f41544b74aaf98a212444ee4317882600f401c843a84c73f4c08d90fe828b161c0ce406d80da30a4131806d028a151c5578fff07860f942a0809100460f64467823105f6151c18b8d690c5a0ed46168d6f184e13c430182b1029e2d443b0830705e20adc3b58467184135be31691e5226e320c8af8ade96a3163c1588fe322dd2abe0a28fff0122098c6b4808f06520f947b9854100da0ed46d08aaf1a0e30b45a88bad18ea43546338be90b1e0e447994b51984e2f5c6c88c1e955f2abc335c66b18412abe18b8aaf0c5a35c43b98d6f1f2a1d3c8b9823516a136862f987349ae30c5c3168aaf17361dcc7a98f95061a45cc64481e914c935be40d88a109e2320a18bc57b1849098e0a2826319f20c5a6aecf9522e5283e2be8a0e99f3161c7ff83c307b20f9486d819c991b2d2c2448b4c96a32b7450985998af6444218bc2630b3201b40a28f731ffe0f0c04883d907ca008c010800f06d6233c1188c2b07b20f9446786bd076a024404782fb0c5a0c5c295813105ee0adc2f4864916a2323467c848d139933e63b98f9505820b0c0f591c6862f2ce430082b907b20f94467807f00d6023c04882fb076a33e432485e905ee04c47e786e30586034c0b0831708ba377a686c40b15ad33e6467861b0f021b8c8f88c8d95ba2b941648ade96a331cc63d82c918e92abe5ab8b5116962d34507c49b029d233e2c490da84c7098c0368b9a84c7098c0368145119e161c7ff83c307ca42ac1b5835f0cba17e4290830703be34e414a9075140a2d52467c26300da05148dd8fff07ca42ac32e85f9060e233c61583d9140a16242718aaf031233d2467c62d119e28142bc8c210cd64072502cd39132b0a5438f48cf8c5a31e48b68c8719022d5463784eb091243aa38fcfcb0c35098e0a2871f0b0e098a38fc06d173601b461588cf028a1c7c03683c11ee60ed47ff83c301220f94011836b185a17ec1648c2709c6062430e87810f161d7c3818e21066a0cc410e8295060e34e431e8994859317ec2bd82c90561248614a8d38919f01b461247f18af6456c8db471f828a01b438f8c248f53102c637471f984219ac85c81e9149119ae2448c22829f0ac47f1876480db01b40a2866b029d05c63a8838c829f01b40a781451ffe42ac2f485dd0bf21cd41e18023012208c41da81710c7a0bdc08d8c610c361e0439890bf18851b4639a83f0829f)) (q (ReplayFast.packedGroup 6 0x7b60a781ed18c11b4624886d1061e2e9a368c6a90d5a3e5431b85d3058507b6036814f0826111c240811b189a07b436889b683db104c240811b03da2e9a368c9d903db12440f68c62833b161c1ec83bf033a0bf483946cb97962ac42bf8bce861f124443a423f8afe2d420f6c5fb032a203c30e87810f161a9c38190c9066a08fc41280de829f01b40f6814f08a6137c1ec83c1077e104c1af8434829f1b4403681ed1ffe0f0c1b4835f086a11541f285470bee1b2c2c485791ee615046b483b5029e10ec0698707061e465c8af8ace861f0c3c5054707870a1c1a0a7c71713ba273c0a78c5293bb302c6518cd51b2232e238bc62d199232c46758c151702336c24b840b09e20ae438b430f891230bc5ed830f18811d860f58760939f126c80348ef891230fa368c1ed00da17dc471806d088e07b420984811fbe17dc1df86cb0a8215e40368413090207b42238fdf077e151c2a685f70d96162431e83b5088e1b442758413088e18b44ee8a0b139e23bc8cb89d691df18b447787911036428415b82b91e8608742c782f1226a2d7a4e7c491137a273c18789d6941730c4625830f17b927765578ad503d61dcc28882b9169123be27584130c5a12443b990a113ba14442c780d903d623ba4eec62d1f6122860f58ad48e0f441c56a46d18c5a35c43bc876318b20ac462946cba37a1b4235dc30d0c95157e0f581e91431088606c81911b9107b603685f700b607b4701822109930f042718fff0786024404780230042003c1b4835f0abe1c1c21d82ff029218fc2c4828b1f2e0ca42f490aa844307b41e18fff099242ac1f2865d063e17a48dd8221135a0da4011806d0bee0ed435d82ff0c7e15e42c485870516046c31687730f223e5439786cb09d6487c44f84771e72176451d8af0913f2bf48bf8b6e8d97331c44f8cd88d770f0c7ff89ad06be0dac01083e507b2023c1da81310d7616247b785c5043a092c290916d11411aee1af8369076a05145dc916d0876034c316877322be3e548c68aa0899307b411089ad07860d7c1b4800f00463ffc1f283d91c0601b41da84c90d96233c820843b0eb245b435d821d1792228640d88a109e233a235dc2fd0b12023c04881f904ce053435d49ad988a122462747598a921182365c1ed1ffe0f941ec84c9119e0bf41e18021011e024411083b5135a36cc10e8a0b03da3ffc1f283d90992233c04783c30042024417e8db30b120d7c1b586ca899307b4110806d0eb20f0c1b4835f0876008c701800f208205148b68fff012208c41b583e5011e3dcc02d83b50992315c4ee8a0f060e2f2450e84eb0c5a1dcc3bc8791189e1d8c3978b83162628ee0f5851093bb0bfc0118f07178513261b4835f0876008c701800f20820514316805b076a277427584c9141e0c1c51d8bc98a861182507c2ff1f2e052416d83488eb307b411083c300423ffc0478131135a05148b6802306d60f947b983b50eb20bec1648a0f178718b43bc876322be2c4a5dcc62d14062c3c66c8bcd19d22dfc2be819509e21d1c3b988a10dfa3e5419a823522e52e2624d879e9707176415c91b117112d460f58968899313242448bc7160e339c5bc830d03d60ae4303851122e61e943708fb508ce199a264cb6f15fa32fc5e18cd30572181c0f5830d0a221bfc3d291af09923ed251dca1d0912339c5a88cde943b332c5a88cd2941f331c6788cd9161e283c67449dd998e122466c49b183d607a450e49ad935a32fc24689fc935b122424889f6913f3ce465746cb8a42092c2e242c9851617a429d864902060a3c17a428b85ee0bcc1458230844307b4701806d05923ffc1e183d907ca008c010800f06d2233c2af83c50441157e295870684430f0c7ff83d907ca0d7c1b48cf90876034c46786bd044218b46d4422184420e142fd90510c3a07ac3c086e324750e166288489188d088662c85fb04420d465b9848916d10b260f6806d113e3ffc1e1809107b2008c1b4835f059242ac2f4835109c6340c21d814905fe0bdc6a3858904610d4685583e50cba0c1c2fc83b506a20bfc6a385790b120e121d3c10103d63a0a1c2c62d070a157c80e43858876034c31683590c3a414474387810f161b8c38182c3065e0ae411a8a9b09122a621a8c3b506a226c44d783a713590d463168a050af2161c613901c859307b41e1835f06d23ffc1ec808f012201b42fb805b0592138c681843b02920bfc31f85890f090b260f683c306be0dac1b48fff07ca023c048889f1ee601b41da83510af613ac36582ff070a2f244ee85fb05923f3c011875f1c4208747838731177127764ee8601164d277682a8a3a870b10ec069857b0c5a0d641c2858913ba1f762fd860116910e161c28489188e2b242fd840f83d641421c2c4eb0af6140c2078c510bf60b24828838503d62a6a365c57b0a0618b4613835886a307b444f806d06a21b2a2afcba109122e7a1a8c3c306be0da421d80d306d618b41da855f06b21f745c185790c3a41443c081df0dc61cc429082c306a230fc2ec91b08fbb15e462891c10bf61f74290455f86be0da421d80d3076a157c2c489dd170717ec2fe860118b214f45c149dd8876034c17f8e8720a208740ef8e7904cd157e1da855f0912051461f455f8c6a157c62446cb93520f0c1af836900423ffc04780910c5a01b41da875905fa36cc10e8e290d96) (ReplayFast.packedGroup 6 0x30a46218b4521ea111c3708c37092a1c947c6892ca22318bc883c7731f2a43d6568917f168943964a290e121ea18b43b98f9521ca436a87fd17f158943963a386fd0332453424a90e5106d43d631690e10ee63e54774caa722fe2c7205dc54d017525465a08acd21ea1dca05dc41d128a3ddc4a88c3f125202ec5a04951a1c23ba487f8c0512a22bec06e81eb225143fe247862d124a2cf4451c0dd11453ba6870862f091e1e4c3b987211f2a3ba486d4d038256340a87cc8ed02022baa87aca511f2a1b2a875c60f22a13dde17f812b1e8e432487e8485051612d425b82bf077e3ddc5e746878572102c34350e18d7a25f286dc92911d245fc47a50d59f52433e1468230a193003400f8fcea173056c0ae803301e102ee15c80baa14304ac34984828c8718b4321507d8bfe431a823c08f0805410e065810ca04f16348f550238332489c31b500f87c63ffa803c19922993f8e006801f01e13f7e1df800f1f9f03c43d04f4782560bfc7a34fcb892a0c1c41b4fb18f42057e01b815e817703748be80ba9f4b2b2459e917303ca29327c0c4250da245327b9c2f722660bca6f6c00d003e37b2558caaf02562ac27b0c0dd219d3d1e2f7841b051600346f64f3b8e8e1e8c3234aaf863e2aba799c62b0c5a33ca783c3e3077d3a1e5d38e871639155630e919b0f16034c381855502b53bbe09582ff033a2f0c06987030f42056c006818905160cc42f78307090a1b0417a4eeb80fa4272774c0dd017539e638b91551cf13b9624a865a9dc717a432c466b9e7619aa743c62d22a939e64078b70823b0474350c6a10cc91e860ad87a102bd399e0068023070132f6317862d197938a62d284ba8e2f18b438b4bb997861bac5dc82c09c13310c2be8ac89c0710248bc4def857218041674cbf891e122c65f4ded81e2340a6e4ccbf081232022b0c0810ac136a600087c68023015c0088cf89b23336c178422b802a077411580929af7015c00d828a9563183c18f8a0b1f520fac25d8081156135b623084349a8f0f8c2604d0385fe2f3c179817902b533e617982f500b2336a675c05700b20bd2673c2b9168d01de03b808103764262672c2ff19b6009466ec1270515336e15e82bf0049335e02b805502bd2c7e30e86010bfe2c7a386c2ff1f2e0bd403e870d03760572557c2f505e601642f48aae99a744ec5054ccb863e0d22660c62f0f221cbc8148b9c984f12244924bd5a05223e25e7c15b02be028c0dd4bc98c5e18b46674bc38f1643825dcc5d30b9a40725c1c48916792c4e1408230956306042b04aaf863e3e5c17a8a3b851a196250ec5ff0c022d6a507c091097515ae178856b0be1282e18f865a89f717d415e84fb0be11ca631787730e52125c2058b491f1a24c2502c62d233d2776278858f228e45ba4dbcc610afa2b4a4b2c21d22ed251617f9126927706ac1a54879880a176443c490f8b0e4162471c11b05e5172e0f282c08ac302340c38f9688eb122431687910e5e1de43b1849b08ea46c408d85d50b961584339821d1c1122b6069919a90f33d1c21d487583be1b6a0e8c1d103e51c5e315862f19a11c1e386815e8a0f447428380028dbf1dcc3bc8f950daa0b14123805d23151b46069818902b51b2e0f29172893b18bc24e468b891e122463b44c989423f5a207c6e30e4d0fc60fa8e8a878b1ca439943598bf618045c3419d9b52171c2e9919a829f40447a587810bae488a06fc05b00da17dc06f8e030992037c7ff83e507b2053c0ce8589119e0d646308d691ad90d6606f8fff07ca0f640ce88cf0b12053c6268359215619742fc8307140a2e9a1acc14f01be310c0a78c6301be3ffc1f283d9029e233c5d3849b0aa20c345a241ed9af6187a0cec0df0786003c0118f73029e01b41da814503f625f40f68359078a0fc40ce8c430c5e41f461b43f1997a338c5828cd719ca15042a681eb194e337460684a507223bba1acc97d1ffe31340ce83591ad2333c58a8ced170a18bc5a843599ffe0f0c1b48c4d033a25f4048835f011e016c1da83f10c7a0ca421d8f9701a6046c6f68c4308ea18ac7a741ed829e037c1e1814500da25f41e1835f06d210ec0698c4d033a0d6431785c715f6103c662419d8912310a06fc06d0bee104c06f81ed08a644b426f843507fa067466041ed80da17dc39a8413090204b4223814f03da46f434589d915a217dc8de858718aa07ac6318c61125a17ec187c0d920a107b603680df082612040969159088e399a06fc06d088e053c2fb80df11c61cd40f682fb20b215e42c389d9189a1244187414183260502187cc55125a036481141ed80da17dc06f873511c6111c0a781ed0826120408d897d189a0c3c4ec46ab962e15fc677430f89221b2c31587930d560c3c36880d9121d1b4624881410326243a187c4910c561e4c3558195061e453406c84a112891b2e2488bd5162e33bc0f586cb0da20c3a365c0d912c9037e036814f01be3134630844713b2104c240812d0bee46f434584910bee46f42bc86ca8da31aa43568f950c6e174c16246cb901e318a06fc06d088e053c2fb80df03da1cd46308c4d13b225f48dd84130902046c36880d30e1610ec1f290ab06de19742fc893b0d9507b62c386de81bf053c03681ed18c2104c240844713b231341198ba70922046c38380d912ca21e406f470789220c3c6f788ad0d51))) (q (q (ReplayFast.packedGroup 6 0x2acc5a6c57f22a92b6e65e8077128a338c6548dc9197e2de487084eb070924c617f8003155e04ac5b28cbd00ee31fc6408adb18d231c45a684eb143a102c4984b6580060bfc557812b16ca123c5da8c31198a2bbc5b08c9d0afe18bc8aa4cc58c5a15ec2758cc508121d9c8af8a968ecf18043b34cc5a2aa2d62618c48f05fe2abc095811b0bfe431c618857f0af62bea618ca0515f62db40f582b905821bac5e14bb596ca123c00182ff155e04ac08d8077128a2f248708bb515e22d445b14bb5891e101c583cbc9156213ac8d08cce95631dcc3c9876b0e6e40a45b74311891246aa001cbb500ee2ac40018c310c5a15ec583831098632c1490e8b76960f18cc50e84eb242607ac5748a9b080e1d9a188c773233e3e54574917f16b5000e03b8ce3160e32a40f58b79080e13ac2bd862d057218341888002956331fc6408adb18d22ac427581eb0bfe3d2a5dac94521c22ed45b2848f186233145dc81eb21ca33768aa919f152d33162478eee986301dc613cc6100ee2d94247862d09d61dcc7ca8c2703d62bc479b8aa0984f01dc8b98b46976b25148708b65176a123c7434bb580ee2ea25b2c07716ca30aa5d7c659024a38a25b2cb390572180430e878b158a07ac88f4ab18afe15ec5704965843a0912321cb8515422d8c3218b6e878b183408083c492bb169c7c8893b01250f161e284728e770dcc5ee44a7857213ac203859281772abc6a340778176251403b8c48881f0b0c207844a80ef02ec03b8c4c80eb01d439d84a6926307ac210c2b9241d0c46275862d080e199c3a586e10f5a1084162407781762b2c05d807706211ca617f801f19b90c46275862d167e07ac15c91730dc230f41888c308b2718347b8917287e3199c3a59188870b1dac3b943138c1a0ae47b8431188161834333407782560bfc03b8aaf1e9901de095857b017617cc17f807708263e6c6a3913b0c1e034c89982b705861b9c3a8855f231101de7a384eb0c5a02ec09582ff156201dc15b82bf1eee44ec85c82f501a6062418382c30dc21b8c37e8331175e2c845da860d248507f615c8eaa817702ec4a28385200e1c5c1f889cf03fa33146568b7d0912102c4be87470e4e3e344ae41fd85fe25144988385200e02ec1f889cf09721c5c2f986bd237a2eac0fe848906a2326457b894d020207d453981e51d1507f68a389cf0e8e1dcc339872908821bbc3d18f9519322bdc5b4894d0eca191c15c8311062604042c9914d05820b4c0cb81e503f91ca617f84750e8e1e8c323855308d630ca1f8c717196233246778b111702102c24b84890afa1d1c3938f8d12bd0e164a28931070a401c05d84b90e52122461782ff17561ca424484a11706309c564810103d60fc2288c2b90ed6101428847298c5617cc8de85790ee63e543948b6512ca2bbc8bf8b6092cb126c31587910e5e1d1c3d1872705fe102c8148f3912ca046c235821d0bae45144788f8d153d2dc60f48ee096cb2db48bf8afa8e5318ac17f857b09d61dcc394847508d62b1c8648b3a8e5315ec31587731f2a3e9236fc1eb05721b7a1c2c931017617cc8038717237a15e41c2877316e217cc8de85790e522bcc8648b6496e32bfc5b890c983d635723b5c2b90c1a1daa63dc48f091231ea79bc2b90c1a3cda803c0bb1e9b0bfc0958d470bde104c76ed0c90515330689c8fb4975705f4086801f057e0a2a2aed1430ab924c689a8945126223bc05d8ba318b2273c8708c330c0a19cc1868b409263251405d913512623b725d3c373185924c68708ba7091224c424d871721c218dc375900721b511ae24487910e5e1d1c3d186050c9640a48ac846a92631c5c4984ba78e2e0bfc5d5849b09122e9c5ce84eb0c0a102c3398cc11e9a4566183811b056e0bca76ec0bb226a2e7c76e8c2f159212840f5913f16793b761c28edd19a138c61b9911c9263122461d8931092e401a4b2d0291c62192a326c49b0e8e19343d191428c9b126c24487470f221e8c397875d0c9a380c2ae830712c9452624780dd09a5451e302860716b945160f586de991b123c646505d8936417289fc79f1f673ecc8b94faf8c0e3eba89ec49b0942250289dc2ff02b62f3c04681791f2d44de0f491caa26b02ec7a3cf471a8d44ce8ba828a80db01b42414d4782560bfc87e84850ac2351a888cc8918d618149144f4788263d1a883c48f091231ca872c62f0c5a2bea86ac1eb23394286317862d19893dde15e82e921a93ba67de913f058537b6371869498ab080c2974643a0521cdc3214ad19f520fac41b4ab185fe37b414543c5878a112a4a8c3e3097502ee17f8ab1017521ce890911c909307ac8d540bb928a212405d8c548e1b079454140bb909202ec4a2895111de30945a088730256104c22382b91866121425a84b70c1a1c2c06989290e1a441c16149518c5a43844a848498176251487090e509122124568913303d643d42ea9192909325142f982ff21ca18fc24480bb21c22124774812b214212d425b8f771f36104c24291030e160efc069802306d61c3414583070caa0adc16482c30dce1b8c3a886fd1f7a23a449581eb22793ba6275848917062b24482c2b903d6464c16048498be60bfc31f8b9f1736212458e812b2142104c15c8b9d096e12143068ee90e1a2414883c6e1060e040437682d0a1cb02ec4a290e121ca444488385d12267) (ReplayFast.packedGroup 6 0x47647180d71596487459f40d781ae0b24036811d02da0dd4244842196da487457d437580da0b2406b811d02da0adc4a2897d06b32f0c37582c103d64394583416d856e17bc09590fd090a0f8c38580d3233617fc3008b60823b0b2403b8c6081af11ac164800306b204cc0b684210e2e11d457d8b17104e20945708a9f0812126c3b3861d09da13bc3c0877f0e361cc47a183d1084a380c7e9837501ae047223ac7170afe2d445c3851116d910862aa806c82db123c5a9921715c104760b6811c862317ec82a8a128593238c2bd806d0bd20adc2f782c901762864188842108ea13ac2bd862d0bc217ec82a8a930ece102c50a45e195e6102c326447588ea2bfa210c4eb0af618b43b0848908410c4603685e9059217bc05d8a1911c613ac2bd862d056e0c442f085fb20aa283450a8673142517863418ae4862315ec31681eb0622206c2f042c98d0e0b2447184eb0af618b403682b70bde1b7c2448761114d1a1e16488e300061a1c63d84890d551a1e16488e30af601b415b8687114e15ec31688488593238c275857b00da0af42f682b70bde0bfc09585551a8e43f424284b5076a1c2c06982c30dce1bac3b1878b0ab63f542c6910305923cfc5a14a1d860e389250cc2ff063e2abc5d78a0a81770bfc09580ba91c7238c03b8ad291c701b415b81eb0af64672036c06d189a238c036857b09d6287457485ff20aa286250ec1eb11c613ac2bd806d143a3d2a471c06d00ee313a39bc40b0f26405439b830711c611ca57ec1eb242526b601e90708d174024225451189121a2a036c9ad00da14444a28afc960f455454f4afd891218bc56d8aef12fa467a4d6c06d0a2215ec24488a70af62aca453c62f19b9098e3c0877f0e623d0c13184728cef19dc28645e18af607ac90a8c8d1cf111d62fd85e10bf619042759055142e108690e8b831cf101b6288842100da22bc2fb88ab103611d42f0c9ad15f511d62759055114e285a036c4210a2211d403685e08d1715fc40745e18c5617843458afb169a2db2573cad915322b9c339c4070ecd17862bd85fb09d641548e6848f14b901b6288847505fe04ac17980031a8e1784183840500da19cc45585fb0c5613ac3b38d6e80db0c1c0018d470bc210142fd862b00da123c61488ab09d61d9c82a8a248f5b123c80e467395de12842a8406d8afe04ac2fd8673092a01b2355c6ab15f62b642bd848f101d108628887ad0bf618ac57e88af08422bec5558a990af636943434afd8f5a1904315851115621aac57d8ad915ce15ec247919e8d572b6c24786aa95630bfc0958f730ac201b23d6c4750a2222bc70486df8d0e18cc564881b084307ac36f8ab109d6108420285d908760dbc8c887ac9563206c4d6d21716d910862108b3c8dbf206c06990508d0f206c56d90e52039190e24a914c8b2707ac15c85928a23144403b864302361a1a321c4890c5e119407186df0c8607ac578840b15611b7e07185d509d62c1c65a4643891218bc23280e30ee63574321468780ee1444244862f01c60bfc17b821d0dbe13ac4d681eb15421a1c57846df81c62c5436f8b84935b1224317807701c61dcc7ca89ad22e62a824d6c2ff19ce4512288c46b00ee038c4578bc915fa333c64f81eb16de13ac28889ad0ee52a8e0cc895d820239fa457c12b05fe0bcc2fb8413088e351c3299132915715e48de481b8bfe18045ac46ab891232346d28bac8d072bfc204864d8ece2a8a323c57b0d5511d6235800300ee11d438b86471b8e15ec5b2464798f62b948af8c9288eb11ac0018945185a123c23a8b170d562aca23ac003185a123c17f812b05ee0874316857b0ee6206c38e83b5090a1adc20284951f0111ae0018077128a0bfc799868319e233645878c8719da123c2be846b0bde0adc2f682bd16fe181c3a387a30c8e331c2048475208a1932323cb7f0c0e33b417f812b21fa121424a87650c8e33a42c69103059111ae3418077128a000c7998cf119b2321c6768b0f0afa123c17f87470f4622ac66384750c9a154c2358cae91570bfc09582f3060e192c657468380ee313c03b80e3184d1556001849f8bde351a071c57f0af62c52001c00301c60c264a28c4881c7038c001894505fe0c24557811b02564284870849e89eb16944ae449f893e2da483e8b5c893f441c8aa430981c6000c4a28c25091e0c24586862d15d643848cf430981c625140018c25091e0c2427a90a1093e2df424790e122a9127e850848f093d13d617f812b09ea32b45be85ff1e7e0ae43c085550dc645cc11e8eee89eb18b424fc57d061745548cf8b5c8613123c5e5862d0afa467c5db40e3800601dc4a282ff19b22c3c6438ced091e18b42be80e3155e046c0958cc71e9e40a465740e3928a01dc66c8b0f19da123c0718cc708120c24316857d16fe0ae48d486f319d10c265e6857d0c5a2ed2071c62d091e15f43a386fd0f261d143908773179a22bc45582ff025632bc5bf84070efa1dac06980e301ae13cc27a815b0cc6062419884cf066a0c24185849f053a1a0a5dac3071ea60a645424b65891e200256dc57f156707ac5dc4931a2fe2d1a33bc7510ced000e49882ff00062abc0958b65197a2b6c50e8ab3194e2d6c64b857b09d60ae424590029567000c5b282ff155e04ac4988adb197a101c5598b7716ce15ec245919e956732f43b384eb160a)) (q (ReplayFast.packedGroup 6 0x42cc24cc48b16790f460808e96862301b42888311185212641e8849f0916310a24fd0e1101d0f4632384a707a10c46288806d0af60c4424c849f0aa6122c4078ad48aa715ec57f85fb101e2dc4909449f80da0c442a9806d0a220c4424c857b0c5a127c2fd8afd100d127e2bd81eb17723284909431189d615ec288806d093e0c44572449f80da13ac2bd849e8a2301b403b84ef0a221084317848b08122b6c54f90b30ece14148aa451180ee15ec288848b114e154e2458ada8a2313ac3168ae715b607ac40d921289df2b1403681eb21662ce224fc1eb0ced11be0f583f19bea175c33b43d195662c5a189c30d065d04762058f8a80db000c17f806d0bc617a415f83d10c7e0c4c0d783c518560fc40d7811d18c90fc60d782ff025642e21e2c31f069616dc32c431381c617bc1898f330aba13d41f88c6109d6311420483c5163211bc55043c589d62d1c63283c517510fc65718b5116a90c4e001846717920fc463084eb06262b4c20484eb168e164c61c449d80fa01aa189cc9f080e0c4a1f8cbc918de2b8c6488b5518f2102c24f43d180060bfc82c854d06fe15e415f85e309de12740d790b903ea046c175812b0ac20d2c38b909507e214ac2458409092a11cc399871d07a210941b980dd12291276277854d056e1574288849d188644841e887230dd60b0416181eb01ba23c224ec2ff20b213bc288855d0a9a15e424e85588a231574610851118da324c5d98ae116a612940f5913e8a230bfc82c8579056e1442277c00305fe4164277800305fe416415f855321720bac8df45538bd2454417f82bf0aa617a426c8555106e001c1758fce8abb0afc2f7800305fe04ac87e848509563f7a2aac1a709b20c222a9c00901e2335a288d19d03d648aa24ec49d091607ac31682b723551276204848b09d618b424e877306e62adc3b58a9088cf12b487e43f78cfa0fda1e2c1eb0c0e25a48bf913f05721bac23385da870b0a64765411d988a30e44978b47094a0f12036c11d21c20e1417f806d093231147998c650a2230e2036cf3305fe31bc64a849909ea01b463c449985fe04ac76e4385a1c2000c24c81af0aa6046c095871703ea15741bf856107e2102424581af0aba15541c28e3117b10e16204848b094a0e122b5c3fb09c91556204848b0aa90fc66148c1f081615ac3028ac507e22ce22b5cae516ae18341f845618e2e3084185856114ee07a476786271dcd15866178c470c0a101c56483f11679157622b900a8933438417f855302561c5c24c8c431852318c2888c368933154c09590e10ab2126460f848b093a0dcc2a68bd88933154c095871705fe1264288840b09d62ce42c98ac48933102c2a9812b185a44242a6849917cd156617f9059184207d42a6837f06162b245cf8a4d16e20a647644555893a1e441b9872f17ce11cc24a8d068aa70bfc76e412585fe04942b043c58916101c3068101078a112c08d872702b61c6c8d34511891601b2283c6050c0e2d8a253ccd10916324a1f8c4eb03d60ae41f8411d80ee047425384f5988a122c61544a788ea01dc17f8d7b094d13be0d7831f069616dc7d444a78006183c31a84a7091630a45628b3910ce307c3068309081612544918a490202079c22592072311129e3198c2118862cf46178ac909d6101c2c9449f89d6164a23ac2ff064e0494179438588e61ccc38e83d106e62ca41e2891486eb0c942d3865886272dbc189889e86a312c432e411d86a204745698351023a18bc87086370dd624c208ec62f21c215341ba811d070a21cc5704385823a18bc2758385158e2a4c3068507094d0e1654a838515ad0dd6870862f0c6e1bac0f582c721b645fc06e8b3886a301dc564915f18850c2e1b98bda861343c432b411d8812343207ac4090f51035e2b5865881770c9451d82f080ef000c25686b70d264342036c4a50e6d000e0368309128a01dc036800319da2c345be870d2165000e06b80f50bde000c0368945017623ba06bc945000603d435e85e9056e17bc06b806d017628643168351023a0dd42fd89cf0c3a102c31687810efe1cc43af87751e863ce42ac85530ab903d6185806d128a03d445788ee81eb01b44a280f508d7123c61243518c5a2bdc2be915516d104763168b110afa4902001c0d700da25140018351093e1af408e430b8006035c036894505fe03d445784f5061503d600180d70c5a01b44a282ff08d62514036800305fe04ac179830708ea15f456e8b1115d603d436887d688eb0bfc09582f3060e000c6a3840505ee2514036862d0f264444390842501a6056c38381890c861ada1a8c00301ae01b44a28475115e13bc1a88489177e369466444ef88ea22bc00180d70c5a01b44a282ff09de13d62be8a9d16222bac57b84a10816098c79f44ef8e8e467c3d18c9919622edc5c48b5c88eb000c06b806d128a11d42478c89176236945a74475928a01b406b80030c5a0bfc558846b88d615f456e8a9d16222bac57b84071e7e1284131446ba2aa203c5c0411d91de04721bad15516b9000e4a286bd128a01b400188ef0617035c4a2806d023b18b418540038006035c0368945082604ac45790fd090a0adc25a870b01a60b0c375878b1e7e2d0206bc94500da01dc62b406d80ee01b415b80d7023a338c5828b7703d60b04164c6eb0f163cfa0b6c2ff063e2abc32c812509e9) (ReplayFast.packedGroup 6 0xe160f283848d0702347f546738b7614ca326c07f05690eae00f83aa8c8f0d7c01244f9878613e41af85208bc317846b24643828a0ef2134c2af04d117866c181111b4d176e16d91dc8b6f16e427245a786d20ef22d1c6e50581048e1f3839881a3048c0ad817701a11586303910a8abb0eec29941c3883604a40e1855b9e0e12120e1c47f09020efc0948f6481eb03d40e18c788ab300043fc847588ea36ba2aac1e5042d154e06585f08a2317ec80883071e89141e01b879889df2c2457f849715e511d623a8dca894f0f74201449f80021fe224ec29104190db61b68bce88eb08546dc44319152226c24b889481cf3cf401280e7086d108689e894b094a250a1f6c953078b125c4a44387807603c21bbc6f10f490dc606180c50be10db60bd815a86b33ecc70343538c2a17c2174ca7f0406337a14fc41b090109b630d901106e107162c290d282db16147a8416b861a1dba0a8c31b211d04961828065055a099206bc007002e012c1c383b280db10641df405580da17dc02a88ab01ae05440b6816b0bf618743bf8725038a1084092814f153d04962fd921d024907162fd82e90c3905ae38b8c63169213ac90e85e115fd05460b680030bee0bfc31f81af082604ac223829f0456056c24a82b7057a3f940749041038a0c1c2a88ad521aa318a092caef023a23c206bc055000601b42fb82ff0c7e22ac0b681af01ae1394200909d02560d4a06bc16d0006114c0a885ef056e035c6228c65024a2b4a06bc2ff000606bc229816d0bee18fc8c2812b04da03a406b830715a607ac16086e10dda43545c28cf3196a3ebc4b14151853e31146328ad319ce049628381eb05821b843928c39125e04745a3405580da01541b685ef024a10dc21a80e921c205441c1835f04560d620a8c06d00aa0db400185ef024a10d421b861705b20af407482bf02660e841bb8f65077e3cac1fe900b1e5a05240a8870907923ac471d8e9702d6026c352871507e904961b685ef00aa01b42fb82ff0c7e43840928358874f2e3c58d810112050ba67a482e8824b000c17f812b1f36111c233812509b23bac3c2436d80aa01b414f90e106b3187c3c0874d0dc643d4174c62d09d646240f58ac9158e2a4c2058766829f07ac0a740e38002205a02ac06d01c601542f785e9057a10dc074915103f60b644d88ed6845704ac242405580aa01b407183591362000c14f83530e52069c08582e905b210dc21e8ed7082a00f41e1838303f6168c0e684c307d608aa1acc05501c601b41ac84370bce45421acc003053e0ba41a9c00309c2139409283fb09850a7e00182ff082604ac1458023053d0ba617f81a702923dca14fc44722621212136c12b22810716001812b1f36111c26c80d681c7000c036845301c626c46308ce72339035e17f815d093a3e5a03bc07d00f60ca202ac06d00aa17dc17f863f00ee46fc05cc2d91bbd01de2fb800305fe18fc19390eb00ee17bc2f482bf05d2119c06b810b09621e347ff822a80ef0c9c19280030bee0bfc31f8d7b017201dc21b81c502921384272900b2442430a0e2c327064a000c17f828b2266005432983c509bd01de05c8003064e1ca4085807705fe17dc875863f0bce105421880d707861e340e282ed04570b6474b8f311e563c142ab8b85196a04044b141c585fe0a2c00687a08173000c1938729021601dc17f8d7b064a17dc31f8435087a179c20a83c301ae454416c8e971e563c6c029835301720524272900b10c6430a05cc04105fe04cc7bc828b1d623b5c0df816b017200c435040d789be16d432b4055800601b417f845108a6218c16c80d70bde17a415e846706ea08c402a86f30cb60bd484284b109b2015c7ff81c502c23f0411541c58bda17bc074843306da336a02ac0d70bd2000c036845108a6218c17f82eb00aa335c2aa815a80ab035c19382bd000617a41ba82310bde119c03685f708a60b64228886305fe2eac31f80e9086607ec1ac805509621e347ff83ec80ab04cc8dd83090cae083402a88290b6e07ac0e240d780da000c22982d908a2218c17f8d7b08ea09b417890f301ae13640b08fc3045726c46d740d780ee17dc00182ff1af611d487984b11ffe1144379908509ae0bc408182f31756114c31f84c5026603a421784330292053406b85e506da33940e6822b012a16fc14f89b100a63a0c7608ec71d9a3b54020816f04de0f24389429f9da638dc7848f151df23adc196829e84db11d403b82ff1af601b4001845108a6218c5d58325078a09b41d3815b09c60bb4258878d1ffe114c16c81f506b20fb64d88ec31db6155c76943a7864a11442aa84d921d2179c309865101be0fb47ee843a84db0bfc001845108a6218c23a8325078a17dc31f842f074e138c258865322ae44cc0a6849e838b3b047638e2f1d863b3c0e2802b04d9127e2df80ae878b0fec2009156874f0c9423a82ff1af6000c2aa81492002136487486130ca20a2c06f83ed00460e6a1accb15170a32d41d38962862313ac2ad411d894a04720b6c003035e0bfc0b685e30bd20f1431f416d800646140d782ff063e0c44178834b0bba0aac0b6801504610c460019185035e0bfc23a831f05e20d2c1559095046214ac00a8fa680db127c18882b700da15744be842106b2122c614449f89de15ec316831100da157424f81eb1592122c66e449f9772))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21bc31488af0a8a20520dec12b032f17bc17940fb8026001c07d80f0831b184477e40fb81f610c404580870982382a07dc08b010e13042098013000e43f4075403f81f600fc0c681970c5206f414d44bf8bd2179c09590fd05fe43320dec83d10de021c03c804703790a6e01f81970c52224a0cbc0fb007e06344378089010e065c449860f065222bc44a830d000223bc14d86231e2d0a6e30780fb10de021c03c8013000e115431280f1037647fc45b41bd8fb206ec16c8aa2832f065c01f886f11c603ec30988b30bce0b5c41e886f092e226424a804b097e43f414d81bd1d6912fe0248047088a12fc74643af8096011c79284451d2d065e07d803f031a21bc250860f1082021c03c8047037622dc0cc81011cfe1894740418d90de2144314860f10a61284425403f81f600fc3e286170bf220ac16c82b9115a486201fc18d10de00fc0cb87cf092e1f320cbc86f0c2e03ec0438079033206ec16c8d9c807f06342f38495007e21bc0cc819521fa1ee201fc82f031a21bc01f84c70922123c2fc861d0f161c0c19887810e62000424a85e90bce0ae48cd80d308ba065c88c843b075e43f43f043af8c2e03ec043807903760b641d78eb8832f065c3f3445da1fa1fa201fc5f910de18743c58703066a1e243a284d5014200fc198827102e60f342f384950f021a9c22e80010cbd11768658670832f0c1c17f82f3023604ac8148884831b03ec0cb8641010e185c04584c10319065e0cb80fb00f2021c0dd861710de022c16c845d10a613043ed81991d7911762fc886f01f618743c4874500f2021c0dd85e908ba1f143e087b705721ee48cd80d31a05117630b82d90bd2004c00391ff01d63784329839382560c6617f82f2832f03ec0438617011612ec0c6c2d91bc103ee22e83190a4e144407d889511361f6c2058f410efe1c947c6884081f7144404580870a4e130418c886f08ba185c2fc803f01f61ed444685670f9a1224230861d0aa204243c4827f0e8a133c266818d032e0f3c34486f707421854291839305b647d207dc617065617e43ef8f410aa204243bf827f0e4a159408e80fa8acb011c2b2883481f73d043c487451fae1dfc392840b20fa112c07d86a28fbf17a43e7855120fa0c1c08d91c88acf20cc2b385508a23149c28888808acf01240238f0105963a8a2b2c2db2349144604580870a4e13042f3847f063211742ee85e9002e144417d82f1077e159c8de452786321174437808b010e149c25d864f0aca17e430e87890e8a1f7c26683ef105e42cc46780010fc6205c3f7854910411f8e0f2880b0a92127a3efc4910fc515962ee83030c7e179c7f2822a8a4f1774043801319a60bec18f867f0cba222409891bd0aca10fe39a8002863321bc22e843f0632149a3d7c0e1231919c687e87ae863312542fc83190ce2225c49887c10fbe200c439493182021f2244bc8330f9a1fa441cc2b910e519c62f48087002604c437c4319892a0c0c18c86711066125c41a4671892a0c0c18c886b092e04043e743198bba179c18c847e8a4f21ac293886e887f21bc21f886b0a4f1284440443f88ba17e4309843f10660ae4901867105a510fe309849510de125c21f8889112d10fe437849708ba12542fc8047087e18743bf86ed0e4a113441c82b905a6149c67d8766907317e430e877f0e4a11341c88835105a200c41c85f9126120e602480471a26199c2748549107124c6023852719f6199a401c5dd0bce174c17d90fd0fbe12448cf85790c7d10fe4378497092a10fc444804b008e012474788350406200a444c5dd0bce24c2224c40708911c3e29481088c23011c1658e9888bb1c3c308883d112622240238013000e1f64078845d0202252606e8e428c23179c4378013000e18a430792010c22189421880f1116e47fc8fc847f1fca4162218c86f0862128424d888c91e3000447748b78fb612843e646118c1e22bc30880490026001c40a8883240603c43e680dd1cd92056024804710291c3e4378049008e000438786290c1e184490088af11de11544a48815894223c445b8e91102925262ee85e7112a126c446893188fe3f948de48f1809601242508445116e20541018efe91df215c25088648e1f0b6c3ec80471aee1c3c44948e39172128444948af9066128442048a9a0263f52453cdb90a52376244fc2fd21bd0ede1db852085771c3411482ba8e1b161487145af8b021c32188c57b06210ab62bd91b6817b0bf405e42a7855a0a9c04940ed80763df407640cd8c2616bc32c40bb8cb20a3405d82f5019a04c2439c0d92335219e2d290ee909312c48554829868e209e1439166904b0c8c1908092900f12b427147d785f6332a3dbc1950922133a032c0651a6d1ea623687b680230bfc0408083065200423d2c1111ae91e4e18181af02c11e4624a84e08f1b2f5c2478bdc8d4b3b7c3528ef28f0b05840ae80c1229d1dae2c390d28ec700940938cf88ec3168414085c48e6f16842b847299b3a47f46ac47279fd2039238ec5f50a491c561bc841508751c362cd85708e17126c56547098c8a3b32383c05700b20bda372cc2b091e313a36fc64d0b891b467818e331d851ade7888f1d0c8a3c7a323c05b0c8d1aae0c481588d4b191477846a185fe444a14fc48f173504a6094829e8d2705141df464d81221932140c281050e15c2343c07b208d) (ReplayFast.packedGroup 6 0x374c1d08097065613148de80b51b6a416c33c86b5033e05946c140e58076429a05ac03b0a3e41e2059c189004e10cc81b84e0804f062405a802709ca138425585e0804f09f404b841d098a0cac0d0802709ae0d743448097098a36046be83cb07ee0822013c42d08a209f405a8097002e009c20e84c5065606840c4804d0bee138c1cb80e51b0a35f43948169008a0f4c0cf86b10d5e1a747fe870500be02cc6b581571ae60bb46bc82710a1619c20abc277046e35e419d86708167361408d80b322d2055a072c4510312138c1cb842d04fa025c00b8027098a0cac0be916901ca058c25440e5812e05f413e80b5004e005c026832b098a17dc6ca8d8d1b1e05a40228357033e1acc3588ffd00be08cc06a8663037e07846c481fb0a3e46f205ac097002e01743c9827d004e1074262832b03420e3c46381a311a21acc358868d1ffa039402f80b5063622ea1c7c18908a613843448d82863717fc30c8fd10b9509f604b801703120c6c27284e306ba0cac2628d631abe0f2c3448d4d02ca09f40cf431b80ba1e4c00b831b071d12a6843819e871f06243d284e11ace114421683971382357c2228d4d02fa353c09091690d46270a18dc3ef0312025c02e8793002e0cac1b784c50e1e05f437b845309ae1c4418d819f0d5e35346b3873907a6111425489ef0bf60e3c30e471187420e5c6af470f87420e5c6af832b012e005c2628d4f02c6067c35887110e1e1e9626b8d648e1f04846b384bd07a61ea46b046a388da3582255c4d7030a10dc20b810a863705a40b28e44802f005c255831b0d4604dc09d870f1a9d1c9e23281308e1f000402b83fb0802054218dc6a3026e12ac1d08017031217dc21984e1030e46f418d92211b26015c86146f789c211ec21b46a3802e062435185c306991a8e0c485f7002e142c8f345cd87060084075450b867e4252255c4ab086600ec0998fc7026e364a255c5f7237a12ac21b84510a1615e409d813d19ee407430085ff165512ae0c4813b026e04cc21684ab09c1142e09d8137026606245f2845309c210dc255c47b1ca50a9e1da847e802f17dc0c484e508a210cc8de863d09c604ec09b813300ba353c00b818909ca10cc2fb8453054e46f409d851918ae26c40fa8d52854f17dc8de82a703121394219845109c604ec09e81370266017467b850b100e12cc6a78131002612aa285c57906de1a8c2e485cd0bfe0b0c37387510a32142c65846a38af2407232fc00b0cbd12ae25884b3100e18f4098831f002e007c15f82f10956015c58986a289570084005858307050a9e09e85f71156203a00bc18100ae162c2558383002e008415344ab8302015c003800b054f04c425582a70d4702bc0a8834a8d13061408746718f4a355a0d0c0b10341197e010838283430594088813b004e1c9c0d042cb9dee0b2c789464b93f623340cc89b48513267c4bb820313f5074e0e982891fe5032e08f82110196023408543e184220234087436387c20d8c1cf40fb8b0603ea021c04100860b4a314c58920d51896256848085230a44108461181ba47ba0fdc03d03f5159e248914c86d717ac240848506d63c1a2b2c3e30779144679e8434898f34e42cf856e898316344674431860240e21d7c589237906ee3038ea70ed9047e7ec820e816702cc0b1811e81f713dc2b8408b8b3a15c201fc86b01f600fc41784c1011618a47ab84950cb6195c0dd8629000221bc02580490862132c1d78101088a1f1c42f8efe875f011c2dc8ea08377021c03c92088117131c288886f105e04043ec82b909821834045808700f206ec16c87c51d760ebc79781950976466c3dc80d30fa9144641784c7098203ec024831f05b63bec1658f16898f130402382db1d2d130641780fb09821444080803f0c52125432d830710de125c306800105720b4437786f10dc61c6c37f87ed098e282c7de8844898f131c22a8885231a00fc3148495010e01e48e18a0b03761f52288c03f0c52125400087c7098e115450585108a4f45ec3be451190de125c3e7808700f2012c02381bb0f8a1f543dc87cb032a397c2228e3e898313043e444d5860e3b92260c82f0202011c16d8d768863012c0238e81088a3afa0c6c54d1f1d03ee07d886b205a21bc7a0877f1e86022c04384c108620634440443190de022c04384c111020004025804909423c9c77e870f1076150c416418d809212840c6864a853713f438640fb81f621bc14d88930c5210c447884c78026001c22a80f088630a6c3e6829b112618a407d886f08620374263888288630a6c44980490002215c2188e6b0a8a480a218c29b01f6189c449429b88620a6c07d886f008e135408080010a2218a425088ef08aa222c06e86271c81144614d84d50202022c04384c110de011c47182db1d31135641e886f115e18a2218c0fb10de004c00380f10862238c263c45511e110c614d808b010e130431482db086111763028ea70c9510c602391a510790a6e43787d9116e18a207dc08b010e1304437829b098e135414d90110f021c6c43780fb0116021c2608079008e382c21891191106123c3e685e101ba06d42128133080a117226ac29b0116021c26084d51126000490244d590de131e2508e0a853703ec44a886f008e1f6c2f08189053622e47a087810f121c6c3a287ed11164464218911b11350a6e0008865112a)) (q (ReplayFast.packedGroup 6 0x921e4c6590985071e1e583cf07923cd2062c0c5038d267e272817b09bd02ae32d84e10156137a079c1c701e614824c5c7db07ca1c324bec4010b891e5e17e82290f2d1afe35f82f88d030164340496389d207a428749538936125c5fe4951863e24fe17d82f0927b037c87b493b956e239c548822f130d15de615849313b50eee27f83bb0aed24ce11480fa9263315c2bf8ad291e3167432b48ef8dc61352031c27100c523ae32d8745092a1eda26ac7410dfa06647de84d5099d238e1f283bc8eab2f043aa80d913d1237640a80e112691e460c487908843237406c842091bb24f407088d0918f15ec63148bd8cbe10ea3e7c8c3134e06644e242c5a2f60b12055c0ab0f9d22ee302923491730c0c49d44c78b02131a0e1c01f03850196181806480ab140c02a48b78926439a129c2531f851a768c2869c8c530abc314408b8b02022a004c01d001109a62c4826882cf16040b340bb864a02ea3b1c2ff0ec518ee3178b648553161c15440638132018a0e1c00b03850476302811c802315fc31d4009801200423b0c5810ec109a6180826891670bec55748af896e41ea456cbf1181212845ff48ab85f633e244dc0a321751fb623e87ec913303ac077803b225d225e01b835f07050ce619c863e851f0a3c10848958b120d72449d0131e81223625a90aa90a31624157885104d1222e0bd9060911306540b148858bea477a3e7c3df0f9d036e24980db19f9220620983171ff121ce25681da8fd30c043f447a185fe04ac3d0486b85fe4162432c4331ef508be080811283bb08bc0ee47b5807610cc7be80f084130c7c1048a0a8ef3160c3da463783d215521abc2fb06ad15563bc86370ea21bac2aa485f8afe07ac3a686e30aab1554286485381ba2b720b0c2ff02c121460fa81f90b1240ca36dc0d901ba26aa29bc537052108de2fe86da84130d241a382090cb1052e0a58a5080bb017411b86d086cb0d947b3484b80fa425a0a5c14b14911c1e38380e101b224e21ecc3d9077921160ae803302b521062c28fee907b0c043ef483b818204c23cdc0330f35044e06c81131bda463241ac365073520ce1f286ce905f365c6cd82151b31099e2c2822905fa099a414c31f15a1209e2cd829a8b43168484645cf8b9e3d2a35fc6bf05e1205e010800f01d5205606e80d913bd202e02d83e322c9200e31e83468fdf326c2508cba8fdb06044a8449d893a15c23f4c2af068d1f9e7058e0d0c8a37aa3d4c7a91bf51b66121906d0581027604e86d88fc701ac0ac47e1857218443c08f408fbf16240df47db8b0a08a42ba47d985fe06fa3e7c29322d51f3607787288f8b3e2415a47c186060d2a29ac53522c51ee62d982e30c7d1ed627b85208f570f8c23e83bc8aa70f7426b84ba8207474c08182f8877f195c2f2856e875b0eb40b2428d8192154a118c28d07ca15b41df80230e6a08c2342c09310ce1a1485547a99be20e8c70240298052383a3d2cf3f17011c3e17e870e8eab2f0449f47398e72036406e898a8e7323ac07088bc81e700ec079473782ee400233ec8db01c222ea1fac67d07e91c462f982df19fd1c3e7b7817f05e11c1e46680dd13c51c1638287070332064c4b54707946a06444bb470591ba235c0ca88ba820b158c51b40b5820a02d237bc45120151ad606c819c8d3b396c35a80030bda1a72363c451086d058e0b1879e8d6b0bec38346b38922268a358c30d1c211abe0c880d91ca91a8e2058472812f387404b467b8cf61a8c69e82351a851a8e11b82391b591a7602d805921011a3602c80570d170bec17a467b9a8236ac11d8dc28433086416246798b12416233ac303224d19c62bd91368cd3016402d90828c7308a417e80bd04ce177e0528ff080e3084c03885708baf12443a345af8e9a488c2eb850e8abf157c7428b008aab175c160452f919e000a28fd01b1fa911be2bf846e8a1706bc27044ab97d603844e244a98bbe18e439b442181ba279a0ddc30d03750fde46380e112650fb621083ed12b50f6e3058c54876340642aa417582f605d4669438f863e2b4441b8fa905f60e3a1cbc2b90c16080c2e5852f0eaa1b821c7c8290fad0d762fb8f5086af0c7c1a342a5844e3dba151c00d20dd09f60f483f084130fac41341fb87d60f8c85a41e18046006c00a800d05fe36420a7c5fb0afe053a0dfc5f70c7d068e24d921a834318143458fb4827700ec21a405f89fa16ba014c13b0052017a0cfc0c1018a12020b3c59b216904ee09d805e82cb0f6c1ce41638f5646ba0abc4df01561382072c0e5027204d471340e59c3604ec7544097812e384a05ace151ca604dc73140b39c9a04dc72e40979cbe04dc72740739c8e04dc72b405f9c4604d470b402982723a92013c1e903ca2a7200bc32b098a17dc04b8017004e10cc6ef8029060618fc02f8db501660cec6e9905b047619e433d86b50cd2067c03982a48167009c2198029031217dc18184e51bbe142c1a5405f831200ec2c4851f03f6008c8e24029804e10cc0598017065613142fb80b504663dac2c580290ef636d2014c0970052017c33a86790d8e1ad40cf807302ce058c0b28d9305463a4c1768e9a816b02d40c48027086613942fb8156816b02d40c480270866139400b8dd301ca36d411d83b1130d03960728026816b062401384330166139400b85f7016a055e17d9094816b) (ReplayFast.packedGroup 6 0xb0c37184d517b9005602486330c5a174c5cb891d002a30320ecc12f113102ae3078453015506760698013082601243198631064a3d7c0ec84ad0c4a05f416c8d2f1a623454222819d17f50766000832500263e6c20985f708c210d401d835f19b60ad417f812b088e076482042b588c201240db8d1b0f9e405c68b82b5074d0c96009841321ee08ac24284ad025e118444c41d9800233e417b865303b102ae00084ad230e02ac13f430b9a6243dc2228f5f1a5d0ad60ca819112310a6e2d4829a84ff12b432b4087884a3ee43db40138c5e18b4602858104fe021c5ff8049172218cc1c786ff0e860ad414a85c507de004c183832d09a2417a009c38f0dfe18bc3168c050b0209fc0438bff00922e44198819513861f640098fa908b234ca009c0010c5e18b460285810fb22fa413f838f0dfe0ad414a85c507de021c5ff8049172218cc2e38325064e0c2c603835d1f0a034c24a8657077e17947fb8571014e004a185c62f165a0c943168c050b021f645f485470a823004521821118060dfc18582031a450e3e317827f0ba6171c3c186f10c36301c7d48541060e290c6018fab16590ad6317862d180a160413f808717fe01245c8832f066a0c1c0ca90d720be270c2f485e506320a363f6856e84ff18bc316859d1809021e317862d180a167404385e50bd218bc3168c0504fe02340488325045a454c01086be84ff0004146862f10ba0ad432e84b3012602540438613073a18b460285e518062cb42ee84c500922e4442d88590b02149404590c312fa270c10991671486080c6948d251a32348469383d5031609fc38942b580020a34317862d180a021c0248b910c1e301c42e85c7060e0c9c04984010b0226542e2428d8c5e18b460280870bca1c34024807f056a131a043c62f0c5a30141188087096216aa118c3250b5a1962043c0010c5e021c6038049172218b4602885d0ba6171c2ce858121ae15045218307064e300c5968093040625f416782950df5021e000862f00922e443168c0510ba171c2ce858121ae0c1c1938093132a25f203cc4ff0ac90126316862f063e012403c84ad180a435c000804900f212b4317862d180a12c4259831f0d1a0bec2f48951045a024c0d88f9280f318bc03c862d180a012404385e90bca193c37c87ed22c1021e31780790c5a4374602407980920c7c34682fb096a12dc03c80011f2216742c0834b0f1e171203cc001009212dc25a8495063e1a3417d86330c5a171c60680791836322c7e6407980020c7c346838f0c5a24745fc8b35021e04043138d1680972f5c07089bc80930c7c023862d0c5e417c6024047941617742f3831f0cba0bec33f823108fd00fe25684e0802b23bc1614013860e0bb43558330800f0a34085400180f2204401f8087000e004c03c800101d60c0c82c804b035e16f4272400180f217cc04380150002011c02585e1068218fc21e92210a9a01e200ac007010e004c078804b007e005402385e1081e06bc3e58e4300921fca025c0010c4e01e2000cddf000200fc03c8453109e012c3e3440f810e011c6ef83450bc10d762e385d10cdd01e603c87fa81c70c0c7fd407980f2218c1ae886f00f2038c42a80870026001c16d80f10d221fe40d7889086bb01e407184c503f3118c16d8dde81c7000403c882d1e7e1e0437181f90d96038a0fcc1f9000201e441685890c020d7441c889084af0c0444241f980f236a20cdc5bf214506366ce8de10996377200ac007002a06340f940899f76000a03cc03f010e01e4157818d05b61fda03cc08900f2001c00a82db03e61fdc2a4819b0b7e208468e87c4809301246a98d55042a355a0cdc007002603ac00a81f3010e15242df882103361f2c68790a31cc9066e04385f7215e1bda0c6c0870602001c00a90b723d9035e08082b9081d012e42a800110ae021c03c804b008e004c00380f1007e1fe46ef80dd035e419c4414087833640840c6849f0336022404387111b6a20c46e9825701ad063600a818d000e07e40cd854b05bd035e01f818d0b86152437b80d6831b1c440c69123139d063624f818d011201e415a80e30532374a408c54d1b51127e4f188110a9a127a4e7cda9010e01e40238013000e273a4f3c2b91ec1278e815819a939f06cc07585e09063012410a8dc08f9311146ec419b8f9220c40cd48839c8239c42228e749063001c009841d01e203746ac419b808e066c44188310ab304046bb419b8336377c228803e833715640cd88630ff2034c00088570bfe466c15c882c8ab3066c4318001031a06244168f3f0f161c0c859833503be0a542ac49b588be377a430c433070d1fe602387291b51066e0c68089010e15344da8329033615043fc830d1f411fe6000804910c23bd43fc419b8a9a066a2acc0490ab126d601f854d1b523d5c2f9808700f2114c4da85b323f647fc29281b2936b3d5c229854d1b52183c0238013000e195c26c80f10e51213e22b803e90570c3477a47f7809211d20c6cf8f031a150c427418d905606343fb820323c106360c682de82bf00ec0af49ab8b0a440488249a385de17c2104c2fb063e33ac10448a59d8e189c765488f8d12060c41b45a78c6a223a09cc5a7027204dc73045a79a6a04d4715447980ae229204cc0991c72028471a40998132026c7854235846a38ba20dc47907c6169a20cc41b0832))) (q (q (ReplayFast.packedGroup 6 0x3ea42d981be857b183c41481e7063e435c50582bd1eb2060421888b283cf17dc2298f57037a0cdc1a085b71f5106f67ab905920e63e8c8df40ab847e183c00c81bd0bee1cd444080ab011222bc0878685071e0db42bf82d5036e079c0098a45074e25b20dec5d3047e183c00c81f522a2114c447808906c21a141c781bd06da06dc16a851f03cf079c75987cf032a19ba1b0c58106c11a16598891b138e302c1178bf48ba700642b3c5f70e690db658d836d134d147e0098a4514862904382896d092e159a1d3c1950ba50db65c78b93045e240a187c40b05690a362ce858121ae417c2f485e5051a0bca11fcbe5061e006417d836d063e1bcc342868b074e02240d580130ee61e0c7ea823f0a3d0e9e18780190d0a1a2c04482fb06da0e9a345c31f0d1a0bec2fb863f008e3eec459868b0c66401434dc0cf026220ec45e468b863e0bec25981750cba0d9c1a54685803220f4187451f8026147c599423f802608fc55f45ff8bee46f21d3c9c71816124435a891a86db15e40df8018861f24541b68133061e06dc1d38b99032217fa1d3c30f06da04cc0d5836d02660c3c0db86851726064c1d3468586da0644099830f036e17fe23082d91d750e9e5c98461171e0ee45c888af074d0c3e1b680190bfe12341878681180d0c3e00c85f70e6a0db42ff848d0d02300455c881b061d1a0603a866d895a24f22ffc01906da17dc336873517ca1a045c78aa50bfe0c3e0f5830e8d030c2c00981910e8e1e543c083071e823f543798bf68cdb00641b685f700262e546098bf5032217fc7a0901d0cda1e0437180d9058e1cd411e8abc811317dc44a82ff01110db64de80190bee0db2117c193045d0e9e1d3810f1d01067e0cf88988cff12345ed466f92322fcc597819112b906ae4de849117b906960d581a51eb20004095868a8c9f0dbc43c876681af183406b4649896a1972319c2b30c650d4615982ab035215a41a880928c8f1bcc2a7452f863e1a343e088b90a5e069425f85690cb114be18f868d0f8222e40d28569057a392432e85e507ba131c2974633881e15a41a842bd863e0af45054047895a011a2e9c5671f961aca00cc01917ad0d8630783750b3a38641df90d703b60c9c2e9429b8a822f8200cc01905362f7c3c6801306c2004c1df82ef0c6e28f22e9c4bb00fe19342d4400180021a0223cc00108f1106600084188413000410445d1800222aa2d6c0011015168600085a08b5700047fb45a980021a12288c0010a21168e00088248ad30004433453b80021d8a0a8c00102a1039e00080e68a13000466d44fb800246d2273c00122cd1346000914a899700043dd44ab800242f224fc00121d1118e00090f0888f0004829442980023d6a056c0010159103e0008f90812700040494025800200921eac0011e790c262ce822906110efe2ce870d045217b42f2909b1ede1fb432b429b80322f7c5ec878d0026101c5f2919f1e820bbc185877f0b3a0a6c3868be11652139c91942bd9c52196200cc01901c2124c5ef891517b20eec0f48a3c80332f7c00c83bf057a270446180dd077607a44b643bf8be60db606d8bde861301e432b40db85fe448c7dd80548033006415e80db123e230c0708cfd122d036e06d801985fe0064184891517ca0db43644309800212b425f88af0611036e5f289bd01b62f621ddc88723b10ee624b889286db122c5ed406d895a1894036848286c315041858ab50ee61d3c5f0838d029648ba192cf5f0a750c2e2bf8ab485df15ec5f142bd892626f203ac59d095a09fc03a905f0bce022c1768624856b07a413bc4e904570ae49198d8683f714246fa41bd8afe15ec560419d800221248618e0082e702940ae4079a13601e404541178b0213f40b381fb1eaa0ef40118648812b0bf44d54013802618ac5f3408786fa474421d404980de46b401a8778802b0bfc0de822a80270054316801317de18cc2e98bf91ec22472009c0950c1e005400980490ba616742c0886b21ae09fc0ed8547060e125408b8087171a26fc5f68a3f032a07a42d14087937a021c5c54117822e2faa043c6330ba2038404341178c6618c460589c5165e1cec25584290f5d01d625685eb0bca11fc2b4827e802b004c04a88af0826067421d807506fa005401b86a1009244b40db800b02160c5c1339119071e045c3138728822f240c46182ef1235025602482d91a0101d6009819d0c5a01d400a80951836183c15a4095802a18b448e8049172e004c0ce86330c622f0c34d82b5097e2cd45fc89c90202064408b40158c5a2474009819d00920254192860f002a03644e482ff02560db422340958026067488c8453064901d600080130826067421d91191f3617dc024862f057a0d842c184f70e2a336c2f88fdd0c1e118426284ad0c4a18fc87b88af02fa0b9c17183b905b203ec6958d2f1a5a345469885ad00a209dc022817306160f4c049809500e90d8600985f70826067421d911907060d7c1b090f7090a12b4230860f1346426a1c7caa511ce24ec0c8898685df07ac3578914857b000430984fd0b5217c415e82bf19b6191c1dd82ef09090dae7db87b7060e125482f435d89ee022a192c62d1822306c2fb86330c621cd45598ac0856b0004209843b1f3617dc38a837d09f6336c01285f1025e0daa0cec013033a02ac30780d3009224545c586330ba6) (ReplayFast.packedGroup 6 0xf1c87d44978f8a333424b8cb28d1f1f14670467786e62b12332c51d0a9d198647a8203125518e684a84e481db10cc07645958b2a37922e7c2031199172e895873d0a650f361e983cd1bf116566f383a31bd115f60e9853701f5156e7b4878e872b37cc1ca8dfc8aaf082c7fa834a8a6337049068db4893306c42b4446986fe1ea20dac07d011a06d2233c4671b7d0d861b088ad12a6303a233cdbb074636f2226cdcd0746373a20fca6f151a129453c4411a10a458c0ed43d1944a040452d421b8d86086a1dbcd9f1b4d0e3e4c4848d159100b631a9025053200b20e0c41303820d7c2424355891a274a188c977091a29c216ec49313410ab624c8b3885172e0c59f42798b124662124c63d076d087e65c848d13f107b66ed8de30aae37120f1c62d08990706209855b024100160028b45000a24b40e080050b9d07064a281c10c0218643c086e3000a015454186cb161907063b586010c321e0437181fd000a2254642803114c104f6371803183d245ca016c13d03ca0922002c00511ea07040028031005a288c30f87890d3202dc4c181910393036408c41c1805a00c4002899714422a3c06c81e503d900b60188005005902de30f87870d8a02da016c945005902de14c81e5043500b6016861f0f021e1c3a686c5016e009c1d48a9d02d70a6410d40b7945a11bc506402d944200b459140318ed600145118b41005b13ac2bd81e90ced001605b8005005a00c43b581c90c0218643c3875b0f021b8c3bf853d02d61b2c1c781c1231e23a20e0c99303c626320b5c6e30a7a2364316918f043e25ec278923302d625cc20589810d0225d2018c76b0c0218643c086e3006207020f1c4f103c5087e8c781fd12e1081e46086db120d078e10183910a6100c636580308393185c16e8617038711846ef41c191ae463c4b540d58506034614885c4816f2514002402d8a92001200ac1df2165001630086190f021b8c00280151552180430c87810dc645cc2b380fd231e23b436588de802b00b4002861705ba02dc00186010c321e04371918d01a60ae43bf86ed0c5a1af480e87c707a2070c168810d060e3a5c17f87a1040e04ac00a86c109b21a3a05bc711224500b600281e30c0218643bf86ed0f021b8c15c8895005a172c57588ed21f246042b082d3060e2c4410186f3161500b60f18005112a000c30086190f021b8c8c691730efe185c16e880d11be29ac01680d5038207241c880d0800b001420f86010c321e04371874d075207a405b88db231e25c2002c1e3083e180430c87810e9a0ea4156875f222e13ac2bd877f0dda1b8c31682b9203a07a48bf8767016e00140218595080a102c5328a5d08ce1a820f1c6010c321e0437181e3043e18e4485421f8c0218643c086e303c61d341d4841f03d2463436d88d683c7180430c87810e9a1b8c0f1821f0f7628da10fc5630751078e2c48601043e242c3ec81e2843f18643c0874d075207a451941e38afa2eda05bc57b1e7e1dfc316860105720a2c80e4031a31a239406c8984800b00c488b84eb0c5a180415c918d03c61d9c0218355016e001433286cd082211a41888e2104f2087a31cd18f1365109e1b984268baf043c0be901700f605dc3f1457d8fc22ec2226c57d0bad07263bf86ed00aa113415c863912360c348c040d189e218b43c086e30efe0bfc8c692330392034c2058fb101a204ac080894c889b107c619402d805a42ca068c77f0e4a1e04371844d080a21e47ee8e95021a043c06480d083931e04371877f10f248ca016c02d0391193e3f789d08b9f13cc4ec45c78b8e173a0e1c021038518e600c8c148667124419940bb811a02ea2e7c6310b9d13ce300883880bb0a5402e44518b0a18e206ac2b90dda148c0809181005a158418386f3116100b601686ed0572010c31680d4883f187c3c086e30e9a18b4275864f055910361b9892287a32d04619810112510a2e27587f1083e199a13dc489092227ca103c12b0faa42e400f80c30515070622887f307a1035606a86ed0202460416981c104f6081c35c866109e6103433346a18d4229223fbc12b1ee505ae2c7816a8fe7043480b8417086d1fbe24489d28fdb2dcc24889a08f9f257c47e830d12151f2e30085fd16f51f1e44e8c248f8b1fbc24d8ca488d711ac62447bb8d962ab23dbcb3f091e2ce23c6c2db068d1e0e4cc8491167d1dce527849112dd1d8e524849312dd1d0e0ca90248857124c070842a8e772ad42be8be28b2b05ac18685950aa1141e7ce85070f2516562ca809c8e2b0794859409d9e7e1e2c381816b07ae3e1c189816901391bfe30082b901ba466a37dd18d0ac204447c346f7835e000a378c08d141d0ac61828884854f0ac424a82a6873f02441cf46c9811e0fac83246bfa15e138a35ac4af09c51276109849c8b6f05f42db46b38c9606440ca89568d5f3c1c06f46ab89421eda350c48f149d1a2e18088508d0b17dc20985f087ff0fe41ff809285df0bbc5ef413b827610da33fcf9f09c919be2fd848909363e121dcc4890771174e249848b13e5098e252840b0916098c7a045b7817e02d2162c40701c20b1421245b3832a1284449451f8c5a2a0a15dc2fd0575117633f89bc874f0ae443a436d86023eea1b0c8ad093612945f9433780322f9a192c10108b908fe0d787c081570c9485a4019803208fc05582fb063e)) (q (ReplayFast.packedGroup 6 0x1af20ffc08d011e16c20a8c12705ed053e7b3907707ce14aa072c5ad01c904960118d508087096c3c2402f82ce185c281802f04ce0abc1ab852e805f059c30b82f1055e0494032878d03be0c1c0a785fb20221dbc2a887810efe0f5c3a686e30dda0ea452a8b4510520ae46f78eaf246e3d2c289804305a208040ff802f016213b42cb876910f6198a092c50302ce0c0c1788279055e185c032878d081a04942a783110b3e0542188c30304f2233c1fc8150824b1624114812485e3140c133c1f500c9094e11482f0846f0c442488ec482cf140c0b342258352099a0b3c22502ce00cc0ef90b30066077c1f8857908de001459f8999163a2a4c12982371faa0adc3c58229066508961d38224881b017c11481f4874f18041d38032844b059c01987831332077c34885c9167220f4324416782ce00cc0ef90b3000a160401981df07e219241128253904e2d0a112c03303be3f543c086e305fa0b1c0df83d482cf059c01981df07e215ec8598b4482cf00cc2c0840d00be059c2cd81f504a60c0415788cf044a1a2c4be85ab001e06a41ec84310c7e12bc17690a8881b00cc0ef83f10066077c859803303be2d0c3248fd5104a1e041ea922c87ff10ec01c83fd8e5a03aa019c08b00660f764ea8b4109e624a2164c9a923c62e6a111c89f1f9202f2019c3dd0446019430b82d7000a07a413e82c908a200cc1ea8e648157160402f81d301550f76511860100ca25bc002861b0f021b8c23787af1422114452443d59332038459c43bb881a24521aacac509262622191c4370276173421a432181ba0eea162c48906a906961f581a4837b17cc0de41178b36045a146c07f0d91068e19586b2833f124c162412d82662372051c19f2231019e33b806680cb022c051812d0c2e068c2c482af1cb601943c68323064215a42d483ff0c26153a0d1c12d03460a34001436784fa11bc508428d8346028c096831f06060a32111c1e9216504b6051812d0c52088c13443579cb60d5c1ea85da86af396c1578589119e25f41fd83fd0b46191a111c31f044610c40ba84ab0b4a0f74467412d834604b4051808b05f60c7c14690e104fa1dcc2378a15140a286a164c80d05921922096c08b0346028c18f82fb1ae2185c14686f321c222cc3e58367025a0d5c28f876486cf1f2c850901c825b17dc18f868d05f604b40df836705b6200a1abc6190f021b8c33f882c8347185c05182fb063e1a340d18633011e0b6c40541a385b60d5a0a7c14f14b1028e33780a314b2022c62c814f918e09f2051c4fb029e028c2c48821055e40443bf8f430f021d342fd8811011202f438781a318861664526470f8e9a1c3c4938e2d18791c3e63f859914bd13ee051814f0b12208415790110efe3d0c0458811011213ec0d18c3e89f717ec63e8cb91c5a2552228c22908a200dc019800b001e445426085ed0e1e4412260c7db13160ef2051c4c1029e185c314826905b647743f48f69014613ea414c57b14aa00c45a244c1829e18a4134861704460b6c8ee87e9035212ac18383fb09821dba412c5f706d919be0a782af0179068e0d192110cdd20860d786170bb517262e385c92039053e04588251042053c414482181162094419808b1042209652888251071213e2df85fe90732e0438a8b10906711bc56a4831801a155a416cadd13221ebc54e414f829e2842414ca1f08de2a1a410d0110f021b8c4104825a0221e043718acd0d962d02410c80d04f909ce13987128f1b0c0c3c64811825643447c484950bc615441838318901b00c4324480b8d1a0d240d4840e8ff7471c0f587388ae715cc52847118e2223a23fcc461225d04be09781c08f8b13dc2c18575106603ea27ec4fd1b611c7644d834e8117161c38e808a8d0b0bec18f828c8cff079436587831771022e04586538b0e12662fa91bc87ab06a424c43538b8a13944cf826783621682045c0050ef2022c01bc451006e099a045c53d011507762e182810cfd022e30b82d7011615244da41378c2a1a12045c0050ef20df41bc86690a12185c002808b0ef20df427b86690bea07741ea8352811700143bc91ad0b0613dc2a487c50afa185c16b808b0b3a194c03a81bf05ce118409b47f3885a0d4a0eec57d03b9194e2998583097a171432686ce897b16e425e85328c9315fc54945738afe28421efc5b90f510f761ef83dd0cb90d9e20783670c9113f66de82151b9d02ae2ce86130a8613f40554137836e3bec75d8e3b1e623c9475881370a52192a0cec5890ca619540ce4309845215cc184470f8e1e04c23f8c48f15891fbe14187c084f709ec52747e38b02392a066c32101991e6e4ed848d188905de0c1810f02ee10c21ffc32106460ffc46747659ae2200213dc4891499075e10781d303ae022a10fc27b043d11362268dd0854f0a9c3b240e587ca195a059c0e5016634d22b9c5e5011501a6034879b09c913fe2b8857309fe0ef2019c4510066099a3f0c5a10ae11b6e2bf89888b9317247b143298db60ca40cc89fc8f8f45b4630432992221b6c4dc42f185e20ca4178817f05ed1f168958fbf0add1eee048820c8d9b1b3446847a1815e024a3b3c09120191a3e3158f3a892f125c347473d984a15fc562430b86162f7a388c57f12511b6e0c98191178d1b364ac819512211b0661d8b3b061a2e7235ec49118791ae6359890c878f) (ReplayFast.packedGroup 6 0x10b40e6848108fe031c2b682df04be378433d8d770f922bc20e6c4f70b0e1484045859d0a7a1f1410982df1bc211d420f41578a3a07c2038c5f51f7600dc27b84c70b0e03ec29985c500e217d47dd80fb02ae094481741578aba13dc2fa8fbb01f60aa41738120810f077401b84f7098e19a42fa8fbb0496055c26f85b901f608b423c80870aba12040908419039a0aa2043c5b90a66021c07d422d8496137c2dc822d01f5092e0ee8547006e19a42c384db06a602e20eec0370a7a13942dc80fb04261004270854709ee131c334858703ba12bc04987b104961474045859a849713dc817852083bb16e429980fb0bea3eec043c4f70b0e01c625e83bd0a4209440a240378a92021c33986690b0e17d429e85c30b7601c419c86bf006e0f8c257840e810f19cc7af84f70b0e0a0404385470a7a170c2dd80fb049e092c045852118ba0d7c1c081bf049a3e7c32681dd09c6176c21982df08fa0564014846b1bb1092e2dd80fb049640ba043c6730b0e151c27b82810b8616ec3868f9f03ba138c20d808708bd176e27b8587077a1b3c0a2824b0a410c7618e91e68b9f11d452b45cd801600841d582a8879716e41e545c998ba29bc1c88a468b63009c50681eb145916b64508a8703ca2c4217cca0914062694338897e85ef3b8c17c42f585ee0bd22d5c15d108a1f422d4c195239e187c18388eb0f11127e1018db888d727bc1c889ca87eb0fd41c8891f03222e621fac94703222eea1f5c5bf20b10f2e4538de283e705f434481f285eb23b40f288de858b127c149c4ad04fe0a4c32d429f83021eac2d08532818f031c818406187960e8c03040bf87d6024a04dc0bf10c1018604d83f500c1098634a8118802b0b1435081e50f6e0b1400a829f0d420a6433582610c6a1b2c83a86e7060e1b5417f812b12ca0bd200ac01504c20c0c23590590dc911ae2c082c50466000c13042c58b520b1413091250dca005601787b708d6005404545a98cd616a437282c504c2001404ac12b01290a7e14f8ba08b530b14892826086670b6c19943c992e2036446d41a383461ae2000c4d100020f222d3c0dd0b4e44a2021c04303e911a623480188b471cec80d459f85be39ca2b2c51d06fd158e52b81e515a514be1d0839b004204346c144f9801a4292260c465097112de4d88a8503ca2c3a1bbc18709a1089e1138002859f181c16783770ed9123e15c830d1dd1119e10183b18d960a641d843c3891e037426a83638dc61c6c16185d9221d0b2e69e8d43042a34fa0e5c5470a92072c13ac08b17c9072e2a4854717ca145c28e81df0a92070c4a2853d0b0e09943c086e30ed6051435782c70396034c01b91150095099630d90110bfa30620f8c2df040900de0e185470a9214f42c3803703be14740f882651fb60f641de82db04e90aee54890c1158509d68958205124228f45948be1109a2f9a132c54705b607c401b89450fd2001413a903d04c9092e2dd824b01f509d60f887e9000a070c4a2807d00f601fc1de802105fa08a46d941f1806e14740e1853d0a9244ac2a381f100fe0ef47ff814505b609d42dc82ba84eb151c3f48549040a2cdc60e8b99061a37520f8c0370a2e14740e181f10a8e15244a2853d2256016c2c3903d04ea3f6c1ec83c3077a024404783e50fc240bc01c82cb0b8a45c45f28d3b08ce2694503820312fd0b2e1028be484eb00dc2a4851d038614f4895854704ae0b5c13a8205166e30745238b991056305a13ac945207a170c3cb83c0806f25142c384f90ef200dc2c384f90ef2070c2a385490d9e0d7c0f8827506fa0b6c4da427580fe02442e88d4883e3151c4a2853d0b0e17d40f884f909ee1de436787c5011e033c30a89a283e3145c0f882cb004204c403d903d04ca09d406f426585fa161c49982290b760992165c4c1078507c67ed83ab1ab60ef20f7c1f103de00920f9d0430901070e2b190d70c1e0d7482f85e90b3a161c2a481c3039a0b2c2e2824b07563f6c0f9852f04ea159418b86f9095a116405c42cb8ac6070c28e854921ae183c82f83e30bea0d8c16b82cb089f135c6ef4363a0be1a1425683af1fb61592165c68709761fe422c8dde8387158c27b854921ae183c1ae86f320be0f8c1b1805b0b0e17d4290808b0d9e12dc25682cb081e0b5c0e142cb86de435c30786f30426417c24a85f90fc60fbc16583a5a37a0b5a165c4751512291c5188a6f07220e94165872b089d166e2988a568ac717d406f83e30e6a1a4a082c563020a079455641a38c96068c0c98bc486cf22542b4850321c20d9a2ccc89503e9165e01780048ad317dc2a8c2ff1f7511b66ed8de108da362a297c94503e914ae88285ed0fb5147e62c8b41061a2e8a289c17902f620da280c7f7098513ee086904300160084178436586ca1ea2279cf6d094d13b62e788be8957074c141825e88a301f4849440d8f52188c41a43fb9c7a3bb411d8f0c850b0a147d44291851e0a447d44045808a376209cd08522c6195a059c165073a458c36f40978166025c1d181391d5a04e470f8e5086670ccc1a443f9902e407a1f8c6830c9a130a0e8c4130bee0c5c0e841cb839612721abca7f092225fa199d04d068d0c460f5914885ef07ac0f488d4800f001c280810a85e30e0c21c42d18afe07ac7b142c58fe22b2a146c3fb051a171213ccc3907223172100c64f058a)))) (q (q (q (ReplayFast.packedGroup 6 0x189424185e705260394162406d808e1a040774047895a01d402385f31ad221cc41b87b900d9011e02b807102f2011c03a8005230e12b423182d90d0210846ac405780ea12b402b827e80e301d4256865b00af179c06f847e809312d41f290f6807f3d5c19e8836806f10f42838002806b41a40c1834a802f00dc00b85470a9200d401f808508bd00d602b85470a922f9402b85470a7a09e402b854718ca00d402b854718c217d439a853d00ae151c62e804909e2163c296875b0f4e1d5c3af801700e200d44db82a680e3005c02b85470bd6104c04f85870a4200d43b58945136e0dbc2bb84051e6601c204fc017082625142fa80c5013e096c905409f802e151c2a4841308be00dc02b8547128a138423d8d3b13b5021e3488988810b005c01a866c803716ec32e4017803600dc27085490a8e117c29e85470a92006c01b84e302ca005c16d8dd8810713f452b40178a8e021429e8087002e0d6c04540178a8e00dc00d853d010e020c4a2858709c606fc00b84e10a923174235892f013e1ca4124817d0f3a00a204fc5f5085e185408f408389c616e40414087802e006c01b84e109c6170c2dc8035078214f42a385490b0e0b6c043805718ba172404f842f015e06fc32e82e11b7207b41018b84815f14f42a385170bea251430a8f750be1027e01b854705b610ec8218729125d025e8de8004810f022c23a85c8810b161c2fa83a4802f006c01b84e30b8614f42a485470a3a0df40458c5d0b92449c3bb8085105e25144ed83f5002e0b2a042c01b006e138c29e854709c210b428a85b90bea047c2f487f301070a3c32e408180961c1c1c883f680e34474615401b8ed6006a02cc20314ad006e2a3865300ae125402c8ba900361954622853d18ba00d461c8609136e2f242c385f50816295c6308ad30ac613c414c85250f36276c03882c701b224ba038c6e70dc21b543978667048a11cc15b821d1a21006e02b8c390036015c29e8c5d00e213c452b8ad3072e2d1a038c53d0a92421401a801b00ae194c62e8c1b07220b7c7944059806a015c4db8653003612542c383f1128a1e6c29e8a5718ba012402c81ff0b8a135c7878ba905321a3c58c4059a092412c2e24057806a194c002401b8a8e01c4041801b010a0204261853d041a163402c8057006a0bdc18f82d7000a20fc6dc88b50406204a038c0af010e01c432985470b0e025c29e8c5d0a9200d48079085013e14a406a8db8813f16342c3853d18ba00dc01a85f5098a3c8c75a8f21038e2ea42928053013e318443e89db0b22062c38940af8ca6427a04bc5c3010d01c62a4808b0b0e17d403882550c7d01c601a80050a7a022c7ed8123012e022c28e85c30bea161c7c48035214601c204bc4b10966103a043c5870bea46f42c685870a8e0b5c22785c4806f161c24c803680e3081439d845d101e2f9a01bc03709ba151c05c40378ed600dc2c380710b8a15242a380351fb6041c0ab800517c901c601b912704aa251491240378a8e00da024c6030c1232da01bc049006e25143b59224809300dc1a1912680731c2476c40378ca6161c2fa85250b0e00dc2e2808b09b625f429e81b302f2197442582df042211d4546897f147223841108a30806f022c16c85370b9d00d627b8669006e131c0248087006a01c404b80390ec21ad43d040398092021c0388401012e0c5c2a38945007200d4007800b0a9219a422f84e1053e40d469d85e11189025e043804900e20c5c2fa8fbb01da251401c80970b72137426d80fb05c21f9c3aa8d64812f021c0248071062e161c2a380370a9219a42e2822508be02e2038c0c709ee0124043803d0a8e03b401b853d03be07140078549098e0e7433483bd0a6616e404b822505be081403882ba812f13dc0248087007a003c01b84c7077a14cc2dc81c5018e03b429e8039006a077c2a4839d0cd202bc2d0831d09c616e4057858d128a19a424a829f0852042404b80711585025e2268153012e165419689ba818f13dc0248087007a151c01b853d006a1524263839d0cd2031c07985b9015e168418e81f117c903ce06380490a8e021c4a28039006a17d407d8fbb13b60b9c69d40ed8bea0d742ce853303860b847dd40c78092021c01e80390a8e251406384dd087a10846b240c78b0e13dc0438547006e152429e84c7073a19a42e2822502ae2f92043c0490a8e003401b85490a7a13dc2c3808b0a4212741be845f0b3501c651e82650f0e1b140b58b8a8093071403885470a9213dc2c38049039615d48178274809307142a38037010e251402485870b8a01c427b84c70a9219a406385cd01e603b422f84de81db1f8c21480af20c60894025859e818f00dc3f189450092161c2e28669018e10a4057822500ed031e2c381bf006e13dc26382e105c6420c0908642810f071403884f70b0e16e407d8533205e072c0a282a905c206fa038c08700e2135c06380370a9214f427b84c7073a151c3298156818f151c01b808700e2135c4a285870b8a136429e84f70cd2022c29080c70ed6012405785a1095e1f1410985ce818f151c01b853d0116317427b85870a42021c03884d7128a1d8426c8549098e0e74334845f01da0de4108909f04ae0124057829f1a7625fc23584fc80e3021c2a380370a9214f427b84c7073a19a42c380710b722514271822508be055c04585211136) (ReplayFast.packedGroup 6 0x23b207bc8cb11a6232446688bf0c560c3a079c54101ae03c402b8043014603cc40b854718bd03ce00680f681e30a0c105853f0a8a0a8a06bc0d70a82072a066c55f05ea064c07e40578086183c50540439bbe17cc0cd800d0086104c37884b900ae110c7f980cd09f210f202bc043082e035c0bc805681af14c401a40cd806a14c4148853f0a8a03341518ff280af07d481d851d0879010e6ef8043006a10d409d843701d613e402b81c110820eac06b80f1064615f429840f18a8a083c29840d78be60cfc7dd4057886e10d400685f31eba1534084404388f604ec7e38436801b003402180f100ae03cc06b847b107610da079c043001a03c402b854d09c206a400b869a81e3377c2f980f109be13841a0907281e3377c01a80f1067a0d141a0905901e614fc2c18103034a14c2081c7b3020503ce006854d1bbe03c41a280d7008600d42f9832308260ebc09781f5098614c40488541042103c627280d7008600342a6801703ce0c8c209904a81af377c01a85f3011a05ec0c384310a82005c09181f5042214c2021c3030be641cc7ce400d806a17cc0068303230a06bc2858f9d0ad6035c3c9815b014e06040498541002e0aac12480430a61035e2a680d7122a00347c1814f0451035e00681af1bbe0c0c7ce80350be608747c481230b5603048a780f1106214c2006c11d0a82153401a8171001a07fc06b86611b81035e0778d651afe0f52057c0ef015d0036077800d015f1c1c6b2400d815e377c07785f30bc20d0431f81a51bbe03bc0de85e1068a003401a81710426074c079867b0e7239a400b80d6815f00d405788f4801b377c07780350f3a029c7f8800d041e084c6e0820311e906f66ef80ef0a9a00d40b885f3037a399c10781dd122a0e442b284fd068a048a0eecddf006a159410941bd8a9a03bc3d480fa836b092427c820e81af035c10c412f9bbe0d040de411da0d21a2427041139cd21a943aa40ff81fa0bd4013822f0abd03ee0258d6481ef00d40b88ddf0a620d1470583ed092e0d842f0839101ee14bc6fd40d783ca07a442982f480d300d46ef8345036a3fcc29840378a82083a01ac8d902e2086c01a80d3006e101407f8a230202035c3c88112806f00dc01a80fb0a961dec0ee80ff00d209a207fc21b006a077409780d311b205c451182b9045e463453886e108161bb439280d72302047424a8307106e2a0207dc0fb03ba00dc12b8322806b0774180821b006e00d410d88d902e2093c10d88d902e2036472180ff0bc2377c46c821b01b20774119832b067a0d1473b8e6f04e20c5437a86dd0541077610d80fb006e23640b882250496096c06c82190a7e152c5178a3d03ba341212dc171006e03ec10d822504962364127c10101b2390a125d043021a41a42db91ad0871089646c8171202e092a097c03701f617cc44c912f06da04ba10dc03712dd03ee0b8803701f623643b191d90e461bac0b5918d144500d60869069006a16da07dc8d902d603bc4b883d1144a044c7218189021a043c2db800b207d00de33a8303006e060c073c17d01ca0bca01bc2250436039c01b889501f5086e52881f5142207ac74440fb91b203c44a48a48806f15045298a2311b205c401b8a4901ba086c07d4037860617cc44a80e91f7600da073c253044a0c0c1279099003e002c01080e720ae3a742a6814a84a704340bb800b0bad089646c822502e1093e127817082ab09740aa424fa0d22364125cd83044b0404511421983ea390c73481010b6105c6525854102e1084e2f083450a6100d608680350016177a039cd3503ea39a407e8027040601ca0d2c51b034905c661a8171015e23da0eec39b1fba407a0e5c2130f660772067d1190262033c00580210a8e0bc20b8cc35044a05c410c80af840602bc0e58dc0843303644cd4171986a08946ef81711aca13e41078dc10406266c5ad81930496369c34a83450dc648c429841cb84261ecc49f4171986a072c10c8a9703ca0b1c00b86e702e22d7210cc84116c2093c16386e70ea20ea410c424f83d2086612b8b5c839730d40bc82b90406086400b81ca8497064c08c4225844a150461a41cb83d2072a124c28f0fdd091608390ad119d089629183030be63eec89286f7044908b62a3837e84530c0c2f98fbb0cea4494114837f18be00da114d0730f51089618190590b7e19d489281f50f82377c19d828f0a61087618181af02b605f42f0421b82020e442978e9f202e39ea106c0ef1ab107fe1cd839d00461eea0f6c54d06fd0776147893e83b30a3c14183468173150415780b90a61073600b81f48397079457541c7850e0a120e2c2b9227e0c348f98215059d06ce1b985a6834b16240fa419d89d20b420c7c4e9006207a48c9418b9b4223a20bcc5f3075d05ae06e83c882af471c1d0837302a70eec06c89cc828b11d446c4123867e18e2084c03b102e03ac62f851506e103ee2a68a3c80c70654070877d0e461c0c35686eb066a0cc46d18063058d03ce1ad84aa81cb032408640df89660672030c1af034900ae015806081ab16e42798656810b08a42f184a90109031e1748b78818b00540c78c2281730d6c1098628815f0a3c6e0409f851e36e2042c2fd04a501d60ef803280e307a414c885f043501b661180150641015e896845303b1011e02b80470b72201a023d187095a011c03681ad0292)) (q (ReplayFast.packedGroup 6 0x9347dd40078a06001c051c64100ca0e84281837f0a8210446178c211e323102003c64100ca15041d0860f1eae17cc2298895000e10440db82050742197c08481311ab21ca46ce8d8b026a232204ac627001901ce22d800d22a101be229800c80d300348754065988e019403480190a9a3112034c5490a8e301a032c0650ca600bc61f406580ca2f6c2a480050c2e16042a181f505ae075c019806916e23474292406996d2330c24f8a7280cb0c24002405d985e2cf449289e71841016606e836280a71b4402e82391d8d01465178a8b14da29f40808325094217640d0404f85f6013630782db00371a342f38349068e02a400d80430556070c024865d090e169423c40438c2607646dc860f00861fa40fa806500b23172024c4b509cd010e00d85e90726006c023861303b236e41a383490c1e010c0638b7f14622d8c0f480530b7e06fa021c04701520624309802f00862d744d087ed11261a4424a8b4f0cba0484024828708f1006e1a383490d1a0d4400d404399aa29ec1018b728037010c1a384950035010e307804f14ae184c30781d91b720d240c487e900860134101805080a72d5402980dd125d014e29382c680a3183c5a3804f8692062430981d90fd2183c021804d1b72013c10180510516224a028c3490312184c0ec87e90c1e010c026804f1b72080c59f404f8692184c3f481890c1e010c527827b11250136307861318ba013c0268a7d077229d2027cb7507722daa026c6130c1e317415c804d06362c0a026c3b90e2a2be2021c1d90086013462e8a6d15da1c545af404d9b720134525820316b61224454404d96c6127c537404399362d6424f8a66807f005c3e3403585be03bc0db802b006900460088781007e3cfc02180110f0201bc421404380e600fc00887811faa02ac43b401180861cc437186d3009e014c0268051012a028c00881df058e0b0406985d9222a2064123806910d9004604a803f0da6013402880108147025401f86d3009a014405180118116004443840a386de077c2d7851d10e10256039804305fa16140df4043808621a2034c63508ed010e0218053009e1cc485f86a700e6013443688b7012a1f92021c0a3008620640ef86d300d20134028824305321ff2051c8710da60134028801180222062039c03f00d20cac002406f807e17ec30d803e80d3211c329803f005e21c2021c08b007f00fc037804300d201cc40f90cb032a1aa434b81c90f7d01ce03780690f7e01bc03480171046010c027804d0322036409f86a91f2a0fcc163406f808601bc03981910f7901ce037804310fe013c02680732196050c09f8809091a124c0698805225a1ffa039c6a91f2a01bc3fa8043231e1ef2037c1e50532010c0268051048601cc0c8806f0f8501ce36a8701204901be15c804d00a20a640f286d88087010c3f240699b4221fa01fc03f108d010e021887e80af0374247404b81ba308a021c2ff0be6010a01fc03f10fd010e220863e807f11041724031805e00c4021846f163e1e040258aa70e62165c0b3802f012a00fc5cf404b806200bc5d0403fa0fa00fc79c4043805e2e74018c03106ce059a018c0430c3e1e04371846f00962a4c0188a1080970efc2cb40438c3e1dfc7a187810e3600542cb816708de010c04a804b18a22d246168c3b188e0ae47bf81fb0c75012e00a861f08de1dfc7a18043101e165c0b38095060a187c3c587030f02012c6fa90b3056e2ce459d82631679012e31587dd0b2e00bc0ef8505017a088c14a82b70e3e0c4c3ba86c1080e2ce2021cad515962a4c35d8ac6807f046c1da852a804b009428482a4806f15c44718574806b108472c402b86521b32013c17b017d00362a08547006e07b4006817903e9003600680270a9a114410880350b8614c2013c037006a377c2f9854d004e05f480b80e5021a41a41298177081a007c00580af00de012c1078072804f153401b85f3004e0e2c0fa8125229e091470287a9122a03ec2f0813302aa352c6fd802b1be1009e6ef862302e200dc01a85f3017200fc20687a90f6642141cd8535027214c47c1833b0b7e14940138112807f2f7c0f48db4806f377c01f8037086a10f420a80e900860cf40a485d08087150401f83030be63eec021803f006e10d421e80e906064264288824923aa00341134037806e14642ff403780ae00dc2a281ca806f015c151803680af010c01a884f0a61009e0138d7f05e9010e021851b0bfd010e2cc803f80ae00fc01e851d024a15341c1403f9bbe188c2a3800d00ae01a42a68043014617cc3bd843909f617bc2f0803f016a0d8473e80d9137901a62a68ddf07f2015c021800d0be624542a3877b0872188c2f780b500d2076c08383de816b3da43c7836480d3377c48a80570be6151c3bd84390bde01a42a0840c80d3015c3bd80430146003401a81710f3a1a1c2a080cf016a03da02bc057087a151c0348171006a36d40608531001a0abc07f40c189f2003401a81710aae06d4180853f01fd01a627c800d00d1015e6ef80d7067e0cec079837b00ae03ac06180c105e5015e6ef80d701e20d1401a80f306f6177c0b880430146015c2a0854b001a0cfc19d80e7042603dc69d811b07da0dbc100811d0e66048c08186e70ea21a8c4a68963129d048e006817117aa2cfa08ecf950e9e040c47e896311fd040e3658031055e) (ReplayFast.packedGroup 6 0x19e400c403980723b6a01ac90f17bd00665f28019006a165c5ef4035802e00d45ef8043056206ac01f4043803200fc00181aa807f2f9400c803f0026168c30f403f806a1dac5ef403597ca006430f87810a06004c1778747002a02240d54019807e2f7c00c8be50b0200bc01a80851652487455a403f97ca187c3c58703007e005c4a28a3d137a2f743298743171500fe0768945002e2f943b58abb1586261c2488653154a16cc5ec403597be14940b3402781de3b3c0ab8e648003018401a80270002039400f80ed007e010c6118b9b13c2320c0ca85fd21b243b2021c0ed01ca00fc30b8027006a0b5c34889a113fe26cc4bc82030762127c4c8828f041e075444f403f804e059a01ac53d004e000400a80350c3e1e0401f8043140218b48dc874680870394000801f018a1a442d48b9a807f00d400080e5003e00fc6118b9b0b520004013801513ca43144b8403f806a187c3c0871b0e9a00042a18019004e005468486910fd627b201ac0010a86006401380150c3e1e043a6871b006a010c1b9803f0845010e000861f0f161c0c3c48745004e03946118b9b06d6273201fc5d500ea143a01ac61f0f161c0c3c48745006a0394000802718462e6c1b589e0806b000400a881d01c22754013c01f00c2167432b90d7030e38641ba82ff004e04ac4468093006a1f8c22380a702b900d60248172804f007c1ba80e5000200c403080ed003e167432b849521ae0c1c00a81170f96186c3c48745189213341f787e3052a0b345d14001804e007c424804700c2167486b85810cae13fc25982ed000206b44be82ff02e5009e01981cd008e007c03090d7109238642ce86570966037c03c807d09a1007e013803f00a6007c032803521662d0201ac035008e007c03290b30c92010a032c0270b02007c2ee81df0a4a00ca021cbb921660ab200fc035002e007a013c0670c1e0184029802716fe01940f48a30804f00d42ee91230c1e0184023861318ba014c0218bc901ea009c91986e10f5e0be2033c60f00c2184c62e8053008600d40238bc901ea12dc11580658c1e018401a804709ea009c5b18321125d0186072800480a7005c01a4027806a005c01a80470c1e184c0298c5d01ea2d54643802714c5014e61280e50bf218743c080050c2617740b3805302da006439e885f00ce2b7a029c03501ca00140b385dd02da1cf402385f90c820e84032861b0c5e1e0480e86e321fe0ab201ac03501ca01842fc861d0f021b8c0188053169e45cc0ef8c6b0e62308c00285e5006616742c0856f076a3ce425f8c7280c3005401a803100c217e4348861d0f021b8c0298c3f097e00cc5e989a080c3039400280ed0812039400285f90c3a1e0438d8731084a31242c084090bf238b407085e50b3a15bc1da847708e23ce424a8b5d0d3e417c15c8a1c80a700d407280ed000900fe2f285e9007d013e00d87d6808713a42788cec807f227c328870c806b007c3b580ed0006013c3078034803f007c3078c56803f007c01f860f14ad00fe307861318ba009c01f8407185500fe3078c38804f0ad4318818e803f183c5a3401b863e1a3417d801b008e06bc0d8801f1416196405d8026803f006c0d7809501ca011c021803f063e06c40ba82fb0bce17a44a886f9003e10840728bc90f360f1c615401f808e04c400f883b037e10dc36390670d3619742c590ce8037025418f82fb00a6282c00d8175063e0bec04a833280a7025418f82fb00a6018432c801b80361e32029c31f02ea0bec199404d8da2014c11a8e3480870134076831f05f6010c86b404d867a0d0402690d681cb013c8168208809f0c7c02740d59a16133a00dc3450035018e4a28a31002e29fc4bf80d5151a0d5c0728a6300c629ba072c76b0105035606a888881af005426940d5894229ba05ec1eb017903462f78f72819f13a4305813d0dde1d5c7d6902707b502ce30681010dda1c948c08fcb0895020e2a480e50a8e033c32980ed0b0e005c29e80b3010603440e880d50b8a035c23083de81af035c3ec820081a3161c0418547002e14842f58d6c8107194c2c3853d0166151c072837d0cca022c62e80e701d21e64068808281d314f42c380b30cca022c5f28c5d15a630e41c883fa8107022c5f2808315e229bc1c28bba81070e4404140e78a8e005c23040e5819e194c0768587002e16ec4b3864d0d06196432b84bb082606fc171848481af2f64009873b233e2f92067c0ed0ca6184c30785870a9202cc16b800518ba30e48d18be4818f07d40194011802209ca04ec0110139030e0088fec818300440dc40bf80223f8205ec57f0aa9001e05e8627000e2dc428181f51b5d02f60038b710a0602e60fa8db4816b15fc48240958c1e025410440af815e064c0c88bbc815f24240ca894a814705fc0c0883680ff189c102400780fe19040bc800700ca140c2a083a10822189c2b3846880ff190403283a10a0602bc1bf80b50d0e028c2a083a102ca01fa05ac5890c1e17cc054863f09ae0c048a840af815e0af400340af812a0b52054c5b903b5028e20184a71ad101fe1d0807f080212ec22d83df03b5001e7ab80070b723ea40ed81870aa5001e00383270c8201942a083a10c1e001c1488db90a2601ec2f98837210a12cc0c08185014622541028d9d021242ec38287291a7613b2003c5f3000e16743f181db00f2))) (q (q (ReplayFast.packedGroup 6 0x4454003403180ea00c402182ff012e0152021c07f0086104c2818033062e014c1fe86c68087001c317846f0c3e1e04371850300660e3c0ef8747058e1c4406c804280ff187c3c0885f0066077c2e3850306aa021c39e880080d3001c38584ee804f115c006401d8faa001a007c06908ae004c05480bb00fe01a422980c308ae41fc7c1800f004612cc2589089210a007426c80750c4e14fc29c872903ee051200ec0bb018602a40348457002601fc013801d20fd009e0e380c3096612c404980a5017601a426c80a908ae004c229807f20fe00847c180a302b201a422980c308ae02ec054801300fe41fc7c1908500ea189c29f8d5903ea009a061c06908ae114c116806903b602a422b80130c4e14d410240278ff6009a05dc06908ae114c11640a9815201a2051c0470146058409840b982d619f205bc7a90766004a054c4d7015102be22b8013001e41fc03f402d805a10fa053c02d01b502760169122812f00b47dd4095805a032a045c02d023d02160168524810700b407c407d805a428a03cc02d215d019e0169072805f00b431f4001800200bc30b801703f100be00085870c2e004c01780830a7a018427b808b1fb6172c03391d10ee240bc0e78137006d019e28e8fdb222a019416d820480cb16e41ec853280c300b40008587012d00be3b5800080332a4c4cc8743167d00165d38012800300b400080db02cd00060178001000a2d042b483a6800300bc00080610efe1bb43c086e300ce0064119807900ca2d3c37d8b9a80f301843c587030efe1bb47a187810dc623f43e987cf12161e7c8b98def062609bc10a809c8033000403385fb0c5601843c086e3003204cc3c587030efe3d0c03c88fd0fa61f3c49b88ed12161e7c8b9832f0ede33d40b4823d053a0a5c1eb87ad018501e600080610f161c0c3bf86ed0f021b8c0328b9b169e15848d781112319019600080610f021b8c032406780022e044af86ff191101960fe8b408033471c00c918d05ba2072030d0110f49014e2098033135a0ffa017c26700a600bc1ee4053805a0c0c1c44019a31a2d3a003c0530a8e00640038079177d0066029800d0032114c59e8c21185e249415c80dd0202184434a8114807f0814009401980fa014c006809508b5001e0428925007e131403280070c5600642bf807d098a18ac00a902314b900fe042806700a61504492800700ca15fc0f58053014e00fc05781b300c102be63a838d14b900fe016803f0e961d4c7a1875d0dd60b0416382b701ba31d417f89dd1f7631da053c05300ca07ac281823308a602e2033c065124a001c315857f03d6019c611807d811200fa033c41d01ba035a032c03f00ca4494029406580ce0194003864115ea12e482e8af716e207d46db406780ca019c492805315ee15340fa8013142e2dc4029807d1b6a114c56c40958a9a014a003c053188e001c042c065187d014e016803f188a014c2a8800480f300b406d803e80cf00b4891803e80a73114017805300cb251401f4053988a014c133405d86e6004a01fc92500ca311403380d91036021401f81910c3a01e43c4403f807e017400b8bbe810b00b403380d900ba187c3c0878910be1a6408c81910e6a2aaa03ac02d0e69019e4ba802d00ca27dc02e89af016e1cd44c7406580ba019416a8dde80cb00fc22980ef102a189c6ac40618a9a004a01fc061007e151c03280070c1e27cc65c821f129a2da4477918e80cb0184623806513e2267446482b9061a0c944f54065988e01945b388f916b2036403a406580ba02bc623806104420fb40b1403f807e018602e8b9e807f30f46228065007e03b462390110f121d1410089d1032a4434617403f807e274462185030c3e1e040f18060807f017401f80850c6a124403340858e2e187c3c08747188e02142bd89f5032a413c06a40858c3e1e243a289f3032a443464c4071805a0eba033c9f304fa08da032c167074e2da202ec06500ba3112032c03303be42cc59e405d801a0194229805d0026019c5ac89eb18ce0ae42a3842b06e63262033c06700e2232447c82b90a8e067c4a681eb031501c6033805d002601c42a38b69145201f60f481b280e3151c0384067801a019422989df169624d4096806680e3037420381fd13ce1ba42e98721084d019603e806500e2311c00380850a8e2532042cc47000e02142a38b68810b311c003822f0a8e27ca03ecb59192e27ac4a0918f0326036437480798d320462032c07100ca249406c89d080cb249403a899d020201948c64075894218143158491032608bc2648cc10e820c1c35386e30282051c161811b04820adc8e98a9880e327c45b3894b01b2019e8c7810100cb1ba434c811480bb003422a8457002a0172030cac900a71dac61f40438db6275201fc033000a00040fa83bf0b3a161402387df04aa094414684fe806b25a4518402d8be60b6c67f40198afe0c42009c0190a822f8401682fd002500b600c803520b1004e00c8547005a2f7c0098a3d061618da016c02d003217cc39a8ab4805b28f400c854717be0e343a986d70e0600d4172905905fe00b403889a6805b00d400c82e5005a2e2a01ac63d003200d4281833700862e2c00c858117c600fc2c7829a807f00fc55a81eb06b22ca2024c6271d9d010e00c85410032003451e81790a8e07d4313863d03b216fc23a403f8c7a) (ReplayFast.packedGroup 6 0x2006c00d034502fe2a58000817b003484840bb801a147a05bc00d0d8102d600687ce815f0a4400040ad801a1d9a055c00d040d02a60068736814f00340824077801a01da041c00d0105029622b80008147188400040998c1e000204bc4550001024e0068bc4811b00345cd408b801a06da043c00d122501fe006890c80f300345924071801a23ca037c00d146901a60068b2080cb00345934061801a2f4202fc453000101760068b9c80670bfc039803280b7003402782ff00e6138c00381a701a1013e00682ff0ece01dc0c384d906ee016c02782eb2171016e006876705fe140202cc00314b101161db8000804f0b54006c001001a189c013403791b228ac4f38a68804f00042a68001006e0114077800d08b6009c6ac4051873200fa01ec4c1007a3782022c00100560c0c01b800d08b60fac071403780020034313803700b201148d68001008a00dc02c830120b2096438e404580e2000402285bd05c901160008037001a11542a08fdd008a151c0fa8003086610b402c806f0656188402e808b111636e4028809908ea36bc6f08dcb0abe16b41e684a31a8a09bc11d80be80a316fc03c4037800201440218541001a189c02c845500de000c2608037007e3d7c1ce839b011e0084393846c806f0004037800d08aa01642ad8001001a189c2a083ad0006170c1a6828f006d0146001800100b201bc00680511ed211542a088170736189c3c7803e80a3000400684550a82016440b839b09f2189c01f820f006f000400686271b72150402c806f0a8e170c2dc91dd03ea0d3423a830711b236bc0288de3019a14a401b4059800201bc044405581ba016413040538a7e000201ec03d078a256a01ec4a50079011e2e0802e807b126c4a140358a820002015c54d0001005e2a3800180ea01fc0308001002e000c029806900b601fc032805f0056015435587490e06409401e4001814601d40348001006a0294023407f8006016c01a807100fe02ac000407f8a7a194c03f8071012d01fe03880a9016e0004274850d0ea61bac8b9807e80cf02347e2405d83ea00b40be802901fa36ba009cdd70026376202dc9450145002634e80088067065c003402580e60bfc0248033000e016c2f583690b1600940f7815f0a4101260398086804f019c05a802700e2019c05a8017012600343fd81f5238e024c1bf804900ba054a013c0270125019e1818067002e0c0c06981af0176029c1a7823f1f46028a053c2ab035e0c0c0ad80ad1f3a0acc00b80710f2642c403580a7015e000205dc1af09c60c0c03340b580de005c00080a700de02ec06c806f00a902c625082b9020206ea055c06900a6029631580bc80270e8c00940a188ca130a003c481000d021e241800680fb121c00340738256001a008c0a10021018e31e85aa809f0bfc0624011879e0042023c00300a500d603f8065014a02ec0f982db0ab1007e61a8a15033a29aa00dc30d144d00664528ed11cca3a0c7598ed907a602c422280c08007000c2a6860f0032003c0448072800701d400c800f003e02dc00180ed000213a40274019803200d400d8075003e011c0318547016e01a4233807e80c7314c56684671681011e0308547174500660238035003601d400f85030a9e018c00c8ba5019e2c72031cacf019e2a4a00cc035003e01d400d81e9001e217c14c86c30dfa1d0410b8019040619c462589d706d6316a023c0750036007c00785490a9a025c0fa80b7010e000405482d709d2347c7b14035806a006c5194035808e018c03a8047001e006c04380970069013e03480b500fd00d605482d703ea347c01a4047808e01d42a38a2314a213a405a8a10808f007c529401b809e006c8f485bf00f900de75a86271d7d00b60fa88650e520bd46d7401f8de60c7c29e80750a8202ac04b86f3060e003c01b862d005a030a007c047000e003c032840b00ea01a400b8001003e00dc275862f0b2601fa051c0a70001007e00f80470611007e2ce8581008e001c00780170002007c0df806500d2102c03f81eb0146212486b82e109fd028e02380070c5e003c3098277016d007e00f88f1008e003c05180070c5e005c000809700ca01a403f81eb0462183415c81171fce02da062c2bf02a1030e043802b0f2a0182000c00118ad00d6000803480c7000403140bb800224ba015c001005502de0008c5c8153000425b40a580021e6a051c00101e9025e0008930812700042104087800237fa03fc001168d01a60008ad280cb000461c406180022ea202fc001189d015600089da80a70004632403d8002295a01bc00118c100ce09480068063074c107828f03c1000600082ff012e0182000c06100020bf404b4001818e01543298037002e00540198fdb0c2e0184076803100020b2414c8053002e0e842e5908b08b2374c2e180b6806f005c02a800103ca187c3c086e3058e034c30b805f00663f6c03080310a92172c00984f70b06185c3298037205e00f403281f080ab005c01981df00c200c4076826d0f021b8c163873903be00c403080ed04da1e0437182c701a63f6c30b85490b96015402fc759223101562a4801301da3f6c27b8583006e01a425c902f06fa01941ca401980322c72018c0310a7a01842c081f5010a00ca018c0610b0a017c04e802f04a200ca000c0010a9200c2029c549002500c60188a508087)) (q (ReplayFast.packedGroup 5 0x377c04b804b1846005403681e9017e003a006cddf0012025c0068059003b00146ef8009012e005400e805d011a00bc01dc00300c900be017808700fe00ce057849e805f0ae430684070202476430887190dde02cc169820300c100760028ddf0012025c00a8001003a008c016c0051bbe002404b8015005a026405f83c309aa04f4612402d800a377c0048097002a00b461a89e7191d00b600f80008047000c4b0801f8062127a00ec01d0006240200ecddf012e006c0018b568037066402a400d8942017461a800d16760046101830d002236e2006c05d11b2289c02b8a5a801300040028003002e002452c862b001a02742b9801b011200540a587471d9e1e8c2af85b1014e1aec00f401b802e0004002808906fd003600080170019002600080170012003604e81f4801300140008017001211d42df808480130844107809108a2008c1518050800300d46ef8009000a022c04b800109f2205c219820f073600fc02283cb0019000600b800100ea07d2000cddf00120004002808b0e52236400b8003012e11d401e85bf008600bc17e802c80030014045872911b2005c001803501820a3c141821106b637541358067016a07a40004009805600140044011851e3752007cb731bee328a004c45b1bbd001601a80091bbe02940078005009a0e72002cddf00be001400883d50e0e0024052801d01023c4c00d809e803b377c02f8005001e1f346ea80770179006e10180b88023377c02f8005041900266ef805f000a03bc0078d590eaa0f5418680aa800b00140428ddf00be029428c837e800b003c004801b1bbe029401d8ddd007e00cc7af801d09b2069c024804700220e7402980bb016e377c02f80a5001e375c6f084a5000900466ef80a5007e3774262809107d2020c6bb8dcb1bc601040b78010808f003c023804d815a3752023cddf014a3d9c1ce8053024a14e46ea84cb08e9007617f800f09c600740ad83e70302028201dc5bd010900ce6ef805f014a3e0c0198013006a0e6a019cddf014a1ed200dc03300363772019c0471bbe003c52c84d71baa378432280850b6a378a00dc047001e29646ef805f014a002400d8fe31f0614ec005803b009a004c1cd83e707d2014c0a586b68037011c6ef88d9001e29643948dd509b2378400d84a50065006e00d805c808f003c52c862b1bbe236402f804f010a15e4023805b1bc212945138a5b0916228a026cddf00be02947c183871ece004a023c00f05fe02146ef805f009e236452c84dd008e16246f080630e52049c039814d05da453c252804d14290306107821100460e7a00cc5ad014e03f435885b08003006400040b38166) (ReplayFast.packedGroup 4 0x4e00ac0008ddf000a02a40be8689006a005c00190170306043c08683e100f6002c064838b0b72170c23a8a590072474c18c806b003100160008035000a00046ef8ddd02fa1a248218035002e004c04d80a3012a36e483480070012225c01484e3031a0a22003cddd00260564003889708d90026236807c800b0e6c1ce8021011e042a000c035000200146ef8009012e0054006800f00220174046801b1f32236400f807e803701e4038860923b21c640188f430e4a36e42248529117600ea008c00500020024006800f1bbe025c00a801111b2066426787410e36006c51391d91449006e46c8199099e1cfc7a1879f00b1004600280010012003c6ef8097003600740088939186a02c4016401d9bbe025c59c4011800a0004004800f0022007200dc00500020024006800f0036071400e401b800a0004004800f1bbe025c00a801b11e9003e6ef8097002a308c01780370046009447d804b00da07a400b800e804b279c4934023986a2d6c0088032801b00146ef8009012e0054000800d1846008c0178037004a30d40088b5a804b0054611802f006e1254252803d11f6012c03681e503d22a6c012800e807b00444f38956805f024c037801f00d1008e6ef80971846005401b8033005e008c47d4033995630d40198b5a805f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29868 : (runProg 6 (evenMask 217) (s29868,get4 s29868 0) p29868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h102 h107 h110 h116 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29868 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4154 u84 84) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,Z5043,Z922,Z922⟩,⟨(R u120 Z2076 120),Z5681,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3022 57),(R (R Z6869 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4550 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5177 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5772,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3384,(R Z7198 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z503,(R (R Z4812 u76 76) u91 91),Z503,Z503⟩,⟨(R u126 Z1541 126),Z5292,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2556,(R (R (R Z5991 u4 4) u28 28) u68 68),Z2556,Z2556⟩,⟨Z3617,(R Z7627 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),(R Z4920 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u102 102),(R Z5498 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z6759 u4 4) u68 68),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4230,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5089 u84 84) u91 91),Z1046,Z1046⟩,⟨Z2154,(R (R Z5709 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u116 Z3105 116),(R Z6928 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1204 u56 56),(R Z5220 u91 91),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2407,(R Z5795 u107 107),Z2407,Z2407⟩,⟨Z3446,(R Z7283 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R Z625 u29 29),(R Z4848 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1588,(R Z5436 u91 91),Z1588,Z1588⟩,⟨Z2611,Z6415,Z2611,Z2611⟩,⟨Z3713,(R Z7748 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z783,(R Z4960 u91 91),Z783,Z783⟩,⟨Z1818,(R (R Z5601 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u120 Z2855 120),(R (R Z6786 u4 4) u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4366 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R Z5129 u84 84) u107 107),Z1095,Z1095⟩,⟨Z2202,(R (R Z5727 u38 38) u102 102),Z2202,Z2202⟩,⟨Z3211,(R Z7043 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R Z4738 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5254,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u107 107),Z5822,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4868 u76 76) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1644,(R (R (R Z5458 u38 38) u91 91) u102 102),Z1644,Z1644⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6719 u4 4) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),(R Z4993 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u102 102),Z5627,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2920 120),(R (R (R Z6814 u4 4) u44 44) u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4494,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1124,(R Z5153 u84 84),Z1124,Z1124⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5748 u38 38) u102 102),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4766 u76 76) u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1475 93),Z5273,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5846,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3563,Z7536,Z3563,Z3563⟩⟩,⟨⟨(R Z704 u110 110),(R Z4897 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5477 u91 91) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2744,(R (R Z6742 u4 4) u68 68),Z2744,Z2744⟩,Z3805⟩,⟨⟨(R u26 Z869 26),Z5015,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u71 Z2016 71),(R (R Z5658 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4163 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5052,Z943,Z943⟩,⟨(R u57 Z2089 57),Z5686,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R Z6877 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5185 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2351 62),Z5778,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R Z7211 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z519,(R Z4830 u76 76),Z519,Z519⟩,⟨Z1558,Z5297,Z1558,Z1558⟩,⟨Z2579,(R (R Z6011 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3651,(R Z7691 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z758,(R (R Z4926 u38 38) u102 102),Z758,Z758⟩,⟨(R Z1764 u102 102),(R Z5508 u91 91),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6765 u4 4) u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1058 93),(R (R Z5094 u84 84) u91 91),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2161 u58 58),(R (R Z5713 u38 38) u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3120 u128 128),Z6939,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4670,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),(R Z5238 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2426,(R Z5800 u107 107),Z2426,Z2426⟩,⟨Z3454,Z7299,Z3454,Z3454⟩⟩,⟨⟨Z632,(R (R (R Z4853 u38 38) u76 76) u102 102),Z632,Z632⟩,⟨(R Z1604 u91 91),(R (R (R Z5443 u38 38) u91 91) u102 102),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2632,Z6447,Z2632,Z2632⟩,⟨Z3719,(R Z7753 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z794,(R (R Z4980 u38 38) u102 102),Z794,Z794⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R Z5606 u38 38) u102 102),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2862,(R (R Z6790 u4 4) u68 68),Z2862,Z2862⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4428 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2210 u44 44),(R (R Z5732 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3233 u64 64),(R Z7058 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4743 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R (R Z5260 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2458,Z5827,Z2458,Z2458⟩,⟨Z3519,Z7514,Z3519,Z3519⟩⟩,⟨⟨Z679,(R (R Z4875 u76 76) u107 107),Z679,Z679⟩,⟨(R Z1655 u128 128),(R (R (R Z5463 u38 38) u91 91) u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6726 u4 4) u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3764⟩,⟨⟨(R u1 Z827 1),Z4998,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z5637,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R (R Z6822 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4006 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4515 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1128,(R (R Z5158 u84 84) u107 107),Z1128,Z1128⟩,⟨Z2300,(R Z5754 u107 107),Z2300,Z2300⟩,⟨Z3326,(R Z7091 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z484,(R (R (R Z4773 u38 38) u76 76) u102 102),Z484,Z484⟩,⟨(R u93 Z1484 93),(R Z5278 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7543,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R Z4904 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5482 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,(R (R Z6747 u4 4) u68 68),Z2757,Z2757⟩,Z3821⟩,⟨⟨(R u26 Z879 26),Z5020,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2022 71),Z5664,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R (R Z6851 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4182 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5062 u38 38) u84 84) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2105,Z5694,Z2105,Z2105⟩,⟨(R u121 Z3046 121),Z6892,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4602 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5210 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2364 62),Z5784,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,(R Z7223 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z547,(R Z4836 u76 76),Z547,Z547⟩,⟨Z1571,Z5302,Z1571,Z1571⟩,⟨(R Z2585 u58 58),Z6115,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3663,(R Z7733 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z770,Z4931,Z770,Z770⟩,⟨Z1773,Z5590,Z1773,Z1773⟩,⟨Z2838,(R (R Z6774 u4 4) u68 68),Z2838,Z2838⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4330 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5100 u84 84) u91 91),Z1072,Z1072⟩,⟨Z2171,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z6951,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),Z5243,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2435,(R Z5806 u107 107),Z2435,Z2435⟩,⟨Z3470,(R (R Z7358 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨Z647,(R (R (R Z4858 u38 38) u76 76) u102 102),Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5448 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R Z6559 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3735,(R (R Z7765 u28 28) u44 44),Z3735,Z3735⟩⟩,⟨⟨Z804,Z4984,Z804,Z804⟩,⟨(R u116 Z1856 116),Z5611,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2877,(R (R Z6799 u4 4) u68 68),Z2877,Z2877⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1107,Z1107⟩,⟨Z2279,(R (R Z5737 u38 38) u102 102),Z2279,Z2279⟩,⟨Z3255,Z7063,Z3255,Z3255⟩⟩,⟨⟨Z436,(R Z4749 u76 76),Z436,Z436⟩,⟨(R Z1364 u28 28),(R (R Z5264 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2478 u64 64),Z5834,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3527,(R Z7524 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z689,(R Z4879 u76 76),Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5468 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R (R Z6733 u4 4) u68 68),Z2719,Z2719⟩,Z3780⟩,⟨⟨(R u65 Z847 65),(R (R Z5004 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z5646,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R (R Z6834 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4531 u38 38) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R Z5165 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2316,Z5761,Z2316,Z2316⟩,⟨Z3339,(R Z7130 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4780 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5283 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u57 Z2518 57),Z5862,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7561 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z4911 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R Z5487 u91 91),Z1715,Z1715⟩,⟨(R Z2767 u125 125),(R (R Z6751 u4 4) u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩,⟨⟨Z909,Z5029,Z909,Z909⟩,⟨Z2035,(R Z5672 u107 107),Z2035,Z2035⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z6859 u4 4) u44 44) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4211 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5066 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z5701,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6923,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z5214 u91 91),Z1193,Z1193⟩,⟨Z2403,(R Z5790 u107 107),Z2403,Z2403⟩,⟨Z3437,(R Z7254 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4842 u76 76),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R Z1579 u29 29),Z5312,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2598 116),Z6299,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3707,(R Z7741 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z777,(R (R (R Z4955 u38 38) u91 91) u102 102),Z777,Z777⟩,⟨Z1814,Z5596,Z1814,Z1814⟩,⟨(R Z2850 u56 56),(R (R Z6780 u4 4) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4346 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5125 u84 84),Z1082,Z1082⟩,⟨Z2186,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2186,Z2186⟩,⟨(R u126 Z3204 126),(R Z6996 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4730,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5250,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2448 u107 107),Z5817,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3500,(R Z7448 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z657,(R Z4863 u76 76),Z657,Z657⟩,⟨Z1634,(R (R (R Z5454 u38 38) u91 91) u102 102),Z1634,Z1634⟩,⟨(R u116 Z2649 116),(R (R Z6715 u4 4) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3750⟩,⟨⟨Z808,Z4989,Z808,Z808⟩,⟨Z1911,(R Z5620 u107 107),Z1911,Z1911⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4481,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1118,Z1118⟩,⟨(R Z2289 u107 107),(R (R Z5742 u38 38) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7072 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5269,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2487,Z5841,Z2487,Z2487⟩,⟨Z3545,(R Z7528 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z700 u110 110),(R Z4887 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1674 1),(R (R Z5473 u91 91) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2738,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2738,Z2738⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R (R Z5008 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4537 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5170 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,Z5766,Z2332,Z2332⟩,⟨Z3376,Z7149,Z3376,Z3376⟩⟩,⟨⟨Z496,(R (R Z4805 u76 76) u91 91),Z496,Z496⟩,⟨(R (R u93 Z1499 93) u125 125),Z5287,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2541 121),(R (R Z5962 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R Z4915 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R Z5492 u91 91),Z1746,Z1746⟩,⟨Z2772,(R (R Z6755 u4 4) u68 68),Z2772,Z2772⟩,Z3840⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5036,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 Z2062 120),(R Z5676 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3018,(R (R Z6864 u4 4) u68 68),Z3018,Z3018⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4158 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z5045,Z926,Z926⟩,⟨(R Z2078 u102 102),Z5682,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3029 57),(R (R (R Z6870 u4 4) u44 44) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4554 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5179 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5774,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3385,(R Z7205 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z512,(R Z4826 u76 76),Z512,Z512⟩,⟨(R u126 Z1542 126),Z5293,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R (R Z6002 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3619,(R Z7633 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),(R Z4922 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u102 102),(R Z5502 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2803 126),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),(R (R (R (R Z5091 u38 38) u84 84) u91 91) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z5710 u38 38) u102 102),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u116 Z3106 116),(R Z6936 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4658,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u56 56),(R Z5221 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2411,(R Z5796 u107 107),Z2411,Z2411⟩,⟨Z3447,(R Z7287 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z626,(R (R (R Z4849 u38 38) u76 76) u102 102),Z626,Z626⟩,⟨Z1589,(R Z5437 u91 91),Z1589,Z1589⟩,⟨Z2613,Z6419,Z2613,Z2613⟩,⟨Z3715,(R Z7749 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z784,(R Z4962 u91 91),Z784,Z784⟩,⟨Z1819,(R (R Z5602 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u120 Z2856 120),(R (R Z6787 u4 4) u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4367 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5130 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2204,(R (R Z5728 u38 38) u102 102),Z2204,Z2204⟩,⟨Z3228,(R Z7049 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z421 65),(R Z4739 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5257,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2453 u107 107),Z5823,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3509,(R Z7502 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4869 u76 76) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1646,(R (R (R Z5459 u38 38) u91 91) u102 102),Z1646,Z1646⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6720 u4 4) u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3760⟩,⟨⟨(R u1 Z817 1),Z4994,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u102 102),Z5630,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6818 u4 4) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z3991 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4506,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1125,(R Z5155 u84 84),Z1125,Z1125⟩,⟨(R Z2294 u76 76),(R (R Z5749 u38 38) u102 102),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3321,(R Z7078 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4769 u76 76) u91 91),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1476 93),Z5275,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5848,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3564,Z7539,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z4899 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5479 u91 91) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2745,(R (R Z6743 u4 4) u68 68),Z2745,Z2745⟩,Z3806⟩,⟨⟨(R u26 Z873 26),Z5016,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2018 71),(R (R Z5659 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4078 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5053,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z5687,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R (R (R Z6878 u4 4) u44 44) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4586,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5186 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2354 62),Z5779,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,Z7212,Z3413,Z3413⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4832 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1559,Z5298,Z1559,Z1559⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R (R Z6014 u4 4) u44 44) u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3653,(R Z7692 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z761,Z4927,Z761,Z761⟩,⟨Z1767,(R (R Z5587 u38 38) u102 102),Z1767,Z1767⟩,⟨(R u126 Z2816 126),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1060 93),(R (R Z5095 u84 84) u91 91),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5715 u38 38) u102 102),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6941,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4685,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),Z5239,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2429,(R Z5801 u107 107),Z2429,Z2429⟩,⟨Z3456,Z7300,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1606,(R (R Z5445 u91 91) u107 107),Z1606,Z1606⟩,⟨Z2633,(R Z6455 u28 28),Z2633,Z2633⟩,⟨Z3721,(R (R Z7755 u28 28) u44 44),Z3721,Z3721⟩⟩,⟨⟨Z798,Z4981,Z798,Z798⟩,⟨Z1846,(R (R Z5607 u38 38) u102 102),Z1846,Z1846⟩,⟨Z2865,(R (R Z6794 u4 4) u68 68),Z2865,Z2865⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1103,Z1103⟩,⟨(R Z2212 u44 44),(R (R Z5733 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),Z7059,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5261 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2463,Z5830,Z2463,Z2463⟩,⟨Z3521,(R Z7518 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z4876 u76 76),Z680,Z680⟩,⟨(R Z1656 u128 128),(R Z5465 u91 91),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2706 116),(R (R (R Z6727 u4 4) u44 44) u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3775⟩,⟨⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z5639,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1129,(R (R Z5159 u84 84) u107 107),Z1129,Z1129⟩,⟨Z2304,(R Z5755 u107 107),Z2304,Z2304⟩,⟨Z3331,(R Z7097 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4774 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z5279 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2512 57),Z5856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7545,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R Z4908 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5483 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,(R (R Z6748 u4 4) u68 68),Z2758,Z2758⟩,Z3823⟩,⟨⟨(R u26 Z882 26),(R Z5021 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2023 71),Z5665,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z6852 u4 4) u44 44) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4184 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R Z5063 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2115 121),Z5696,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z6894,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5211 u38 38) u91 91) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2367 62),Z5785,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z7234 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4837 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨(R (R Z2586 u52 52) u58 58),Z6183,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3689,(R Z7734 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z771,Z4932,Z771,Z771⟩,⟨Z1790,Z5591,Z1790,Z1790⟩,⟨Z2839,(R (R (R Z6775 u4 4) u44 44) u68 68),Z2839,Z2839⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4334 u91 91) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1076,Z1076⟩,⟨Z2177,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2177,Z2177⟩,⟨(R u62 Z3182 62),(R Z6972 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),Z5245,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2437,(R Z5810 u107 107),Z2437,Z2437⟩,⟨Z3471,(R Z7401 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z652,(R (R Z4859 u76 76) u107 107),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5449 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z6587 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3737,Z7781,Z3737,Z3737⟩⟩,⟨⟨(R Z805 u76 76),Z4985,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1866 u68 68),Z5613,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6801 u4 4) u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4466,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1108,Z1108⟩,⟨Z2280,(R (R Z5738 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3256,(R Z7064 u44 44),Z3256,Z3256⟩⟩,⟨⟨Z440,(R Z4750 u76 76),Z440,Z440⟩,⟨(R Z1365 u28 28),(R (R Z5266 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5837,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3528,(R Z7525 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z690,(R Z4882 u76 76),Z690,Z690⟩,⟨(R u1 Z1666 1),(R Z5469 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,(R (R Z6734 u4 4) u68 68),Z2731,Z2731⟩,Z3783⟩,⟨⟨(R u65 Z849 65),(R (R Z5005 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z5648,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),(R (R (R Z6835 u4 4) u44 44) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4532 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5166 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2318,Z5762,Z2318,Z2318⟩,⟨Z3341,(R (R Z7133 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4800 u76 76) u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5284 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2524 57),Z5871,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,(R Z7563 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4912 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5488 u91 91),Z1726,Z1726⟩,⟨(R Z2769 u125 125),(R (R Z6752 u4 4) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5030,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2048,(R Z5673 u107 107),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6860 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4218 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5069 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z5703,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6924,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4646,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,(R Z5215 u91 91),Z1194,Z1194⟩,⟨Z2404,(R Z5791 u107 107),Z2404,Z2404⟩,⟨Z3439,(R Z7261 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z599,(R Z4843 u76 76),Z599,Z599⟩,⟨(R u93 Z1581 93),(R Z5431 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2599 116),(R Z6335 u44 44),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3708,(R (R Z7744 u28 28) u44 44),Z3708,Z3708⟩⟩,⟨⟨Z778,(R (R Z4957 u91 91) u107 107),Z778,Z778⟩,⟨(R Z1815 u107 107),(R (R Z5598 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2852 120),(R (R Z6782 u4 4) u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4350 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5126 u84 84),Z1088,Z1088⟩,⟨(R Z2187 u110 110),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3206 126),(R (R Z6997 u28 28) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4733 u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5251,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2449 u107 107),Z5818,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R (R Z7449 u28 28) u44 44),Z3501,Z3501⟩⟩,⟨⟨Z663,(R Z4864 u76 76),Z663,Z663⟩,⟨Z1637,(R (R (R (R Z5455 u38 38) u91 91) u102 102) u107 107),Z1637,Z1637⟩,⟨Z2665,(R (R Z6716 u4 4) u68 68),Z2665,Z2665⟩,Z3754⟩,⟨⟨(R Z809 u76 76),Z4990,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1914,(R Z5623 u107 107),Z1914,Z1914⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6810 u4 4) u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4483,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R Z5148 u84 84) u107 107),Z1119,Z1119⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5743 u38 38) u102 102),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7073,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4758 u76 76) u84 84),Z453,Z453⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5270,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2489,Z5842,Z2489,Z2489⟩,⟨Z3546,(R Z7530 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z701 u110 110),(R Z4888 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1675 1),(R (R Z5474 u91 91) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2740,(R (R Z6739 u4 4) u68 68),Z2740,Z2740⟩,Z3789⟩,⟨⟨(R u65 Z856 65),(R (R Z5010 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),(R (R Z5655 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4539 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5172 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,Z5767,Z2334,Z2334⟩,⟨Z3378,(R Z7154 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z497,(R (R Z4806 u76 76) u91 91),Z497,Z497⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5288,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2542 121),(R (R Z5963 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R (R Z7593 u28 28) u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z740 71),(R Z4916 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,(R Z5494 u91 91),Z1753,Z1753⟩,⟨(R u62 Z2777 62),(R (R Z6756 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3841⟩,⟨⟨(R Z915 u90 90),Z5037,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 Z2064 120),(R Z5678 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3019 57),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4159 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5046,Z938,Z938⟩,⟨Z2083,Z5683,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R (R (R Z6874 u4 4) u44 44) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4558,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5181 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5775,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3386,Z7206,Z3386,Z3386⟩⟩,⟨⟨Z514,(R (R (R Z4827 u38 38) u76 76) u102 102),Z514,Z514⟩,⟨(R u126 Z1546 126),Z5294,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2567,(R (R Z6003 u4 4) u68 68),Z2567,Z2567⟩,⟨Z3620,(R (R Z7648 u28 28) u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),Z4924,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,(R Z5504 u91 91),Z1762,Z1762⟩,⟨(R u126 Z2807 126),(R (R Z6761 u4 4) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4237,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R (R Z5092 u84 84) u91 91),Z1053,Z1053⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5711 u38 38) u102 102),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3107,Z6937,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z363 71),Z4659,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1206 u56 56),Z5235,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2413,(R Z5797 u107 107),Z2413,Z2413⟩,⟨Z3449,(R Z7297 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1594 93),(R Z5438 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2626,Z6423,Z2626,Z2626⟩,⟨Z3716,(R (R Z7750 u28 28) u44 44),Z3716,Z3716⟩⟩,⟨⟨Z787,(R Z4964 u91 91),Z787,Z787⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5603 u38 38) u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 Z2859 120),(R (R Z6788 u4 4) u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5131 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,(R (R Z5730 u38 38) u102 102),Z2207,Z2207⟩,⟨Z3231,Z7050,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4740 u38 38) u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5258 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨Z3512,Z7504,Z3512,Z3512⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4872 u76 76) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1649,(R (R (R Z5460 u38 38) u91 91) u102 102),Z1649,Z1649⟩,⟨(R u116 Z2700 116),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),Z4995,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z5633,Z1923,Z1923⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R (R Z6819 u4 4) u28 28) u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z287,Z4510,Z287,Z287⟩,⟨Z1126,(R Z5156 u84 84),Z1126,Z1126⟩,⟨Z2295,(R (R Z5752 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z4771 u76 76),Z462,Z462⟩,⟨(R u93 Z1479 93),Z5276,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5849,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z4900 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R (R Z5480 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2749,(R (R (R Z6744 u4 4) u44 44) u68 68),Z2749,Z2749⟩,Z3808⟩,⟨⟨(R u26 Z875 26),Z5017,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2019 71),(R (R Z5661 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R (R Z6848 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4079 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4167 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5058 u84 84) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2097 57),Z5689,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R (R (R Z6880 u4 4) u44 44) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4590 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5192 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z5781,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4833 u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1560,Z5299,Z1560,Z1560⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6018 u4 4) u68 68),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3656,(R Z7714 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z765,(R Z4928 u107 107),Z765,Z765⟩,⟨Z1770,Z5588,Z1770,Z1770⟩,⟨Z2825,(R (R Z6772 u4 4) u68 68),Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1064 93),(R (R Z5096 u84 84) u91 91),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2164,(R (R Z5716 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6942 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4686,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨Z2430,(R Z5803 u107 107),Z2430,Z2430⟩,⟨Z3458,Z7302,Z3458,Z3458⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1614,(R Z5446 u91 91),Z1614,Z1614⟩,⟨(R Z2634 u52 52),(R Z6535 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,(R (R Z7759 u28 28) u44 44),Z3722,Z3722⟩⟩,⟨⟨Z799,(R Z4982 u107 107),Z799,Z799⟩,⟨Z1849,Z5609,Z1849,Z1849⟩,⟨Z2866,(R (R Z6795 u4 4) u68 68),Z2866,Z2866⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4442,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1104,Z1104⟩,⟨(R Z2213 u44 44),(R (R Z5734 u38 38) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3235 u64 64),Z7060,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R (R Z5262 u38 38) u102 102),Z1361,Z1361⟩,⟨(R (R Z2475 u44 44) u64 64),Z5831,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3524,(R Z7522 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z4877 u76 76),Z683,Z683⟩,⟨(R Z1657 u128 128),(R Z5466 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6731 u4 4) u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R (R Z5002 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z5641,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R (R Z6831 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4523 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,(R Z5757 u107 107),Z2310,Z2310⟩,⟨Z3333,(R Z7103 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u76 76),(R Z4778 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5280 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2515 57),Z5858,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R Z7548 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R Z4909 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5484 u91 91),Z1706,Z1706⟩,⟨Z2761,(R (R Z6749 u4 4) u68 68),Z2761,Z2761⟩,Z3824⟩,⟨⟨(R u26 Z884 26),(R Z5025 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2024,Z5666,Z2024,Z2024⟩,⟨(R u121 Z2962 121),(R (R Z6857 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4186 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5064 u84 84) u107 107),Z971,Z971⟩,⟨(R u121 Z2117 121),Z5697,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6897 u44 44),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z334,(R Z4618 u107 107),Z334,Z334⟩,⟨Z1182,(R Z5212 u91 91),Z1182,Z1182⟩,⟨Z2401,Z5788,Z2401,Z2401⟩,⟨Z3433,(R Z7250 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z4838 u38 38) u76 76) u102 102),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R Z1574 u29 29),Z5308,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2589 116),(R Z6195 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,(R Z7735 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨Z2840,(R (R Z6776 u4 4) u68 68),Z2840,Z2840⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4338 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5120 u84 84),Z1077,Z1077⟩,⟨(R Z2183 u110 110),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 Z3191 62),(R Z6982 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4704,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1229 u84 84),(R (R Z5247 u38 38) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2441,(R Z5812 u107 107),Z2441,Z2441⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4860 u76 76),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5450 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R (R Z6713 u4 4) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,Z7822,Z3738,Z3738⟩⟩,⟨⟨(R Z806 u76 76),Z4986,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1871,(R Z5618 u107 107),Z1871,Z1871⟩,⟨(R u120 Z2907 120),(R (R (R Z6802 u4 4) u44 44) u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R (R Z5144 u38 38) u84 84) u102 102),Z1113,Z1113⟩,⟨Z2282,(R (R Z5739 u38 38) u102 102),Z2282,Z2282⟩,⟨Z3257,Z7068,Z3257,Z3257⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4751 u76 76) u84 84),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5267 u38 38) u102 102),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5838,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3531,(R Z7526 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z692,(R Z4883 u76 76),Z692,Z692⟩,⟨(R u1 Z1668 1),(R Z5471 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2732,(R (R Z6735 u4 4) u68 68),Z2732,Z2732⟩,Z3784⟩,⟨⟨(R u65 Z851 65),(R (R Z5006 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z5649,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4534 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5167 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2319,Z5763,Z2319,Z2319⟩,⟨Z3372,(R Z7134 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z4802 u38 38) u76 76) u91 91) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5285,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2525 57),(R (R Z5958 u4 4) u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,(R Z7588 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z733 71),(R Z4913 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,(R Z5489 u91 91),Z1732,Z1732⟩,⟨(R Z2770 u125 125),(R (R Z6753 u4 4) u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3835⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5032,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5674 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6862 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5071 u84 84),Z1023,Z1023⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6925,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4650,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,(R Z5216 u91 91),Z1196,Z1196⟩,⟨Z2405,(R Z5792 u107 107),Z2405,Z2405⟩,⟨Z3443,(R Z7268 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R Z620 u29 29),(R Z4845 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1582 93),(R (R (R Z5432 u38 38) u91 91) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2602 116),(R Z6362 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3710,(R Z7745 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z780,(R Z4958 u91 91),Z780,Z780⟩,⟨(R Z1816 u107 107),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2853 120),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4362 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1089,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1089,Z1089⟩,⟨(R Z2188 u110 110),(R (R Z5725 u38 38) u102 102),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7018 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4734 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5252,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2450 u107 107),Z5819,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3503,(R Z7450 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z667,(R Z4866 u76 76),Z667,Z667⟩,⟨Z1638,(R (R (R Z5456 u38 38) u91 91) u102 102),Z1638,Z1638⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6717 u4 4) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3756⟩,⟨⟨(R Z810 u76 76),(R (R Z4991 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1919 u102 102),Z5625,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6811 u4 4) u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,Z4484,Z247,Z247⟩,⟨Z1121,(R Z5149 u84 84),Z1121,Z1121⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5745 u38 38) u102 102),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7074,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4761 u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5271,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2498,Z5843,Z2498,Z2498⟩,⟨Z3548,Z7532,Z3548,Z3548⟩⟩,⟨⟨(R Z702 u110 110),(R Z4890 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5475 u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2741,(R (R Z6740 u4 4) u68 68),Z2741,Z2741⟩,Z3801⟩,⟨⟨Z859,(R (R Z5011 u38 38) u102 102),Z859,Z859⟩,⟨(R u71 Z2012 71),(R (R Z5656 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4053⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4545 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5173 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨Z3380,(R Z7167 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z499,(R (R Z4807 u76 76) u91 91),Z499,Z499⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5290,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2544 121),(R (R Z5978 u4 4) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z4917 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5495 u91 91),Z1758,Z1758⟩,⟨(R u62 Z2781 62),(R (R Z6757 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5040,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 Z2073 120),(R Z5679 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3020 57),(R (R Z6866 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5049,Z940,Z940⟩,⟨(R u57 Z2086 57),Z5685,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R (R Z6875 u4 4) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4570,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5182 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2347 u125 125),Z5777,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7207,Z3388,Z3388⟩⟩,⟨⟨Z515,(R Z4828 u76 76),Z515,Z515⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2570,(R (R Z6010 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3645,(R Z7649 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u102 102),(R Z5505 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6764 u4 4) u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4239,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5712 u38 38) u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u116 Z3117 116),Z6938,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R (R Z5236 u38 38) u102 102),Z1210,Z1210⟩,⟨Z2423,(R Z5798 u107 107),Z2423,Z2423⟩,⟨Z3452,Z7298,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1595 93),(R Z5442 u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2629,Z6431,Z2629,Z2629⟩,⟨Z3718,(R Z7751 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z788,Z4979,Z788,Z788⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R Z5604 u38 38) u102 102),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R u120 Z2860 120),(R (R (R Z6789 u4 4) u44 44) u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4427 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5136 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2209,(R (R Z5731 u38 38) u102 102),Z2209,Z2209⟩,⟨(R Z3232 u64 64),Z7055,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4742 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5259 u38 38) u102 102) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2456,Z5826,Z2456,Z2456⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4874 u76 76) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1654 u128 128),(R (R (R Z5462 u38 38) u91 91) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6724 u4 4) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3763⟩,⟨⟨(R u1 Z825 1),Z4996,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R (R Z6821 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z294,(R (R Z4514 u38 38) u102 102),Z294,Z294⟩,⟨Z1127,(R (R Z5157 u84 84) u107 107),Z1127,Z1127⟩,⟨Z2296,(R Z5753 u107 107),Z2296,Z2296⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨Z473,(R Z4772 u76 76),Z473,Z473⟩,⟨(R u93 Z1481 93),(R Z5277 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2507,Z5852,Z2507,Z2507⟩,⟨Z3568,(R Z7542 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z4903 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5481 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2755,(R (R Z6745 u4 4) u68 68),Z2755,Z2755⟩,Z3820⟩,⟨⟨Z877,Z5019,Z877,Z877⟩,⟨(R u71 Z2021 71),(R (R Z5662 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R (R Z6849 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4170 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5060 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2099 57),Z5692,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3045 121),(R Z6891 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4594 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5209 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2360 62),Z5782,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4834 u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1562,Z5301,Z1562,Z1562⟩,⟨(R (R Z2584 u52 52) u58 58),Z6114,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3658,(R Z7729 u44 44),Z3658,Z3658⟩⟩,⟨⟨Z768,Z4929,Z768,Z768⟩,⟨Z1771,(R Z5589 u107 107),Z1771,Z1771⟩,⟨Z2836,(R (R Z6773 u4 4) u68 68),Z2836,Z2836⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4326 u38 38) u91 91) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),(R (R Z5097 u84 84) u91 91),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2166,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2166,Z2166⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z386 u68 68),Z4687,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u120 Z1223 120),Z5242,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2431,(R Z5805 u107 107),Z2431,Z2431⟩,⟨Z3469,(R Z7303 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5447 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6543 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,(R (R Z7763 u28 28) u44 44),Z3733,Z3733⟩⟩,⟨⟨Z800,Z4983,Z800,Z800⟩,⟨Z1855,Z5610,Z1855,Z1855⟩,⟨Z2869,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2869,Z2869⟩,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4450,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1105,Z1105⟩,⟨(R Z2214 u44 44),(R (R Z5736 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3254,Z7061,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z4747 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R (R Z5263 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5833,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3525,(R Z7523 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z686,(R Z4878 u76 76),Z686,Z686⟩,⟨(R Z1658 u128 128),(R Z5467 u91 91),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6732 u4 4) u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z5643,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R (R Z6832 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4526 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2313,(R Z5759 u107 107),Z2313,Z2313⟩,⟨Z3337,(R Z7124 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4779 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5281 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2516 57),Z5859,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z7549,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5486 u91 91),Z1712,Z1712⟩,⟨(R Z2766 u125 125),(R (R Z6750 u4 4) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3825⟩,⟨⟨Z897,(R Z5027 u107 107),Z897,Z897⟩,⟨Z2030,Z5668,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z6858 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5065 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z5700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6922 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),Z4630,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R (R Z5213 u91 91) u107 107),Z1184,Z1184⟩,⟨Z2402,(R Z5789 u107 107),Z2402,Z2402⟩,⟨Z3434,(R (R Z7253 u28 28) u44 44),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R Z4840 u76 76) u107 107),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R Z1577 u29 29),Z5309,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u116 Z2590 116),(R Z6219 u44 44),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3703,(R (R Z7737 u28 28) u44 44),Z3703,Z3703⟩⟩,⟨⟨Z776,(R Z4953 u91 91),Z776,Z776⟩,⟨(R Z1813 u107 107),Z5594,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u56 56),(R (R Z6779 u4 4) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4342 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5121 u84 84),Z1079,Z1079⟩,⟨(R Z2185 u110 110),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6995 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4706,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5249 u107 107),Z1235,Z1235⟩,⟨Z2443,(R Z5816 u107 107),Z2443,Z2443⟩,⟨Z3475,(R Z7447 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z654,(R Z4862 u76 76),Z654,Z654⟩,⟨Z1633,(R Z5452 u91 91),Z1633,Z1633⟩,⟨(R u116 Z2646 116),(R (R Z6714 u4 4) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3739,Z7831,Z3739,Z3739⟩⟩,⟨⟨(R Z807 u76 76),Z4987,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1893 u38 38),(R Z5619 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2908 120),(R (R Z6803 u4 4) u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1116,Z1116⟩,⟨Z2285,(R (R Z5741 u38 38) u102 102),Z2285,Z2285⟩,⟨(R (R Z3258 u125 125) u128 128),Z7069,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4755 u76 76) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5268 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2485,Z5839,Z2485,Z2485⟩,⟨Z3534,(R (R Z7527 u28 28) u44 44),Z3534,Z3534⟩⟩,⟨⟨Z695,(R Z4884 u76 76),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5472 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R (R Z6737 u4 4) u68 68),Z2735,Z2735⟩,Z3786⟩,⟨⟨(R u65 Z853 65),(R (R Z5007 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R (R Z5653 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4535 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5168 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2320,Z5764,Z2320,Z2320⟩,⟨Z3373,(R Z7141 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z493,(R (R (R Z4804 u76 76) u91 91) u107 107),Z493,Z493⟩,⟨(R (R u93 Z1498 93) u125 125),Z5286,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2538 121),(R (R Z5959 u4 4) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,(R Z7590 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z736 71),(R Z4914 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,(R Z5490 u91 91),Z1740,Z1740⟩,⟨(R Z2771 u125 125),(R (R (R Z6754 u4 4) u28 28) u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩,⟨⟨(R Z913 u84 84),Z5034,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5675 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6863 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z5072 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2141,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2141,Z2141⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6927,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4651,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R Z5218 u91 91),Z1203,Z1203⟩,⟨Z2406,(R Z5794 u107 107),Z2406,Z2406⟩,⟨Z3445,(R Z7274 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z621,(R Z4847 u76 76),Z621,Z621⟩,⟨(R u93 Z1583 93),(R (R Z5434 u91 91) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2605,(R Z6363 u28 28),Z2605,Z2605⟩,⟨Z3712,(R Z7747 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z782,(R Z4959 u91 91),Z782,Z782⟩,⟨(R Z1817 u107 107),(R (R Z5600 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2854 120),(R (R Z6785 u4 4) u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R Z4364 u91 91),Z88,Z88⟩,⟨Z1092,(R Z5128 u84 84),Z1092,Z1092⟩,⟨Z2200,(R (R Z5726 u38 38) u102 102),Z2200,Z2200⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7038,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4736 u76 76) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5253,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2451,Z5821,Z2451,Z2451⟩,⟨Z3505,(R Z7470 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R Z673 u30 30),(R Z4867 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1643,(R (R (R Z5457 u38 38) u91 91) u102 102),Z1643,Z1643⟩,⟨(R u116 Z2694 116),(R (R Z6718 u4 4) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3758⟩,⟨⟨Z811,Z4992,Z811,Z811⟩,⟨(R Z1920 u102 102),Z5626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6813 u4 4) u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z268,Z4486,Z268,Z268⟩,⟨Z1123,(R Z5150 u84 84),Z1123,Z1123⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5746 u38 38) u102 102),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4762 u76 76) u84 84),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5272,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5845,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3550,(R Z7535 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R Z703 u110 110),(R Z4893 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5476 u91 91) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2743,(R (R Z6741 u4 4) u68 68),Z2743,Z2743⟩,Z3803⟩,⟨⟨Z864,Z5013,Z864,Z864⟩,⟨(R u71 Z2013 71),(R (R Z5657 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4547 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5176 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5770,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3382,(R Z7192 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z500,(R (R Z4808 u76 76) u91 91),Z500,Z500⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5291,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2550 121),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R Z7614 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z745 71),(R Z4919 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u102 102),(R Z5497 u91 91),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2790 62),(R (R Z6758 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩,⟨⟨Z919,Z5042,Z919,Z919⟩,⟨(R u120 Z2075 120),Z5680,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3021 57),(R (R Z6868 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4151 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29868 ok29868)
