import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34374 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 3154436131) (lf 16643981352) (lf 3154436131) (lf 3154436131)) (node (lf 119860593524939) (lf 1103509463463952426) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826438324327) (lf 747680007421476886) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900803498022609030) (lf 11543085067) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 6124994647185017716744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007723) (lf 5906153504) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 12819325107) (lf 125358016593996) (lf 12819325107) (lf 12819325107)) (node (lf 69825498701903) (lf 74772696842248) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 8781695105466144456742) (lf 3391773) (lf 3391773))) (node (node (lf 12684861589) (lf 8265060165114212745244) (lf 12684861589) (lf 12684861589)) (node (lf 6778560517) (lf 1103512759717183496) (lf 6778560517) (lf 6778560517)) (node (lf 1892455) (lf 882782498684698636) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 936853181466984510) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 9150485875051465343020) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 134706147819630) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007735) (lf 999881586957139990) (lf 1007735) (lf 1007735))) (node (node (lf 112711552835717) (lf 105561572507659) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 918839885556187200) (lf 12819226795) (lf 12819226795)) (node (lf 1531274456747098180) (lf 6125057697579801018376) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 1941693) (lf 8560081973902582349860) (lf 1941693) (lf 1941693))) (node (node (lf 83572884127876) (lf 8486484142194890063896) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956063) (lf 9150621008329054142554) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 101166881488944) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 1026906485403975708) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 134702523645972) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108013067185963174) (lf 675621313871790100) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424597) (lf 936856480538820676) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 918817895927611416) (lf 9463472261) (lf 9463472261)) (node (lf 102266125508770) (lf 123156845821996) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 1103509465611436106) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 936839987327189024) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 1035953267681312868) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 8043699260418551283784) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901705) (lf 747672310840082440) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 936838888352776228) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 918820090991149084) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 123153758896224) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 76971719786508) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 909823887658270768) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 864793387331960872) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 134701180551200) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835916005) (lf 747678907909849108) (lf 136904835916005) (lf 136904835916005)) (lf 3408225))) (node (node (node (lf 1237127) (lf 85770362912779) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 105565599039546) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553310987325458780586000) (lf 630578719320277000) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 114361557975072) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 7379400274593406222360) (lf 5436088337) (lf 5436088337)) (node (lf 170432221659158) (lf 13422641224) (lf 170432221659158) (lf 170432221659158)) (node (lf 14967070931) (lf 1044936277747367944) (lf 14967070931) (lf 14967070931)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 12550643859) (lf 8264979100320919928860) (lf 12550643859) (lf 12550643859)) (node (lf 4765294659) (lf 16644030584) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 792710504929165324) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522875) (lf 122058139484230) (lf 3522875) (lf 3522875))) (node (node (lf 55528357437477) (lf 1008926169741606952) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362699776136) (lf 134701180977188) (lf 114362699776136) (lf 114362699776136)) (node (lf 109412288176133265261609002) (lf 81369766608916) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 95668720124038) (lf 837764095804915756) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 1103492971191943216) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 792716003695263766) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 1035930177937129530) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 12483117114) (lf 7449485359) (lf 7449485359)) (node (lf 679955) (lf 675614715594063880) (lf 679955) (lf 679955)) (node (lf 2056379) (lf 127550328864800) (lf 2056379) (lf 2056379))) (node (node (lf 1728659) (lf 8412553050711841521688) (lf 1728659) (lf 1728659)) (node (lf 12953559227) (lf 1117004865827848268) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393756454942) (lf 8560199052099731406856) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 855785095679164458) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 918820094346887196) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1103472078054785036) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 8191264172823892541452) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 8191291221909447508030) (lf 3342667) (lf 3342667)))) (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920940888539839889416) (lf 918828889097732140) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1062963875027697860) (lf 1103509464806129726) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007699) (lf 999881586957287446) (lf 1007699) (lf 1007699))) (node (node (lf 918828891648401540) (lf 13690830859) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 1531274456746983444) (lf 7231862342004387381256) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 14093884496544902529086) (lf 936849888569327652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080579607) (lf 1008889886529028120) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 136354072559706) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517664) (lf 7674512144379207122956) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 1044936280431722544) (lf 3457321) (lf 3457321))) (node (node (lf 53328528777241) (lf 136349911810076) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 134700107087892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 81369766297620) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 1044942872669519940) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1035911486239457304) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 134705073340504) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 882798990016725024) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 981894677043822664) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287234073) (lf 765686709349597192) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795))) (node (node (lf 84122774184073) (lf 85769020833820) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691389105) (lf 126459138850916) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 738667310608580620) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 104465953243198) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 16442245152) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 7674638249566820237332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 123154362794024) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 9150485882748046737466) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 6051198663690790535176) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264484952) (lf 104458302767136) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14026940557) (lf 9150287705672744402968) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 1117002667207360584) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 7453340364479616499720) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 1071957877524906022) (lf 3211535) (lf 3211535))) (node (node (lf 14698373267) (lf 837755301054070812) (lf 14698373267) (lf 14698373267)) (node (lf 14161584323) (lf 134699301470216) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422339960868) (lf 101164465569804) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3440961) (lf 114361558040656) (lf 3440961) (lf 3440961))) (node (node (lf 88255274378863047984037892) (lf 1026943867054456872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249731208) (lf 134702523793446) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742821) (lf 8560226080294565445652) (lf 7315742821) (lf 7315742821)) (lf 3539307)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 864785693569187884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 1103512762401538096) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538181550126) (lf 855766397270605846) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 102263037575179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 1116994970625966138) (lf 4228243495) (lf 4228243495)) (node (lf 5973368853) (lf 738665108095631368) (lf 5973368853) (lf 5973368853)) (node (lf 208915397443676) (lf 747687704002871332) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1946361877) (lf 864774699795087384) (lf 1946361877) (lf 1946361877)) (node (lf 12953559197) (lf 1117004866230616140) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 8781695088973470040072) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 882798991359115306) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 8412724189696705167388) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 134699570216972) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118569510) (lf 1044912086343942156) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490125) (lf 909834881834991684) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 112159246352395) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 8265123224305089069100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027648652) (lf 1130531062973005892) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056437) (lf 882795691481792544) (lf 2056437) (lf 2056437))) (node (node (lf 647175) (lf 119853881704459) (lf 647175) (lf 647175)) (node (lf 35737416605713) (lf 125357211287616) (lf 35737416605713) (lf 35737416605713)) (node (lf 14899888278) (lf 8560027915313891016712) (lf 14899888278) (lf 14899888278)) (node (lf 17248821441) (lf 855774093852000292) (lf 17248821441) (lf 17248821441))) (node (node (lf 711652314142883974) (lf 1026904285038542872) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105565935583406) (lf 125359358771296) (lf 105565935583406) (lf 105565935583406)) (node (lf 141302345490641) (lf 8781316788803793485836) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 882802288686039088) (lf 3309867) (lf 3309867))) (node (node (lf 87045020344130017658339344) (lf 900814488306286632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259987013) (lf 1130531059751780372) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 6493992585651732906004) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473755) (lf 127550328864838) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 774704906874748956) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 11543593004) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 1130534363923857512) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 882802288551657504) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 16643981319) (lf 1140957193) (lf 1140957193)) (node (lf 102266595197074) (lf 1008916274808094792) (lf 102266595197074) (lf 102266595197074)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7453277330577507614758) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 7527046286976412385308) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 136354743648356) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 7674593209172499939340) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 1071961177267748926) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 1026930672914726952) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1103475378200330276) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 1044936278552674324) (lf 136355080093896) (lf 136355080093896)) (lf 3457381))) (node (node (node (lf 79791760605869319544422404) (lf 136348502523944) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 7231790284410349322248) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 1044939574134423584) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 936845489248239752) (lf 10200875032) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 794717) (lf 882780298453483528) (lf 794717) (lf 794717)) (node (lf 3326223) (lf 882796792335859750) (lf 3326223) (lf 3326223))) (node (node (lf 119859250970770) (lf 8412580074508629049372) (lf 119859250970770) (lf 119859250970770)) (node (lf 1017928978064244931) (lf 134702523547656) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307766132901) (lf 1071957875780075532) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 127555697705048) (lf 3178821) (lf 3178821))) (node (node (lf 125355869642914) (lf 1035953265466703912) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1103492970520854566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693613) (lf 101165136347158) (lf 7315693613) (lf 7315693613)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 8043681230626878980140) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 134704134553680) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 882787996242837526) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 1035933476472012864) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 8043699256020504772672) (lf 11879702695) (lf 11879702695)) (node (lf 6241853509) (lf 882780298318970888) (lf 6241853509) (lf 6241853509)) (node (lf 2105581) (lf 765702102512386084) (lf 2105581) (lf 2105581))) (node (node (lf 86321931657349) (lf 8043699234030272217112) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362592315) (lf 1008926171754922074) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 6124985642184786214924) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 8191264189316566958122) (lf 3227941) (lf 3227941))) (node (node (lf 1564831) (lf 1008892086894460956) (lf 1564831) (lf 1564831)) (node (lf 1026930679425286276) (lf 1103512759985618956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 6124994653782087483412) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260753) (lf 1044942872669372484) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630618117) (lf 83571943735320) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 9150566939844758159404) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 16442392646) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 1044925280483049504) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 12885770304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830104726) (lf 7010510420318724866056) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195139) (lf 7453367401470543560740) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 10201415704) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015844126878) (lf 126458870415456) (lf 105015844126878) (lf 105015844126878)) (node (lf 140752589668560) (lf 101164465258508) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 936845484885590064) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 94565113888808) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 134702523662358) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 6494001592850987663380) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244383) (lf 1044949469739286608) (lf 3244383) (lf 3244383)))) (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 11543756844) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 6272523563778688778248) (lf 53331750412361) (lf 53331750412361)) (node (lf 991351) (lf 1044931877552914464) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 1032203) (lf 2214731785) (lf 2214731785)) (node (lf 20669825044) (lf 125357748158536) (lf 20669825044) (lf 20669825044)) (node (lf 12765696389844770185290) (lf 882806691161735176) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 101165338640520) (lf 94568469331996) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151792) (lf 15436071014) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 59930430971973) (lf 765688907164893196) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391803) (lf 1044942878038360132) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 1008918473160097832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 1103489671851704356) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930565173323) (lf 7674728321559367811092) (lf 59930565173323) (lf 59930565173323)) (lf 3408231))) (node (node (node (lf 684626317392527492) (lf 864785690750451723) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707655931444491223180) (lf 123157785346106) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 8191020976244990836744) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284712) (lf 999906875724562464) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570224147) (lf 8264916047727113371672) (lf 5570224147) (lf 5570224147)) (node (lf 172631513325610) (lf 8486511192379956658252) (lf 172631513325610) (lf 172631513325610)) (node (lf 761885) (lf 8560172030501967134728) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 936839987864404006) (lf 3277079) (lf 3277079))) (node (node (lf 1279072873855819796) (lf 864776898818342940) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 5167980613) (lf 1103492968507588616) (lf 5167980613) (lf 5167980613)) (node (lf 9003074085041039229092) (lf 855760900920426508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 882809985267433534) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642884) (lf 125352782102568) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 1103478677137915946) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 6494001593950499291158) (lf 15906676909) (lf 15906676909)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1032232) (lf 6912598055) (lf 6912598055)) (node (lf 119860459299010) (lf 134702523875376) (lf 119860459299010) (lf 119860459299010)) (node (lf 61030076833839) (lf 765694404723032086) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 94566456066059) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1026922978078392378) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 127550328717344) (lf 1007707) (lf 1007707))) (node (node (lf 1237139) (lf 9150359763266782461976) (lf 1237139) (lf 1237139)) (node (lf 12819325099) (lf 9150611993433217990732) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701855) (lf 1044909887320539144) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440925) (lf 828759099868315690) (lf 3440925) (lf 3440925))) (node (node (lf 12684861581) (lf 8412634117704157593628) (lf 12684861581) (lf 12684861581)) (node (lf 97926681079912863791333380) (lf 1103463281961631756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 8560172032700990390284) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 104459510792254) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 900814491930394668) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 134702925660222) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 1044917583901933590) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 13422878792) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 8265123235300205346880) (lf 16040452267) (lf 16040452267)) (node (lf 1531274456747098132) (lf 6272631650169745866760) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1153058959936815292) (lf 855785095276511268) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 85771907383428) (lf 981868288764755992) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341883) (lf 14630600794) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 936849889374634032) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749213) (lf 126454307012636) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 101165002874900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365787996326) (lf 101165002129428) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473749) (lf 8191291225207982391364) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 981868287690473479) (lf 10000343173) (lf 10000343173)) (node (lf 102266259726498) (lf 9150593961442522431532) (lf 102266259726498) (lf 102266259726498)) (node (lf 6375989319) (lf 1103512764146368586) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 91265370996768) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 8265060189303468556360) (lf 105564995961004) (lf 105564995961004)) (node (lf 5973286937) (lf 8560036922513145774088) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 999889283538681892) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233365) (lf 981870486713860124) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187619047604256) (lf 136354475212896) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 1044912086343483404) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 936845485422542896) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 102261695397928) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 134701985955872) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608659657) (lf 8781397857995132813332) (lf 128108608659657) (lf 128108608659657)) (lf 3440993))) (node (node (node (lf 1368199) (lf 94567060045864) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 9150449853951027707962) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 630578720528236552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040055) (lf 12348751904) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 8412417942723020161048) (lf 5436219409) (lf 5436219409)) (node (lf 170432221462550) (lf 1117002666804592712) (lf 170432221462550) (lf 170432221462550)) (node (lf 14967070923) (lf 1071957875511640072) (lf 14967070923) (lf 14967070923)) (node (lf 3293453) (lf 101166210547750) (lf 3293453) (lf 3293453))) (node (node (lf 14698127507) (lf 8412553052910864777244) (lf 14698127507) (lf 14698127507)) (node (lf 5033730115) (lf 1103458883646619656) (lf 5033730115) (lf 5033730115)) (node (lf 13134568226422340206628) (lf 792710506137124876) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3350935) (lf 127555697705030) (lf 3350935) (lf 3350935))) (node (node (lf 2751766533) (lf 119853881704488) (lf 2751766533) (lf 2751766533)) (node (lf 1044949476249731208) (lf 1103503965503078436) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288167125515646877738) (lf 999880487445512212) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 102266124582956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 1103496269726875696) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 101165136658454) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217805837) (lf 12482723851) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 102263037968442) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 7674521149379438624776) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 6494001601647080685604) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 8043645190834743672856) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 112158642618444) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932668928030) (lf 936823495189987336) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 936849888971980842) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 8265123215508996046876) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 1103473177566429196) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 8781559983183671934988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 999903577189843006) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 134703328313412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 1044917583902081046) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 112158642372619) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 738665110377365512) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902398014) (lf 101166076330020) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256524826167014998022) (lf 123155503644696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405487) (lf 14630764634) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944728738600452128) (lf 666609716570521612) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 1071957878195994672) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 10470015004) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 134700107235348) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 999880487445200916) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 111056580591686) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 9150611975841031946284) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 134705744511064) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 93463186325536) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 126452897923174) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 119860189937736) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769369) (lf 828759097586614280) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 10469310492) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744825) (lf 15301689444) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 8560027917512914272268) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 936853188446388286) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 105560230330408) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 134703730999328) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 792714904183635988) (lf 136355080093924) (lf 136355080093924)) (lf 3375461))) (node (node (node (lf 79790579942186610048679940) (lf 327687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 8265060181606887161914) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 6124985639985762959368) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161192) (lf 936853181466918944) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 702645113209454616) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261784) (lf 8265123241897275113548) (lf 136352328261784) (lf 136352328261784)) (node (lf 761947) (lf 7674701293364533772296) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 855775194571587622) (lf 3244303) (lf 3244303))) (node (node (lf 102265185861778) (lf 7527136358968959959068) (lf 102265185861778) (lf 102265185861778)) (node (lf 15235326147) (lf 1103472077786349576) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 936849886958714892) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 999913478834339920) (lf 3506497) (lf 3506497))) (node (node (lf 125905692565667) (lf 123152416636968) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 138001058676774) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 999880487445659668) (lf 7315742797) (lf 7315742797)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 105564659515436) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 134702926594110) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361574202983892762670) (lf 855766398478565398) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000834017453136398098442) (lf 900825483422728199) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 8265042170506912530496) (lf 7449468967) (lf 7449468967)) (node (lf 6241804357) (lf 747672307484590088) (lf 6241804357) (lf 6241804357)) (node (lf 2105595) (lf 8560036937906308562980) (lf 2105595) (lf 2105595))) (node (node (lf 204821) (lf 8412616101106624823320) (lf 204821) (lf 204821)) (node (lf 12684992669) (lf 1008926170412744794) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 909820588183830570) (lf 3326241) (lf 3326241))) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649893058) (lf 1103492968776024076) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608643239) (lf 1071933684510818316) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 936856480001867844) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 8412697176895033917484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1103512763743715396) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 90164651393056) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 14630469639) (lf 647199) (lf 647199)) (node (lf 35737416572945) (lf 1026926276613275712) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254830104726) (lf 6272640657369000624136) (lf 135254830104726) (lf 135254830104726)) (node (lf 141303889002688) (lf 855774095059959844) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (node (lf 105565935583390) (lf 9150612004428334268512) (lf 105565935583390) (lf 105565935583390)) (node (lf 140752589668560) (lf 675616914617319436) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326251) (lf 7674728336952530599984) (lf 3326251) (lf 3326251))) (node (node (lf 87046200935750735069642768) (lf 1008900880973791272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 134700240994326) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 828752501322055700) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490139) (lf 130849266401350) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 1116987273641803820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 5460866824533992112136) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 96761721258016) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 16644104312) (lf 2214731789) (lf 2214731789)) (node (lf 2523172) (lf 123158724870216) (lf 2523172) (lf 2523172)) (node (lf 52233044189267) (lf 792708307113869320) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227913) (lf 792724799788285990) (lf 3227913) (lf 3227913))) (node (node (lf 84122707067016) (lf 8043555121041219354652) (lf 84122707067016) (lf 84122707067016)) (node (lf 869299194305118384) (lf 15301853284) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1035953273856082082) (lf 747674509863337996) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473719) (lf 107764488126532) (lf 3473719) (lf 3473719))) (node (node (lf 15235080355) (lf 1035937872303685672) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1103478676735262756) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080077512) (lf 855765297758978068) (lf 136355080077512) (lf 136355080077512)) (lf 3506533))) (node (node (node (lf 79791760605869320014209030) (lf 9060728872) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739076749) (lf 918836587021303866) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 666607516339306504) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956299961) (lf 107756837699616) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 1414197357364863018) (lf 9150566957436944203852) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 6510321741) (lf 7453367386077380771848) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 936839987327451174) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 8486367050803601473564) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1103486371437723656) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 855760899712466956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 130854232637528) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 125351439925288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1103496269055787046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 82468069965846) (lf 7315497005) (lf 7315497005)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 8265042159511796252716) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 138002669437008) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 8560172038198548529174) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552868493) (lf 12886007872) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 8265060184905422045248) (lf 12819243183) (lf 12819243183)) (node (lf 6241853461) (lf 74771488571400) (lf 6241853461) (lf 6241853461)) (node (lf 2105533) (lf 828759099465662500) (lf 2105533) (lf 2105533))) (node (node (lf 702645114753925252) (lf 112160387203096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 69823350956091) (lf 1026940568922259546) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 936842186887659562) (lf 3162407) (lf 3162407))) (node (node (lf 1826975) (lf 1026906484061798428) (lf 1826975) (lf 1826975)) (node (lf 1026932878448541828) (lf 1103472078591655956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365787996386) (lf 828744804740546580) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342673) (lf 1071964470836248644) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 774702707851493400) (lf 2483200005) (lf 2483200005)) (node (lf 837765199746654370) (lf 981879285223211052) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449747535) (lf 134705073340486) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 792724797103849504) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 136352327729216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510288969) (lf 7231871349203642138632) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 8560172045895129923620) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 136349643374616) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 9150621011627589025888) (lf 1581121) (lf 1581121)) (node (lf 17181712592) (lf 882782497342226444) (lf 17181712592) (lf 17181712592)) (node (lf 3244337) (lf 96762929397808) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972785569808) (lf 11543085096) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57730333745223) (lf 1103486372377247766) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 828753600833699860) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277151) (lf 1071971067906162768) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 10469212171) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 7527136375461634375738) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 6493884492663606050824) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 104465953177632) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 136348502573176) (lf 3288473609) (lf 3288473609)) (node (lf 4228177943) (lf 9150611991234194735176) (lf 4228177943) (lf 4228177943)) (node (lf 12765696388745191374922) (lf 101164197134344) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 101165338624136) (lf 9150359765465805717532) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231119024) (lf 16643981418) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930430971941) (lf 7453250294686092181516) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 1071964475802632260) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 13690830888) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 134701180829732) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 882786896731209748) (lf 61030076801099) (lf 61030076801099)) (lf 3457383))) (node (node (node (lf 7379382255801213173892) (lf 1008900883591462956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 9150593969139103825978) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 8559955857719852957704) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284664) (lf 1044942872669356064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 8412490000317058220056) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 1008918473831350348) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 8781532959386884407304) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 999890383050309670) (lf 3293463) (lf 3293463))) (node (node (lf 1279072873855819788) (lf 7527172387765978988572) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 6778593349) (lf 1103496267042521096) (lf 6778593349) (lf 6778593349)) (node (lf 9003056068993060733092) (lf 882782497476739084) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227975) (lf 7674728344649111994430) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 15435874344) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 1103489672254357546) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 828753600967917590) (lf 15906480301) (lf 15906480301)) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 7084387488397454164012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119860593516738) (lf 1103489672657010736) (lf 119860593516738) (lf 119860593516738)) (node (lf 69826438324303) (lf 792716002487304214) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 864793387331960843) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (node (lf 745555) (lf 828744803935240200) (lf 745555) (lf 745555)) (node (lf 1007675) (lf 114355115524128) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 774702707247513624) (lf 12013723795) (lf 12013723795)) (node (lf 12550824107) (lf 126457528238156) (lf 12550824107) (lf 12550824107)) (node (lf 69825364451407) (lf 1071931485487415304) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473693) (lf 792726997603581994) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 112160655638556) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342723) (lf 666609718919331852) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 936825693676290060) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 1044939574134489150) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 8265060173910305767468) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323533) (lf 134702925807678) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 936831191771381782) (lf 974931) (lf 974931))) (node (node (lf 774704907479523460) (lf 981896874993221643) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257321074708) (lf 6493992579054663139336) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 69826438225983) (lf 882806693040783396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85772108734596) (lf 119856968712216) (lf 85772108734596) (lf 85772108734596)) (node (lf 69823216705567) (lf 1117012562409242714) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 666609715362562060) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 101166881636400) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293663) (lf 9150620974244193681436) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736542807803314182) (lf 138001058529300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846502) (lf 81368558338068) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 8560226106682844512324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 981868290710913048) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1008900882987483180) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 134704133767248) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 1044926379994693664) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 15301640203) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 112163608428616) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120901657) (lf 8781397851398063046664) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 1044925280483475492) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 1008892084880736284) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421881) (lf 15033417824) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 828752500785184780) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 999895880608448560) (lf 3424565) (lf 3424565))) (node (node (lf 10699552938607316860963) (lf 12482723880) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 44535120437257) (lf 16443179040) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 6494019607249497178132) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 1122313) (lf 102258474024971) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 8265042167208377647162) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502292496) (lf 5534689829625983565832) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023655) (lf 127555697704992) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 8486204919017992585240) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184537) (lf 136352864600136) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698569931) (lf 7231979435594699227144) (lf 14698569931) (lf 14698569931)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 14698373277) (lf 102265050841116) (lf 14698373277) (lf 14698373277)) (node (lf 5033746499) (lf 1103463281693196296) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 855785093665898508) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375425) (lf 936859785516154954) (lf 3375425) (lf 3375425))) (node (node (lf 6778331173) (lf 14630469672) (lf 6778331173) (lf 6778331173)) (node (lf 127556839309448) (lf 1103509463061299236) (lf 127556839309448) (lf 127556839309448)) (node (lf 109412288176132714901618730) (lf 936830092259754004) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 126455045701766) (lf 837764097147093036) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551710789) (lf 134701986283568) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503516619794991923246) (lf 936849887629803542) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 1116994971229945914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 675614716802023432) (lf 1728707) (lf 1728707)) (node (lf 1007709) (lf 828753601907441700) (lf 1007709) (lf 1007709))) (node (node (lf 172051) (lf 864774698452910104) (lf 172051) (lf 172051)) (node (lf 12685107357) (lf 136353133035596) (lf 12685107357) (lf 12685107357)) (node (lf 15101321435) (lf 8560226073697495678984) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 101166478983210) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 981870487788011548) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 1130496974353940492) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 936825694213242892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 1044939574134636606) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 83571943604235) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 9150503889449974857772) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 134703328460868) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1666398940256026706) (lf 747687700647411744) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 385041) (lf 1008926169741606919) (lf 385041) (lf 385041)) (node (lf 35737416622121) (lf 1008911878103760960) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577716375) (lf 7674584199774221926408) (lf 16577716375) (lf 16577716375)) (node (lf 17249018081) (lf 999900283352629284) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405471) (lf 1117012562812010586) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738332016672) (lf 8191020978444014092300) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195179) (lf 855780690921766960) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 1116978477951549468) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 137998642118676) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 6125057704176870785044) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 114355115524166) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1026915281496997932) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 134706147213400) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 1044928579017981984) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837191354318982) (lf 868359) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550824099) (lf 981894678385999944) (lf 12550824099) (lf 12550824099)) (node (lf 66526426767385) (lf 7231916385199915925512) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 7010555472807673069606) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462601) (lf 1116978477548240924) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744817) (lf 1117018059967381604) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 104465953390654) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 12885426216) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 134705744511008) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 101165002440724) (lf 128108541542600) (lf 128108541542600)) (lf 3391845))) (node (node (node (lf 79791760533807327459983364) (lf 1105960) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 8412634134196832010298) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 6493920521460625080328) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 104459510726688) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940553) (lf 774702701744554008) (lf 14026940553) (lf 14026940553)) (node (lf 16644513944) (lf 8412697194487219961932) (lf 16644513944) (lf 16644513944)) (node (lf 6241869901) (lf 855758701897170952) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 8560145025396877279270) (lf 3260687) (lf 3260687))) (node (node (lf 119857371906194) (lf 8043645193033766928412) (lf 119857371906194) (lf 119857371906194)) (node (lf 14161633475) (lf 1103473177297993736) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 101164465717260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 1044949475108126800) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565637) (lf 15033172008) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1103489671985922086) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 1044916484390453268) (lf 7315742765) (lf 7315742765)) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 9150449846254446313516) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 134703329247300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040902862) (lf 882787995034877974) (lf 16040902862) (lf 16040902862))) (node (node (lf 86321394720901) (lf 981890277923356683) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 109964048269376) (lf 7449600047) (lf 7449600047)) (node (lf 6241804309) (lf 792708304429383688) (lf 6241804309) (lf 6241804309)) (node (lf 2056429) (lf 828755800930730020) (lf 2056429) (lf 2056429))) (node (node (lf 237589) (lf 109961363914776) (lf 237589) (lf 237589)) (node (lf 864795044787617948) (lf 123159932829786) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14967070927) (lf 666609712812425228) (lf 14967070927) (lf 14967070927)) (node (lf 3359011) (lf 936842186350706730) (lf 3359011) (lf 3359011))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 918844288368394372) (lf 134699570364428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 675621310113693716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 107758045675588) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 1105931) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 981879283881033772) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 134703730999366) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 936838887815544864) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 14630469643) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16510501014) (lf 6494001586253917896712) (lf 16510501014) (lf 16510501014)) (node (lf 3162371) (lf 8560145024297365651492) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 1026904286380720152) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299262110) (lf 1026943868799320160) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101313232) (lf 7674521151578461880332) (lf 15101313232) (lf 15101313232)) (node (lf 3457325) (lf 882802289893998640) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820312) (lf 1026915279751708712) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 48933703852103) (lf 1103473178237517846) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 7674584206371291693076) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 999910174259609674) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 94566456573996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071978771065200842) (lf 5534653800828964536328) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523817079) (lf 936845484885409824) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 2523156) (lf 1008916276150272072) (lf 2523156) (lf 2523156)) (node (lf 104576584825608357357961290) (lf 8560081958509419560968) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 8560081975002093977638) (lf 3260681) (lf 3260681))) (node (node (lf 101165338640532) (lf 8486276978811053899804) (lf 101165338640532) (lf 101165338640532)) (node (lf 9445602264933595545776) (lf 15435907174) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 828755799320117260) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 936856486981271620) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 109958276907048) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 134702523777060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61030211084387) (lf 855765298966937620) (lf 61030211084387) (lf 61030211084387)) (lf 3539301))) (node (node (node (lf 110511187370117) (lf 8456044555) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 8265123232001670463546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 7674512142180183867400) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456441) (lf 936856480001851424) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675923) (lf 7379472332187444281368) (lf 1543675923) (lf 1543675923)) (node (lf 172631513350203) (lf 981896877409255500) (lf 172631513350203) (lf 172631513350203)) (node (lf 6510321693) (lf 7674728314962298044424) (lf 6510321693) (lf 6510321693)) (node (lf 3211543) (lf 91265371258918) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336097181763) (lf 1103489669972656136) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307497435301) (lf 7453340366678639755276) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 1044957171689521246) (lf 3227973) (lf 3227973))) (node (node (lf 125355399856260) (lf 15301640232) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 134701315194918) (lf 113813212455107) (lf 113813212455107)) (node (lf 13429720636300764741676) (lf 82469277925398) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 900814490588217388) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 16443179096) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 936831191234428950) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 12885426187) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 8486421113790339317824) (lf 16040468655) (lf 16040468655)) (node (lf 5973254165) (lf 74772696530952) (lf 5973254165) (lf 5973254165)) (node (lf 2007277) (lf 792723699068698660) (lf 2007277) (lf 2007277))) (node (node (lf 702645114753925252) (lf 8265123213309972791320) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362592303) (lf 125358956118106) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051105) (lf 6493920523659648335884) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 855785096081817648) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878649892996) (lf 1103473178103300116) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 675621312663830548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7674755369545411149892) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 864774695634010119) (lf 4630683653) (lf 4630683653)) (node (lf 95669055742114) (lf 8412724198492798189612) (lf 95669055742114) (lf 95669055742114)) (node (lf 5302214727) (lf 134705744511046) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 101166210138144) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 12885934144) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967257) (lf 747672309632122888) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 936838887815823396) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 10201579544) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356162593) (lf 15033253984) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 76970511826956) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 999895880608301104) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 134700241305622) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 747678906701889556) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3318163) (lf 8781695128555888640080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1116978478555529244) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 8412580091001303466042) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388905489) (lf 828739306377019400) (lf 44535388905489) (lf 44535388905489)) (node (lf 1040503) (lf 107764488110112) (lf 1040503) (lf 1040503))) (node (node (lf 5435957257) (lf 702645107438092312) (lf 5435957257) (lf 5435957257)) (node (lf 170428463366166) (lf 126457259802696) (lf 170428463366166) (lf 170428463366166)) (node (lf 12765696389844703002698) (lf 936849886690279432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 101166210400294) (lf 3195149) (lf 3195149))) (node (node (lf 12550660253) (lf 7084387479601361141788) (lf 12550660253) (lf 12550660253)) (node (lf 1153027620096901296) (lf 1032298) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731139018789) (lf 765688908372852748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 114361557975110) (lf 3473723) (lf 3473723))) (node (node (lf 2751766563) (lf 1117004865827602472) (lf 2751766563) (lf 2751766563)) (node (lf 128107132035209) (lf 1103492970386636836) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076604459) (lf 8560172037099036901396) (lf 61030076604459) (lf 61030076604459)) (lf 3309929))) (node (node (node (lf 900799099506311300) (lf 11543085063) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1008908579568877626) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 675614713043927048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 111055641034784) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1220755) (lf 8486276976612030644248) (lf 1220755) (lf 1220755)) (node (lf 12819341499) (lf 123158993305676) (lf 12819341499) (lf 12819341499)) (node (lf 1826911) (lf 909801896486158344) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 1044926379995103270) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873654419468) (lf 109961632350236) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4899512325) (lf 134699301928968) (lf 4899512325) (lf 4899512325)) (node (lf 9003074083391570215076) (lf 7453367388276404027404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 882809986475393086) (lf 3260743) (lf 3260743))) (node (node (lf 2751782947) (lf 868392) (lf 2751782947) (lf 2751782947)) (node (lf 981897982156300482) (lf 134701583482922) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307430383788) (lf 747680006213517334) (lf 130307430383788) (lf 130307430383788)) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 7527109346167288709164) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 134701986136112) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 7674638250666331865110) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 614411) (lf 981886979388424203) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1035930177333149754) (lf 4228259887) (lf 4228259887)) (node (lf 680003) (lf 7231799291609604079624) (lf 680003) (lf 680003)) (node (lf 2056411) (lf 122052099637280) (lf 2056411) (lf 2056411))) (node (node (lf 1466515) (lf 7084387477402337886232) (lf 1466515) (lf 1466515)) (node (lf 9224227824150620029098) (lf 13691076684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451359) (lf 909801897425715208) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490077) (lf 792726998811541546) (lf 3490077) (lf 3490077))) (node (node (lf 103364630315148) (lf 9150503880653881835548) (lf 103364630315148) (lf 103364630315148)) (node (lf 125907571876035) (lf 1130484879725854732) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 76971720097804) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 936853182003937342) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331929636) (lf 8412634126500250615852) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130305886822541) (lf 138001460691006) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007715) (lf 8781587010278994346006) (lf 1007715) (lf 1007715))) (node (node (lf 918820095555379332) (lf 13690830855) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 981890280339488832) (lf 16040452263) (lf 16040452263)) (node (lf 1531274456344330260) (lf 828752500516749320) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 14093884496544902529118) (lf 101166076182564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 8412724187497681911832) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 119855224012890) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 7453151215494289850380) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 999900284157935664) (lf 3408169) (lf 3408169))) (node (node (lf 35736342732825) (lf 10469851164) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106405347334) (lf 1103489670777962516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908841) (lf 936830091722489876) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 999906875724726340) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 1008889888475185176) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103509466014089296) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1071947978161569824) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 9150503904843137646664) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 6494019600652427411464) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 1071946878650351652) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233353) (lf 1035913683047612444) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421873) (lf 1117015861346893920) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024035) (lf 738667309400621068) (lf 6913024035) (lf 6913024035)) (node (lf 3473717) (lf 1044931877553242160) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 102263037575208) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 134703328296992) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899593) (lf 828759098391920660) (lf 136904835899593) (lf 136904835899593)) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 109960223064104) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511141) (lf 109963645616186) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 666607513789169672) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 130854232637472) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 85772107743256) (lf 11879456909) (lf 11879456909)) (node (lf 12886417560) (lf 13422805064) (lf 12886417560) (lf 12886417560)) (node (lf 1126021967331868874) (lf 855758700689211400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162383) (lf 1044936279760633894) (lf 3162383) (lf 3162383))) (node (node (lf 14698373279) (lf 9150422815860589019164) (lf 14698373279) (lf 14698373279)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 882806691430170636) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 111063023157322) (lf 3408193) (lf 3408193))) (node (node (lf 6778363941) (lf 119855223881768) (lf 6778363941) (lf 6778363941)) (node (lf 127557309112456) (lf 1103478676869480486) (lf 127557309112456) (lf 127557309112456)) (node (lf 1941613) (lf 8191291198819703324692) (lf 1941613) (lf 1941613)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 126455515504774) (lf 8412580083304722071596) (lf 126455515504774) (lf 126455515504774)) (node (lf 42336231399437) (lf 1103509463866605616) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538449985582) (lf 101165136805910) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81000833945388945089052676) (lf 102263642112058) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 12483280954) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 8559964864919107715080) (lf 1728659) (lf 1728659)) (node (lf 893021) (lf 747687702794911780) (lf 893021) (lf 893021))) (node (node (lf 1946361877) (lf 105563317338136) (lf 1946361877) (lf 1946361877)) (node (lf 12953559213) (lf 13691240524) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 1044909887320686600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 882798990151155754) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 119857237147676) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 1103478675124649996) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214755541699262988326) (lf 999876089399148556) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 8560289153779092930622) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 9060024331) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 918828890439909420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 1103509465208782916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 792723697592205344) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 1026940568519524363) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 1026926275271098432) (lf 35737416605737) (lf 35737416605737)) (node (lf 16510599378) (lf 738665111585325064) (lf 16510599378) (lf 16510599378)) (node (lf 17249018049) (lf 1044936279626416164) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671562903) (lf 1008889887871205400) (lf 10671562903) (lf 10671562903)) (node (lf 864796144299262110) (lf 1026943867457142880) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944727638820388896) (lf 8559955859918876213260) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 855780692129726512) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 864785690750451752) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 1103509461987557396) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 6272631656766815633428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 1044949469739221062) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 83571944439832) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1103512766159634536) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 101166881308704) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 868363) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8412724213885960978504) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 792708305905909768) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 792724798580326438) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 7084324429206577840156) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557171377) (lf 125352782151780) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 747674508655378444) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 1044939579503476798) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 105561572507688) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 1103473179177041956) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117020816129425608) (lf 101165002588180) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 327691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 918836585679126586) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 828743704423596040) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307046488) (lf 999903577189629984) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14027202705) (lf 1026904284635398168) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261784) (lf 981896876067078220) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869853) (lf 8560145008904202862600) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 882796791127900198) (lf 3293455) (lf 3293455))) (node (node (lf 119859250970780) (lf 8265006121918684200988) (lf 119859250970780) (lf 119859250970780)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 1044936278015803404) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 1071971072872398928) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 1117015860944044072) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 134701315047462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693645) (lf 8781695095570539806740) (lf 7315693645) (lf 7315693645)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 864785694911365164) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 16443179078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040902830) (lf 7674728322658879438870) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293082253) (lf 1008911876090232839) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 9150485886046581620800) (lf 11879702699) (lf 11879702699)) (node (lf 5570600981) (lf 101164196823048) (lf 5570600981) (lf 5570600981)) (node (lf 2105589) (lf 765702101304426532) (lf 2105589) (lf 2105589))) (node (node (lf 172037) (lf 9150485864056349065240) (lf 172037) (lf 172037)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 6051198665889813790732) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 93464394514474) (lf 3195173) (lf 3195173))) (node (node (lf 1302679) (lf 9150593952646429409308) (lf 1302679) (lf 1302679)) (node (lf 8412634141899923931268) (lf 1103509461450686476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 6051207677487115059220) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 999906875724578884) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 702645113813434392) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 119858310889516) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 134704133701702) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 90165859352608) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 119855223881739) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 1035933475868033088) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16510599318) (lf 828753600028393480) (lf 16510599318) (lf 16510599318)) (node (lf 3187075) (lf 882795691616272420) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 126454038577176) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935485086) (lf 1035951066711900256) (lf 105565935485086) (lf 105565935485086)) (node (lf 17181712606) (lf 675616915825278988) (lf 17181712606) (lf 17181712606)) (node (lf 3178801) (lf 8560172052492199690288) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 1035922479140667432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874311) (lf 1103478675795738646) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 738671708655091732) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162463) (lf 999913472794493008) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 1008892087498440732) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 6051162634893771505672) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 96762929217568) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1106046) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 8486529204579442917448) (lf 20669825044) (lf 20669825044)) (node (lf 12765696389844770185298) (lf 855785093397463048) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3293449) (lf 8781442903887011250214) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 774704904928591900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 136354877866086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162520101) (lf 7010528436916257636364) (lf 59930162520101) (lf 59930162520101)) (node (lf 3359035) (lf 107764488273988) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 13422362664) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 1103486373316771876) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030211084331) (lf 882786895523250196) (lf 61030211084331) (lf 61030211084331)) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 837764092583575563) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 666607517547266056) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 107758045659168) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 8043555118842196099096) (lf 5570207763) (lf 5570207763)) (node (lf 1414197357364863018) (lf 8412724216084984234060) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 761933) (lf 882780299661443080) (lf 761933) (lf 761933)) (node (lf 3227927) (lf 1044926379994955814) (lf 3227927) (lf 3227927))) (node (node (lf 51129505521685) (lf 9150449837458353291292) (lf 51129505521685) (lf 51129505521685)) (node (lf 4899512387) (lf 134699301781512) (lf 4899512387) (lf 4899512387)) (node (lf 9003074085041039229124) (lf 7674701295563557027852) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162439) (lf 1071984267011932264) (lf 3162439) (lf 3162439))) (node (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1103509463195516966) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 738672808166719510) (lf 15906676941) (lf 15906676941)) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 109962706092076) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 134705745166440) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 82469278236694) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 6241689621) (lf 1044909887320227848) (lf 6241689621) (lf 6241689621)) (node (lf 2007229) (lf 792723700276658212) (lf 2007229) (lf 2007229))) (node (node (lf 85772108734610) (lf 8412697165899917639704) (lf 85772108734610) (lf 85772108734610)) (node (lf 8523358271) (lf 126458467762266) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018385) (lf 828743704692031500) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 882806693846089776) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 1103478675661520916) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166999206) (lf 7674521155976508391444) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391829) (lf 909834882774548548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 864774700399067160) (lf 4630814725) (lf 4630814725)) (node (lf 102266259734699) (lf 1008900881645305900) (lf 102266259734699) (lf 102266259734699)) (node (lf 6375989323) (lf 134703731114058) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 91264163037216) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 123153758814219) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1116998269160849472) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288921) (lf 7674593206973476683784) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 90165859631140) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 864776894657396764) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 1117015860944126048) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 936825693675978764) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 1044931877553094704) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 94566456066088) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 134700241453078) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757367775272) (lf 7674593213570546450452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342687) (lf 1044957166320730200) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 85770967695388) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 8486367067296275890234) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7231754255613330292744) (lf 53331750363153) (lf 53331750363153)) (node (lf 974951) (lf 12348604448) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 6346382606463792283672) (lf 3288604689) (lf 3288604689)) (node (lf 170432221659174) (lf 9150620998433449492552) (lf 170432221659174) (lf 170432221659174)) (node (lf 122610245066955) (lf 101164197281800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 14698143901) (lf 8043618171436002656284) (lf 14698143901) (lf 14698143901)) (node (lf 1597507) (lf 136347898544234) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 828759097855049740) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 12348751942) (lf 3506491) (lf 3506491))) (node (node (lf 3020234789) (lf 112158642372648) (lf 3020234789) (lf 3020234789)) (node (lf 127557309112516) (lf 1103496268921569316) (lf 127557309112516) (lf 127557309112516)) (node (lf 109412288176133265261609034) (lf 936830091722801172) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083))) (node (node (node (lf 900803497552822404) (lf 11543830572) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 1026922976736215098) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 6051207670890045292552) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 114354578571296) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 774702705905336344) (lf 12013707411) (lf 12013707411)) (node (lf 12685107371) (lf 1026932872340865100) (lf 12685107371) (lf 12685107371)) (node (lf 69825498701915) (lf 936823494653034504) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 1071947978161979430) (lf 3375389) (lf 3375389))) (node (node (lf 10537312397) (lf 900805695837372444) (lf 10537312397) (lf 10537312397)) (node (lf 6778626117) (lf 1103509461182251016) (lf 6778626117) (lf 6778626117)) (node (lf 9003074085041038983332) (lf 7674728317161321299980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 909831583300108350) (lf 3293511) (lf 3293511))) (node (node (lf 6912548903) (lf 8456585256) (lf 6912548903) (lf 6912548903)) (node (lf 113263389532354) (lf 1130514568553513002) (lf 113263389532354) (lf 113263389532354)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p34374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec89e513f854e186a2edc5db0d9944f62c483a8a27700b40485139817e0b2289bd0c50e5d447e06d843d223d44ce21a805706ca44ca89ac05722670ee41d15129a25202da898c79308c544be02b83b9074d44b6228861aa2570a8c30d51298dd6431403746f18de202da095c057027604aa893c0fb0245449605d80c70589448e2918ffea24343143cb511f844a0efc35ec0570d79447636083a6a2371b9c05b5119848a0ada838d07104091fe640b87f90c59445e02b8215006201aa88ac0c9018e186a889d0c50e75444619e82baa21f148c233510d8192031c2ca861ea0fb02dc83e81b8a21702ec06382c8a213091416047318f7a1cc23bac7ff0ee9441e0e4827aa20b03ec84147818ec61e02881c34905911c8e39180b6a203012c12f90ff839207ba374c6e9016d3ffe05b84671ffe1b9a87ed0c7036143ee02b80d1011a01b487cd0c50dbd41960319064845f021411750f79f9e03f40c350f586360cfa879c297048543c64128759902e1d62877c6f70e1d1b963cd87630dc943b639887bd0dc543ae0738269058143a614c82c8a16b039c13490b4a1cf20143b450e583f20cca104c2990411438e33590e18d22200c40b8814a1bf1d1c394c7f50e51428e05d80c12145419614c9064a1bb120429450db8caa19aa86cc8250f5b205c3d650498cb219ac16f821b067d1d5e8248756900b201c40246ef8dde02da3cfc8170f3d435e09a82d4a1ab0cfc827d04f0ead09063448241047e008c0638fce9fdf3fbc34841f9832e07e2869c32305e94346226861a9043208c4109056a19f121436650cd889a033238dc0e50e35432e154861aa0f303f483c508380c20674098472d846202dc841872c8e57203c39550c981ca01e238fc7ff0e3d431e38790c58ffe1b4a836c05b043241b2861c05902554306169903f05e942fe4118756a17b032419c50bb85a642e682a866a8e731cb439c82b6a0db00bc03546dd90221b727eed06d056d1b3631686911fba1fda355c6cd0d5542de3669056a16b012c05250ab810a016c0e190ab04621c7484dc8110e5941de02d90aa8e471b9c40786da8e37010405246c5889241da360c781016e1b1437846b78e361c8c35b86c10d9e1dfc84d50b38dd602da35ec0b70dce1bac35b86bd0d9e1dec84dd09b00dd42c63ff877aa15f1c8c3de877ea15b1cfc15b50ab8386081283bc68720ed42a649b893d0c0224e2853c0452009429604682b50dba1ce64088738a147010c03c50a18892033284fc19906711bde3ff86f6a13b02dc37782b90e7f1b0439f509b800e0e8a84cc1c7009607ba379c80f0de5425e02c803101b204ec84ac06b20d702dc83586cea1270a94848c0630411423e0a684b4a11b0a9419c508b8b8607d2844c80f0e35421e02f80788eef203c3bb5085816e1bac35e877b0741420e40886e8a1031c2c0d9507f8e36203c385507da0d61c2a83dc0b70dd61af437b812aa0f306647e75077883a100283ac6c10e4541ce41287e1902e1f82838c723016e1b0437741f98d121a1c83741f183e200640fc506f820605c2836c0b70e6e41ae40786e6a0d302ec05e8338a0cf018c1529065838e082203fc05f00fd418e7e68668a0c3006c01381ee9fef011c7fb505f8cb61aa4366c8210d9a204e40986909f9f1a2434381708eab19547e743338c8618e425a43318666031c19846cb8d961d5281fd03f0ead41760e881d30c99416e32785c50cf11b263d2866d0d92202a82cc0990861415e32a9042a06740cc3ab505590061d0e40b87428d8f20143638769067d414e3e286c90ed60d02828c1cd0051413e3668764a09b1974355504b835a0d02824c6cd0eca0d02823c7650e9b208c3a650458f3e205c3e050438cfe1aaa3a2c74506821b1c3b45041904240fe4118740a07b0b54809c69120261d1281dc1ff05bd1fee3fd862c8f43201c3d047ab8f56208c37f50398f661f1c3af50378f3a40d641187aaa067208c40050318d8e1d44170502f8c5a1ebc40387faa05b201c3a2502b854208ea814c29f0479409e2938481900a201c3e1447788ee02fc24050258cba0c7c16f502380be03ac03c501ba036342c1db8d00a037406c68683bb19fd408615b871b101e1cda80fc0bb017e146233ec6630cf9407618786a2a0370f341da8d028df31fbc37c5019818a00a280bc569202b1a443e79013900e20620e6c1cb039a1932808c44f0809403e3318678a01b295c1858a8ca017114c06650098c76191c25950078cc219f2232c43508c91ede40787b6942b28541858a62a00b017c1ee807ca007017c075807ca003017c1ed807c9fff203c3c944b7853a1872258c4b70c7a12c27fec5310d453fee225847f017614627fcc6b10d453fce1b38ff29fef017c07683d900f93fd602f80ed07b201ea7f9c41908920ff27f8c691067e205440b87669fdf20647f6c6c70e8a0b4a7f5c659099619b27f4c3130d453f9e32186351fcb0c443514fe389da1a0c1f685eb1fc313547efc6910f563f7641188129fb719ac2b18fd990061f3640b87cc9faf17ec35144dd8d06141426e84410d4d3f5634184ed07da136a7e9c4e909ad3f46236847501993f3e33586a91f9b20047e5c82310413f26084816c9f8f191c31e85a10b360a9c1044fc58b76131c3374fc38cb219b27e0c5ed13f90bce342831905e508460e7829f0421) (ReplayFast.packedGroup 6 0x5d404652258ca207d2911c03301b608941e5806ea44300cc1d983a3243f4554036521da4363cec1e48f30a4370ecc1de8f34a43301040535217853a113430c52158a2a484e24584e6a423065c081816aa41f17ec217520d89c23f22905c0bf017a186a904c5830c19481e04691c7036548160759001808e4002901c197029604c2900c33d031a43f28ffc48b0a1a139a8fec15b026147ee06b80390826024239cc2470e7147e607782c4a3ef00c403745538aa619328fac29b066d09b613686a2a3e70a6c1a491eea27709bc89d51f18a3611fa8f7c0ef059147b621c8784a027404c16b51eb80c2067406651e9869e1a8a8f3c06d23cb43e404751e3833e04c28f0c14d2106005c84350818de642028d0c0432341477e38881b0a3bb053481151db853a0b028ecc29d0589475e29f8566a3ab0a3c85951d3869a1a8a8e8c32d0199473e14d81a122bd402e0d0900aa12f0704118909703d147362928460a3970d841d05197833a01848cb51c98366023c8e3c6dd0e19471610280110745470e22991a2a0170aa480551c1a18e06ca8dfc413011d40160769004a37b009c0fa51bb85a61d0c3b3833ea37314940d946bfa18609ce37c86be84e309cc13886a2a36f16042e851b580e6444688886cea367009c1cb51b18f0a1bc4367878100de46be00383a0a35b14840d991aba1de430a8d4c2850b0a408410251a78e4a1e041d251a58f0a4202898c7852261468e154861ca343053c843519f803e07ba8cec6c30e8145161b083a2a2771094054427981f604c213ac2790d4209d289ac79308c1447e2b98398a2370bc419d832ea2231bcc095510f81d2108c05450fb8dbe434e37b90c28e730a0c0e0873904610dae348876d06810da61b583690c9943060258273084e02a285bc2a9066d42ae16f90a58e9a1d0284bc7190e5d41c60219086a037035401b824f2035413685783a2a037020c852472381061c8a807c05b20e11aae33f86aa9fa7021c88f46c1887a1b0235bc05d0d6d208e0c59096903f03748a2481d8872443a40dc2872221206633f90b6902f020c87d47558cfe1d5233ec64f0cf920562d3901a8257062c0954811886e44d2407c0832275201e14590aa8fff1a1486047fb8d0a434a3fbc04f03dd1fd633f904c80df015c037406b80ae01aa038c05700e101b602b806c80e7015c03945e58d0217922f1c6810bc5178634085e08bbf1a042ef44d98d06136226ac68309a9024604180908463021411843a580ba0e921d1c05d07450236041808c87e3021c1f843a180ba0e821d4c05d07510e9e02e83a6840b016c10243ef810e0fba047c083011d024e041809287e7021c1f946a78cfe1a9a26dc68309b5135e34184d68fe71a0c7e942f98d0a0be217bc68505ed0bd634282f48d5319fc3544233810a08ca3f8c64f201d01e603080788fdf201c3fd4751900e1d423e7c8070f9d1f1e40b87f68f1b205c3c64701902e1c0235dc7ff0d751c663ff87188f0b203c88d46b5901e1ad23b7c80f0f091db63b7876c8ec31dbc3b0474b8ede1d2a384c76f0e111f163e387c48f671f1c3d947a58f8e1e923c8c7c70f211c1e3e387068fcb1fd43f247db8fea1f6a3c7c7f50f1d1f463fa87d08d87208c36141c5904607123efc8230fbd1f5e41187d68ec71d8c3f947bf8ec61efa3cdc7630f351ef63de87f08fbb1ef43ee47bb8fde1eea3d4c7ef0f511c463f787108beb20442fa46b990221ae23b9c8110ee51c5e40887168d23207c34847fd903a1a423fbc8150d211fae40d86908e2b2064348462d8ffa18b2361c7f70c5917d63f585f4838b1c540e240138d86004a35fc6bf00251aee35d80128d731ae400946b58d6a004a87ec0d900ae43f28cdc0e50082421a104c06304114666330905aa00f193c80345798ca215e2106c0630419082e031820a841f018c10746798c9e19e2273c68709cd04c6030813080f7017c03d408180be02022bbc6510aed15fe328857e8af719442bd457d8ca215f203ec05f00f919ee327867a860f1a24183510582964412801c0452005429e07690a68423018c1085197855243328cac5f70d45464e0a381b2a1fb43f40355191884611ea8c7c6b30d451b4e36987ff0e760aea8c6c7470e6b1fd439a506d81b641b28c5c5fb04ed462614380df067a0ad2864c04100c243228c3c6b1061e3f5a8c2c0bd0c39460e2fd842886b715cc1cb435386b61a6c1a947898ec61e22811c045204501e60218078a303020c06a824f006e02328bfc27d22fb039c164517b804a0e6a8bcc19b22bd3f6e0f28fdaa2ef071c8bac2a7212145ce14c82c4a2e3009c1cd516f853245b62ca8616a2d7052425a5169838e07d2376c12f096902de05b86ed0fde1eec2844ff5808e3fd28b3c65d0d99187e151861ea2cb017c022807ca2c729841918abca2c31bb405b50c9829a43228afc0ef22bb112c06647238e4602424aec31f12b901e60a48078a2b70a741645159867a06c23bdc0e9030d1bae05b86eb0ffe1dec8975157819a039c0c351558eee1b3a360c057010e1b048995153880e11ea8a8c7790f0f20443c3514f852e0332373c0b70dce1bac40787ff0d9e1dec0368007074145360739146a2971a1c202514993f627f43008a02a28f018c14c80cca28b0f142305143a18e06e28a0c0bf01960b1289fc453227d44f605b86eb0ffe)) (q (ReplayFast.packedGroup 6 0xc6c82b53c786ca0fba9e2c0c1003a05b49a98170a787030c06093c1868a0cda9dfc1e505a54ef60f385f10ad14eee008800524594ee6019806d276f0e0c3b986d090cf07fc433538f80c2017c9c753b589d21aaa9d9c3b9078a3d4a9d8c6cf0eee0e82919d233011d4ebe01080150ade0e629d6c1f5275717e435153a9822612a29d3c0610772387c09d8e80a4430d8491053a580c6017c65e8e8f9d1e087c76753a380c6017c1da83cf19794e8603084b4a73f084c10a8cd2a73b4c641694fbb818201847128fad05b616247c390b71f754e6e10c886ca72b0314060806127294e661648f42a72f018c030805f1982380409d8e429b33018c030805f272e32040a28d98a72f018c02f813f027231aa9cac4b5091614627a2d1ef1e894e4e96180c50182018428c8663091612d29c6d38d00c2017c9c8ccdf027a32129c7d38b271e31bc030805f026a32129c7c06127164e3602f8c96a7174e2c09d81411b354e2e6d181371be14e2600e801502414e1e19d937ca70b0c7c3fa9383867e4e063b6882a99ab084c66a537f802a007c2fb85fb03ed4a461899290a6fb030c05c82c8a6f70c241ac537980c2017c7058cdb0276397a9bbc06300be32dc765821f1d194dd610c82151d354dce031932c9d4f017c66d82151d4d3c8610c8f20a6e3005400f81f4a6df031405c847ea6db421c00c9090a6d71b543be83b90742001c0365369850a403a9b3c6b704094d961b083af07414d8e0df93618526081205ac3a3016a08129afc04101ca01ea9aec29f04b60b129adc0bf23094d6620f935786ce0ff2270c4e102e14d5682e9090a6a70c3435150ed850643b2377c05903261bba9a8c48d06de19329a7c3f724290606072807c824b0604092534d8a664b0c7e8534b8626061c07e8170a6931fac3f285dea68f1f943d848e3822a044c471534580c2017c0a947ab80c603320bdc7ab02f54d0e34483090d454076358901ca683010c03f44a586f61e9c252862b0ace4c6416a47a78f4e4cfe3a582d6a67b0dec99dc5410ac14c1e3129306a6731954334532b8a924caa99bc3130bf6028c13d4387870e0e3c014517b802e45ea99ac31f06814cce7648edf0bba3ba2998c1ff1dcd4cbe35787f0a65b15242d0532b8b8615da994c65f0a861b326aac24f1aa94c9e237853aa64b1e94250532390064c863a182d4a63f0b543a5880d0cd94c762fc86510d454c6e2b193198fa21d1a98bc10f05a94c5633284b48eab0c8c3aa531390064c463a182d2a61f15042b1530d87da177a26ac3ed09a94c2e25f9309890a128a983c4a3260b0b54981c74b0f4d4c063a8812705c14bfe016806aa4a31a1492852fd85ca4b92917c43d245d4bee978866aa5f31a143e352f38cb24bca97bc7590e9d40c68188826a5eb4bc417052f385c219b4978c6cb10194bbe801835ca5db13fc26b52eb805a01b487c880ea5d30c441ab52e782160b52972c6630cf54b8e3f78826a5c349d425052df8cc61abc33d52dd85324b5a96dc04d0151417e33f85ed0c02417a96cc1d503ae193296bc1c704150fce21e8365075245441f946b580b606fc35a52d588820d942c483a8a5a716241d34e79a5a6147c2928e78a5a73e9c2918e76a5a30664181816aa59f196c35452cd9eae0f147b452cb852e0b12964c5b515b94b1e2d785a915b120864108800a02f13ac1bd9016a58b3f6433552c380c212c2960c5410acd4afe20584091a454af68708fc2a5770d9421e83bd2573487c1d052b79a5604fc68940138f12004a95ac6ad0cc60b9c33d522ba4560e9a959c02d0816023a876c24921d94ac60278120a1db0234876822ea55f17741f852ad890a3f8a955c24920da43e404652a985420332953c30106614a960838170a0f7016483d5137a26e08ba951c2492543070c117529f80a615cc0fa529d80a600a294dc1c1049a08ba94cc2830382091c1185297888a160c1d1502b83320c0c19a47c3860640aa3e0c4f10a4e1f043e1879f100a12a425183b10c4a19a22f0c5e1062e08ac18342cb81ce02a2161c2cb017a0b0a94ad02d0ed1141628286050d4d4a4e7e18fcd20854a460518186a51b4a341ae528f88a612da946d1cf0a754a2e0ff8ed8a51314fc2b147cb8fae1f2a943c529250b1f1441452838d5e1a8a092c0fd02d5047e0928017023d4a062e387f0a4ff0dcc250527d8c8e15da1cec0e908f90e4e1c9801b073949ee07480a8a4f3013420f8367072949de3a582d2a4eb1e943fe527389fe13a429452718bd24922937c79f0f9a158431584a0a4db0c6c17b526b863e0b822f1c7eb0fca178a3adc75b24d340b416a52678e0e1ff2932c54d0051498e27f84d8a4c3121492fc7af0f42128a19ac2a106694976401866ca4b71f043e1879f100a128c312866ca4b315342a58028a48b13d49225257897a128c0858186a4ab0c2c351523f89d648fa0bec11502f9494e3f287ea8c431a44310866ca4a3204c85f82f8a49f4384334524d8f1e1ec2925c1c90479492604380852481491e870866ca48b020c0d5817aa4871ebc402866ca48315042f1523f890a136a84fc2a10606427a91ec05b0efe42c483a90b30016081291dc01703dd471e0d891c7011948e602680a6a46f10042028367086148d602781f4a4671b743bc5231844a48be1b283bf245b0e8c915d15500dd48a637986daa44f) (q (ReplayFast.packedGroup 6 0x32ce05c83ab018a11ec2038c79174e0614438801f27c24f442108423196621b4702c2ab04324e92659d0e50d46018c0308cb3068a0d3c7968ecf05b63812659c06300c24df47678e051ca6358474e813f01b200b488b86d10dba203c0478245049a05cc78282ff062921c606186b110e232cc714853123de3cf2714d37d1e720f3c79d4cb38d62030c1dc83bd10e614c49be8f4290e73d147db48718756031405c806300c2015400f80db10e20ee41d983bf077a21cc10c8f611f4e3edc7148fbf27a211ec7618e87080e108c018818b1966363a7b0c6b10186030403085311c4a0b6c19b8f8690e73bec2988ef890e321c47af8f61079e14c47ae48718d5a1ac4174418598f22e9c02f801f030a20544388d0118e233fc68183c119e24f44655853b0d624df49f58cce90e321c429d806300be33040308c8d0186030435882db066e33b2438c05f102a018c030801f076a0ebc65f8c8b1a1a33d49e88cad0a761ac4356937d19a2084c43988710caa436c4008fcb05b6410a9f3c82121b54e3602f8cdb19be0ed466e418598f24b0c030805f0a62061466f8159271a4b94260884c830b0eac06280b9030a11ea9f1c30b02d54dfe1278fdc98c3340c1d78cf8830b31e45d392c30b464f9c630818499670a140df824f19654dc605c801526e132ce3918091073e1b7c38f820498c3017c5be8b77075e2dd20c2d37f080e14c419983ab018602e4030805f00aa007c0c28d01191a32746578cf7031600fc63086a3274617ec2128d07058a08f4631843d19a632cc06993e30e45318602f8caf00c6330406193ef27d6334a0c2d37f0a620ccc061805f030a32ac6308ffd27da333c9f7c34f23dd4fb6031805f197a4fae109886c98c3017c6558063197a030c05c801f0bf61094162823d18c2333c9f1821310c506161d580c30172018c030805f075e0eec65d8c87193232a467c81bf027a062c0c286a3274617dc2fd842519e617341628c5f010e10f42c08ccd01a64da61099368830b017c0308c87031632a406180b9003e4fac0b98313030a0c4418682c70476317c66680d327c600dc90353eb803a0054091537f8666007400a801f26fe1fdc9128ffd0626048a9f3cc79258610841d593e106663ff4060801d27ce0c349f4c50d02d94f9e5d38c79258610841d593e106663ff406081248667018419953e5827a062c0dc4cb380c6017c1428283196542e685c82d4a7c709241278ca2a7c3008400a865107314f7e210847aa7bb092439153db818602e4162530989d64c229d1c0c50172106c23d536f804200541cc85f7072937ae73083b91cbd378e73983b91ce931ee63d8ec098f3168c45c4c7385b63e02638c0631dea4e8c7794ba7974e017c6398c711bbe0f3c6f04c7180be2e9c6398de307564e9c6f083c91bae143463c4ba798e20efc1de8ded18e2168c1d58ba726de37aa9d7c21910d137ae1d983b91bb237ac8db8db49bd7018c6df8c7b842a21a25d3c3ab18e20ecc1de83b9174d31e606280c1017200740b8816d061a46440c34ba79bd614346f28ba721ca14c49d78dda98e3017c63c8c7b2726198c3568c770cf20ed41d78c7527ba31c263dc5a300be31e49a2805f27b60ed41dd83af18ea31ec63893dd108e133445e53dd80be2d9487283ab0a1a14c49d7d3af27894f6e02f8c76a7b31df485886f92166002486145a38a36168a9ebc31102353ebe3a387290451168e2d183ab018a02e423f8faea7ab15242bc53998c8e18ec25a4cd599aa330a7d7c45f00be12ec68547c18ba617442a4857c8b471f042d3845f07563ebc1de85a30cde200c40587430f8a14b429384f52732076c16c53d38a7e15827ddc0d900c601847128ef91d8204ec0c58031037e01ac87e86cf067642247dd82db067d4e6606c80c5018602e4031806108fe389477c8ec10276062c0188215037e01ac87e86cf067642249cc8fbb80c63be41428fbb0409168e7d783bd07661f042d1845f07564e4c06280b900c6007c23f8ef91f424f44760821510e14f462b992349f5f4e4c7d784c711a53ebe22f83ab018a02e49e847c188be0eac06280b90f823ebc1e993d188fe3eb27d7c3ab018a02e423f8fae8f830ef41df845f0756031405c847f1f71168e22f83ab018a02e43e085a3077e11fc6f453cf8e860b622d1c45f0756031405c93ce8b3f168c31d859e8f83117c1d580c501721f049e7c47f1bbd1f0622f83bd07560ecc9b78dd900c636fc9c9911f1b6a08543e04ba7804200543288399174d4f369e683d3077a3d8a9e6cf5f077e3dc29e5cf5d07663d529d3c3ab26dd447e0108015223d4dde9ba93768f831f044385371830a02928dbc57326e1117e8db83cf274e117a78bc13b1b4136960308df3026e369241ac6550d4d117e8db83c507a20f3c41a845908be0eac01080151f623e54740839900c2387c0318ef5003e15542b98ebf042a00c488b81bf0d9e1b443798717025607a400482db048a208c7c1828b0f863c5a8dbc83500be46dc2928c9aa36f20d402f8d00a27b17ec0518430906b116422f9393076a0edc1dc83ad11a619bc401880110161e7c7e587c5279613c425484a10a5218942448487106a04d48db884a906b20d4031806100be015464088d720861a9c0c68291227946de09983ab0316430c37e8781236e0ea29e5c3b7076a0ee402f8d0ea793) (ReplayFast.packedGroup 6 0xbc41e7826703fa10d47d54267810a021c789830305b63dfa11dc01d050a0a441458f2d25a23c120fec0b9002a0294122818b0282036401780550f0a1ba4367909b00d641b470281fd239208bc782418385fa1a6c29d82fd05fe32240318183047636146a7845f04ce4ebc6b0426780c6353c34f86a121ca030c05c8ef110d20b0410a82671a8d0bfe17e8c89024a0504085806100be3d740a8845f108d08ee0928175030621ec3508c89028200bc060801d10ae117c11d816b06160bfc4288bbd1e2908ee0318ef3018602e400f830d06260c4411d8f151c060b0479c4e0382ea050406c802f2555215e0c580d9018602e490388571f32091418882c1233e381243dc12500c2382c70e8d3308be21ea0c1c0c10172007400a8183238121ee35080c300c2007c0ba8857061a0c4c11d887b1c062ef6124824d1f350bf606180c100c20bf40c5818d1c1638449e082fd031601840c78e21177a3224092814100be439408583ab274e3ff490d81531f66061c41b42fd8756031405c82fd08fd3e6e34f90e5233e3e6c74e4e059c0a4e946b4c2151d390bf6644812505fa1c3c6b490c50282018c03091e91bfa434e07a90d2a3d347a40a0805f02160eac06280b900c241b40a9883708f6030c05c929108460b1490e4d69991204940a0810b00c2017c6b48187243649e60a988369ad33224092814101b200bc38790c50e1a1b741d580c5017249e46b49153011d467e00a919e9f37030c05c8ef1058135a634f86a121ca030c0318d691a9e41b47cd8d60a4f3050406180c10172018c00e817302ea353c0b5906d06120c2c93c42fd8a363224092814101b2030c06080b9003a06cc0dc817302ea0cec8f4816b24360c2c17e8d73067a49e61608d60a437049464491e902ea0eac90d8cb31af60f246c3521b972243947fe92c2a3d305cc06080b9003a0054053841d23fe05b2644c05f024a336c6448d0088bf148c22f4c9b82ea326a8e4c0b9002a097c0524cfd810a070c35c4c9b81a6023a644c4bb1936017c0308c890272042c060801d02a6211c9f484b09937017c24e8cf100c2322409c80f51936042c8e4818699370eac0108015072a4dbc031805f197a01846448b7721ca49e42118cfd19fe021c21a8f0f199e0a14071907b0316326a8e4c05f00c232240318cbd0186030416d93c119cd47069f180a4a0ef05d48e44fd7881e023a7d9c0c50172109423d4fb180c63e7e33285a09f373bc48f74f99827647040354f918cca12e27a2c24f01213cf62a485769e230a147ee4f0fa6fa3bc61a891e89d0f08b41794e2380c2402263cc3bd075e3362092c125186f13f49614ba781860304358833690e3036c10c828510c71e1483d86cf000601aa40ac3bb078e33c22d1c6b10a6d0b1e9c682c7077a0ee47b442c79ebe0f3c7ae418580be061440a82c7076a34321eac3d51f2a0f4c7cc43d587920f2c7d8434587660efc1de8fa885f730dc1e28c2a830b0ef40c242c780be2054687418587720efc7dc4125974e31e40c2887105f6049429d83ab07660ef4711887121ca030c05c806100be007400a834519661a8c1ea81590b464f5c16345a3803a0054189811a87ab030c9f743459c46031406180b91eae47bc743847a824b2e9c63c818505f60d141de83b300c601840928f571c323bc416d93c31ef904965d38c79030a0bec1de8345077e018c0308125279a3bf471582db27863e32092cba718f2061417d83bd068a018c030801f07aa382470093d1043237dc09293711a6e093c4314125818204921eacba7030a0bec1de85a30182018c00f83d51da6395c9e880d90276062c74f91170d9e1b543958711036606e419d8f0f024b0c2c0924f0f82e6018c7699371062a358c17882ff1e0e0a2c94d43d5974e061417d83bd0b46018c00f80db07aa390c9cb93d103163a44018821f00d61b5438881b906760cf477582fd018603041974e29a63215a21ead39b03090d161d583b3077a388c43883d50689388e9f08c2c87ab0ef41d990e50756031406180b900c6018402a801f0d4632cc70c8ef124364e8c06d82851cee11ec7cf818b080e17ec212843d047a36047148f10868b0ef41d983b921ca0eac6228fa126de1a8a17dcba718f20614438853b174e31e40c2887121ca0eac060806300c20bec7af8e1f1dea30e41ea8fb107963e5465986a305b63e0c1a290b70b3e3ecc2c288c68f070a2c83b43d5830a018417d8e1f18f22e9c740813b01b230e40318ef51ebe21c487285a30186007c1ea8f9500661e0c88b806b1d7e08643fb9235243a17e49f786a28f07018470f8e81031604ec06c80c301821b5438881b9067647bc79d833d066e3e0a1eac5a705f6115c1b983d526421e0a17dcba700c2017c17d815927110bee0c283d3079231e45d3887121ca0eac17d8f99187a32cc35180611c46018c77b93c305b63e12659c0c501724f7a17dc185079231e45d3887121ca168c1d580c5018602e423d8cb31ce630ac17d921d23de3a1e1a78fd705890bee0308e15031604ec06c8c2b00c63bbc05c80c508f6439410c82db1ef20bec19d834503721a8c3878425218a4bfc6bd42fb80c63bbc1428c2b0172031423d840721ca030c0608055003e0cbc85b8f9b05f61a8c9d185fb084a3e4411e8d7b08823c3c714c02d27b90bee18582fb26e221fc78782491af5)))) (q (q (ReplayFast.packedGroup 6 0x80462a8c8302a24b0c030805f191a2d9c872810b1ffa054c63e91b7028605d463f8837049e0c4c41d41fd82ea07f238cc6df0e3207a237ac4eb090a128235cc6a71f9a19b235ac03520ed14b60df936888bf138c0b6437783160dda163c1ef0af9061607a91aa815f034c8e3403d815e060c01e83b9077a06140318ef9186e3edc29d818307720ef47b04185815e049401e813703060ecc1de80f50216018402f8153186e06142868845090a13ac250879d04cf40d426b41858756060c1de83b31f4e099c16085a303060efc1dc8125005e0ef406180631f7e3bec6c78fb510e6020c1b2906d0d9e1ad48db8ec2815f02bc01e8125026e042c030805f2726117a057c3ab018a02e423f803d03060efc1dc83b3077a0eac03081851f4212c427e911f058e19bc405880d0f8a1db405742c780c63be488f8c7a815f018c77c8ec1042a14b429384f51f7500f601e8151007a02bc0928139058e1ae4371c6ad0a751ae602f810b00c2117e0a9884c858f130401e40af824a00f4057818282a34e4c25d84c1117902be09c83af01ea042c1d5806100be054c2588333058e14c4286845f1932062c86186f50dfa1bdc36e87810e1e02bc0a8445fa7c232cc9e242c7908e4e4c263884c82a30ebc1d580c50186018c02f8cbb02a221242c4861d19f5054606280b900be16041d4847b000e0d942038c9b19e6107462f40af80c212c406080af073e212433284b5097606cc0b9920c807b049407a818302160eac030805f058e32740a9818b02a210dc21e8d0b2186341c37a82670dba33dc1bc803d1082326c20e8c6282a30b1c02f8125021601840a9882d193a018c660815105b633b435c805f024a042c0308153193a342c22f8847174e14ea35cc18b00c6017c66080f523e6334c142837781be41ea1adc0c3066d0b1e02f8125026a32720a8c12500be054416381370272337a163c18300c2017c64283bd1c1d0546163805f02a2060c1ad8c7919bd0d6e1ad8407024a017c0a883ab0582317401a8061190a03d464b818b21f6326a1adc3ab004200541ca42c1818a02e48c8415182a203440c183b3077a0eac06280b9058211ec6b684231ead0b060a880d91bd505460c183bf0772018c0a882c127963b847b69117236e3aa2160c18307660ef47ab8125005e054403590e507564f3410091b726ed080665993e1018a030c05c91ef08fe4074162415185821b3c3688125005e060c1de810b0756018c030805f00aa0544416835b1cc6383c7718267031603d47b3843d06ca08021adc12500c21b3c37981830772398470682ff83160bf607a90c28403080435c42fb8326430a100c2010f090b060c183b3077a3d5a133c021002a08ee20c839483fb093c0464183991204940c18e5f03fa394c11d93db04de2f248728f0e847701846f980f500c638fc0858da5005e0eac02a8021002a34f404180d10476099c36f808d011e0914203919f1c66445c0df86d10d720dd41ca8e7284cf34f406880611be6018c71f810b1b4a00bc1d590c500d6445c16d821d1c6639a4741911f23e639cc1e28e7e847734f40308df301ea018c71f810b1b4a00bc0b9823b05b639a211dc01d018205ac17880c301720d249688e4b2212018c71f81c30516034404183ab00aa008400a822f0e5e1cc486286bb0dc601ac88b880f043a38cc20383751d060d6c73941fd824a01840c18df300c638fc0858c891b4a030400e906d050a1b3c39582db1cd207f40b9823b1a7a4b440b58e4b05e24a8a11dc1251912060c0fe8173021636940318e3f20da1b5c39f82850432036c05c8015223202920fec0611be603d40858da500c638fc83686cf05b639a436887170dba036c01783ab00aa07f473f823b1ce60de41bb808f19fa34f472591011c661ad40438831083a39f211dc021002a0e542038423011e34f20fec0631c7e08641d58021002a007c22b83c507a2378c741911f073238cc2aa81bf03d2091412387c31c95060e644806105fa07f40c1823b031638741e78e1e84773224092814100c6018411d8ef31c3a3ce407a826684773224092814101b200bc1d58063078a0f4422f81b30e1e43140358e05047641b4777911f1ded08ee798911f1e7d060e0fe818319120364092802f21ca042c06180b900c6018411d82fb08be0b0460b8edd1c160bfc9d9818b1f32061c75390c11ff243aa160c2fb19120f3c1e2823b024a042c1d580c30172008400a883306920b0494883951f29117e28d845e90670eac0928c8903fa0bec1e283d105fa31c41e78851270e20ca428c0611c3d20ce0a0802f031643f416d82151ef23e1488f8eb085f70bf403180611eba3bcc70e937d069231ca11dc1fd191204940a0810b00c2017c93c41fd85fa3224092814101b2030405c8063003a00540b9817503fa3bcc6c280a502d60914178823b216a096475e8f15222e06fc145913684770074060816b05e2018470e80631de63ce411d906d05b61b3c7c0872b25a24a8478a41fd991201841e78e1f05fa31c4092817319120f3c0ba81fd1b0d099e888906c83fb060c17e8c89024a02e400a80a7014a17ec0fe82c721ca0eac13393e11e1d099e87282fb1e1d07f6133823b0172005405380a50bf6030400e816d02d60bc41e290e5083e138c17d8f970d46148c21c82db03fa3de45d3883284cf08ec060801d02d6) (ReplayFast.packedGroup 6 0x4cec992d3250fa526be0f381e5135d50061b684ae931713e44c553ffa02a4cea73cc4eb1cf14ff63de877ea7f7150434086cca7f317c49fbc1e71fdd262e27584f113154d4e344935295eb13ac27b8af4a7eb20a49f9c6010cb61a9a9f8c48525c149763fc925c95d713ac27b84f115d54fbe27584f116314dde0899376a7db06ac9b853eb83ce4b4a9f4c62f0c66166a1eac0eb07a94f8e98284a8a7c31f743bf5369a6d21f4a4dfc1e5137d4f7e00c8208a33b197c8ce53dd8cbe1b0a932c57f0af20e4493253db89ca19329ebc5410d02197416987470e821f4436184931c414f4607a8376a79b4c4c7e153cb8cda200c3e687431c42127c16c4ebd8b6a3af29e2c4bd248d4f0e0f382d2a783127471053b383ce0b629d1c5e927454ebe2a186010bbd4e9e33f9012a74b4e942f885ef14514e9652385f315fd4e8e2f685eb144d4e6e25e9397822a4dda4c0c4f709e213e44c0538d8096029a99fd33f0fa94e2e1558276a71312f49bb5387889214ca9bbd307263d4dc618f8744a6df17ac2f48af6a6d717ac2f48b02a6d31e942545055a0aa19a29b3c74d05bd4d860ed82d2a69311241ff533d8e921d2c3d286910c52129a998c3df008e0f9a995d31321b54c2e24291aca5a71a042a085e9202a158a966c6810a8217a49a452c98a92199432652559f2e2312901c68924a9442605e80bf240527c62dd85af13e12b3e884866c922710142248430899b244c56784cd124d244e26384cb12254b1e0648336a5830c3c83b52ab8f8215fa951c023004a090c0658404a543031c0649202a53703b403e5283804a006c0905279871644f293ac4710199498e08982d4a44f008491352618c9e1ab435152578c8e166a924c6470c2d49062f49240a48716dc4ff52318cba0c7c3545227818a101290dc8030f3e495a90cc665095d483633285a4a35b1a042a186570ff246b2904c4a70f4a1f4a903c2d520aa436a0ebc1d7039215e2901c243004e10128fec655097a490c73e4fbf9f7e209a568c4bd09822b428f4c4bd09822b4a8ced19d05a94786323863b095d47261c5932aa38f065c081816ca383076c1b9857ca37f4c4c33747458e8a0b528dbc67f1f6d46b6401866aa35719fc7ef51a99cfa121425e925ea33f200c337513b8b82152489d51938976498473e4f3d8b823cf28c8d275094d3f7e7ef8e7ca2e7198c257513b8cc2166a89bc115134d447e3a082d2a22f180456e51118c022ce2884d3cf100543f601482cf21f7123c3265037890a48fc81b84a0a1db13fc9f34fdb8a8216dc7ed4f15966e2cfc78a89eaa1d74b3466f50e1803607d2860c62f0d45423615f827ea107453c1ac50778c9e4a0a81fc2f9207e0b4a836c5430c021792831c38b0af940a61c684309fff04547fcd3231f853f361c881ed0af93efe40290da9f7704544d44fb78f8e200c86d48418b0e21022f1c6810bc53ed618d87fe9f6712ec25e8ada95c712ec25e8ae29f57198c3264fa7900619a23d3c7a709513e8e0d581789f3716942e54f9981fa048a7cbc6810bd215042f14e798cfe19549234de7a1c219ba6d5cde70a3e149473c849d1b55379e6f38fa30a4239d26f3c49d1bce14846d34f85887a48c27bfc0d3240d3d860cf91fc9e8b063c8d6487b81ba21ea0fec0df03f91ad606986b49e7303749b54f2d81aa43b278ac5b126613c4e07182ba9e1f03648c94efb888a4822779c21b23511b0606e86c098ab17a462a4eef806e3d1267ec05b19f90f5614c936c868b0d141ea4ec389d64c2a75ec5e926793ac622292d29d4f16a49644e8f81ae46fa741c035244d39f62749262903b038440e481b81be206a40bc02d102d39860e8820c90af014c42b43ef886a0fba418c19b1061392e0cd845e993700d464d4e218bd24b0270cc19d2119384607591729c1b0c7c3fa4e0b834242da702c1032405380e074913a901f03ac8f0473181a2203a270c19b09c1164e2c987309bd71ab49724181808206026f1c2e525bd36960cd920c9b1f162462f4d69810a0be26a7c0bd017e08f401383fe84ab0954467473588a60a8c06642559a9e1a042f388810fd6020c042873504aa077c4374d4f8d02179c2fc88c524a64922683c30306b133ee81a84da9977170433c4cb3838e4242647c5ad03c217c49444c8b8532083a644c023002e07d2373c6e70002003495c4c87838e0832642c00d074131ee32485a098f3036c62f4c7386c20e92638c2472311318e228861e98bf4eec9b34c5d809e048a62ac37f25812ef65de8b4b0bde2c1a5dec5eb0bd22c02470c8e1098223a25b3d38b16ce32125d3c93306fe246a5b3d38b027a325a56bc0eb059122f656d92c715ad138608484e090f70f3c292846690e7039490c4869808603ec0a4811c90af095c2b98851839207ca423c4ef02f1211632683690aa3154401448418caa418c35343ef86c610241f7483b839e40a241bc10909ca05c2419ce8f043235a2418c44f09c61462416c1032105185e332859a8c2b185406586168e6318ec31986410c8e417414c820a8e2f0a1c0718ffe85831c5c38e4201809a02920c1d0b1074105462f78560824b16249b0403d80c2018c01e8183024a05441de8e010756017c87283b91c4a0ecc70c82011c12086408581531bea050441c415180c2017c87283ab191a0ed41d783bb1916321c6478cb30582)) (q (ReplayFast.packedGroup 6 0x18849c186770ce2171c2fb91c10b8224a4186865113de17843258649059a07bc2be8389059e512c96145e18bc249de3479435286217b448b84ff149e1ecc9fa45e18d0213c43fe87b30bc229648d5c4f1122e28da2f0c2c30bc22af450191ab15cd178634084f110261f7c3fe87b30bc2245c58f51c182ca4704a14892915c62bac3e38b5d104a49dc976ce0d157147064948621270619dc2e391c0a4ef13fc59151c18586294455c89fd15c246ae15784bb1e4933ee9b08578962f0abc9c249298c42059458b8cfb0d5e4e0c4228aeb12522c543fe87b30d5e12147ea932915f246463318cba92531abc58b92fd125245d6089903ca0e71a643f84e23838e168267dccfb167a059458b93f10ffa1ecc3e38825162a2d145548485247e19742ed923099f7059471146a78f8e20943534b5f89ee2bf259fc67f0d022d7a516c44f07fd18860b2862093c3152430b462982263b0a310c6290c42278459449e3a2ea185a4f0caeb288228b43fe87b3167e2d0a310c62919f62baca1689e1097a3ddca168a350c421d2c16981df13c5417e3129246946313149bb49e1962e28c438a902d13c133ee314905f097a1a0c5758cfb257915ee2a4857a99f71a0c67d505f967a2114242868315d61ff43d98fd515f9178682f86010a8617823c7c48507da12ec1bc845b094210543c787a29eef1a0495e4cfb8bce196467d46c98cb21b2278ac503015d2d9e25d8b6699f7121433688030e861e7c3fc82d30dea14f48e046c98d921bd25b3c37913191fce24287f2967f245c91f8b1107da2d7a59dc4851fa92c6600c802707292c5e341868116252b8e34091aa95bf49dc3104917890a4bb2422c8450bd617b4512484595f617cc51f48298a9a152c73746298bee05944f78cfb105215dc2bc830d1642419c7cf831707160dcc314942f28822c5c4228917090a41cc25d8ae315be288482f8ae88c5317dca26816513de33ec41485770af20c3459090671f3e4e0c1a5838b06e6196458c84bd09e219b4401879f0dea1284a188629248d2c6678a8b1913da16ec5694b198c2a3ddc9799111090a2c62596d311104927be2fb801b013e0e444894845a8822ceca239329167d20a64148cfb165a0e2c2d385d102ca33ec1c4866502c22114241838b06e62d9ca179441162e41cc4f784bb15c927be4f78a4321ff077c7f75073962e4b825b3ccfb071219940b08845071647a4241837302ca41ca596c5f7061a15f4590d0ff03de0b341834917965a2c9451c905f164120a64148389289a0e2c2e8866519f6058442293830696169c241837302c205740b2830d25e650bca208b1725ea245c0c3810b2321245e0bf818102b604c45b38916a5eb50bc97052f3a3d241ce33788030f3e128480cc4f11c4713ac58a4dab8cb20b7a414c82919f705840ae81650a9a152c80c8e231cdd20a6a26832b02ba05942fb857d03de419c00f8027122602640bf80cd285648342d385d108d217dc214883119f612c4093883107d60c5c0b288291b564fc49799073168d4bce32c92f50cd533ee41883eb062e059441492f3285e2c5ca0f848519f54bce9798127096150ae2fb942b225a10a2a26c6b327052c5e27884eb162d512e344864d272a0b3aa24c2af067d511e2428b16925b0d049888766922f24b425d8916a06f13ac81b4f8983ae3e22a22c2cf060d510e00f81d904720332422c6511616211480c80630186186c2d24f899f1239ba913c0b9018a489c23f8428858f009c00d854b058d388e28c8e229f13030c11e4e6f82c200a2735ce6b1f1214947374e6b8a42147c7354f8b9cda3e1c2918f8a859f0b341678028a8831a0c3408b248c4320343104913922610baa1fc42f01d211faa1ec297047950ee40990351fa950e61b383fea86f0fb47ef4b0b8ca21a24166854d0c9928be58585eb0bda28ba585ca550be62c2aa1acb5d0bda2962a14d4290bd617b4515543388b62b2a973d2e7030d4b3e2a186010bc24b3aa18cb230bda28daa17cb5b0bda295a516d42f0bd617b4516542f94a617cc584542da85217ac57849e185a6077c4f0542b889a18548e4847ea7e317b452053a7854e16828e4c5f723914e0e32885f726a54cf6918831f27053f7e27486811fbd49f60f393a6a35719fc3418b26a3534cf416a519383be0b4a4c6c68327e120a641483eb131a50a48d58b3c931b0fac2fb8b3d16ba46a44c6913716b62c8c8c98ae10b8e49f48b951a9931a44dc8d48b229053059459e942b105250a4a164829967a0c3432886890bee1a8c41486af16b520a65ae83eb16462ae427f8e7d0f6620a4706542d87d646ae2788b2323562d72a15cb3d07d62c8c8fe8b5c908b1a2401482cd108950a658385f314a1509e5a585f114a1029602480a4931b13d4274898ca84b29542f88b4ea84749a43814fa389ea3e8a4d9c1e703ca26ca087c10f034e4dc2a10c4ff27e533ee340881319f6507a839d0731675507e5909073165950760f381e51379506e22d8526a83325b4274896ea1bb43743364fd99fb219a2a0bc23704f950560ef89e8a8274cfc7105411a6360b62a07c0df0a5950360d59334a8170c7c7f853af855e3fc2839c601275e41cc967432d8612033411e832d060d1b1e363866aa04f409c99c5409863e46ea92bd257095d4b162f492c52675501e9d7907327e550162f887c6a807) (q (ReplayFast.packedGroup 6 0xb4a592c4b523c612ba579c3e72662421a56fc0bd01760cda2d5c5ab16ad2b362da85b713ad294e27e8e0c84cf099c97a816515c6294c5668b5d1cf22c8a529ca590caa294a566c1e715be13ac97e8ac78caa2caa529ca3709d6491a50cc31f067d245e2db89cc8c5b0dfc48b426784ce18b45298a1902ca2b1c594898d14730dfc5864a19858e0594a208a530c6e0c343448b2909d612144c687fd06e60dec3d287b30946042c0c384d7247e13f41f58a190d3210a42378ae494331a8c21285388c5b0b1c186868924c217f4163830d0d1249842f381650c5a2b8c7bb8a188c5b0b1c0b2830d0d1249842f385410d021ab431f86790b4e3ddc31684eb090a28e4a01837b22ce288a316c62d146d286659184eb090a286251cc4eb274918b60f3925f03ce1a049ff8acc84cf099c3168165158e510451c8b09164a0dfc37a87a119f61c5251cc2670c5a0594563816519f628e47618b0c947328e462a8af28c5b0b1c18686890bfa4982133c2670c591e8e358853a8c5b2d6c52b8b3f14a60b1ca0984eb090a4b841b9837b15ca4fac2d384d388de0f7a196c1e70cba3fbc9e192f30e96134c316426782c20c34163868924c21ab41338de30a6e14ec0ae851108e610940c3812100320054196832b21060c1a133c16515c60b1c3318deb0d120c3497a926104ce1e8c2378425030e381425a848314323d062758b2294334b841bd8f888f471b8c163426782ca0b1c35686630cf2169c344830d25ea37ac9308f770a6e14ec27e84730836109421081870216381425a84830f46099c2758a3684cf500c251837b0f3a099c50c47a38216169c3d184eb05860b9c2e691a1026616047a089e5055e2a927a0ccd31e6a3d0472b8f3b01b210f491047a389461e8c3e881e7261d497e1bd941ea3fb497c26b507384ce204a82dc6610d5a416a7bbc6ad264d2b1e27584f715e5245e1bd8ac688d711cc23580cc858f245c49882c7166128ce09382e29263245c49882c714662d3425e82c71262245c5198b4d148e41cc9e64a3389e205949d98917058e508425e8681146647f47bb4a338d024fbc5195421897a1a0452693ef8bda4af28fec48523fa176492e53a58d024fda9a3c5df268e13625a0c68109da50ea522c10b2079158e9ce8562947f199432685518a9e154248bc917148a28fc0f393b316824cac2db89eaa2eb17a434081e70e2a40b43e79174948b245c9d98165148a17a434089b327fd29162f48681148a4fbc38a902d0f9e4e92949c6552525507e9ce8e20a827059459453c1866e0aa4152859ea7674f049d953ffa7ae3fba9fac5ff0b3d4f064988b4312624f0452b53cb8cba1fba9e0c93114a613c459f93f698ab079c62a4a538be217a452953b3858e24c45a853a58be2079c9d993c115bd4e8e3728460a33f12f42788adf0f8e26342ae919ea6ef121492e537381c6118a994c6490c2d4c0e81a87f2a19f13ac867525d8cb2497297ed3cb0932126ca0951759c42127416c5111a606129a81bc37f06f62b12498c931058e2cc44988b3d12622904498816503ce2c542f4868109d63fba7f6c09f030d2c9e8888b4492630b1c9948de3164e3fb449881650bc22c6a7f6cb27058e4ca46f186af0c9e4ddc0b284f10d021c543d08fed0c5224ca7f6d175123d2c9e99486af0c9e05945718b271fda4ddc2788de30e2a40b43d093730c5240da7f6c4f10a8217a46f187151fda12148b34feda05a3fb40f3926311ed2c9e0b28ae3058e4e8ca128b2725fa29529d1c5e909e21c547f689bf83ce26fa9bbc5e726a54dce9e18a34a50f4a1c821532982ca2b8c16392f5122e2d4c5588b1d09fe13a43e388251c19245e0b28ae3058e4bd49949373058e4bd448b5373946e079c2788feea6532b8c5958a5925fb13a49fb491789d2204c81a8916a5eb509c2f685e914914bce5968e0ca4d349a43f152ed8c02293a913c1e5244d49de34093fea4eb079c913d39d261d412e82591c1a52a0b528d5c1ff0b1942de2349274a0e7077c4f95037a78623fa7efc3ed08293e269fb8a1c9d870fb41bf903699f74e8c9d24c558d02405462a4b678092048259dc2a726a92c862bb805303dd24a601e88a286e312341b84829889e1002310c44908010b1e31082c7265e1884163892902ca1abc9c18aeb0b8e1704a148ae30f8e20944148b2116762b2ca1b8ae6967712ec348874b06f226341ad4b2195c22d9c5914829960e2c3c57894211609178608993051d850d6e9798a36858f05942f08621058e2c84575854915c650a4348874b20e633ea163cb3b15c624a41638aeb06b62caca14848526522d621adcae328522bac3e3882506b620a254ec3870aed20a658f860124622a921adcfdf09fe0fb49f98e0d15390b1e59d85e112520c342fb89ef02ba42dc1c582c70aee3e24324882906b60c1a85bcae324ee42dc1c4816102ba17dc27891c10c9246ac2bc51c195c617dc4f78f89061a0c1c19b80c324ca46ae0ed8feea1b313a448b50b793de17dc91388290aed2cee59d89289643188433093730a920c342fb89ef0af215dc0ae83891cde2c840e390b70b392cee59d84f1286a50c427f891721b24bb259dc4f115c61ff43d98b23122e2d722f0c1650bc247044948aeb0d0250a43fe87b316761a043fe87b30d221d2c8d5891725e7464c4f24b3b961e2cec59545e182ca) (ReplayFast.packedGroup 6 0x29c00d83fe911f4ecc3b34889827637da42ec18d1111213606d806e8eb71d6c17a484181b21b9a265c4f127110bae33188b905d612f417584cb1172018402f884110ba14840d6884d02a6236c0858e0d10bf410416a485d8996210442f885d11b6223608a937090bf132c42080c50182236c96184fd0a3205944468e0d27024dd2175c4cb05d621049c980c30182236c19b831f05d23d32420c663113d20fe18c82f485d730dc175452989e61f1a1a1c2030b190bae265889b0186030426588b905d60cdc33286530cda202c3e288011f9614a41a180c501820184706831910be223c25881650a310d0e336880d0eda20043a6803d0266017c94988cb1b560b84676931f03fe03d41a0834323690bae45c9015099620fc333806305d64de43328e63035a22644208ee2907f4054265883f063e4a4a80ac66709960bac80a938f109d40560858653263d380622281bf209903e607c80f5094521062c48840911303640d890c700d9219e80a81508997031406092c30a3213f433288b900c2017c00e801528be132c43388cb109212f4949832302a622240b2812290cf212c01e92c309fa0cec329806100be007400a81530216048c0b984f1097a496c3368e010a4e200c22b879f09520dcc1f08866a1bb13c425e90dc899722e4a2f806100be007400a81330996048478b545f8cc6234a700c06300c2017c7008cc11c8603640c581b10e1e431437b806d0006430aa2ed23102024092a2dccb70b12336a1a1c0db01b20d0aa2cc31905bd515e09982ec83fb00d40fe4f39886e3ce2789c2891e250bfe09a82fea8ab028c9074fcd8bf63f3299dc5e926753bbe06a8eeea8a71ab429b4e8381a63a0aa10c5f928412a2e33f8a8aa7b301649ec504d8b1241340925451878a00cc036400580d6001410252b982763ce41dc86f90256003c00192b8a50b149c9429042a89f0afc15e80cca89b13b438a407b808601eaa25c11505a9511e0288394a38347049ba4529835613d4294533996b617ac586482190424ce2a20c4ff0fe9423604b908ca877011c03f52fd868a33dc97e8d0e815303940544a9989d613dc54c498d89d62632a1bc311030d50b624284a6a85713c427b8ac2a84f066419a5425863224b2a10c54d03d615e2a0fc18701fa4ac29d2d3a5157d504e3208576a1f73b1468782151df9078e0f182d29e1b091c19f4f078a1a14da545c6850d022a2a781c66521f53a6634d81869d2b0c6ca244d559e06355474a4d639e1a3c941248d6c9abb35747838d63049a3a7a6aece99048e093c6ae4e999a92092474c541186360bd287bd0f70d453a3e01c8e8e964319240e58b20a807065c0818130a7ef06640b8523b804648ea9f7c3670051299625e84c114c94fae201854b06ce15f278bcc8d1b523c5c63b4009a18600243c24c8d993a32340a08df4993b04d409b8c9c8463177411853d786da0ff29deccdf1e4a086477153b38eb20bd29cad395258549ae32e926aa74b0c64548537586360d02987c3f908514bf61d88d00a4ef04b40a9527585a642949354a63863e298a4e7c02f00d9271e4e38319139d497e0ef903e95d32ba465393751d1948de0ef8226a3a30684258510f9e4a3aac1238f0c943712f450d4ccb809a443a510ca210976290a574cae91995270618f832313811ae632a86b890e3016c4384f4b89e64742531c32314c5396e7a585251cb5474622d852ea2eb3b8c755821519bd43c618d904321e20bda794c5eb15351e3e2f5878e95d3087c1098cb695ab338479482191dcd2aae56a8ae8952f028c2164a9395262a5c25d8aaa9527130425e8a9295d32ba425d8b4695ab130425e8ad4a2cf3d34792833d1cc5332e765937519951b9e02e86e6a10701440904fbf95ce116c58741018ea2209a07fc0ff02021932564cac91d9608746654b2d965a48c273cc1ff20492d7e2788b5e943b116c50e4ac98436089465b4a1d86f212ec7d048ff9f7e20d23eac5130a690cae19591d080430054010805f07360f923e7c2c704ce1f54358853b25ea11bc3e7816515c623fc2608a1d14462b2247fc4c1058e1ac429d846f159a49d450f47cf84ce1f5497a87cf16b60b1c358853702ca13f429d846f061a1a249308de30cc6109433c81870b4e042c73c88ff05aa1d1c3e8837b277939e65718e7915911f3e16382670faa1ac429b853b25ea13f4237908302ca2ca424284eb15ca135c1bd87af0f9e50747105083858e1ac429d846f1bc6198c33c85a724ea287c2618900a0e719549628499236d28ee0f3941087eb10b491b83f520211f563ea92f520e6059452886810a8228ec32a90cf146d28ee51d8659219d41ce3ea826725ea05948398ae325ea288c591507382ca420c26090731595420e163846f0a6a13f40b2908303ce4f5c8ba50838d0239e4595507389d645d280bc5b7137523d626084c511e91f5697a87d514ae2d6c2a08b3f02ca2ca45b0832d1575288e27593f68fab1f5416386ad25ea288c5088a550cba0c7c0b28a3509d63e263558ec389fa14da511c2c70d5a059433186791eee169c51b848509d61504340916714460dec93b47d5858e1ab497a826702ca198c57186791eee169c3ea8ae103ce405c59147d5858e1ab433186790b4e079c98787d50e960b6424d849d24ed39e624284eb20e538a6332859c91ff130c47f4c559c52))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc1ac885d2982269297dc1150216054c093815b29c21964a7492fb128a0b8418b94c2a9c3193c0938697132e14dca6184fd29c226b2a74c10b02a604bc327815b05d20cec08b811500c2049c09986510c6618bc34f86970c6a130432c92fb05c20b8c18b81fb03fe0d64a61885d132653060f8920d2982513aa61c6970d3e193c1748359025e04b403086370a7614dc07785110a1a453c183817090bb2dac5e0885d17ad52d603690c703754d3634b85370a76112c1d594b52986402c140934d054a2f345bf8c3d17ee313c60780d929cf08646c754e583ca1ffaa71c6510c9e172aa70c3171699537e1ac82e8a69b1944319869f0d2e193c2e5934d06b2451ca6cc29d24194d3632886330c5e193c9a682a51f35423e46e877b0c5e18d4a6c88dd093a18bc31a94db07b6423c60a54dd8dee04543878f8aa9b7194432785d2a9b3423c60f49358ca201140fa81c903e21a7c34e8181200609ea475c62f0c6a12d246ec64f11ba050c1768bc491bb2374327893a91bb130448a84bd1256045449a877b29b22374a5888eaa9b31274a6b850d09fa126c248893502161a7c34b93270a76061c492891b08ae02242f78417249a135a49ac77b0ca2124424d84bd124e24d486d88030f5a535c27e850d09ae247aa6bc62f0c6a12baa6ad155186d158e2f88562a98b1a5ca6280cca69b1a5c80582a92699534e0df94d1850a0812038d15500e1533e20f839aa96f0f941f394b72973108c91c499f8ca2193ca5c899ea467035c61b840b24655336328864f022a267aa65c19105f9532606e9450a98f1a5c7d9c5130a6d288632786511442079c7d98b32a98b14449a654c393a21a5c29b853b0a263f42a5fc4bd098a24aaa5dc4bd132952e632884bd13214e863178635095e112c1f349d18c5e18d49d0477b8ef652e426084c52976274447854bb822a252a9d3c115128927464e885a70ca2193c9d385a893a3194456689d0a9731dec3278a00a74f042c319862f0d3e18d425a84af0b36168409794b88ef7193c9d385b70ef6044c49d477b8b6e16e4a5d877b297d530622984aea2af1a7c8ab54bf8b4e1944319862f0c9e18d446985a907ce12d4257859b0b4201dc0978453054e03323bdc5a70b6e042c32886330c5e1a7c327863511a616a408a84b5095e166c2d089a9025e112c153877b019952ee3278ae4a74f194432793a709822d429d3c5a702161944319862f0d3e193c31a93a715b604544cf84b5095e067ca5e859b0b4252e622982a72972061ca5bc0e901ca0f9a9d3c4bd0ca22b6431a862f095e12d40cf85a70ca218cca5b94bb089652e49d394bd8ca2193c2d454bb88ea2cc2a5cc061019952de32886970a762cc2a5ac69708ea14ea9a3c5eb07da13b49a354b3845a0be2a58c1e5265546ae32f91aaa1bf437c91b47d78cbe07fc8c9858d0fae1d029c5c0fd1c9549be18c82f3067e08ac9c544df89f240f21b6c36d09be10122b1c1e70ac53e9e9378fa6a95f4d542d253d787da100c7ce53a7a74e166a8d9c01923654d561529354a5e307942b14ed58bf215e2750c3230cb216c481d92f121b5335624593d699633a4c66a8cb09d273a4c10c82151d413a4e749821f1da9406e19e8287203552b6013801f00320c34a2254ab838e48d2a45d487043e522a7ecc6870d4502a602080a88d9312f43644ebd9d7a13047ec54a986460bda9edc68927b5529e22990caa043093c06a9020a94b1cec15b4ab78bee15fa52fcab70646297a6c7c4451b1d4ede0198363081e4edca51c0d100dd52860c680e10de1527e1518242a8b3197c0ff9458a1ab0bcc18c90d4a7034e0499a549d89f21f1a6f7c5870b1237baa4dcd231a32349422281bf06c20ebc82654998a1a10022d4c5a9293228022d4d49b13ea16a44fd549b8b6216dc5a4549996a216b45ab54978b722d4238cc037049e1c6477754878062521a9c8c22500e5383e018806c8e7b10842fe41b7836e1c4439e4c83a722051c09d8e0e98ff31fc0a3813b1c1131fea4b8c82911331fc0a38888a92f04f46694c7f995e04f463f411b8046046aa4ac02d0119524e1818242a9230a748af548f839e1654105548d89a205b2a45d1130569522633385d2a90f087c035548586ca10f41d15483805a01b2a1cc449287152060ba89a2a8ff06fc102547d808a07d40f785f90aed46e607683dd08fe060423b8449085d3e2e07091b89cd739ac7c5547b928a07fc4c954798a9217042bc5477839e0a7c84850a381f6428c0985475817a421aa39c0eb21d151c60218120a8df48f41d1946d801a004480744b7853a44e425b51cd876a4732a35c5ed0c1951a61b38a2ca7fb4ff43064527888e10ec293546780b2016c171427385c64b8c02c8272a8cb0a9c10753878a1e4e1c2734563a176188c2b141f780a607daa31c6ad0fe1518609684b4a5c70b7c17181912185410e9719042a8bf192c31f84b291f3131425e88f89487290c25f8902a71f123c25a42f5a17e0bd29bcc05327dd0e7620e839ca6eb1ab433c52758cba49d263cc28518f14dae4fe90318bd6276a5a6c65d20621fd2584d36b169a17bc58453718bf60b0a949c17f02d944a602b9128a4b7417410651e783260bf28dac44326c9405621b93649bef0a7c0664c37887a0d941d048db8792103c8f348b98a42063c787489f8206392a44cc449083a) (ReplayFast.packedGroup 6 0xaec0c483211a42002c5c28d2d209a112c1b292a91df6349aa02c21b042608646978d1718a64dcc8538d28a6e7162422280e31a563454a7483b5226353dc3cb50cb8b121114858871f07460044092505781c60a4c10c90118772363a77dcd1d1a360a2c77d8c5301b6363c1d9900f9a463c4e20c94389df7346c14581c30b12081439290a71a5e1e0475883bb1a553bce22590ca8017111c3ee800a970b06f40e18d1b10330a84a49400b8b0a086c40c80850016346c77983030542091411f4819850a016c8078fdd037a070c12287c31a351f760c78d148e2f038c21b8717074642c43cb84670a3620c238bc35f09c640422dfd21f1a3d0ae614480e3086e01741db94f90b7e3c4c10d82211a32345c8338d151a42063415c929706be00341b287172262349c2918407145a34b215cd4f90b7e3c4c1108d171a2a086c68c90671a42063407182890572091421b805d216242cc042883b1a3516fe2df821b0442346468b90671a2a0cf469045bfa9f2160c1db828901c610dc02e8b85056e20641d1877f21621f743de87970b7a16fc77d861128d64dcc23384f3280a204c41287df24e242cc190850320ad206614480e329f20adc2c183b7086e017400683a70efe42c43ee87bd0f2e42cc2df861128d64dcc23383210a0613cc40c54f98b060edc21b873b29ef42c41d354f59a3e53ce0a694f198a64e961de8d2aa43f34540c7818d1a5a348425584ad170e2e0c90f93551a314a9e178822ea43f427c68d8d25280605346298d2b077a04cc030921f1a62482c805521fa54e3ac4003921ea54f11142c481c3010a0a4c030805b170e2e0c82683a30432085485887811a3a345c36c91dd2166500c099922100da3454691802b031e06346968d21020612b42558349039a4a9c1b48028a3bb036468a480f901e34bc10b8d1723ba347a407c80f1a49328e07592950101203e9028d2301d60214149805b0b1211141b08d151a3e203c0a68d2101020eac1ee83a3194634a294ac14d1a3d398e2c48361088a0ea20dbd189067a06340db4df18626025c0c34d9ba8924a548c94ab3956633dc1dc8fa095670eb41d98d0a950f089410f8ec494bf297c18c8a8695072acc18c8a8294bb0c7c1918a5c942f0c7c52f4a059b3628141918a169b370c7c18c8a0c9b2b050c09e8d9a992f398c64b813f1be1298e53193a4948704fc0a281471b2925be25e811512dd23e647c8a42a9df0d8494b54ed80f25056a0a8c1ca9d719448b454e9886e14941da8466a9cf2f843bd8b9aa9c3014c1cd52eb81a24baaa67c0490245530602686512981530e0288122a9830d9ca6751718ca200648b8541981ba0f3c233912100d950563bd8ba0a74f1dec5d452dd96fa1dec5b246e58dca118a757c21125ba09f2658d07b27b2329e00783a0994b32947578ee7042a3382652cca5043a085c6534ca59d1a088c65b4ad583320c1a564cac915a92c8659081f0820f041c0b54ca199624e9c6828ca119624e9c6828ca480f703b403d49c9935e27229d3ccb10442088c10b8cb49943086c650538181d64d36023807c83ef0e6401381f6a5f700640138398a5e3045481e4b418bd62d0296dc4f7248d137e08a84dea4cb4e047064fe9849a09246d84e8b8bf63fa2682c21d044a088c7454c5ba16230da62cc5871a09315e62c926518ae091c62d5265849209346524c7b8c7e31ea913cd170aba348a8dec5810751331e85883a299471e04a504c5998b2328c1278cc6a2af17dc9324faf9f5e0b5a85dc5f70aed423e2f492269d7b16d475e4a7589e2265a4afc5b725e113a62748a7509ea257a274c4ef09d22582551d41909ea13bc5514d078616341c13d4f398bf60af4a27846b07ee10b270cc3050c992f7e27a87c6978f1a5c29d4a3d86fe4cea4cfcb7f133e311a510d02306b9269622891a28e6343e4398499f877230f24bfc0dd01b6302a498c1bf05a5237632c90ba90bb014c8de83988ef7127446e810b211e054c0ad81330d3e193c08a811705d20cec3bd818712fe24c44cf9291012e027403086510c5e1a7c34b8635095e21745ec8bc716ea30ac880826903ea03645fd8359180a071c1de828320162fb4a738c3290bb0cec328869f0d3a0e6c1c98027075607d442e83491479267e32881f116d62f045ec80d919962f7c2928bdb03761c4479c493182a6065c081869f030e193c0ad82e900c21944319862f0d2e18d44d283591c3226cc25e8a21095e24c48ab914d05020a74906899f0b96332c1f349318a2a24c40b84e198c5e18dc34f8635289e096418381711557145425749a58c9e0ba43178635134a12ba51ed09f04ed26ce4d99415147926961a4831703b6065c0818061024e18cc31b869f0c9e1a7427e909f04ee0b1c19c8e19017a0a0415481d9133e013496d8029070a2d34555499f978e2fb46198b75185603641de82151b1d25fe081864f05d2018434b853b0a6e530c07485110a1a0cac9fb477b91ba042c84781530c9e056c174811500c21dec34b812f134a4bec260899f0a6e530c27e831706924f9c9a6897e933f0454a60899f03ca4e9a97dc1150c9e4beca6654c18c9e146c25e899f25f707944a649a58216054c097864f02b60ba408b811500c2049c09992fb097612f4988874f134a19744d649a58c9e253419d86510c6618bc34f86970c6a0b84171831703f6)) (q (ReplayFast.packedGroup 6 0xf5c6908d251a4634ac148836104ae346c0e18cfd01e64a3c14e8d31088a16241d1528f84ae346c8f98d210daa1c44367872b03a647bc8fc833b048a34541178147031a0bc4a7c81b084af0a5c12b51f184322132866cd25075634ac9b2881ca15f348c6928361086e01741d5952d03a6113c8578d311a2a433402f80eb29f6451c8a7829b1a32346c6908589031a331ca4750cd88ae0f82857c44f08ae074c14e94fb07c13bce2688508994703ac881459787ba03bc0e9805f1bde34c49028d23214e345c7798d19037e34942cb8ca329fd165e2cb81249de703bc1ee904c9bdf0a7486647218426086c68b90a71a5d1bae1b08445075e16041d187810db200cc360cd150c2703640a3806c8b2f42bc73145938fba111414780850b26165c2c489b08b2f0214147844500ba54b4375459380ba54b437887812a250c9614c82c5048a17fc2c98437170e2e0c22787211a4e44cc3bc877f21361ef46f7859728ee346c14785dd0d82184c11982f1064a348427094ae9bdf084410589d39a3606f4118c28f04611c862c087211363322c68c47218b0216249478d308b7b34ac076844b1a4a345402f81d3136234bc1dd80cd13a6347406f85bd1de60a9c1518d211a32346c0c6833d2a66161c3c187210e2247c40dc45bd9a3a34bc0768d251a623fdc8b28d17044216f24e9c05f089603b40e98d2f019a34948a3829d1a3237bc2cf953313a526c6076844b1a4a017c0e990a71a2e26c468e914f240a346c69180cd228e0d841d7829d1a3234c4700880f29ff53fc68949b19fee429c076844b1a4a017c0e98d2306c20ebc0668d1f27b6345406f82ab1a2e4434689818b27b2111469882a70546346468d8275042626c29ecd3d9074126c612389b0aa6b074c140828929f63472a99c2170436345c8018d1caa630f3c695552f8f362072a96c0e11a2954ae1d691caaa4304cc040510d829a02020e9d10d2a42074ca94c2db1a31095e12b91f8aa2b4b64121536d883211ea94ad51d00e5208ea7e8d1286db036ca4341d3832e074c689836d1a624a54629951d104634521b6c0c721224a5468a8c531a2604ec1b652958336031c84880bb0032421c09784b083a702ec06381d31a264db4a8a909100324a54843536d8176031c099951d26da314a0e9c0bb018e424400c81d30266421ca8e8c5283a7445469280c72122006405d951500fa51dc68d808503a6083c0c48d31088a0a3c30b83ab1a2a0f7469480e11961549609e8d2aaa2b548462980bb018e42440e38d17043e34741648c531a3e087c68e83492a2a34528e8c19d23a10db61b6910d833234821b6cd15039e346c146831718a6071ca9280851a2e00c402b818901b24254a93910d1a5a34bc0cf836d1a25549e2218d24aa4b345c111910d1a5d548e8488d18aa43065c689551f8b0e3492a8ecd2b028e3452411d4771a360a3c04280c72122071c68b81d30032083c2ff81890176208c03e83ab1a4a111465880e11a520f7430b482398a6208ca8dc4451a4954561b68d2f18a603646908189018e015c6599477041e345c68d85951a4a34c4222948f218a4e94707436d98a6031ca8e951b2a2a34c462980d91a42062406480c700ae2e1c5c190651a2e00c4a32909128ee01ac2c085991a36431482e8d25291e48bc2218d2706da34b2a8dc0c71a3a08f66298d21067a0a1c06c8cb31a2e522c12282471a36073c11e551598a6036469080c72a2a3474112881b0e7632cc86294871a2d5456629819b2a2a031ca8d951d84463beaa8dcd2d088e419468b88232a3351dc0428d1aaa2f095c1625515818e0a3c68d81cf212101c62c183bf00e20e9aa82c2832a0a3472a89c581225d5446a3b8d1aaa1f51ac111950da0ca345a9b2c4370f2e42c49b245bd9a460d842de550b8e4a1e046395509854a4dcc68c511d8b020eac692805d223951fe10a947eaa0f09d4123821f13610ade1418247056d540e07795031a5154160778d292a06349468a80eb18a603bc69480cf2571540e21b8d24aa0304cc09d81311a25446e14182472916446c11751238872448a1cac047072953fe07691651a2e084c68f8d1d23e653f616d8d2080131e5c3c986f7001153ee02f80eb019953e60b9816aa92706341438784a91f021414690b2a53b0da494e4c5ba7c2038462d879729d234aa9edc28105060a141448d1b1a32523c698521588a611446968d27010e34540c790b321624f8461b51b39a3a087c071828904220adc1238d1aa2df073c0e3830b04fa17ec13a8207004e008c031818702da45bc69480ef26924854066516f839e008c18581c704fa061c0b68d150bf217ec1228d1b0b020bc40de843701c245bc698828f29f60eac1d691b31a4545be0e781c704ea2e0c68b858103a2074c8b785991a5e524c9ed8c531a4e088c018922ea927073c0e3827529260c3c0c394f90692347aa7dc22f29ee1cbaa7cc1cf03a2008c183816aa927073c0e3947304e926d668d8d171a3a09d41238221136951be1ee8080a8d70374037543981c6119a9f0c3b51a551fb69b98d19038e1fb485893df0b0208329efc3b9219711141d345bd8b06348c91383b1252e4f842de504da7be01f277dccb31a2d2e168158d1a801703b400583ab22c9002e005832181be3452005d0a71a5e0a4c2228589280a432c3f686110e7603b402f82ab28de) (q (ReplayFast.packedGroup 6 0x44c4a1c480f9a4a16f4697880f1a3226d405e80bf01d603b4a9c8d1d1a52446c62d49b59a4a16f4697880f1a32161c0058d311a2a017c0e9854f136a34722a7cd19001634c402f81d30a9e03342268df71a51153e2de8d2f043634942c3800b1a62345415182a91a3634842a78782936f34940058d310b7a34bc68a805f03a626d6095829d223a0b2469480cd1a4e0ceca968437076e114c1b28d2d0746063c291877d21621c443cb81b908c204cc95f881b808e421a407c00b28ca34c22a7c71f0e76206a005c5bd1a5e002c2c18d24801716f46978cb11a523fdc695854f1a32002c68b82172935002e6588d291a4a11142de8d2f1fee348c1d8836107461dfc83a854f1a3203b40058d1d0b3e346c3c1880f1a3e344c16d8d210536328a2cfc2972a2d153e2a782111a3616f46978c8b190e347413a8d170442091c4db454f8b7a17fc02f80f30b3e26d402281c70052153c30b49b58bfe16f42cf8cb11a523fdc2bd94771369421614490b2936b16f46978cb11a523fdc9138d171a4a111469183b106c20e8c3bc909b01da074c68d89b50382451c14c84491a4e0b141228230996334ac69285bd1a5e0edca9684451a2a44c4a744c5b850a10dc1db858728721e5c858871f238916f66928c5b1a3a4f6c2de8d292a5a34548868d131a56003621b818b027a0ed4842800d1961421609e83b52109316e62d90af1a61316e2de8d291a2a074c88e8d2518b6349a857d2051a4603ac85795211a4a16f46948d2b078210eca968d15221a344c0c58c5b06c24f648a284b0a15f481469185bd1a52345469290cd18b634b48578d26a28b349c22795348b7b443407683dd2a4216f288ec451053a53ea88dcd150a4a34aa886cd1f01e6074c0a68130a10b062c9ec4f91886e0eb48a24e639a2a10dc2298d2d27c2148ca1c4df79a4a3464142805d2a5a10cc9b992151a611f7669884511a4e114c69693e106ca021c02e952d0866073c68d82830fba42126f7cf611a5931c6367872b1bde348405e92d71a2e1b5c39f82111a3631c468a4def817a4b5c68b80cf03a6082c10881bd2236346a67ec0310d8131e60998131256d20e6695828906420ef46438d19280a363a2ccc03105120c846c7806f1a321b3c031872b0b311c8668d818d291d16660e982892532363c68d8df71a310fce67e8d2b1a5e34942c0872101da314c1f98d1d1072346410c82851a2a0c840a3859900e631e436b95270e7e0aec696833b067a382c6904cfd8e4211348c24839817a45b2390cd2b1a5e347c1f98d1d0e4233f46298d15064211340e981470b3201cc36b873f1bde03340308153107137be154954499fb0f74040910d026616f62de84b08e4311340e98cfd1a3208643908c5299fb0a9c3d54599877a34921f9cd2f089a2e1c5c180ef053a485c1f9847b0b2f347c1fec0ef23de3bc42fd82c487e7165468c859718a616041d583d71a56348c0198d1f23e6345469080d90c260a443678cfd211251fc68b433987e6346c19c8d2487e7110410887770b0255346924339854a0d943bb872b0882177419c92991a2e46f496b433988820d943bb8d1d237a322a11ec3bf252d04ae0778dee821304ac0e99491021104ae07980631a32349416d843d1a42349c0958e0a8213345468e83f31a320ce46298109027608f219cc3f31a3204241fe883106710ff6093843303a611ac8e185991a4a10f46938cd509690fce16d8d211c1603cc09583399a4e10f4692412ba86e392a079c1d3003a00940818d131a4a03cc2198445088610f421b8d311a5a349c69484e307fa20c42358109854e0aa4a7e8d1881e734541f9812b1a6251b40848d2d1f22040c689833901e6062ca92412b821234b41f98f911a4a040c689833901e6005c00e81d3025634748bc8d291a2a062c95c8c5329f603ac22790871a4e04cc043907a825734940958d190b12042469683f31f22040c6898339280a552491e43f38256346469281031a260fcc88e8d310b120b6c690829b0542347468d94052a121e0c69487250f024b547318d271fe6348a88ec12b1a32040c88e8d1287e704ac68c81031a260fcc698911d855253f21f9c1091a5a138c69384d10256346469281031a26162416d83f31a4217741508d1a82573454a9b9547053e346c04283390532347419081031a2601641528d21032242cc37b80f3002e41ec095813318a6447403f4f91803a074c067952d019a112c6944109aa96346408184fd0212008c7c8820caa97040c68982db1a42553c68e955303a6552c68f55538206344c14d94fca8db00940118085010e346ca368d26aa9f040c6898193067203cc1908d152aa634c4aa79525aa4a41eaaa7c023010a346caa7949eaaa70c840818d130326349419c95518b12501491e554f8206344c18194fca8db11441218169080948f691e946d075155361b283a8aa970d2419b554983163452aa3c0230419551640d8d20aa870f4c695554190363452a9fc4d1080954f68ee8c52aa7747cc68f551daa3a0874039553983a6086c10e8d1d29f6314a19cc339050254de0119090867334641488d210502074c19c828b1a360a441818d20aa67147c21c9418a247063c8915531aa5a544ea98806ca9ff10ec14a90b2a9f3016c68d80850d9e1e1468f94af9a42064490f8d12a51f14340b84cfd8d9e1ddc36883ab23e6) (ReplayFast.packedGroup 6 0x10dc6988c5f0b0207a468d82a3019a0184689820b105e07ca105c191041634820f4c1c31a32002c629812504320a1421b83210772317c2c090571a6237dc0f491a31a41082e0c991c31a5907ce02b91b083d3070c68c8085086e002c62983b9024a0a1410c832100ae46c40c88d13024a0c842df41c3824a0c840058c5303860a04153829f054a34c468d8d2103d234a421d8d25077207cc68b87ed04161604308860d0d4a177469687171a4d082e0058c53024a0c840e1829f1a3607a46948d25077207cc6438d1683d3070c14f8d1b054e34c409283210016314c0f483ab03e6345c10582251a5e0f5c6928d2b1a461bac41c420b853e346c1528d210416096c39b954084b70214190800b18a6015ca498d1484170a9ca8d8d3083e700c410f806f0dae1cfc15b41e983860a7c68d82a71a620494190800b18a607a4697822503e6345c39c82b70bba1cec69390c51e26488c69141f3824a07a4697800b18a6089403180f3038e07cc9bc8d230796275a0f9c1250016314c11281c3053e346c1538d311a4e177469283bf13a907a669281e903e63c4c69341f383860a7c68d82a71a6217740f480cb024a002c629820b03e6345c19285988417002c629821f1a2e07ce0e3929e83d3002c6298d23076607a40e1829f1a3604941558c872a0e345a0f4c1c3054e34c4222829f01960494190800b18a6160410381f31a4e0ea4691803306c20ecc0f4922c83e734c468d82ab0016314c2ee81e913aa0ecc691929f1a2e09d412389b883d3002c629821f1a2e4a7c69186eb1a55070e03181250016314c0e981e91a5242846938d25076e07a4694806303a6070c8ae8d2c8387002c62993a5087a021c0f48d2900c60494190800b18a6070c1f98d31051207cc35e91290b0200c496b8d1683e7002c62980f303a606540c98d211a260ce409886cf026601ca0e1c1250642002c62981d3019a1134698858305123f4c0e18d1e83d3018c09281d303d234bc06681f31a4a0ae43ee820a83e734bc69285810016314c1e88125057234c422984511a5a349c89990b10f2e207468a41e9824a002c6298d2503d216042ca8d310512096c0f983b7843e3bea0f9c3210016314c4d8802b000e00cc01888111a46345c3bf8573038e1cfc88c81f284b7002c62986cf0eee4f7a0f4cd25024a0aac0058c5303a64b5c68b8031043e26c436b873f2366082c3ee87aa824b049468e41c3a43e064c68941258a9e0edc6978b8717063494092825b07e634c40e1843308f611542cb8407088a002c62982971a3607a420d84211a4e348c2ee83b307e245441d1445586ca0d8469383a91a4510ce1eb8d2306c2002c62983d71a4600cc69583ab088a0e8c3c086d90d810b0623d918708fd070e16083b71a5e096c0928d250016314c0e18d270752348c1d98d25076e34bc092825b0386349c1d48d2306c20fcc69884450a9e002c6298057074642c4a9d82c91a42345414b80d90e410ea61eb936c838734941db825b07e634c4222854f06ca0c941d1877921360b241618297048a346c0e18230864b002ca7842c1a1d2346212dcd251a5210dc0058c53077254b4092854f00ae096c1608d1b0592347c14d8d21295e53dca4742c183a64df48a7425b824a074c8a38d191a4a096c698829d019a01846898d1f069253f212dc4370016314c1dc952d0a9e015c07981d30526096c10a8d171a3e0d2468a8d21031a167c68d94f9291e42c41d180072a0201b212dc00b18a654b48084257a8ee419413e41259a4a032c09282c50016314c07981d304ae1a841358d17042a34640c38c8b041245bc0b5425781960b240f4cb871706096a092c54f1a4a002c6298b87170607a4694812523b2456c2288d2722661e0436c89b10062345c135825a824b10cc692800b18a6153c0f48d292a5a0ee435b93bb01962e1c5c18d31024a346412b8d27089e34b42c98d1b26ba0b2412dcef11a3d095e2198d250a9e002c62981e91a520ee4a9693bb0d6e34c40928d19076e34bc1f5832508a907a61db854f0866032c697800b18a62e1c1f991ef089234c41628d27061e07a401980311a46345c1eb857304d641dc2e941e9848a47bc12d8d1903d2345c12b8d1b0bba201a0f4d363058207a212dc36507521de484d820928ee274a0f4c365048a2e1c9b181bf1c021c740f483ab213615542e982312582096c68d49b1877251aa411c031101f5354037454f8a9e34642c08d250b121854698454f8b02322a1dbc3b70b0226c4a8f83b79a3e0edc2a780c32205153e0318d1900c2208a1dbc00b18a60edc10e82232a1a34621dbc3b71a62002c62981d3101e34642a7914f1a3654f43c190890d9e4a54005954318a5203e0058c5303a6451c69290651a2e47740058c53077e00c4219922a8a9f0a4c0058c530866153c69285bd877e317a2a7c00b2a790ede0e9829d019a074c0958d290016314c2288d271a4a44cc3c086d907a254b41db8d192a1e002c62980312a190ede005951d18a5002e4078581136a002c4db8d1c801726d440785811a4a002c69885bd1a5e017c0e983b71a5211347fb80cd1a460a9c15183b106c2346468d821b234e1e0a1dbc9b5101e1604692800b1a6216f4697805f03a610dc1db854f054e03342288e631a4e1e5c1b28cc6936b203c2de8d2f01d634740768d291a4a0edc21b85812236)))) (q (q (ReplayFast.packedGroup 6 0x1e3e275878e9a2b13e49cd4d13809e414203dc14f00f53406124949499ff11249b64cfd81aa4dfa66ac19925510d1e1a391d2998f0a8c9254ab3827a3d121d8c3b129dd153e2a78ab3077a0ed41d78cf48a9f153c66383c9078233fa663cf93079e33c22a7c54f1f2932c61ee83db22790a96152820e994713cc1bf84bd1f4d325e64982c6992b1d4416f4c938bf64d4a641c5550b950bd617a881298f3197c81d4c7189fe4a1262fc66122764cb48bb93d48973049c25c4c5b812e03c2629c5ff11fd2e1e2a4932d227e166a2c9c6b106224a342c94b858bf6480a5c1c53f2355153e2a78fac952f17148034a7588f614ca4f8c11509f205e24eacb570c022d6a217c5f707f20e2421749d3889a11fa4dbc213204116362a186010b1920860c7818d104126d608a8978917b193c3318cd50c99041608282d08e5b021439648719cb63d32431d477041e0a94183485783f6409241cd33f251120be82382de900f122c92d47ed8cb2438a3eec1e51fdd118e21b84628f57079c9884783904a1d64a08477f8cfe1a443b094108e7313c49e247378fe20ba2392c4f328351c8621b92b88e3b062c0d9444187162ada202c44f0809049622081248e2f02241248d548dd7008c0138b1922ae0e62373c6b126851b4e10f92008c4f0f2445c90c70c25158638a86270ac1187e30f91a3060d1b0607e816c814f012405345aba8662bc2079c0f30b5616d44f845ab8b562d4235ec1e50aca0b6235bc4bd249d184630886b7192a085471d46b7843e084c64946119c5e324410c8e2c8b7f011403f45bd86fe05422b2d3190ac9167e34d8fb2880b0d9c202459988de10c22cbc19b02e1164e35892e88a9f2acc1e28d0082d70c44184816a88ab17ec23d41f380c607ca219cc83192d106e27c811527c5094e129918d05a50fce2fc857c877f41043fa43b79dfa0b6c71543a9845a52a219cc4f914e90c962fd82c6864317ec54b42eb85d64e5215cc0fd25250ade06f9084853f05d480d420b86220d6200dc41d24f6006c9a441d381c247b2092c363255d03ce45e8ea715c9004607382592595002e0058d190022344c07981252a0a5442005cd1f0022002c07982911a420a1468e83490213054c17340f381e634940088d13001610dc22284431a5234c40848d2c81e7074c1058d1901e600446898125019e002c62990671a2e087c68e80ef1a52345495c8d2481e70044689800b18a60adc0088d132a92074c1058d1901e60494067800b18a6015c14f909481e7049407980851a36073c9688df10f850ade09d8d14841700440058c53256e082c09280cf0572347415b833b0da6082c09280cf0016314c035832500020c8215bc1d30022344c15b954906410c9600895491a250c8615c8d1d0022344c005887118a50ae610581d31a3e0d2415b80111a26049468a818b019e002c629805710c5082e0e980111a260494067800b18a6015c10c8d1d1a3e03bc1a48d291a2a04ec0c582b70f0a1b3c105800320f50ade0428b8484170494067800b2a26314a0e9c0111a263484a9481d31a3a34840058c5320ca345c01881250022344c68a813b01de34a40c880cf00ae51dc68d948f218a54c20e9c00b18a6074c10f82190416345c0e38d1883a700446898d212a52002c62981d3053f00c468b81c7024a081605e909083a700446898d210322002c6298057024a033c10280f303a631e484a420b824a02f40058c530432548a102c0111a263484a8c952883e7071c94e40118016314c68a8011028e34aa0f4c5230a15004600881f31a31004669281e90eee04940088d1501de34a4067800b18a603cc1dc84371d6230dc1d38d311a4e16046318d1b05161b9c0c7921f1bdd07ce0f48777024a00440778d290016314c64585811a4a540c89741e99a5604940058c53002207a468c86cf01de34a41e78cfd2a1907a63678125002234540778d29019e002c62981e9043a08546978d171a3e34ac1e7814728a2348c42b8d1b0516349421b921f0dcd07a609280111a2a03bc69480cf0016314c69583cf028e01ca008cd251a3a07a468c82850016314c10c81f30d9e1ddc8448325053e082c102801107490a7e00580f1024907ce0058c531a3a07a468c8219024a033c07981d3026204cca7a807283d303cc0e981311a4a04cc68e8125019e02f40058c5303d21b3ca438efa83d304cc68e8125019e02f40058c530eee347ca798cb301e230dc68b8d27043e521c638858118e6403a092c1251a49070e01983c528d5049609280b303e504960e18d1903d234a41058125050a002c629821906424e9462f425b88920ea2105c58904b507ce0f98061053e10f41058d26853f07a4694812503863464142800b18a60864190923d2aa2096e2c383f31a61082e0f48d290016314c0e990a1274a07a4694812503863464142800b18a608641908d8f1a620fcc15185871a361e0c39290890f021b3c1d2800723e107ce0f48d29024a070c68c82850016314c10c83211a2607cc2c0820b1a620fcc2d385bd088634b416d8d2120164e647d8420b824a070c68c82850642082a0f9c12503863464142832103e634c4105c4452aa107ce0f48d29024a070c68c82850016314c10c832107e6161c1df8fd31a4e318c68d878321121b3c95b807283d304940e18d19050a002c62982190642074c82b8df70772) (ReplayFast.packedGroup 6 0x7fc3a787530d961d443a187590ff21f6c415876905a60b540f18d6905e6151c2a2854328820cfc0869299055a1cbc39986bb0ec602c402e860f0b21097612e8313131e142c42981ab04ba0c2c53b8fad289523a625d8da88a1709740b783130616262c4298245162a29e44ca8485022a259ca2581a30e821d2481a90bf0e0e1e9491f84d7282205f4253843f081e00e455f850b0f6e1b6a429c16f061e2aa4429825d061e2a92429c30f0626214c4ba896728961484981874090a70c3c189825d0df62d1c3a784850d060efc2f08115022e0434474897310a61fcc32f87af127e1fbc0ff85470a8a09ca474c4ff11d12d1e3d690d911d12b1e41f92f728b1211e81c8e7c8df70c3c2748847157631940b784e9108e1bec122900d05aa1d043a490bf0e0e50447d18b46908f1bec0b7830f158e315465d8847142b045450a4847822a0b543a08749206a1c1c4238aa90a421fca65dc6fb158e04541df4c65822a1bea62ac69b0cca19e42e086fb158e13bc341830b138a2a043ee85e915111d5e18c8757107d2b1e12e830f154a05bc34d830b04ba1bec3f885c1162a2c740d58a7713ca0794a124aa382a601f407580ed1e851bee18984e913521a6c187831312ea1fc42e0894b06260c2c4b28319062653944ce44e989d21bec50a816f04ba0c3c1898aa3158e05bc1878aa90df62854274c30b02de29e412e830b062605bc2748ac78df64e220bcc7490e0e05e24b8cff72371195e32b85b10cd525be2e193d4928b3aac79282131dc51bee37d894492db076c1f946fb82de0c3c18986fb12de05bc12e830f06261bec55186850cb204544b68485279a4af492e866d03b6155c29e880312e21e7c93f83f28df70c6412293b30df52a9e17481548df70c6432c874f0ece200c82482df05c20d0419f82ff01be1bea54ecec31c19285618c875a936b144429b49ad8e8214dc7e58a52933304f463249978682439c86d4993951217ac538497981da421a4bbcac72171259e08a874492c3508454e495d83ca31524a2c31306161042474caa7136a0efa2cfc77f12b905be185825d0626167c0b7477f86320c8c4bc473981a24bfa329c0ed28dd0efe98293088673044c08a88e884bb1a6c7838cbb0ca63a4c187830b062609741228739077e25144b0833912ee1dfc4b349618cfe13c478449458cfe13d43e388130ece42fc7848a148e7332ec749830b0626097432983bf0cfe1ce426f89608e7332ec1858e93062609743298665077e19fc26f899713263a844a243bf933226b439c8685077d3c2625e92bc933326647848a7c9f5b1d0c3b38319068132ee185831319752a4624584b2935b26b45488f098d0a137a55fc0d30121285650a87fb107e2afa50aca91142a50344b34e9386160c4c3318cbb8916484425a4a9389e22d12535c4bd14d527c625f8b4292d71d643fd4745a84627c21dfc9691a2a2a4212ec31306160c3c12e8a611fa60efc208c11512c90efe53c8a8f27da259212ec30b061e0c4c2088745157a0974191896b1d26045427e83bf05a909761878745157a0c8c245825d0c764e6480784ae84bb0c2c187831306623eb43a28abd06461a6c7e98cbb0d422a4c940838b05d215f430a825d1ea23c242eb8ab895270c2c187831306621d1455e83231fa6122c5498663095e12d4807c4fd024e2d3265dc30f0d3619948e48cbb15270ba45498f4c9f4f04b49cc474586160c4c74984fd0f0614343a28b448f071e0c706474586160c4c18c8e9309fa09147d389ab035604543a24fd38a1a3a4a7d6c31306160c3c1228fac92c7512c4b14fad9f5a3ece5ae85e916a53eb67c98fa709fa3a4a7d3ce0d104a209c41587430ea21db4169831f24d64e141a0902505aa0bfc06f82130df70a1485686fa9f272ac477dc5e915713a9e49985e912710a4632c90b8851b0a441468ec895070c7c554485f9256243c0d588e688233464187830b062617ac753885f15123bec34d9281080e11dc7c9841115a62a0c4ca4f93952a2a0c4ba441188220cc47c3831b13562a0c57344118822116c20d897c9df71a6c68c92811df62a544be8ad3022a06ac8e08ae69df7198c33c85c10976265408a8aa905aa1d0c3a789ed168a39e459c485f86161a6c77d885f151a12f47838a7890bf3bec7538313061e1a6c42f89a9157604545b091c103563c1c5a1485f86260c3c25e8f9309fa14345548995168a045442f93c89f27122c189830b061e1a6c35092192422402425986531f2626ac5ac8a03022a16c485c4f939f2614dc4f64f939f26436c9038803022a1d64a0889749f27169c2d88579156a3e160ed8fb49e8b0a0c84b4efb9df617ac1898fff134d3bee20393389d6326749cb8b5095070de420d4a5d94ba2a0a753c30f062617bc753850d133a2ac45a98b31111b06ac4464ea786160c4c749d2110961163632d858c8c4f00cc313400d81c20032731c0e129d1396e2db94b09a0b34147494e0181b64e4244cc0e9113137de188908c8f9f15543e742678aaa099a6f7c67f279505f627c817c9a6310f49e34d2f886e54aa696c0eb209934ae07791da9a530344a414d278292428a692c02d29450e76224839c827304e48f34d23832e41ba690c0e92971347e2f490729a3b19fc9ff432d8cfe0cb2166c2cd2885346e341919e9a331a6c7834d1781b63e1264ec1391939)) (q (ReplayFast.packedGroup 6 0x3f067e089baa0df2d542f68a4ea0bf27b49cd894aa0af02f4065847c8b5f16bc4eb85b115b916be2dd85af13f5414e5ae85eb161d0fa62d3857707d201d4629415781fe055a422c4bd108941469c6827a924f12f449345298bde14a2826c21125ae09da823c15502b2010c94d504182aa056408c807c93b313c427b89d8a07301340c3500b816209f27f0c27718aa09ea2dac5bb0b6a27e2425c4c110953f460d080cc9f8f05944f24f39918214ea786c10b25ea3b5e9488bbc969f19fc3408b4e9da33b5c7688b309daf13c427c89909da3199c25e8eb099233fa46484ecd891a28fa737c0fd02392a1e68790fb150e08247a34c9199a2200c3a18c9115b137e61768f709b730cac5604db189d6121488882d49b3314345484657898a195a6cbc4ff2769348e358820a8eb704543ad4d13822a42e266ac50d0b45164e2c985a28d5719743e386ab0e9e209427e82df05c21aa40fd81270bfe25a2668c6590cd5136e0c381811a46054a0bdc17b09b532469df89d6911322246484cbf85aa32d6085929080c70c4c0314735a2fe09da00ac0150e6932b600a9038994700546894961802a2582646c01519a9164e00a85928dd700543754551802a154251fc015147d320600a90a0825700540954c7f802a5312636c0151e71314e00a925895b7005487e4ac1802a5112534c015289d299600a8e6e93a300549f7432b802a0caa235c01508d525ee00a90b6859f00541674929802a455a1c3c015070d235e00a914e91a7005495448cb802a402a463c015239d230e00a915e819b005406648c1802a3f42014c0150051228e00a8fc690db2e143e7484b89d613dc560462d89f213dc4bd4625867e08ac15593368c47417c970455f8bf64b020a8c4f706fe328c3118625264a05422acc1e50a7e4f7488f452f94ca29a2175c55f0ab246fa062cde31229018e2fd80a304f9018633f8ae680bf18b456d403da0a614ba010c5f70861007e3418fe0803b03bc8a3401590da00f445180631096005401080c51bc6007409082eb003e1abc030805f20b64a04460811303ca31a46cb813f1b6d018e0ff884b002a00840628de3003a0484030805f00c63664646484b818a00846f1884a803f008406286af003d1dfe149877e917b042c85c40c5818a21b244dcf5f1dc616247b9487f8d620c441ae465782264c7a219c5eb26190cce1098b6c837732fc656821319a1031606282ea803f005400f81ef00420c3c1998015003e48949d641b59b7231b410a8db0815706ec05581b4818b10cc40188d30cae231c06288d6886710cc176874300421ac49a28015003a048c188810b06660b5c8c981e510fe230c4e893aa88674134219884a80c7018c6cc8dc09093184463f8147027a22241098c808043212401082e690cf10dc1d040c580c24b0c9cc84fd18a5030e18c8f0d05e50086010892881831a0ca26405586260302010c0550556212444d806300c2017c00a801f0042219c2e285c7021207d4085886d118e0b54308865f03fe1d0419e93668183028c2fd827e8043015415590410666018c02f8015003e0f9c43382eb08de008405c81ef194221b205cc3130bf2498202ad04110ce018425884fd273205cc099889b0666031406180c10172005400f866327260b2425a851b20b61ab432588cb25020cdc30e8f7703ea22f4436806300c2017c02a861103fe37e47678cb51d9a3b5c768818b088a036418e80872349232e44d938511954106030805f003a00540918152994717bc651486785d22122427c5ef0a7e219a424c4331092042c4274dcd831e06ca427d04110952126823843311a64b0c27e80612732017c0ac8063003a0054090884f1b9a36ec62988490b12161c47f443380c2017c219504d80c2017c0ac50479252030c33e85c51136030419b806311ae231c436831f25153ec610f8cc098a7018c7d8920d0b4e314a59dc6490c7e191432585a116764ca2820c05f00c2055a533ca6708b629c281dc1db08811e9e34787a6a07319443448b0b21f9408685282e2a03715340e38578a023010c03e500d983e3fa67f48acd959a2b642dd89f49fd32b94a4b8a009f5b0b1c0b84d45848e3512784c0b104fd15b602281c70ada0812783ca59055e2af2749c30b060d38a61578a568adb321c2b68c87008a38a22b6c56d038e01140fa854928f938a60e3908a8b3317ec2cc4da9934e17ac4c2456d87b615b248bcab1122e2aea2b6d177038e321c02281f50ada185a233c43b08cd363e02281f48a8f47bc065854699771ab47834c6598ba530c2be4c55809607d25a3c6a511b12afe27c8115202529ee2e3867c942b2c9c59e498b88a20ffa4b4d0091c51041e0cc8301020d1dfe0688d8e88ff02ec064847e8b3f167c3bf896892e74c4c334496786120c1a4b2c67f1fdd0816102807c90a705240c3482f8226045447347459fd2002a37dc02f01b20504035460f80a645a22c8c085050642ca2a3c0ef08fd142e34c853a89d327545b044299a62454461b420189ee0dfc9b485bc804b066c2278fcf004a452a0f1c42d040210a20b7c0a30bf6244a058c4e9062602c44d4816f09d202c4429830b03c6285453d41e3822a214c0d587448163214c28581e301610976417834083c706ac4b340b184ba214c28583130d360c2c37d87f10b4e252c4d1896506321214341865f28b2) (q (ReplayFast.packedGroup 6 0x2436348903d0eda12449fd890c89a7199c01085a90cca134c22089171746433432c849f0b4e2ef47118ff909ee204c348903d1f961db43a5810b092241241698aa727f614d492b853703b604bc486846d025644ac52fc6990d3609da220c021082a433432c849f0d6216bc29d8bbd1c46115c27b8af30ffa422c81e43e989d642da010c5a7093e134c20a84412142196401083e88883297c3328b870a690fa676891028043169c237838b088217dc01080a324760fa2768d051063e433476890fd215b13dc4098ff11fde3f2c11090b2a1431054866849f0b4e1ac42d7853b08ae297c76890fd09ee40f495e87fd2117042c24e905f8f2250dc0448416a0a342b4501504989fa4ab427e850d1c1a2caa6dcc8cf24e22312269c4d30cae36e27fccba30d0219645de8af3a5b6388a2dbcb1d0b6e2792269c49f09a6169c4f08a5f24162bca165c2690595134e32b84d29da3276c2d88b049d6327f42d88b549c47276c2db8b009b7323c42db8932921b27d4524890d2891366625e8b3b96762cc25d1cb4b0b6e27f2486c31f16a51056486841509f2422a269c9370b6223c220ac90d082a127c33385a70b52422ca25874b1746134c87e4ba3a19a1a424c1caf10bd62c8a486c49f121a47248a3898295fb04545d184de9307127c48685a7219a2bf44c1894b13c61a444ac874b23252bf626f8983a392278ca14490d921a1a3c3468ff90b6e13e44a5490d921a16dc4a589fd0d0217a4978490d882a127c3338b4b133a27d4a25868109be1d043a58743177a1d3440687670b5e245c5a9831f209116be3589326882b32442d7849f1b7210546cc457b897a2cf42f58afc882b15eca5f8c910b5e194420a849f0b4e417c4f1898328522b8c71181df121915ee6cc8c910b5e127c9e681db12de179c2bd45af9da216dc82f44158b5e127c20a846f1b71388e7118b3d2736269a711ce2312b226542f684bd0af5388e7f78d1527e110568a3841494bf278456282a721a110567118a5f08ae50a486686910e961ff43c892bd207a512c4c289a7093a10541f583ed23fe263a52fd0cd28524af4a5d90cd28524bc2486d2f112b116be32c85af1c464bd452f8ff9121a16dc9fc89ba94bf127c2378eb11922297a4ffc67f13fd388e24f90511c46169c23790cd13c643f426f908b929616c44d150518b5e127c711846f177a3fe42db84df12953fe626f899c9c47169c71189e31b313ac676885b72149388e76885b71922417a6dcd1c91b33422c8504c9189e213e44ca4a5f94be491a5a7d1ff0a1a3c4c8f08576967716dc4f649e3a84215244f18ac4959f056c07d815894bf199c758855b2799285e50b8a5e959b066c2584aa180ee03c226ac48509a929ce78983e4924f1314493498d95420c645394941862247441ac46ed8cca1bb2486c9410b6e24324c1c6870b4e122c59d9331131a4c52486c4f909ee260a483c90d11e60ea448348a39c46228a184c3091b71250627c8940958b1994996498d825a28fa2d7c67f0d02490c5a7449f893e16ba425d05104ed1aae8988ff88c4713c4923452f8196424226dc6671921127e5668549093e169c3118ed503b6136c54a89d705a61d043a587430e9a20343b39049063e2b9a26dcacd0a92127c2d38623061e15242fc857706e63b540ed86510cb22b3c48a86ab12fa4f3489f91e909a21ac4901852f229e511c26d46ab861e13e408a8fff289647a43a486b10f4a129c242931d0d0e2b2a311c5a71daa076c26093cc8a5f19942468b87095d127e4c68acd093e169c29784eb09ee13142a4865123d224545628acb0cca17dc85d83910d0e366424591ff27aa04b40e689d08a5f14bc24f8a1b00c2169c54a86ab15cd127e56685a71096130456685a70cb2433489b868f279a4c7c0ed849f27aa17dc31151378cda200c3a192470bce4d849ea484b89824f340ed93d50bce17dc8a3857a8c5b047c005457b8cb24af498f8681226d14be4c684c114362b342d3862d0a5e4d842bd452f898201843a0874b217e1a4429785a3229e1434425514f8ca217dc8a5d0e51fc944fe26091e919aa2b2a50dcae10bda287a2bdc4c10af64f542f386990bee286ca158cd51095286e26080610d221d2c3b082d5021644fc297c52f143544fe29d8ccb286d14be3338ad1058e52cc297462d931a2b342d384c10c5a076c0308ae1143e44fc4be462d898201849ea85e70bee18b4978897c931b26348a4c1db2799263656685a70af64f542fb85e7219a45242d393d50bee179c2bd83730c47263486686590c4619b427b8803161e2bc45158b070eb20ea40b28a70a2930dcc311914789f213dc4c251458e821d34812513f8bda2afa89dc48b147d195e32c8656a263125492e512f8c0a02da819d0330751215e0f393c3165a4bcc93a87410bfe13f4093874d10ae25a288fc5510b391aae18f86aaa23b1a143408a08a2370c4c98e5119871242ea886c04b009e061a881c9cd0b622ad287ed0e90b624daa874cb550bd62c127f2c6b11fc9439e2fc901ca19b19fc3408b5ca16f13dc57844d38716134a567c113098a2b3a859d1490d5142be8ff938707fd250627b8940a15b16c45ac5097a12e429625e89eca143421482f50978b6212f459c508d8bf22582845c5b1167234544d149ff8d0227fa842d0730b6213c459c5075853247e2839c4f113d9) (ReplayFast.packedGroup 6 0x17b44828a0a91cf1964010866b10061d6434086b714f23a1c52044918042126409988450922238632c866b101a1db4400874d1f96200c3a182d52896043442d89ab063e28644cb923124d6181c302837691bf060465b48bd831e44ba2ebc7550bae52a2422c021108a22f481d86810cb219ac401874311e6239a45ec8450042196433588030eb240ec3408a6121c605942758aa4908b008424886590cd6200c3a188fc8923124401085d98cb232d485c401ba3fe143400d8534892317643408021285212448a387ec89231764a1486810cb20084248866b10061d64871891109d62114578449189221764a1486810cb200844538a9921c5229e32c80211a3247fc2868535003622f40c346038a8618048d545d98cb2008433588030e861a042ec91470fda17ac48745d98cb21764010866b101a1db44008fcb0922146c24c813302e62444587831f2462383450c89970c0e181445388a90c0521160b2883f14e1180e06f88de8bb3180c2fc84910042199c2ec88e1153214342458535243217445a745d98922180c32c80210b8619ac40185d90e8647fc286853523c23c4c4b682d28c07008432c866b10061f345588a3d153d17664008681154a24fc55a449b8216196401090b889231a0401085d90922126c42289810fd9126e24885d90cb2008416389070cd6200c3ac84bd122228947438a6a892317643408659004219ac40188010e86126c48584c112222b0c2e182d515f21244301490b897a176224dc6590cd6200c3a18681097a4dbc24d49078bb2196401086810cd6200c25e8f29148d17662ec89070d0219640108981249e3ffc48885ed12a1241e2ec82c714da1a040108911156e3f0c40187590bda20fc50345d98bb219644c0890a8bb300842ec891111ba076c2fc86810cb2199c4e18b5f27d6493c483937715e12ade5af87ec927f150c24293dc8bb302c45368fc3101a1db440187590042244455b88dd03b617642f3926e8bb317a47e188030f5a20043408659127e059457684850d86176491f4ab792221a0432c86b71da22bda488c68112212a6e01680ae94db1a0432c80210cd2200c7fc8a478f8e1adc27b8a9a938717e405886510d0e463a4a7c5f90ca2414249fc5e90bd629b249cc391005124462f584f70fd9243ea25898492171a0492385eb1ffe2612484c181240a09fa483c5d905d23d9a482c759107d23f6a25897491e752748c9893e91cf512c4a748e18cb21a047fc90e28f8317dc3e08ab691bf063c8d244998932270c49c44998d02008432c88e113861264335880311be17b447348df8cb2008433588030e86512c46f48e58cb21a0487144999386238432c8681121e0084472866b100620043a18fcb093223cc2f6849b8fda126c16a48f391ea241491885ff0c02278447e4499921e23844e188e50cb2008433588030eb21f3434088f30bda1fb424c84eb2676247c0b2890891e7008447d8d1f120923964e1891111c223cc2f686590d02008486d88030eb2241c0b2890b09d6438a470cdab121e00844e186590cd6200c3a188dd05aa076c52388e30bf2512c33388e112de12448d688e4948f196433588030e86291c16a4dab8042243c4e186590cd6200c3a182d5197e1a0424d8eb10fd9291e24e92c49387131448749b9846e2b02311c2d3004226e436391930c4526e64dc80c3138527ce4f99193148d278e2fb8389261d24f645d924510b5069e0d38e22921f278c010890f11e2196433488010e9a200c3a1893d063e1b1e32c82d30d8e084c6d550859e0628fa4f1c0210cb219a4401874324c5170e2e189e2a0a31acc9a95049a8ee09da473d49d11cd410e13e90f304fd2c6e9af9341030d2c4e10c8f1c95df44f44e8832082a300845898b1b02a22bba4c4c4ef09da2622530ca13157a0ea4530503b8bda284a7fcc5eb153d3b462f48fc310021a0432c8441248d242647d8e8712113ac62f5891a812f025c06646038a864f721a1c5430c060d0a711c975035a265246dc0d111b5054625e815088cf038c2334d0181a234020f4c43903d1258607089608e43036439049299b3224a24f0c5c313c12b162e18ac49b33152c88c49b7850a26da68ec05721292b6e3448ada99fb13449eb4c5f8cfe410a5d1c5e91a391ade27886b6801301640044071888a01c246dc03911b50cb62f8832c970f170462f46d380621b4a38bc2ab0e2d1bae00c86ea9677037ca4941d3831e074a0f4c18f03d106de06f81b695e7036ca454a09889e52624b0c4372399245e3428fee921b198ca004623863228222dbc5f70af115ee028839a89a70da4a23449f810633f2220c541258a124c36144158d0e44ea202c0210fd90f7e07e943680430f7c20a86590042169c3338b3b0b522e8c34084050d1e2ef497a8313014636647e1880124361d3424193152432049c27e8fb305c61ae40fd93f4880b196459d8d990c450f7e220849f07be152420a80210b4e10145718a8b058e17e40b189608883127c1ef91c90042169c2f3857b22924f52202c021093e0f7c8e48b5f0d221f1c3a588031f8600841ef85a7214a464c4f184bd14810f7e0108eb10d02196424f85a7212e0f7c9e6903b21f90f7e8429097248d00863338441004210548668659093e169c17485a91746245c269846f07be14d4289850d080a4f0419092f50586459c48684eb0b6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f425e8ea11671264e472894f145205945af80210cb219ac401875915164af44c987fb20a52a3e2f58b5c94531a1c2fc8651203a006a4a7ca8f129e2b0c514494f951e006c010894f23261d043a59035101a168c86d84fd15a9253e2d184fd285229445158a3707d20fb44a74a8f8042229c5769193156e2a3a576c8a7158650a432c8021223a1ade35b8a40914f229c4724ac391ca006c01082c702ca168c27e8ac323261d043a59035101a436c56acb0f15ea2d7426a8b2a95872394163801b02ca168c27e8659004219ac40187ad14a228ac51b83e909a92ade3a5880d21b62442557c115260e4c8c33448e58cb20084472866b10061d0ca258da891cb451c4728021155d239647289a6955f196468948e580422392556c1152222512a54cd44b12b12a3e32c905523252a167558cdf043e3c92398c7310e712a0e0c0920504e9279e0cd80cc93bf3a8c76c82131e3903064ef80c113cd29fe0ef88dc921f12f4487423984720c2253eca85151e180c5444a71a87a0d241834a6f8d6242ba536c21d1da529ae8f784e5064129862788a40948f291c50049dd92f610c2473c8e713f926f68cd902304f5253682b91ee811725344ee808b1379296e4198cbd0426333a523ce2915751f061c487c08aa707342a9401386ca004c69842cb9916082a025c04b059528a6a148aeb145128f60ff8a34943328644fa4a35960a17bc5a44a2995161012512c2bd1e71213e1bf884e943317bc4ed45f3937617cc4ed449189f21242508c46b0859281e5ad85e916a1253e242801e80bf253c02f49c38a7e270a4d8c031136127ce3a28dae92a713e4275895293e313c453c49cb942617c45584951950625424e1c37f241216f24cdd24b066f0c1c56a833691eb23d452b499787ae14ea4c0c323063e296a4b6c0cb258d12362468faa92a329f418c8aac8d5319743548c95104d1a9e33f86a6929f0de41bd8b0292931ab433d4943923617bc499493f9f0e33b41dc8f82925f15a4944837f1609244625e8b44921f1314497490b93e224ea483d309163923d62f88b50902b0de457b46e1a3be1b82364c47f02e10f3629d853701de112c23d43c786f624ca1e1c8f507860f4c1e383cd19e90d1697e8345102a1b22482cf031d9a00a247ecc69042631aa47ac3c311ea0f241e08d0c91eb33e41e78fa491e723d4261890291cf17a44fa43d19cf633e409d8e1a87870f4447383c3078a343a473cd0b07963ee21dbc3b71f19238675a8eed042a33ba45ec8bd196d14162828ae0908b211465e8583198922f676e83b91dc10f467d48fa107a233da459c20921260d62451c8a3273e32bc10c8e9e91473b4c7d88e9085770a1415d48458b0a316241fc0d101b234e20fbc57303ed1cee069907c8e3f3a346a6824d1d910aee06d82190576444c035400581b60a1415a873b218a1c7c00247cd81b206e2364c34518c11b1e1e483bd243a087c75b46238c8e18f4451456181da0202282d11715cd137622d8b0c894f032c85e44998d0e4c72248c4eb1285120602a8063052e5452206c21f1a3905462638f4b09023f12061c46f24f1006e0a884a700361964010866b10061d0c24880c32896269a061c0210aaa030c54481651e81054600d802111ba05440ef86592172103408a894882a3006c010865902a242e4206811512ad103600d81510cb21264010840d0cd6200c400880d0e861d643a6876d0c461964010866b101a1db4400874d1f96200c3d690b90266059457187ed286250d4242923f063e48c49358a1909ba0434043834105120dda206ca110cb2008433588030e861412061c6590cd6200c3a182d3101a1db43ac80c3081914168c989ca894f196425380210cd6200c3a18151003614142b080210cb219ac40187430ac6512c4ab45058a0a008432c866b10061d0c402816513e600842b187cf145228d467d80c08ac3512c4cd45058cb2008433588030e861d64400874d101a1db431144a780362abc00d8151142200842b1440d8cb219ac406876d10021d3440187590e86237485c803b06320bcc19f86c71e89054632c80210cd6200c3a1944b003605444d342eb8c56129a0a8c659004219ac4018743197e124432c80210cd6200c3ac849902a2006c41f851b101a1db44008fcb02e604cc46688cf15122d740b2831f2462383450c8b230682111c06f82890a0e46920a8c1510bf2006c2488659004219ac401880d0eda1d64189866711ba076c937894f1511054600d849102a210342f38afb097a2bfc32c80210cd620343b688030eb20c4c46e82eb03b61b249378844881b006c0a88afb097a22ca0a8c01b0cb2008433588030f9a20140a88b2f0bde0dfc27b856082a3124400d85050bde179c32c80210cd620343b688030f5a1d6418988dd03b649bc53f816502a21b24206923e8a0b12f427986590a0922ce57d84f115fe4af468d8685108b05440b28a6e8a0b491c545816515c5124655c801b8932211400d81330042238200dc8e70932124432c8845004219ac40187430266141468c801b25cd141628d8659004219ac406876d10021d347e588030e861a0445984eb21c617b4a1a8881063e28644cb923124d6181c28293d105a922ce32c866b101a1db44008fcb146e22d459588b3063e28644cb92311c1a181c15888bc91cf124442282c70cb20084335880311ce) (ReplayFast.packedGroup 6 0x2a541578eb183be502250dce8715ba2b9c93187470e961f6c50d8ad328c6169c75889d69437091403084f114361a42758c60315c13a8e0ff902123253a7e0ff89d69d0f19842e086790cc22b9c34c86af0d5a51e454a8ad303b64bcc93a84fd09fe049c5488aca9cb707fc8c982af21bd38a62e094629c47076c4884e05864631e22dbc5b7018137de6368ab0999f28dc15789e4839707b40f58028820b072c0824cbd999e37dc681821b197937de11282191ded333e79f8ccf043a3b3a6e2c0d900e536be2098c83875a1b7c3ba90b106c23e441c18581190536ae07d83691945331634c8430941f169c33e49b7837e26dc10994d0939333140c349af935e27240ef8a0e9b5312d4258848b203d35b613e827f052e2b5a6b2c3db287534e67978eeb043233b20d3ce230352069c5544d258d361a64161910b11ae09f268fc65d270a43d427e8769260212ca68ec5c11da92ade5588ab713391dfe76c8cd71e9235943bf8f509a3700847db4d198bee418a689c1e723ad329e3289194993b16b429f858e98fb047c6d140ff81fe4ac2633c4350812207a231c3ad08c5290e37987770886329c17d49c7806601b4a6480d91c81266678b8a43133232740a18c7c9333290c4cc8c669093212445149c19382271a683cce7076a33aa67ec0cb227125560ff895499ef194c3714cf58436334a677c29b1d25331607e9470996b28ac22d8a409957114c2d24c959dba110c7724c6d93ea0abc5244c6b889e1462634c3130bf6028c87b4c618bf2410a62ccb19169d2e0ea10802903da24a25a7c5f90a9a07ac2be4b2f8d0e157a581d273208a4c2257fc24d1e092bee81d8ab8934304544d04af989e22d0a4adc11512b52a6e2f8927c9423079496949dd89e22aa24dcc1e703ca26ea489c5f113751d160058745049e3712476c1e703ca23b2427c6990d420d7235bc4f7109d0466188811889bb2d0c26e8ae48b3306048b2856381da10c2240c237295911c6050838d0b31110602383988843024c00d426784ce4a4204fc09f20510fd687c8d24870b11c482c40938042024a1a6c42122950d261f085d284cf03f4841409395860fd42fd894f012619043198267213e0d1c99b4267812618ec31986410c8e253c56183f52522028c07e85fb04ce0c44333855515f20d4c15e834900c6120411b815d02ca110437091e9023225ec577434995ee328a049c94f15860fd405192910bf60c4433385550126427c83c9337057a095c1a68349068e1adc1508f9b183d024e4a78ac307ea4a4405180fd0bf6099c18886670aaa024c0ae816508821b8408c856306a60af48f489dd12f60e144dc8aee8883028c2fd929101fa1104370d2832106244a049c94f15860fd405185fb252203f4122840706220cec0b986670aaa2844099856306a60af412b86b7241a172c7328d6f1e9e063406986e101251ade88a812b225a0c822b1d2910bf60c447028a9b06a23f9c15084b4888304cc94880a3048a0cec0b984410ba632c41d590e50ac61adc57cc5fb1de22a6e99b8055039248d2508d41f0242006482146b799be205c6b6456396fa205c5ca44419ee204cc0a78e891f1a3644687818d15350fd6133855525ea253c1638a8b0cb2158c35b42a18c72430208cc1191fd9099e4a786b11586099c05185fb0b46066c150934b07ea341c15e846a8543028c0cd85fb18da138c99b8d2305422842133cac30aaa099c3d1846f0982136a133c94f0cde200c4008267151611023d5c5d3189511063d5855525ea19645058a5108824be257bc02721c12bd6138941e95db07c44884aeb8a7e4f724a7c021129e23740f28a02929f253c57590db0bd2200c33f949c929f2bac2f4894e95d7436c4018743277e27f23b7c76f22692b5686d88030e862a62561c91103b6237255bc1ab16610c560588314954303b423d4a7d8b5a2e0a246c64f09190d0e32f834282f713bc0bd4a5b81c2448a514c40719f9264e0c380fd27ed260e2608aae92bf077c52449118042260c488899312be280a4c9c5ef161d260e48880c116a5244686d88030cfe264c4888982932703045de8b0109ee46da488c4f71221260e72d89da929f19544a58fdb134d24462f787c691cb200c453c7432896267225cc4fd097120ce80b8a48902b26cc169480b96a6158c52c4805a1b6200c3a191928f1b0dec40a472588ea2a82154c2a906b11bd61888fd889330c4c24c45f3823240e229ec83314b632aa20bc8c10f450fa6091815a82a303fc63240c182a2030420b865900422b8c1f4441791ca03040b28a8b004219640a883e993b24dac87140c191ca194406085f9003640746fb85a30f46190422583f31daa0f5c23d40c1914e054401086590cd620142f980c107d246da0a8c91102a2253c2fc88e500360084328914b23d225bc25e8b3d162a4c2c59c415191ca006c4a785f90ca224448728fe5067605cc57180210cb219a440185f9048a05441b983f30a7a152437a87f882a3008432c866910061e7c0a884168deb008432c866910121f6c2428b2b1646180c58f44178dea2bc20a8c0210cb219a4401879f1326260c575880b0f8a20243ed878d275212a437a8117162a2c8c3018b1f12de2b2c2d5872502a23c5420b49838dea260a4c9c6f5165524464a785f911ca1964010866b10121f6c5148165132600848f4891112de)) (q (ReplayFast.packedGroup 6 0x68c77084390d924ec204dc0e71d96068c77084390d92033c04d86cf0db21ddc3cd81c308c2119c1af840713163ba204dc0e71d96068c77084390d92026ca1c41c38d92068c77084390741026e71e805d03463b8421c86c90f2e1e4c858809b190a074a04dc0e71d96039465b81a31dc202fc14482831dd23b2404d83ff1a9e009c1af8263293e20442c0861e8137039c76582831d920a2477480e5196e068c770809b083e331c76d8ae903851f0e3098ee28e73015c3cb8793218a074c000806c8dc31b240d194391dc11b260d1863d9dc218a677183b51db917666dd85b188be3b7a2afc175082b420417f41a3819e03bc07480ed1a9a32dc0168415034601b439c81fd2779068e0768cb703463b8c0fec3bd1db9068e0d18ee91c7a07f40c7818d1dca529c76c41fd8daa1c4436886dd082a03b465b8e3d01d235340778ecb019e157c6dd817503fa3a0c0d88d011d1a091419e8ec903921f0c76c455f9dc61b4436e86cf0eee068c77480ed196e03a46a6802d01de3b2c06780bb0abe3b740308a7307ae3b6c8da8ee508be02348c08d01048a16c222fc17301fa117a2d8ce8d198e3b222afcedf29aa3b72217c5211dc910560768cb71c7a0b060a38ee2834703bc765828901da32dc02b80e91a9a00b40418e3d019e2fa45f58edd088a3b8c1de86130d9e1b4436b87770f0a1b7439f818f03163b946fd82c11d1a460412781a315d20ad2160c10301da3d8408184ad09560e841af8ca284cf1e4c43d422d97622ebc351411982321054160822d04ce43541579072882b324408c8245058e27c2133c9dd16be10bc01080930abe046413391c90b622b449e681df082916c66488119048a0b1c21789f1152640cc86d455fa0e62a4c217811909e22ce42d88804885f10bc57c8c9120321a1c32883110d5e46545af442f84ce04641228c91058e27c41608119045a079c81f441589e227aa160c4f11679046621782c10232024c57c4119858232445af8a61023210bc20a8021085e0b046488b5f14c204642ec8414885f29845af82c1165e406217cc22b05f110562788b3287fb0c6431242c194c24064648816505822d7a1c2cb4f2842171c58c42c1992227744f884f1111e2d12133c4f116610756501894b11e227b431489e48187069c42f401380ba021c009401d8ca2007402ad0e51d15007694880fd0232028c0b98407048a1554133805500c64cdc0f681eb0396314c577910b19fa0d7c6cc8389003a04ac85385a52562006c09980c30a8e0eac2e382e916ae0754a2d883f2772205c6b340c382321a4c02a933700c633f488581ed252203f40f58aef003a099c62981cb025616946cc80c30172174202ac2670d264a4407e80a30ca201540e58389085e51549a8830525424a9202ad29101fa046402a838513de314c1f98389005208dc160438580aa0a5c1338693023219440b28a6b2a29099e349929101fa194431e863f0c763f34133892907e619c41c58a3f0ba10b06885817084cf099c94880fd0146072c1c4842f28aa0b04950817085834a4407e81cb1b3219c4051842f04ce04640ae8acb0d65099e31d8fcd0c7e4a4407e81190146018c99b81eb0396442c577842f23de33bc0b841d599c6205c6b84119823207b494880fd024217e40ea90e5258107560518119252203f40e5842f03da07ac4bd857328aa44f485384490ad619442fc81d501860e144188267057a29a40cb815921ca0ff2133d291266e32341a9814b09610756a2a929101fa44f422485d103aa4cdc13382c122120c1448242678d124a847e741d5857e4394160411992f6194405185f900c64a4407e82670232314c2be838b071243940148fe50abe08dc0ea85d1082a05c436492a10859099e948831301fa028c2fc82670dc22d3c0b28c6092f736645c180fd25211896948810b05aa1d043a190bf0ece189417b488f8636223c87a82ab1f0a015204fc5fb12f6027c5774ae592f60c82314c1a90c51159e16b933f0e92159c175c7a505d52b8633f940a95bb03648d24ad981b252d250fc6510afa1a5432647d38fa6042c82f47a7a1ca287a252c1130f4e129250fcaf503e1238e4718421067124fe49f8a1f1a0d2b4e77c8f430432342a55fc595054e4b5a54ac1e5157d27ce2258fd08e8b1d144f9411b8032046a525c08523a9287e1e783bd1f0127de09584530a71275e1278a5692fb50744fb81df14951f0633387c10181136e3e18d2280c30184572802115ce018457284db00c22b9486d88030e864d8454a897d00c22b9486d88030e860304903810b2522287c8c989d6959708d411b89ef08d62bba54ac06115ca045454a920715cd2a56030802115c901864eb806115b22b9c0f28ba315c103161e68d2280c3018406289158b82401a062c0c5152a2b7448a8b0309fa2b9c3568ad309fe2b2c331848b095d2c0e03092e4922b2b9c18f8b02818b24540624b039d3e040248acae7122a2b4c030811314364b7c54a41018cba0b7c08087f494370c7c825491580c237aa314c4bf1605018675a82e70d5e3a1c56e89d703fe245450d8a1f016217e43318ae70c9e018457085431d9a4c5c4be8fd91596121487293dd01721e743148ad29d9b150c32e87411f961d349ee93f305c6120c25c4eb59d0e2b7457382e513ae2a5473c86cb105614149184a1b95ce286c48a82e513ae) (q (ReplayFast.packedGroup 6 0x1dd43bb86df252e0e940488ee90b02318c38f40a5809232dc0008301000e01e41ee8ee70086000c224800f17d22fac23e867d273242ec2d48c7b0c464212024c0fd000e000c224830118ba0eac6a681471a521b4436e80011d1a11f420392eb1dde091438f8ecb224a235a006c0fb299d000e000800300f232dc76f83010756051c76e800d02fe0122039c28101990126024912700073b7c0078edb000e0c041d5800307ba3b8c76e8cb7006630dc3c086d90c2638f2001cedf001e3b6c18083ab1dce3b8c00180490086013c6a68cb71d1a32942ae93b6800737ec76f800f1db60c041d580731dba30dc3bc86dd000605cc0bf8e3d1a9a00e40698fd68007051c18083ab1dba30dc3be86f9001e3b6c71e818b2186000c0528407081e21cc6a640a586020eac61b877d0f521de43b9800f1db60d8c0a38429070613444a786c1099e066c21740739dbe32dc7cc800f1db6051c0b988db0dc9003e0038001001e106418e400f8602001c76e83d9196e0eac0a38edf001e05fc006400f828e3484006c2c11a99001e7708ee30b623b8c77083010756051c0008e3d01c2001c03c8edd1bf610dc006818b05020024385879327ca50e419d8ad71d9500263bb86f30742003c86140079dc238f407080731dca002476d80511dc60c041d58147196e06640038d4d1cde34a404d81590db2067c3cd845f1dbe10d409e400781c2051c00080a5014e101c20f8edf010e10d423087970f2a43143c386131c1e001c74683f1216a097c9998ecb1196099c76c4199996e3b8471e80731dca002476d8301075605cc372809b81c2051c0168d290da21b7404792b3080e074a039cee31dc20c04000807302e6026c6fd8079196e38f41d588b92a5e1c4a04dc127013501ce71e84fd00e612c204dc4fd096101ce7708ee30a3e0c041d5800100f232dc40e818f01c2051c3cb87990e7243143888d2900e6383c3e68d4d055a3a3485a8eca80133b8c77083010756051c00083ef1dca147c21c8e3d001237ec03c8cb72992189c36c81730f361b2440f4009831e038421c851f0dc207a428484d1028e03f404d86c902da11840cc8009064e3b6204dc17302fe026c6a646e181c2051c3dd87bf0f321c4c23086e10e390fbe71e8373060200041f78dfb00f20f821f7cee11dc61494070830107561c6c36480fd0336392c1f7816c8e37062c7708ee3028e05cc7c5870d0dba3a3c372c17f1a991b860b986c98002101c20980a71a9917668a282d486030c042ec8edb1dc632dc30fc3c900c10c0676e8ee30c3e32dc364840706023b8471e8437077a25843cb90b1218a0e8400386128603051c21184191a9a0c0476f46c99dba051c000944706ce3b7c1808d4d02fe48e230fc051000201f2282c5050c2a3ba208ec05101fa04748208120823b014408e934d02b1176600090108b63149471e442b8856460c38d446780020c76224847c829305247fa4301877a0b061b2843d276234a20a3c1471c79068ea5f890a8307035c372808e828f04cc00082c1196e051c6fd813520e236ea0a3c2c1196e0004771814300f236ea09ec40b08c1026e20993a31d1d00060d18ee10306000404d830120d1000671e8ed9028e32dc07583531dc6051c65b80eb1d960cf4143818d0002353436481a31dc202ec292831d0266050c09e8dbb04f237ea18ec0830e76225c44987251079051e0c680011a9a020c36481a31dc2033c02b802d1dc6051c30986cf063a1e12000c6c903463b8406780e501ce32dc7658e3d067a063477181470002099a0a3c525028e450c309409b83463b8404d8183886e3b7204dcee3030632dc71e814703463b84292941908ce3b6c71e8183196e026c0d18ee117d22fac01780311b763a3476e87211bf612b42558daa84cf015c59d826688cf3b8c0c18cb708ce353471e814703463b8429280e71d961b244e386d50db21c443cd86e101661f3419d833d15be3b622c8c4351dbd119e71e8183196e00b4771809b0d92068c77085250c261b4436c86dd0f36119c76d85910d92068c77080cf0176326c04784611b7610d42d84467830632dc771802d0d92184c36c879b0da21b740d18ee10a4a026c05d84131d1e319c64d85d887df3b7c26884350ede0fba0c1cedd01ca3534771809b03463b842338edb03061646203840b03a5060e0d18ee1086e38f4771809b0d9225843cb879521621e1c36e91af01ca353471e8c9b1b76033c05d808f030605cc26886c088cf38f40728d4d03463b84209936512c1098e2318797216234ba0e9d4691dbd060e06780bb1936023c69885d88137068c7708ee50136147c771409b9dca3b7404d8d4d1c7a020c02e81a31dc21b2452d818303463b8421c86c903a632dc0758ecb050e0a0c76c8ec90dc21e5c3ca90b10dba098c61b8ede84c7068c77082631dde3a340e48303293d098e203841313160d9c76d41d3831e068c77084390d92033c05f81d30f2e1ee423084070816104c76f8edb1de64d5a0e9c02d0d9243143e141839dd238f402e86c903463b840c1881d0f2e1e4c0e987b70c1607a20e9c6c9038742c486541839c7a020c0d18ee10d92296a04dcedd1dca026c7728edf06ca38f40c780e71d9601740d18ee108721b2406781c31d92060c2c841c39dbe039c07281a31dc202f40e181d304be492a0e9ccb715d226c474641c386ca) (ReplayFast.packedGroup 6 0x149403e8ee107b204f2059c18d000636ec0a3817500d63a0c04781b1048a3b2c19d8d2a814f01c476c818d1dc600e476f8087000636ec14a80b31db6029c6a6803501a601ac06b800f01f7015c07d40d79dc6035c0fe8cb681af029c6a6806b000636ec06980711db20a540c68ee300723b7c0438edd00ba0eec3748ee70dba429c07e8e82814f02cc76d8ee500022fa45f580a7075618a4770844b1996348421180d6814f01c476c8295031a3b8c01c8edf010e000c6dd80a7196e015c01780d901f741ac30940a781663b6c0388ed9052a3b8c772800117d22fac76e805d014e3b842258ccb1a42108c1ec80d7862611547fe8478814f063401c8edf010e051c00080e10a4a52848d2879b001305cc0049238814b017476e40719dc63b940018001034201c422588d31d92029476d80a7196e056c02b83c901b2001c86288cb1dd2292c0c58dfb0206478a053cee50002029c4658ee8814f029477281a1000201c422588d3118e00e476f8ec90bba3b6c0008ecb014e0f748538e8d25321ccc3c491530249029e764828f00723b7c2ee8edb1dce3b741d8858327f90296038800f1dc607f406c80031b7600bc77281a1000201c422588d31d923b8c30986d10dba02946a68175011a34041228ecb053647e2052c6cf0e560684000844b11a63b2418b80391996232c4f988c7048a4ccc1408ecb04664a643ff40719dc6000c6dd81471dc214940388cb7005e506204dc1c1046101c677180031b7604f47718ee100023b944658ee90c523b7401c8edf06ca026c77383db00e1026e04d929680e301ac038409ba1621e5c731407183023532035c0031b7605d4053404b875a10dc17d86fd0f02472a01cc04b1a9a3b8c01c8ee509c6113c9ac8148807301ac7708ee3028e147c01c8e3d031e03840d987130f3601c476d80a5103901c6070851f028e063c0d987130f360f0440e4039809635341f5806b1dc200e477180031b7605cc439841f027900e665b80dd007101ae0258d4d083a112477183ff000636ec1b3813c80973b8c0018dbb1c7a05d402580a71dca138c7f9813c80970fac02580031b763b8c0a380d3031e05d429080a70366026c3878edb216246d476e404b996e034401ccee31dbe000c6dd8cb7005e051c01c95331dc100e67718cb70002112401c847d000636ec0178147080e107420c8d4d1db60f2407d81751c7900e67718cb7007211bc20c861f1db500e677180031b7632dc0178147007201ac36786f30f6e04e46fd813d0a3632dc7f984d109fa000c6dd802f028e000412d8ee71dba325403885091dd206548cb8ed88073000406b825b159232940258edd007235320a4c0031b7604f624e8eda823b000c6dd802f028e112476f92bb1db903f61228e8d049e3b2c044871f052e000416240a79dc23b7406b8ee301fa0d9c0538e3c81fb3b8c06b8ee1000636ec01a814700023b7c20580fd196e04741d5934c823b000c6dd80351dc23b7c9198edc81fb0f3c07d40d79db602ce0018dbb093a3b8a053c437000636ec01a83b50306102c76f840701ae051c2928e630f321c440d9818f145a3b92052c3ab06ce000405280a719fe3b82053c45707560e5445e40a58756000420c934d1179026e1b3804707b208ea047c0df22b100e628d8e3d0106110c02e80031b76051c000818f01a605d48d281b305021c3c64086f7032e0bf46fd400da9924484633400380063b72003c0330c25000e00380391a9a000c0068dfa8007049c01c8d4d000612c42868513057100e60038003007212c428685130d8100e601c800301363b84237808f1dc63b6c1d78007028e21a40598cb71dbe034421e92210b02141201cc0a51dbe10f40008007014e35340478edb081e00e41b08ee3075e000c28d814723961de43be87730f520e0c4a784ce814b001c052938b192902ce771808f1db60ebc003814710d232dc69486cf0eee46d444f8ee4814b001c771808f1db60ebc001851b028e472c3be87a9099e244407e8c5c81373b8c0478edb075e001c001851b086e1b2406b936508c1023e00380511f31001e00386e4801f3fdc65b4009880e107c2c88460800f000c0b9851b000e3b6c0048cb71c7a023c770800f01a2051c694809b0daa3b943888dcc811f38f40048cb700063b8c06881730a36051c0008edd077a34a436886d50dba1c440d988b9031a3b9476c844b191a231c7648d011d95003e1e78ee2801338f40078ee1000604f40008ee302e6146c0a38edd076a10dc00480791bf500260c5871d00121c2a007c0071db600041ec81490239001e09e8ee3000e37ec0b980011c7a3b741d7800f080e104c2078ee11dbe01e465b86271dca01262718620801f00e40a3800101f601e465b40078006164c0b9800f0efa001c76e400f82e6000c28d81470e221c7471e400786c20ebc01c851b028e40541d283a1186e3b842c080b3088a3b7c7748e3d1efe09146958ecb0492318c7644003828e000418083ab000e003c76d8003009205cc0528407083a353401c80fb196e01e476e8dfb02b2023c36d8a4310623b920acc007014a000c20e8d4d027b034c71e40fb9a5203448f240a5800e119c00140498006001c0008049083a029a024c0070006003c76d8301075635340248cb707ba3b9c76e8e3d01a60294746855d06c2353401c8449000211f420383830ee2)))) (q (q (ReplayFast.packedGroup 6 0x27ec29f82011536276c4dd8b2f1d160752038c111140627b44e6838f035a01c44fd85c5139a280c004828d13ea215c94889ba80e306b4038800913e901c629f8a03051e4a444e6886f10d626ec48989b900e10a3e2aa89cd13b6286414741ad835a378c4e6811113da280c14a838f911a252a14aca03035a378c4e6811113da018425d8119071e0a544f284ff24c90a566f1829513990e3e501811113da378c4e6866300c221bc43581a5035e0c7c1c789e5091605944e283310f06347c27e84e71cd62a4423b839d024e0ff46bc9275049e26ea1c7c31f0cba13fc6388d9725e64e14080845904a23c420d6c11113da018425d864f023223c4089838f035a06a44e6894b0d5e280c1d883bf13c90ec633f83b0871f0e3c03043b18dea0e562f3903c871f23c4089811111d227b21c5c4ed09a907f635681fc811f063404743878be2344a0fdc4ed03f5001e1e48006870713ac26c43638a9234721a7c4eb28590cb61a88a24863b00c42064307891629ba180c34f14e10bf61ed890885f7053c97742f987b62a0a170c4f9155907ee2f58fde800b086400241f7875623ca0c2c05303ed0446501810f129604444e6944b022a06143a08a011f961ab454e418585aa0a443a08fcb0e9a38340c29230821f043c50141858b4e13f42ff865d063e409417081fb024e16144b489fa821f04444e6810f063e05cc28d801b1402514c27e8e0d270a2d3493288250316037c3a1871d030a0b5215cc00900c1044615c8a011bc6044447842c585ca164a15cc2c5057227f418886b109ee13ac4ed89e5264e1a1c5018061194e195475e89f4858b252c27c82b9857227fc68d8a0285830de403042b991ce439407e8fc08223044c08842b1a8062662088d46319aa168c2d389e509fa13ac242811120b600247bb89fb13ea270c4ed4111890a13ac03084c323f9043e08781ad13da0cec09982e70cae37ac500410f8222043c4f2813309d60ac45188a0085630cec95a410f852a043c4a54111863e19744f68119035a12fc94384ff13ca0a544a58111266a1d9c3808fa2852b05943ab89c4851b280c0048a1913b627d4437867f063e0a544fd905b13da27642948ff106d61d3c41280df05190a560048a1913b627d4147c581063e197433f90ad0d6d031635780c4851b48c47068965204a111c0c7852c850304644c142678a8610ca12dcda51c3108ee7838a02846736645c14231898624ca040d35f010250ec2b141fd8d5e25420f4cb6106362aea0e9c113120500262e38008838329f43e593d2837351dc8338276836704d42af419f92a629fc24841999e9a3d241de8cd6832b152c2be41839626335a0acc651259105264df89f903be2932053c8ed014d051e1958966827b1a8c31b8306827313e4557412b861609fc52f80a1046e00a2092c3390c59003e074800e823b02a44e4410389ca3f2207ec65121cd03ee22b89e281c30be403140d799c6086479540b3a8b6338a056c1770e29029e47d81df11dd029605380a5015a27d453f8a48815b029c05289b911b9029e01080a58586291c0f8897d05d23a6a039d3f1167901c69e187430ece1d043a6832d12ca2cb4a04927525e6409499a82930562064c223851d016d01ae6d98dc7043e31ba01cc14d029e2a9a00ac12d02a900263f8867d0cc61abc00a8009271d0056331867d0fe21a6400a803900d612c49cc84b50aee42341c580a91d323692035c67d0fe21a6400a814d00d6011484380bb026101ae2bf8579071e314a01cc043029e048200ac7f10d261a64331867d28c600e48f084b10af200540a592b0802b518c33187f10d321a4c00a803987ca0e3c1c583e70ca2112c23e8da9070e314c25581cd0af100561f383e507160e3c3f891e122e612c4846848b24f63a648e3400d998233d46874009825a0b9a001c1cb058d000671e8147000200540c780031dc201ac07085231a9a002476d800d080e48e40b981b300721c3a006c00d0073000c7708edd00720ed4771403980723b7c1b290b10006219c770400d80060054770852301c200e476f879708c90026004800300d6353400a8ee10a4600e476f8147001a237a004cedd0756000c0358d4d002a3b8429180e1031e00e476f814700020d940388edb1dc6219c3be90b10e221e5c0048f8a80e300e476f8365002a000c770852301c210fc20484610f2e42c4433400f884a115493d40039dc6052400a818f000636ec0a3807100e637ec17f86f70df21c3c36a800f050202b40d8833b1fee32dc05286fa801f00540398dfb000636ec07a800f075600e476f843f031e021c0a3907b06ee03647659381196d01ce0388ff7196e065c77180d900ae00e476f8015087e063c04381470002148408e807315b9029615691ef1d95003e7718071002a063c0018dbb0a42003c0178613218e3c3a038c0031b7605cc0ba8d211a99005601c8edf002a10f476e4015802a18f4771801503fa32dc0388ff71db501c67718015075e3b7200ac0a71dd201c476c818d1dc63b9401c8edf010e000c6dd8001014a32dc01780d9002a03ea052c0a71dd201c476c8ee50002035c05280b3002b0a340cd801481af3b9407080df1dc23b2c0cd812a81673b940538ee908a601c476c818d1dc600e476f8087000636ec0a380010dd21e1436e870b01663534020819b019a0a74765833d0372) (ReplayFast.packedGroup 6 0x193c33188d9116a058404e8087010a39f427f87b11e321f9412f8305046e36e45328c5306d20fca1bfc0a310620dfa1e3c83109ca45ca1bfc085117622a4279837f119e222c2f5925086ff0594186c90d08050906189864f21ca1a8c08c8254804b009418990e50d5a0f1a087d2a1254605c2012c6ad010e020c042810f04822e345ff86c5004a14e2087c35d0d5a043c9308255061a329c1bf430d821e498412a84f711521ab432788c510da22041e6888a821f0c34a2984fd010a043c43c887711061974878410f810a043c4428891162e21921e6c085021f40fc0ef810e878f193c9308e8b04aa0dfe27b88a886bb003c46a435589ea13cc42a43538b1226da1a2c93f00c10c060ff8b38840f441c13f41d3868a01820b5c481058d0496029804507c104765039339003a50ba08dc11d060205ac08d83d505ca15b400794772336462c0e991c9040e206c6b280bd0176061c20b88e307b204943a28832840f0b948cd83d506a6213c8498431003225e20e9d19b28761584662835c823b0f542b69477233609d400782e512220c040b5811b03a60064103908700fe02ec427811d082e25bc09241d3801e15b41ea82e5023651dc8cd82751222074c0b5909306aa1ac40d1412591c604946e38dcf1b66093c47c431997422e9435141d39b9e443c0e94301841a083c00c947482d70c0400c8023210e02ec0b5430187aa0b94849835282370f54172835304520c4408d909285cb003c17642cb9b5e47ea158c1c718a908c6a3b8c8b04ed08a608f820ba3362722007c00f022107060f285ad107104de0f281df144d04861088e61054a3a4a007c00f25be0b943318137164a048424591c7159904dea01938e82432c9407fc48b1f9103161e7806080d30ef4030406789ee07942f7837f0acd003e00786af0cc619e42e0919906224b7c172864f018a168c3d185110a26019c23d87a701de03a410590f7038217f2033c5a30a264b7c18882e51636018435786630cf2169c3278c6903e203fc03482b100ce09e411881e51111031635786630cf217048cc85a706224b7c172864f018a018407f80690986019e58d90e500ce3a2c0f88a4903be32ba07fc933078e3a9c4ae40c58d5e466403086630cf2170496f82e508ee0e4c06280ff143a246a07fd19908ee198c33c85c100c213241c98a1d1602079481b84a4818b24ac598878d09860794252400f801e4b7c17280c501fe018449b8b0509860de408984f727c503fe06286af0cc619e42d392df05ca4a0449b8b49146a0794089933f125d031635786630cf2169c06292811692423c5aa40c58d5e198c33c80c50b99019e58d90e51d1607c44dc8cae801f003c03340c586221abc8728ca680cf198c25a92df05ca500a007c067026e03142c0822925be1abc33186790b9a0c443218ca70916123c325864705ca193c007934101fe134c0908b67003205c4163830109b6357462b86c700c1003e35785810452198c33c85cd0622190c653848b091e3eb400785a2812b0a94165400f8a220c443d19261286e11ec04a800e84531abc8928940826f160435786630cf21734094d0e52235031696f82e5120201842c0806925be0b9435786630cf2173418884c30226439465381290b461e8c2888cf7018a0f34416847b01d2507c1528848825311dc65a831880cf4b7c17286af0c9e0cec094932f0b4e19d42e381f1026e292448081ff022614fc4dc806705ae21b43a08a8b027f197c3a693dd05c6120c09384b4826f4b7c33a85a705ca193c0ef85810cbe07fc8c98ea30e8e1d243e887290f4a323c91b822912660aac03290e5026e04fc4518807120d070684f827482534b7c17286af0c9e0cec99785a70b8e0ffc02a82450b02019c5d3894321520702033c1ff0cbe079429f8113279e0b5c7d787270e9e1f643a3805700ce089c17182df14fa163c3e88287025211142de88a921390ffe96f82e51266044c5a98b4b0c064c843ec42b1a5be0b943d1865305610fc664492b0833306643bf43ef91960d621ecc2ed11c637420dac1b511fa087c10c8dac877f328408843b19bfe162470e43a9855e29021cec39d075238ec1108e448753085c1098e58873b38bc716821b1c710e3e979831f270a084c08043199a164d046f242f3822646a2175cb27166d0b6685582d4852b14fc9df81e50b5a4c6a147c4f9022a06a60f282d90d7a0bac3a4417995d2044610081ad129604444f68179035223c46f1828d9402092e24d807082f301c408582d500e2042c0d6894b022227b427a81788403280c08889ed00e2042c0d6894b27da27320d6c1ad13fa40c4501867f02222764522807083ab06b408889d900e2042c342936b207906b610088f1022227b40d6807102160b543a5880d1fd6280432784f103aa27142f089e50d0e3a2c4dd8741217e27f41d48a02840304444f68071021606b42658a010232271434282d50e821d0c85f87671bc6273418c83fd05e640f419f824b137507560d689c50d0a01c408586af139a0ff47e0903c835b01c4085811113da06b44e68a0305aa0c7c3a08fcb28823f1a0d6c111064a0c343449077035901c60888071035b280485286590cda200c3d6875913da34544a58a0321b227940b287fb138901c60388de3035a01c43578a030c9e044408c89ed11e2044c25f80090fe246644fa8bad0b4e)) (q (ReplayFast.packedGroup 6 0x1bb4176893b16e20d5c5e291eb02762ee2252c13d057a194432785d31fd2018423386330c5e12920b6c13d057a119c32886330c5e193c010816d00c2174c252c5a10c2e4344696899e82db04f4233869f0d2e193c31a816d0dda0bb48e8835682db04f415f8093057a19443278c7f02da0bb44938c1c82db04f4252891114d24d3c2338635262a0d54096947700c605b2252c46703b6419446e849b8c66169c7cf4491827a1244049865116a512463278b6086ab04f423386330c5e18d43768354853718d498a814b29cd04f609e84910d3a1a7c23386330c6a0a6c8be8257241a382c90c413d99fa119c32782e9182618cc34f86310d2e1a7400d8a63027a51dc895920c8923442c32782e90ca207c45ea89af23ea052418f8c12891f101c64d44678ca2193c2e586510c9e16a4233864f0c2a13a46274481969618045a944678042185462784670ca210845a444678ca2119c300847988422d4a233c65108422d2a232c97d173510c63e38691104a10c21b5c5f1275d03de348874b0f8e20943a7865b0a7e1b3491882d5063e49ac1b58ae101ee182c304813506ed11860f2939c88bf046420241298d6204a222cc2c31d350a061408990885310a450542958ab21a2c14a43b18762389a129cd5504a635146af445583fe0442039c4bd00e510be21c81df085d114e4ac84c102710fa656783e8889f046401092f50fd909a61348910887f0c444c942a980ee0bb214ec29d055110e62f68a98886b199c6fc4161908a0582219c19307fd10c69188e0d088e0c7c3b6874b0d960cfc1a082d3204a037c0c7840884973e3c2908e70801b092c00643d9831a0a1c047871107b110be09c8956885317b4544441fa1ca03f20a8c65102a1009601286be863b009418e441d804a4692207c025281d0ade01282b6816f009405b440d804a53fa139c02504e5102e0129128881300942964377804a0dda201c0250ddd0ffe012907a87e7009437843d9804a45821eac0250dd10f3e0128784879b009435d43c7804a3f721bfcf550ae63aa21b7ca6714f108c6643823086d3003c2e5435d8a42391a1aaca691956486219ac48b15550c367cf8fa70aa10bde6678aa484c304fc3a0425f822a25da12ac249049e3a5a126c255049a093c5fc425597a209245e942539aaa1c5c1268e9a8497092c10c82251df9092e5368f4684830dbc2d241d59ec607540768f6d1ee208061da806083ab3d8c9a68f591ee205f61d7806082f70eb4030416f840e363a0b0ccc31a061624688415f84c22142087cd19018103ee22589e6813b130c03040838bf2504c07e4025804a020c19d801a810b27848bb8ac48107009404186590cd600840124083913a020c01280931189020e40187430e02009404188812326092a041c02501060b4c0ed80c1003a05f442d402586ba2274042802511010216042835d0401021e82790f4810b020c04282af03be094a012c09d004a021c04180fb116e218491f87b50e1205f207dc0fb11762354356815f013a021c04281610fd21f9c3b087b302de043c0bd84ef24a905ee04e88d50c9e0d740438085112a22bc9368f97110e13ec5c288a4821f17e446a86ad02c21fa43b0864f06ba480c087416f810e22c42778ec309b105866dc88cf11aa021c042906d1c52232207dc15f06ba0274043808301f622dc45081ab090a05ea07dc08701f6491437f90351cfa22d404ec16f013a23541ae88a103aa22fc356816083ab4914381902d289505860b0809d11220c2c0b788d50c9e43949308b8504aa13ec455416f804a02744304161813a009443080831ad21d7c383817c82bf009442d409d813a233a087c085111649b444e409d821e02746b4888a821f027404380850eba1f94938906d1192222c46288d5010a17e4a3c81db207d027607d809d119e0c2c08788a911aa057c01290e5010e021442d84fb1f2e4c74462415f8d5a22ea087c67f004a0d54454885b0bd6499c92240fb86ba227204ec35d113a122c0b4810f09fa2354872830b0bf6498408c8025010e021442d88bb119e24f404e81ab0e123e5c3e488c501f614aa087c8d521ca0c2c2fd926102d2139c1fc809d91aa0094043808510b622ec467893d09ea1c147cb87e5118a41b40e58240804b23541ae8025021e0274163410f813a2204445810f11b2227404282f70eb21d9c74a81d4821f043c18f83231109043e04e88831122021492f8874813b02740438083021e05840428d5b284e097c6ba410f821e05841988083013a02140b0825f1aad043e0b0815f021d05860af809d061a0cd40ae8c6b061a058418191f5266d05862408161013a057c186864f192e05bc89e8aef00a23a620b7c335083224340b74335864a021c0418085085a356c11b823502ba20648688ae51aea362c7fd8334861b02740418087061a02146ad8237103235d446c831f11390c360af882906190cd65a38d8882bf05940af425f84be22720afc89d013a021c041808502be0f1c6ad83351aea097e46c831b111509061b188c8813b0dfc04e8165113a222c46c808524da1d844158a532425027604e88bb010e021444e88d9111622d4423926c813b0274051808702ba058412084fd0a32114c45d88a904be236446788b50bd61e3ca0380611192171430b425f8aa2314c4648bbd11b2021ca0388ce84830dfc12086931176) (q (ReplayFast.packedGroup 6 0x1c0538b6f000a2dac110806f0536169c34b81f701d252dc665847d019a05cc122851b16d214dc0db81a116e507de05a806f16ee00145b580a716de0eac00386510c9e2d8c06a817323021b7c858817f290903565b580a716de2d8c127869d0d3e09fc328917b0c9e530c488895b16c902d60378b7706ca0a6c0028b6b014e2dbc01f83ab000e101c2118b631dde1b7c8589297290a2e042c082a70c3101be1aa800680db52f4003403f800e169c32886330c5e193c09e400783ee0014328864f000e312c5f083af0b95001e10481f7000a0adc19a83d7007e001c1d5806f0d9e1ddc84482b50756029c0368c0717ce30141b08215016901b61d5821f29a603546398bec800f00140fb800704120adc19a83d7007e01b40e7909280df029c3098bc306922f02036c3ab00de1b3c03683ab0c26029c5e18349843e2132037c0a70d3e1a7413b83d707561ddc15a806f17f631cc5fe42b587562f6c6398bd880df1ddc1d580a700de301c6398c0480df0eac328864f043e036c141824700de1b5c39f82b50676029219ac3ab014e303c5f283e5187a087c06d803100de1b3c3bb94851e26310215bc20903ee0eac00280a70d3e1a5c34e82b7181e2f941f28c3d043e036c018877b101e08b4620805106690ade2c094e2853718bc31a844b095d0826003864f0ca22dfc2e5863525ba4c548828b7083ef0014328864f0ba62dfc5f281f7189503560538c0729a62fba003c0070b02001406a83ab04122dac5f28bdb07ae00fc5ec834900db029c5e980db0c9e01b409982ed17a9082606a83ab000e1604053820916de2dfc5b98b7707ae01745ba8361056e084c14d8b6c856f082406a8b7f07ae2dd40038b77014e2dbc1d58581056e2db4a8594d2856f2ddc1eb8b7506c201745b983ab0b020a6e2ca8b81088a0e8c85880a716de0ef415b8b68841303541d580a70ca21a7c34b864f006208246038c23043e036c03786d70e7e0d6414d8bc8841303541d283d7041230a21d2c031000e03541d783ab0b02029c1f283a5180a087c06d806f0d9e1ddc84494d317da16548658c32874b00c41d58581014e0d841d283cb042a2f9c2ca8c11088a0e8c3c086d907910f2e01883ab0b02029c1e586cf0eee42241d180b5088a2f9c2ca8c1087970eac05383c98c262f0a1d2c36100620eac2c0821f01b601bc367877707490ebe1d58581014e312c5be8c0d18720f5c018821f01b630b403783610d9e1ddc84483a3088a31342ca8bf5016b06fc05a40d5800a1944327806107961eac0308005014e19440fb8b6f16e62ddc143805d075e2dd41c984190846101c5bc8b63087a00dc06a824f0e460ef60c68b6883ef018405386510d3e193c34e83c9077a30ac60383930846087c203827f1722093c398813303ed0f2e5b58bdb077a2f82193c77b04590a7e10f83f51ddd034605380db01a22e3a003c0a729c6303c5bf800517ca087c06d8c29053e30bc01f86510d3e1a5c3278bcd06b2001c36b873f0537462412280a4800f01bc0038326807f0a6c5ba803f16d50a7e328864f053e0f5c2e4429f800a2f946148c3d04132dfc01880a7181e087c14386510d3e1a5c34e8bcd031a082421e8c4129820d9c20c8b970af60a7c116420996fe029c60780db0796102a002c20900090f2e1de8c4a843b029c10e821b16dd0d5e2d383e48653161c5ab417f8b0216a2002c32902fe00141f241b9814e194434f869d024f071ca3b80339fc207c2002c6510c9e18d42e58005024e4c52002c64f0ca200cc2e5858103e2091464480a70c6618bc34f86970d3a06e41f894ab246a31741ab81330b4a2ed410381c9266e2edc5d9844d000a03a423e8537067a232c5dd41b98c9e194401985cb0b0207c412280a70d3e1a5c34e83cb173e0ba4176833b02660d6400281b917390f2e327803305da193c32880330b961604099865103e20914053869f0d2e193c34e82e906760d640dc877b17ea0014606417f82fe2df21abc65102960fc20bfc651191207c4053869f0d3a1dec5b2923518ba05fc1034329a9b601841aa8b7f06520c9a1aac6510c9e3fa219ac65106ce10641cd403380663054104c053014e194434f869d03e22bdc912839b0846081a019c0a70ca2193c6018b7100660cd460f85d30b960eac2c08c17183a082400091f106931b3c3bb8c728413029c60180db0d3e1a5c34e8abf0412308418c8445028a488219ac0a718060894088432987a60f246174327985a0f2c625429b806600c45ec4209809e53aa0b6cbbf17ea0b6c612413d8b4216a209dc1e72999029e2338633027644948a080a71c225364a7d40a7814e04cc328813b03e2124409e84670c9e18d4104827912fa2bb432a90db100205b47e583ab243216bc27e811913661fd441a84bd21ba409c1938329087630e44208b7c84f30a6c5ea420988ce194432785a71fd2126c83a83e682db194432780610ba63fa42608c4a814f194409d81f10c9e0bb45ea897d014e131460e413b827a119c34f864f057e04ec0a082ed045250520a0c635262a0534a76413b894a04f415e84670ca218bc34f864f0d3a18d41ab80c902764c541aa921927420cd4104825711860d248b880a3238d04ee1ab80c902da193c176893b16e22f1434f86970d3a050409d831904f22ee21abc16d027a0afc15e84670d3e1a5c327863514d2) (ReplayFast.packedGroup 6 0x13c2324081800a01dc019814d014e1a7c34b864f07de2a9a01cc03929ae00cc00280a70d3e1a5c32782a91196537a01cc03929ae13f42ff865100c21dec04086b90b69020601c877b000a029c328864f181a312c2e78181126a16042ca8b9517c226dc5fa40398066001401c80610102053c2608baa8103001434e85bf0102244201cd4d709fa00cc2ff80050d3e1a5c34e8039009e2eac0448021045a23fc1ee853b121d0226019800500df05344754039a9ae00cc00280a70d3e1a5c32794a706b200e4002869f0415013e002814f023d00ce019804f00da01bc0028077183e194432781410b5101be60e864f034501b6002862f0c6a01b425a90a3282901b600283db182a3074317869f0d2e1a7431a849d22d60c62027c033000a013c60b8c1900c201b41d68c1480db0014328869d008e0e4c1cc8367030210b2027c0ed13a500fe17f9229193500ce5e380050ca218cc317864f005e0f7460f813d005e0a9ca6388c0805f194432785d30c9e1944806400787820182002c64f051a00bc0198581000e001405386510d3e193c34e803f03e209ec027806d16f62db410e8b7f0ba601bc1b983e080df0eac3288af716ea5304a708b7716fa2de4203948521621e5c4b08b6880db1a74053869f0ca207c47f0801904f62bdc644864f12fe089410c8bf317ee174c036813307e22e740a28bf480db0eac2c0806d17da532436787771f222fba036c651298253845f78bf1014644cc091878100de2e72027c02f0d3a029c34f8651000e00fc0f88fe1003209ec57b8c8900661604002864f18162dbc5f38c0312fe087460785d3075601b46028c07298253846068c090146013c89981230f022e7c037c6d9139d01b62c080a70c9e301c21b94572441013e0538651026605141f88b9e805f0014053865100da07c40e49101048a4894029804f005e302c5b78b8f180a2e7c20983c525d60514606402f805e01b40e4922500a600ac32881f1048a440400380050c9e01bc112821917e62e2c5f68bf723f6104c6418bee80df00140369101005e07249128053005619440f88245000e193c5bd8b6d16c62dd410e91fb08262dfc6418b7680db193c003828d007f00fc0368b6b04322f3a036c21f066500fe0538b6f17a608545f34033800e029c328864f0b9616a45bf8c0f17ee08641464007814e194434f864f0d3a001c2e585a904222dfc607803f00662f9413b821f137500ce05386510d3e1a740e38032807f194412281f1014e303c5f282471801001e328800703e200fc5b58111009b26e44af403f800e013432881f10c9e044410f8bd504f20bb2003c007000a029c328869f0c9e1a7401f8b7f0ba601bc1f0403f809a00fc088821f03722f6a01fc04d000e160400280a70d3e1a740448595188e267c03083e3007e09fc5f294c100620d240368c408113001432886330c5e193c2cd85d307c2029c34f869d00df00fc824406da2aa44ca026c007000a029c34f869d181e302c603804d2092029c0028581000e2dbc6078c070b2a3044605806d171e01345e986510c9e25f4488840700de022460294c1181244cc41d877917f2426c04d408981ba3e44858879708c501be00280a718162dbc60383b900c20f8460694c118120d940ef83ca80db029c6078c0b01ba01345e980310772194434f864f0d3a022413f897d1222101c0369477049901b604881c30dbd013605386510c9e00fca7582b103e230140158b8f048a0b2a003c0a70ca21a7c34e8127014e001c5b7864f17a6088c146403f80a653aa003c007044a00ba003c0a70ca21a7c34e81110442049c5b5400580de00141ab8006805f193c1464005800a00bc026803f187d01360538c0d17c21a7c34e94c1083209fc5ca8911036d00fe0178b7d014e30340028be1006230e40038d170b0201b2017c0a7016a013401780d501b22f0a017c00501a2001c2d3806f296e1944045917b009a02d401f81a1075600bc018834902761b5438893a702e603a4841813317921b4c45c8c2313e630ea017c0db02e603a402b81a107562f6c21e813b005e2e6c8418133178238041ec86d517ae1c444f988b917c50346045804d016a0014003806f01a203540bf8bdb171200b409d417f8d3a029c34f827f0ca245ec1d5864f00620d2436886dd02762e44127918102e6530c488895b175104ee328864f02fe345a06ac005000e029c328864f180e2f4c111803102fe48ba045c04d016a0014003806f007e06841d580a7080e11a421180d10116301c5e982231045022e068822501162f6c5c4802d101d022e01883490da21b747778b911a2e16042c186191731013605a806f07560014053804d080e10642118bdd18120a7c5c9404d816a0014003806f007e06841d585a7014e194404580e9296e53040268173186a2f74604839b00620d241af86cf0daa1ddc388823d1886113423e80cd0a3606247878bca811719448bd80b5000a001c03783ab014e1a7c327869d04fe0354a61891101162f4c5cf813b12b5022e00289110d3a029c34f827f0ca2193c045897d1711022e0038225000a2444327808a836f193c4eb40d581a2029c0b980d517ba30245c9822123ee43e48c040d58ca21a7c1b3857b030d02d60028007007e0684328869f016a2de41b394c1083215ec0c380d48343169c319862f054e166ca5e40b5816a))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc7f286430c7219043228a1f069a1e8a01dc6590cd220243ed88030fc2433409c89a7134626ac42c88dd0522150c1a186010b1a46b401d810d0d56162c3aa81bf090e12141e68de700261cbc2f6822f0bc901be02580c100c2130433385f725560dcc01087c1072201bc052866f10061e7c0538119094212a424180610d02130433788030eb2012c2a4845f027226ac2eb8665195a1042053c021098219bc40187430036107c088919308a5029601084c1014d01be01080a500de029e09c89a6814b012c052804b0182199c2e8801b061e17dc03084c100424aac375820d0b6e190408880a704fe4e0454340a7861e06046508ca506a24c72052c0050042196433588030e861a0400d80c10bee10e43e38119033e1b9c7e94093888e1072048c0df078d012e00d806109821964049804b11ca19b2040c8030f5a4362025c04b0102199c7f490e5000a202c18882910216061c0488fe5084a1e8a048c67f089d0206576804b809602440308093010227a42dd82808103024c68a899c80970244049806100962cd44fc8fc510061d0c65f806113f22cd42dd84c70cb224440ed89728097024404986670102244402582ed099a16fc030839308ee43aa025c09101020e4c33380611fd211dc2e9804b07850206002806102e6091419d86670bf6028c0528133252213040408fe90ba6439474580a71de20d2c0a5933728ee0eda053cce11ade39940168821015d029604880930cce13347f485d30869024604880550042029486d88030e8602d405b810b014d02de002868900aa1ac4187818704e2244205ac0910042029402a86b1061e02d408581871be209a46918317094e4f9c27e8a74816b024401080a521b6200c3a18055014f388c16b4055800a1ac402a40a581262d4a048c0930042024432c89a12171024601086b10126022c03690db10061d0c3ac87fb12c5022e0108ac28097199c040806f02660604a4481d5029a012a040c14f1fd2174c0ea406f89820182025c33b1b2238ac6f68e89006a05d4069818b015e06c4122870d15da1b74247403d800a19340e682cf05a204140ab40398072003c0254039954a012c01e8b2b00de00e404080910116046418f813302e6146ca2989ad09fa0b4c9df9265270a2d3408080df0e3a41fca6940918102012c01e8b2b063e197429f808b0232514c4d684fd05aa125462f408b8d5a0462040c03d165601ec048803c80f719fc03d403d963a012c15c8b2b163a020408c80a500960c7c0378133067600e40b983ab097606b46cd8a37003a0e1457884770b560de401e8a1d1f0e4f8c56f9093021a4d3477c808b1a16086419f40a5962a0206025833b0072514c04084fd05ee4e12040d0e5017101be040806f1655020602586ad124a0204595409b863e24b2040c9ad24c500f6a1984f3007901c66cd811080df046418f806f00e202043a78767104a49ac812833f0682383414285010a420ddc07c80f52609020618f867f007205cc3a187c705a60b54040810b021a022c19f825111ee4a4448c85eb1245022e0d781a50ed21d943b587511f961f14935902524623834559852705260ffa040c2d5021a0b4c01d81db0bce210c18f865d0096499412e83410a0624c43b4875124d600942438def0aae151448f9479124101c60898a1a80df0c7c456891d24c6044c3a087430bb23f2c3b392311c1a0cfc1a08293031e111c06f80b6809f111c219404b9652006c594809316522cac01090db10061d0c58e835b00722ca400e80c103b62cac010932a807300e4594806f0d5a02040258b2b063e19744c78f89009e26b416a807102ee0972038c2d505a6042c1098070809f2cac03786ad01023b0c9c2404b8096013c17b8aa5165628dc7588110809700e4037804b0d5a2ca2025c0050096179c901404b809e2a94025808b163a02462f48b228117464453b8111158e2c7a044c37b00c102060278aa480f703dc218406f962a2cac4c7804f111a2a92036c0051709013e007804b965200e64c7802104bd00ce3b187bd07e6100c02d82dc805f063c1e3400591d600bc0028039006605340364033800a18cc01980390c5e193c32880a70d3a172c2d2856d0d3e466c13f811b014900e601c8033000a194434f86970c9e1a74025822927d216a4193404b8066001432886330c5e193c0a68c1f0b3616a2017c6510c9e536c7f4802f000a012c03d80390d3e1a5c34e8326809700cc03080390ca2193ca6d93e901e630f41da8c46807300cc05380050ca218cc317869f0c9e1a7401c85cb022216942b68be128ee077c0f28277149100e63278c4b0ca216a401980a7181a312c00286330c5e16742b68be104420442019c0050d3a1a7c01980390ca207c402292250c6a029c10390c90c5e12cc00280330d3a1a7c01c865103e2011491281c9137a053c040804e807301bc3bd8089007201bc0278033000a029c328869f0c9e1a745f08c4b07ba0f6c6228c39185a25f413f827701ca466c86482a302662efc07a804b1892232c0b685952099022601c80a70ca21a7c327869d0b4e022c5f08089209225f2045c77b00dd02265fa8c4b0c6618bc3278c390b420ca2037c0050d3e0224114869d014e1a7c037827f00721944327846480df02248cd8004809f0014019806f007200cc00280a70ca21a7c327869d0b7e4d7c58d827f0672) (ReplayFast.packedGroup 6 0x9be1d583a084db0eac1d34061873e0182135c37500c109a622e806084cb0ecc030425f8772018212dc3bb00c109562d9806084a316e4030424d86fa0182124c4bb00c108f6268851884731344200417189a205c201cc3f70071059e0b38038845b139401c422987f600e2112c3f90071088e2878038843b145401c42198a2e00e210ac50d007105a60b480388417122c01c41b38d0e00e2069c0d30365009602c8024833f1a240cf417f84de05fa104c0db063907de34282f483e7150c32d867f04ce12143f787e283bf077c0f98d59048e35820f9c25515fd07a627c80a882db2bdc644816d016e0b420efce971a8e092474e41d58302214c58d41cd88b60182002c00516a1070e002893a837f00140f441b9800a2d5a0dbc005283906be0028fba832b001426e4177800a28e20b7c0051611059600288f482c7001419c4161800a13a20afc00513a9053e0028a628253001459f411d800a50ba087c005140d037600288d081a3001455d40c1800a2c32055c005130d02a600289a8812b00145a14093800a2d82046c0051621022e0028a8c810b001499c4083800a1f3c9c18b508103001408e4073800a2d6a037c00514ad019e88a89f70c3501962fb83890329017e0b1803880ab12045a4404b81be0a24049403b81361484979402d81be0f62010c181200605ba00dca4f055e2ad2002c04b000a008400d806e80431524042810e800b001408c802100762a2c02a802d20de1fb2016c08b080e0014025802100590156045840700760014025802102220154016c01d19a2200c3a1802c80ab0084668880910021f6c3a6805f14a201547028a5880bf2a2c32c81190042017c54490e31d4250d202fc1190bda1fb202ac603141900ee02580550076007402f403b809600ec02fc0c10037076c00d403b8042001466888030e86101c016c021007612f40164055800a00840888cd110061d0c16381190042017c3e38073085e015202fc7430cfe020a00dc02111b9001600d804b000a017c03294350222019c04088030e861f1c041c68123262952040c02119a1019e010806710063342033c68d286a52744d5401b80ce012c343801b01fa030483083070035019e02580c103b6017c01c8ae300ce006c0158989161e017c5478fee80cf019c02580c10cce006c3588311010602042b890e5015d020e18886b1015250dc041814f0b25020e1768a208103019c02580c1003643940a285750622443435887a30b4626d493d83df286e165c0cd87f7035e105c0e9406780be00e44c48a2f15c6101202fc06500be008486d88030e8604448c98ad480cb012c20f801a80bf022c02580058bee001400d404b88f2012c01090db10061084453404b8036012c02f802b0d624c9c576405f8842008423c811100ca00e402f8165150101962108b31004211e404090da80bf108459883231d4243b45a481b70071015603993cc8093139c01c403793022632016d44b132900ae20f802d001e00ac176887e805b00b42c985a30a260cb2016c00f00aa00ac18886b102ee24441c98b1b12763fa42e9805f28060f42015c2c5005604a402a802d0063012c02f402d825200ac02a83930d620b14099851b048a0c440b9833b1fd2174c73d8c3101560374387870d218a1b7401894371b06034c0468037005a3aec17d8cf8806330c40c080d104de33e475d836d1e6d00ae20f82c50f4616bc01580210062047422b8b5116b62c3408884f703ca019c3e98e208063169c1b98083006100ae3d185af0d620c440158373009217e407e84990542190c32086450c42287c1b894610395012601587a30b5e11b423a82c50062244457b90e50622443435880dd01a2057c13583091a46335421f403194722d42015c6b10b5e168c3d183ab0266146c122831102e60cec0e180ab0e1e42c4862809500ca439440b8ad91b8a037407e802b006201244cb839b004e2bdc4598d4b04de3412024c3ab02660cec0df83690b02012475b80d11af50126a4280491d7203446be409582e604cc28d833b038602ac38790b10b46164c3d184750b5e0eac358809521ca06e40df80fd06d216046789485141233ca04ac3ab0d623fdc78989971a063424a428581012a18540b041c38b261e8c23a86b10a3605cc19d81c3039a3fdc4cb8c9e839b06e464c41c38d6216bc1d58133048a0c440b9833b21ca205c06e80fd039a34ec068826f04ca38c472881c31c9107360b98245075604cc40b85f3132e0e6c6a18af704de099471c8e591c9a070e1418af2837f091473d8cf9102e2b646c1803101a23aea0dcc133234201d40a690051bba386c73d82ff21de02aa0dbc48b2432403c98a41b18cfe007c2ed86a6835f009c05e8238810f021ca0841ad8bf603720d2ccbb0071068e4aa82af12e906862a783e100c1038616981db01c10016002914a833f001412d417f800a09b20bbc0050f4d05b6002855282af00147814145800a3f920a0c005192d04f60028c92827700141a34139800a1b9a093c00503e5046e0028ada822700149aa4105800a496a07bc00526a503ce0028ef081bb001480e40d9800a417206ac00525b103460028270816f00140e640b5800a3ff2057c0050d45029e002864c814b059401c406f80960304037801d004201840528119058e130433788031516379ca1a896b08510296002801b0182)) (q (ReplayFast.packedGroup 6 0x1bc00882d50e8242fc0ae402b802e001400a86b10022168c10a8db1264e022200bc02b048a030427b8043012619fc3488761002e02343fd808a802f010c00b402b818213dc02180930cfe00e200ac04100560052020c02b0081018e04180628057019401580dc80cb053c03280d100e201ba032c14f0116010c0a380c109ee07da028c1ff0d51010e042810f023a010c040801580a200540454051815206fc3ad4043823a024c87281ad010206bc19d80a90bce197402885492392199402181512896106c3a08373049a1d3495585991b9e0bb407981331b96054c63b82bb14650146039809321ca06b404a80b1010202a42f3861502be06e40888231289607fc3a08fcb27e60d7477f40438492025201cc715205a01bc8c9811080633f840e38a5e803f059c00a802b0616007c15e8235231604a40428016803f007c01c80150062082c02180490606088c13a80cd01d21e8a021c0150d6200ac1f5804304ea05a472588990a71010e00a868901fa01cc0028011045649a49204039802a1a2407e80fb0d6229a4111853900ce11b422485d324920122018c6b126f5007e00f8043007204a404280308087010c00f801500560c2c1828a5f020e0d62021c015003e192c15f8a690452066c02440398bf60c2c16780a1060a09f200fc015005607a41858689012619fc03980a9012a010c0028039010a1fac5ef87e5104a4b3c00f81b8807317e4185868900ca4c74028813b14d2259c01c823704b205a449c920e80a305a40954043805602a4039867f0bd22a54088401f8416056200ac015021e00ac0f4800501a201ec04940158d120c2c98e86b302ee0ba408f8177003e005402180510faa11bc042405181ba02c434485e7015e00ac07f808508e202ac05a8050815704b42584051805652340248225005208dc74991f514be07ac087404381ba04a4018c02b002f07a497880a8802b037401580b109fa08543418485002a01cc7f180510a62005a00ac08501ba144c00f802b023e11c47cc8014803f0374015811f025e00c400a8042802f12147f1868303d21c5400f87a107d6030400b8373035e0d3a028c02b03d21a2498e806d021e02ac81e4015842a0054a46404380620374015811f025e05dc0f480430416058c024812d07d605bc0ab822b00a201cc01c8085243205142f14157841601241f580dd005607a405886891d262b7c8fa921902c201cc9668005263a17e452f884b044a072a021c0dd0056047c0978485008604b4a4640b58c9605ba028c2350a6a056c2358aa080871a0c06e802b0d124024a2f948d02ae06e40398543035e4672018c03101ba00ac7cc804300a20682018c11f025e411c08580dd0056047c0f480b1025a533c62e8129016a14dc34c827d046a11ac8f0808518ca00c48d440b581ba00ac0f480b10d120e5405a4163842a12c2097c7d5025e411a08fc0dd005605dc0b1811f05de070c6e78da3280636520bbc0dd00e61a2407e8005002206b42d184fd042a05dc1a7879d03be030206ec04101ba018c16380a500e61a042fb8699010213ac3fe87b30a6e13f41c580c083bf40d41c54041835e07a409480408157045405541c18cba09720cacd5d18ae01a40ef4165953e17ac55c415da96601ca0a2c5430371018e344815d028a018a0aec0d1011a024c18f8d9b0519037604980a5011a001433f85f11445020e34c802b01050236015806e80c70b1c015c07302ca00ac031902b02ba47d499b80dd000a17a4052809301a20304276807a80c7018c749822b046a03740028165014a043c242807302ba2d0427585410bc60fac060846b0641018e052848501ba0294002806300e617a434184eb0e29018e06e8305014a001481680730a820b4c5a081db00c637bc046416f8c7e12ba0b2c0a5012a0374002809300e6150427f867f0cba121481787f281bb007405280dd012601cc0b281b902c207cc0604165818201cc1f685c3032a05bc27f809481bb02940b280730d02007404081730a3607040fc80c109da1a443fe876d0f22024c303860501ba03442e192ad05821a9428382f303f60d04134841c83f3030427683ed0d021ff440987b30fbe177c3158fd483830294039801d010206e40b081c10d02099c27692528383150c340808d0cb6433a0b2c1650149066e10c821d019905be1608383249a07ea0b2c02b003a05940b785c300e606e40b0819a82df19940dc81610c2a07e20b2c01d0482316400e802b048206540e081b900e605bc1b9816482df065423b807301820fb41608f9d02de14bc11c42418382170c0dc41f988ee06542c085d104e23ef20e0c58102c201cc00e819b818207cc049416f87da28a47ce823908a209020b2c0c107da07ec3c59035012639f404a41478c4a034207dc1470b9616a407d81ad02c2185462840fb8b5206e4002801102ca03ea0a3c00502de04440dc8011038103ee29f8a3b00dd010608e903c802f10ac0d040118022003c0d740118b46042c188819b09fa00aca1b86b1001e26d43d180e901f60a740fc8359002241d487281451c06109400b804104f2054c10a84ad02e2051c32485a5037205840398543268e030213cc2e50b2507e6a1b87a301d21ac44da819b00560cac0fc846f24f6005c94741f9a86e1e8c07486b1136a164c007818105da11ec0a9842503f20512138c2550221) (q (ReplayFast.packedGroup 6 0x6401180bb21ca053c6d48b190262005410280ae802b007404c80fd01e1004e0b08017012e02fc05e861d0032008c629820f004e02ec09290e501de03a40a78da90262004c0af8171041600f406c80148027008c05d8097029e058400b8da90262059c0a58477080e03bc05e820f024a43940de8171041602dc257883101b2044469c853d036a01a40868117002633a200bc15d0a7602ec05e812501de11cc1208b19002e08940d88037058209f4157825c82c3025c2e640d9844a07ac053c2491145025e04b81d1004600642a880bf017a186c906409782c203642fd8097021e07c40b080d90bf602f4053823f012e06640cb810f004600642a881d902ca03c421381a082cb02f4074873d032a06c400b40a782c2036434a8023003215440a380bb004e0b3c05381af08e605920d7c0bb0a16059619280fe81b3065c0b08097021e009c00c80d9010217f206cc097021e009c00c839702c21a640d084770a6e138404b810f004e00641cb81a101d203bc0cb801702c21a540a380d901aa02dc0b2822504ea09f43088283067a06ba0dcc1f102f1058604b810f25f6068407780e902c202c41034161834203a40778161012e043c05e8197002e0a0411281b9036207840ca81f1050714f4451806902fa32a20cad47719660652140c1970c96008c00c8551017e02ec05e920b241a51dc0f494ad0d36040c6d28537007109f66668f3100d23cd20b0c0270032008c2a88147032e439405382cf016e035406c8097021e4bec0d0801701de03a41128f090a7a228c0d8806918ad02be1f4815f015d025e0a381610d321a4c34d809701b2035405b80bd04ca03f41df4097812e02ec07f4097828e008c0b0815d0d361a6405d820b02e2025c07780e9040e0b1a04bc0bb004605c40a3816102ba1a6c34c8147017e02ec05e80230032186c163911f012e095c62d41fd849207f213ccfbf168909be03781108377083c07d817880df06ec03788a284db0b844ca426980d234320ddcad30a7a01a40dd42678bee17320b2c0890371003e007816484cb003c39a41a3801e068a00dc00f003500de0078036800b38a4002425d801e458a12cd199000908ee007823a83fb07f40024109801e042212ac00f23e909361b1800484830e140024239801e3492117c00f1bed08ae0078ab68453003c67e4225801e2702111c00f22150876007899a843324540024217801e151a10ac00f15f50816007831483f7003c77d41f9801e25320fbc00f139507ce007896c83d7003c4a841e9801e0cda0efc48d0009069e00781a6817302e400241cb94f600120e4c00f1f25071e007859e83872e1c00241bf801e1cda0dcc00f14b906de0078a168363003c50241af801e26ba0d6c00f28e506a600784b6834b51e4002419ba6ea00120ccc00f26e1065e0078ade82ef416c002416f9e7a00120b4d4530009059e972800482c7401c00241618cf200120afc67700090576356800482b319d400241578ce600120a9c6710009053e3318004828f19840024145801e2a7a09dc00f12e904e60078330825f003c5584129801e0b22092c00f065d047e0078ab8823b003c55a410f8b820012083c5c5000903f600782c281f7003c17340f38b8e0012070c67b000903760078a1281a3003c55440c1801e2af205ac7f10009018604180b51bd237946ef806918ea03046b2814d1b3e369c0c58181001648146e4805d018636fc14280cd1b6a084c4db8061093d03362b9885c8187001480080bd008e081410785c125f503066f28dd902fa377a05acddf04b63792004c009000902ae33f88130e9a0c7c63c843081533b0410f8f428143518c002408d8dc60012041c0831d5204440f28005011a02542e385c5014201547b740a1800a003c088808d012a17140418ea9096e3c8c10994650001025633e8004810700140468a97000a023404a8f6d0b8e32240f8824501423dac7ae8125096245cc22181f5032e082c0de81c9038e05c4785800105e2020c145822f0e5e42c4137826d06ca16247b289a51edd0286002808d1bd6198c2e388311eca07c4122808d18363d74092843d06ca07d413781bd0392071c05b87791e160004270909b05164a9a04aca0f0009024e0588230811b0014007808d0cc2245433d86990d36024c0c080211ada001404689150126198433d86990d36008475489491ed209244d94021804207c2049cf6919ba01a47ae408d9ed23d740348cdd03023da412d806919ba05f47aa8d6b269a003c7b68f55240a3c8c9ad85cd1ede0dfc2b9824f06a6000410882f904764bb4528408b84aa2d62042d4770061020e0138081859e08dc7494073801e08ec22c406f840214f2033c1a5000900ae007882f0055019604481a880c737ac002404389fe0292007c00f000901060e68a40807350fc23b402b818631f200fc65d063e026c10b825c802f005c00f8ce70c3e3e0a00fc17d04ca33b200bcf7d19ca01a47bc401595d20662008ccdf1eae09947af40058126004408c8043012a197400284ff090a06c40394005800a03740088119008619fc348874b002e018c00f81db035e0b5a002c08b000a02a4342804309bd001604586850022046400b80430d221d2c3b080e100220054002808b0232010c0db8916802b010c00b808b0022046400e86850071004600b802b002a17dc09c808b083e) (ReplayFast.packedGroup 6 0x7cc1528099037e15cc084819d0599000e0138019005a0b3c005802525f62c642fb869b02ba00d443181f3004e00640118c53029e474458582cd000603fa01ac00b003201f4013869b02ba2b040b581d702be0262016c00b003201f409c8345006a009497d800b003201f409c8345044a2c642fb802d2842406c07e800c805b002c00c802525f601f409c8345163215cc0168c8b0bee089401b8035044a322ca3b8039195e33246698247012606c201cc25f1e76087c75f4037806a02a46854035849202340f5402da5f615cc09c800b003201f458c85f7006a057c01690e5006e33ac7c080691f0d00b609c800b00324bec03e8b190bee0dcc01c802d0016006403e822500de03f400e841b038d00e609c80c5040243946738037844a01bc094829701fa05fc80540358106005c09c9175044a00b6676825f1f0500960058019002701f40d0400b8072004c07580ed037a009c005802d004a3a1473f8e5502fa39d42208b190ae6030c2aa84071c6a023c7204025802603b401b8097001601840168035003201fc05e80bb01ca439404e82f1037a00940ba803d1f0e2a8c796909f1e3500f6016801301da00dc04b800b00c200e405e80bb01ca439404e80eb017e00f405b818b0492034a01ec1750106057c0138019059e008c2208b190ae6030c629810f080e4e0c0ec803f0c3208dc1d88dff1c0e068c4a3402d802603b400580e51a7e00dc04b80230176009c00c82cf1b1a02f4872809d007236140be8d7f088215cc0618c5303b2029c84f8d76801702f405d801301ca439401b8097013a00b401e800b00d608040a18d330316537417f409d804e006416780230262053c0a680e10d363a6407f80d503d1025e011801301da00640468123032e05aa016c03d0046004c0768037004e0064167808d005a01ac292809d0402001c01c80e5012e110458c857318a6043c203807f018605540ec815f270602946ce8dfd02ea51ea052c18b213e029204bce151bae062c069403d805a004c0768097032e00f204bc02d00d6008c00980ed006e009c00c82cf011a00e407280eb019e02fc05e81bd08822c642b9855518a6043c20380c303b2186411b82c70246039c06c8d87012e3afa073d09f1e5d036621b80d91b2635246a98d370b12062c20440d9812e3b1c7488db70b12520204bc24f0e32084c4ac81151b8101ae01c801301ca03ac0de802700d63a0472b8d4102f639dc2208b190ae6030c2aa84071c6e390c047c2130e3101ae0de8027000e08047398e531a7a110458c85730aaa101c71980c30e32084c71f402d802600e4016806b000e080473980c301b101ae01c801301ca03ac06780271d02395c6fa8d4100ba05ec21b8287032239dc1e78441163215cc36d84071dde38da016c0230032004c01b831701da02340b5812300720394075806b01d60394047817b01da069c04b80c30059023e6c38de11e7605d419e813a80d7001c1008525031a0c5c0118019013a05ac091806b01ce023c0618dd681cf0634035808f05b636f2047c18d01a60454a658d6121de023a035ce151a66367458c84070d6900b60168da11a6e387c0358e08805b016416d8ed31b82354c0168ef481b308046f982db1c7d029e00980e501da00946a882db1a69009600980ed00c2006403f8133006a05d40c6801301d603b40de80a7080e2c6405b94cb01ea009437b826b0e1e023c79940b79c4a38740be8e16814f063401f86b504923892052c0a5014e02dc73482011cd902de01f86b50a4a384a053cdd50402374a052cd73040235e204bcfa11bb63e5479a8e771b0201ae02e802d886e05d4016403d807a3e0c7c3817b1ef900f601e8f8102fa3dea01bc013003201fc01b814d00720564076808d1b5100f600382011ef100de0b380390026039407580ed004e1a6434d815d02be081c08c8083007a08642208cc519f60dbc34286910e9620540e68111028a28ac01b836b160100f600980ed0072057c041815d023203ac34d80e50d32081c05d80bd024a1734107803d019a04444a281fd13bd00f600c802318a6057434c857d198a076c1b79429122d00e604a8013003201fc0a680b502ba055c6d44015932a07344c24013802a025c2e6803d002a004c0138097017a008c00c8c5300d6068407480a7007215f4350826708ee14dc27e80b7030e0294085814f195a083c275848309ae1ebc3d08111114614f40be834e816f01ac00c802318a600e42be8097002600540d080a704ce11dc29b86a1007a00640138111032e2b040e7819f02b22ba201cc013002a01ac0d080a70ae203dc01c8023017652340334039817e01ac0d080150ae200e40a780bf004e54fc00980af845a2c2a053cb4f017e02ec34c815d02a600e458582c7020501ae00c8023002a00f40098027163215cc2b780af08e6029c0af812b058e048c1f48111105e01aa053c0bd012e00f400a85730376008c00c8013163202bc2398141024600542b98373007a025c05e815b02b22c2c107848304da029c08840af802a15cc01e8097017a083c137409987d200aa01ec015002603bc07381a125f615cc2b780fd0616505a00bc0c50402336a00ac1d3163202d401180150032004ca1080bd1252009c167869b0439005697d81d28027004c87281d30176008c0a786eb016e05c4105401382c2004c0d0856f002e)))) (q (q (ReplayFast.packedGroup 6 0x37c207803317461832018c25100c900be0a7926b0972383200ac01501a100ae1258f8c804b0794596831f00064efc0f2838f0e82026ca0484470e9a063c14480df204a00cc10d908f0c19000e22a8002803315941694003805e000c304860b0cfe006418f9025005617640e0874f0ea216b43a1876905a60cfc2ad80ad004900be001867f278617c43a38741205a1f44575838709261c52001c0030033180408f4003863e01c430086090c16160408881ff002e04cc08f831f071e39e40e0874f0ea2063c3a187590ed20b4c19f81db03ba0824110805505660aac1c7831f0382063c2ec80170266000c00c887d022a282c4ac80430839000e2fc802f02420c2c13b827f060632e40018eec805f2334544872d295100b60998016805714fc18f865b03820b7c080818f0e9e1d4c3a887430fb61da49df858f067e01740484001829a0002014c15f0001009e0ac8000804b14fc01280df004e079c18f865d0cfe00a402d805d28ce0b643a787530ff21f6c2c7855b092a01ea014c0df005e0092013c18f088e14049188825104e1d0c3a882d524d604d420a4025863e4bcc7068101169a49940f388250406062c06f874305aa435c86994a48047026c9799275165a50240c780590095006e242815d00362d4c4d6944a8037022417040198032006c5208021871e13f40b4401b8002006c18d801910fa0ab415982f101f604e4099838f09fa140c28084ff079e082c0a780090d9e12cc124814d19da0db47da401b86360bc400c81f1009a006c520813900763aca00dc22f277e05744d64019855e044200bc0fb000100560e6814480271a6c34c947700620a6483282648023006c088400ba2ca418491d8045001600a2003c22304a9000e07981808003059c34c869b0002000ca3b8007046208640188229229a095a003c00128ee025403180fd000e004c12480150022094c52040118302004400b8026802b15b40c280248027000407e94770026358c84c910e8027037403180011482059c349814f006e04441c7831f09fe3d341058112800f059c3498001029e01a4082820b006e018c00181cb023219fc04a92f50e2a40b440a84ff041e032c11e80fd0b4e01ac79340038176031c000809500c6083c8488219020e006497d847f0025000600382230222000400a91d10306005400380c9018e044400180690c3a088c01b8073063e047200ac0070192031c088800300d218740e5800100b6088c0c4809500c6046401b83dd07b6020c8e88301004228f44388015080e149401f40159c9e397472f8e6701c634bc858840c8007001c11180bb02ce1a64031847f0072020c00b8181269a000c8b28f08800f0054003806302ce1a6c015807500ee0444000809507ba020c1ed81cb00d2008c08c814f006e00b40108a3d080e0c0401f803d00f24e3c091403f9e4a3d5c7af80e304c500f62928e5d093a368a016c063002a04440008095000e072c0348119006e008451e8cb125e9008601081108057466c4e4802a802b001c0e58063023200dc0888015004319fc3ee80ab025d0056003802302222ba4000801502ce1a6434d81cb00d21a4c031814f005a00f4010802a807b32240519337040e07d404f8053046a515441b816c805b072c51e40218396322462e815a802b001c0e580230371001e00a8007002300940084007802a008c0b3869b0d261a6404a814f0302000c784820704f600848b280450ad602f4121811b060a077a001c1670d3202540318971000e07c4022800303dd001e03181670d3202544b88083000e073402082c101a204441578f1e800f018c0b38699012a25c40418181198a00b410c8111128a04dc0038ea4805b018c0b38699012a25c40418181198a1854036802c802b059c34d869900c602540a780cd007a06044b8934d28760bf40238083001636a469381d5025a2744216801528522bf201ec095004603340bc402382ce018c01f82170106008c114803c807f01fc08881cb00d22d2403482ab006e04740f29408806f044401b803f00d2088c11480fd02ce02c434c8061000207fc5ac4061a29a3aba01fc111010200fc10c8b5303ca0224755885d1ead00fe0318037042e020c04081a900462d640d6889a806f01bc0b18107028e03840ae869b0d3208640888b53006e00fc04480611ead01be5ac8095022201f4047806f00c60232037c21100de059a047cc87042208ec52f816680df1a6c34c80f3006201ba046c0371e490206031803680ff044403ec1ff000101ce00080d701661624790406f83e20524039406d960e2c3c3008b0480d73dd407981f1045e26e47564069820e058a030d3bd0c1e2a1201fcf2503020084755827f137208ba01ec0eb2006060411c4039a77a45944a2403784922d1201ac31f01a100b67b980071eb5009e6658082804b009466d861f1ea500960be806919b1008e00b8cdf04be3d7a001c02501fa008c005801900fa000c088800d197a080412d8268804b000ca1040238016006403e81a1163217dc80d8003821e002c011802525f62c642fb802d00064e0c05a8573004e01b42998e4b03c5009e0018019004a4bec58c85f7005a002c0138035010203f4011938300fa314c2bc8037041e031ca46809903c6056405740378016006403e826e806b008c00c802d004a4bec58c80032706048c005807d18a6) (q (ReplayFast.packedGroup 5 0xf4097822b0135004e00081db05a61d043a68005228e001c09d81150002076c16987410e9a001c01e867f001e404a003c111007a02ac73c90e8800b001c00985fb003e04ec08a84f9005605bc00291c906e6034412493e2805700040f69421022200f408e820d000607fc30a8f991b85007e0008407048a04440ed803d005a19fc32e838f165a0b4ca049275013613f40c7844705121d0481680df00b200ec1ea87150bea1754361848907fd004e088800103b600f4097838f013613f40b4822a800f00040ed803d005a05cc00e812f07fa4bcc01180431501000600f8555000200f433f811104a200ac12c81770232001c009803301ba07dc87f40338222009401e402b822216b401e80250239007e022802b008a051c0cd81110066000401e812f1662007c1c785210456010c09c8a811d6608840434045822200cc01e80451692000c028404580020114023811c808b00f408880330002007c1c784fd1b3600ec05585e70af218ec0cd8045267a08845964045807a000c1758a4f21d206ac00e89a2807705a408c4033800200cc022803d0cfe04440978047023a001412681190075011e0048270808b00cc000803d0cfe155408893bf04a216b4816811d02ee04640e4871480670c7c01e402ba7aa1a6405a4007802e0c3403a83e5266232841c681f8800302840008173000e00cc022803d063e04441c784fd008604e401540458222046401e867f025e00fe0fd87dc8067044408c803d0cfe00cc01d824d2842047430a820d03fe000c780403b842a43fc06e4033800205cc0038111023200f418f80ab071e179c27e84ff034a15e42bf81b300be191c31d854d00860414024813913a2011c4704007822200f4016803501a2008c6cd81e514822cc41268a1506021aa2000c03d000200d408880d1132a04546cd85d900662904180824d1661000600b8111023202d434c8007000208ac0f28a111d8a00ec0d5811e807700f401d813a800302d4349814f034a15e4004864727320924082800121f5001e088803d000e38e474481e50492002418f812e800f044405a869b1c7239c474481e5000e092472c839d00120214117403da19a028408c803d02222d4c0f28fb31fdd00f6050803f0222010401e800921ca053c01f8017009600741198fa70089012e0258b44808b00fc76a85f9002e05440228b450466012e13c847704923ee2022d27722ca00046d440418bf2070a01fc1110142046452c943521fd00f6004808a807303045ac8e5b14b100de06f874f104a49ac81292311c1a0a140274033863e0b542ec87410e863f2c3a6876724623834935833f0682000c22382890326) (ReplayFast.packedGroup 4 0x47a001c00f001a04bc0018017062600340888581001217e400e823103fe439405c801508ee006c06840178222003400b867f0002009c0ff813b023e512c2a18260802f0304006c111003200344d5801300060c4c00b90e52639006e1248ef8803304440008027022a07fca2585d90e822d748668543027d005e00b800f16a5000e00181110002169c2c080388007044400181ff28ba00042d380190fae150c08f4019800607fca2e80dc802f0034088401380520002007c0170266044429f85ad03ca006414a8487091207fc0f285ad0cbe14fc1c0849705ae3ebc9e7874100ae1c9c3a787d9044e31e497182e304e629f464e80db0dee06440e284451495003600181ff28b9002e0838000800f006c033400589d6019a000c00700020014088803d004a0284068400780020014278803d022219fc012803e8003044400080fd0142001c00685e70015003605081190002076c4b2803c80172c8491d81f1029e02d4004869300160924006812702de321a003c1110002076c01e803501a20ea48dd4005800a00040ed803d005a004c0b98007025e2c04169940924ea026c979802309ee1d243a180370a421e9407c4007800e066c31c80b8800f010408c800103b600f433f82d30e821d2c3a68691000e003a009c013028e066c020800103b6))) (q (ReplayFast.packedGroup 3 0x43a4218811c803300540028001021e000c08e80179346223459c4015800a0004087800780062d62002d0cd0222001c0068017000a00540858b5301560c7c6cd8ed71491005600b8005000e00345a9801518da006200ac01500362c0200ac015111e2a0200dc40705822ef48d4401996a60444006804d281100160028118802f044400380010b4e02240f280170d1e11842b4401780623c343ee40138026446a00ac0130279003e0099382800f003c006899d002a09240038b30802b2674a2587490f4a1d043a68fcb022a13e42518483005e2d4a007c0010b4e00340888089051e00944d5400d825e044400085a7211e) (q (ReplayFast.packedGroup 2 0x444087800f023a00845ac400f8036003c09c80050002043c00181b7002a00140008c27021e000c08e80050002043c00180190022004c00b401b800a0004087800304922ce200cc0050002043c088933d063e0e3c19f87690eca1d447e5802f041613fc50a400f802a19fc00281190002043c0018019001e) (ReplayFast.packedGroup 0 0x400580050006001c0068005022200945a440058012000600180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34374 : (runProg 6 (evenMask 217) (s34374,get4 s34374 0) p34374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h42 h56 h64 h77 h80 h84 h90 h91 h99 h107 h108 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s34374 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z928 27),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6486,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2836,(R Z7223 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4243 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1129,(R (R Z5574 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2082 u120 120),Z6751,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7470 u80 80) u99 99) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4781 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u77 Z1485 77),(R (R Z5740 u56 56) u120 120),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2409,(R (R Z6865 u99 99) u108 108),Z2409,Z2409⟩,⟨Z3452,Z7632,Z3452,Z3452⟩⟩,⟨⟨(R u77 Z684 77),Z5005,(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R u42 Z1732 42),Z6026,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2613,(R Z7012 u108 108),Z2613,Z2613⟩,⟨Z3651,(R Z7777 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z5256,Z983,Z983⟩,⟨Z1962,(R Z6566 u28 28),Z1962,Z1962⟩,⟨(R u57 Z2938 57),(R Z7275 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z292,(R Z4467 u127 127),Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z5607 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6793,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u126 Z3208 126),Z7520,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4878,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1563,Z5830,Z1563,Z1563⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,⟨Z3503,(R (R Z7690 u28 28) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z5046 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),(R Z6130 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2663 u99 99),(R Z7049 u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3710,(R Z7808 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5295 u56 56) u120 120),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6666,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z7418 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4674,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5655,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u42 Z2256 42),(R Z6814 u108 108),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3326,(R Z7557 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z4910 u84 84),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5849 u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z6942 u80 80) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,(R Z7719 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z5102 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R Z6294 u80 80),Z1829,Z1829⟩,⟨Z2694,(R Z7103 u108 108),Z2694,Z2694⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4119 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R Z5518 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2052,(R Z6724 u99 99),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R (R Z7448 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4739,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨(R u77 Z2334 77),(R Z6846 u28 28),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u77 Z631 77),Z4972,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u1 Z1663 1),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u58 58),(R Z6985 u99 99),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3596,(R (R Z7751 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z877,(R Z5165 u84 84),Z877,Z877⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6386 u108 108),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2741,(R (R Z7154 u99 99) u108 108),Z2741,Z2741⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5231 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,Z6510,Z1925,Z1925⟩,⟨Z2842,(R Z7244 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z247,Z4402,Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6757 u99 99),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7484 u80 80) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4820,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u126 Z1530 126),(R Z5748 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2423 u43 43),Z6872,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,(R Z7643 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z5011 u127 127),Z705,Z705⟩,⟨Z1744,Z6046,Z1744,Z1744⟩,⟨Z2632,Z7024,Z2632,Z2632⟩,⟨Z3670,Z7788,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z994 u28 28),(R Z5264 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1971 u110 110),Z6594,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2943 57),(R Z7287 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4543 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1175 71),(R (R Z5635 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6798,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R Z3233 u64 64),(R Z7526 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4885 u117 117),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u27 Z1572 27),(R (R Z5835 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2477 u64 64),Z6896,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,(R Z7695 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z771,(R (R Z5054 u56 56) u120 120),Z771,Z771⟩,⟨(R Z1791 u43 43),(R Z6142 u99 99),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,(R (R Z7078 u80 80) u108 108),Z2668,Z2668⟩,⟨Z3729,(R Z7813 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R Z5300 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z6690 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7426 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4699 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5683 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2260,(R Z6825 u108 108),Z2260,Z2260⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z574,(R (R Z4917 u84 84) u117 117),Z574,Z574⟩,⟨Z1637,(R (R Z5854 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z6955 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,(R (R Z7734 u28 28) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R (R Z6322 u80 80) u99 99),Z1833,Z1833⟩,⟨(R Z2713 u120 120),Z7123,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨Z161,(R Z4162 u84 84),Z161,Z161⟩,⟨Z1114,Z5530,Z1114,Z1114⟩,⟨Z2057,Z6734,Z2057,Z2057⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7454 u80 80) u99 99),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4749,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5707 u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),Z6850,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,(R Z7596 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u77 Z644 77),(R Z4978 u127 127),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u65 Z1694 65),(R Z5970 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u58 58),(R (R Z6994 u28 28) u99 99),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3616,(R (R Z7759 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z887,(R Z5172 u84 84),Z887,Z887⟩,⟨(R Z1870 u108 108),(R Z6410 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2777 62),Z7165,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5243 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1936,Z6530,Z1936,Z1936⟩,⟨(R Z2850 u56 56),(R Z7258 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z270,(R Z4419 u127 127),Z270,Z270⟩,⟨(R u7 Z1146 7),(R Z5586 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2140 42),(R Z6779 u80 80),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7497 u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4837 u127 127),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u126 Z1542 126),(R Z5752 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2432 107),Z6883,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z7663 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),Z5036,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z6074 u99 99),Z1757,Z1757⟩,⟨Z2638,(R Z7032 u108 108),Z2638,Z2638⟩,⟨Z3677,(R Z7797 u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5285,Z1046,Z1046⟩,⟨(R Z1976 u110 110),Z6624,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2950 121),(R Z7403 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4635 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1196,(R (R Z5640 u56 56) u120 120),Z1196,Z1196⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6804,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R u126 Z3306 126),(R Z7532 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4890 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5840 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2488,Z6900,Z2488,Z2488⟩,⟨Z3524,(R Z7705 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z779,(R Z5061 u84 84),Z779,Z779⟩,⟨Z1821,Z6164,Z1821,Z1821⟩,⟨Z2675,Z7084,Z2675,Z2675⟩,⟨Z3738,(R (R Z7828 u99 99) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1089,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1089,Z1089⟩,⟨(R u71 Z2019 71),Z6712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7436 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4721 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5689 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R Z593 u80 80),Z4926,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1650,(R (R Z5860 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u121 Z2548 121),Z6966,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7740 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z5132 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z6354,Z1837,Z1837⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7135 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3780⟩⟩,⟨⟨⟨Z165,(R Z4182 u84 84),Z165,Z165⟩,⟨Z1119,(R (R Z5539 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2069,Z6740,Z2069,Z2069⟩,⟨Z3102,(R Z7459 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1447,(R (R Z5729 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u62 (R u42 Z2360 42) 62),(R Z6856 u99 99),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3390,(R Z7608 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z4985,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1706 u99 99),(R Z5990 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2599,(R Z7000 u28 28),Z2599,Z2599⟩,⟨Z3632,(R (R Z7764 u28 28) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5178 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,Z6426,Z1894,Z1894⟩,⟨(R u62 Z2790 62),(R (R Z7192 u28 28) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5250,Z976,Z976⟩,⟨Z1951,(R Z6550 u28 28),Z1951,Z1951⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7268 u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z288,Z4450,Z288,Z288⟩,⟨(R u71 Z1161 71),Z5600,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u42 Z2147 42),(R Z6785 u80 80),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u126 Z3201 126),(R Z7508 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z477,Z4851,Z477,Z477⟩,⟨(R u27 Z1554 27),(R Z5822 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2451 u127 127),Z6888,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3491,Z7675,Z3491,Z3491⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5041 u127 127),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1762 u106 106),Z6098,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2657,Z7040,Z2657,Z2657⟩,⟨Z3692,(R Z7801 u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,Z5290,Z1060,Z1060⟩,⟨(R u7 Z1986 7),(R (R Z6638 u99 99) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R Z7409 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4662 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6809,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩,⟨⟨Z550,(R (R (R Z4898 u56 56) u117 117) u120 120),Z550,Z550⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5844 u56 56) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6936 u28 28) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3546,(R Z7713 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z783,(R (R Z5069 u84 84) u117 117),Z783,Z783⟩,⟨Z1825,(R Z6194 u28 28),Z1825,Z1825⟩,⟨Z2682,Z7096,Z2682,Z2682⟩,⟨Z3753,(R Z7844 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4109 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1105,Z1105⟩,⟨Z2035,Z6719,Z2035,Z2035⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7442 u80 80),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5695 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2319 u13 13),(R Z6840 u28 28),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4934 u56 56) u120 120),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2572,(R Z6975 u99 99),Z2572,Z2572⟩,⟨Z3591,(R Z7746 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z859,(R Z5141 u84 84),Z859,Z859⟩,⟨Z1857,Z6370,Z1857,Z1857⟩,⟨Z2725,Z7147,Z2725,Z2725⟩,Z3786⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4203,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1125,(R (R Z5569 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2078,Z6745,Z2078,Z2078⟩,⟨(R Z3118 u108 108),(R Z7465 u80 80),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z402 1),Z4777,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1472 u13 13) u25 25) u30 30),Z5733,(R (R (R Z1472 u13 13) u25 25) u30 30),(R (R (R Z1472 u13 13) u25 25) u30 30)⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6861,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3427,(R Z7623 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R Z4990 u127 127),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨(R u42 Z1723 42),Z6006,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2608,(R Z7005 u108 108),Z2608,Z2608⟩,⟨Z3644,(R Z7769 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5182 u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,Z6450,Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z7216,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z935 27),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6494 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2838,(R Z7231 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5576 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7472 u80 80) u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4782,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u77 Z1487 77),Z5741,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2411,(R Z6867 u99 99),Z2411,Z2411⟩,⟨Z3454,(R Z7633 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u77 Z686 77),Z5006,(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2619,Z7014,Z2619,Z2619⟩,⟨Z3653,(R (R Z7778 u99 99) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z5257 u127 127),Z986,Z986⟩,⟨Z1963,(R Z6574 u99 99),Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z7276 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,(R (R Z4502 u56 56) u120 120),Z293,Z293⟩,⟨(R u71 Z1171 71),Z5625,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6794,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7522 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4879 u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u27 Z1566 27),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,⟨Z3505,(R Z7692 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z761,(R (R Z5048 u56 56) u120 120),Z761,Z761⟩,⟨Z1788,(R Z6131 u28 28),Z1788,Z1788⟩,⟨(R Z2664 u99 99),(R (R Z7072 u28 28) u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3712,Z7809,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5296,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6670,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R (R Z7419 u80 80) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4682 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5656,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u42 Z2257 42),Z6816,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3327,(R Z7561 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z559,(R Z4913 u84 84),Z559,Z559⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5850 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6944 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,(R Z7723 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5111 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z6306 u80 80),Z1830,Z1830⟩,⟨Z2695,Z7106,Z2695,Z2695⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4122 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z5519,Z1110,Z1110⟩,⟨(R Z2053 u56 56),(R Z6727 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4745,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5703 u117 117),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u77 Z2336 77),(R Z6847 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3378,(R (R Z7593 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u77 Z632 77),Z4973,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u1 Z1666 1),Z5954,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2582 u58 58),(R Z6988 u108 108),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3613,(R (R Z7752 u28 28) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5168 u84 84) u117 117),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1867 u99 99),Z6390,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2744,(R Z7155 u99 99),Z2744,Z2744⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z5232 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z6514,Z1928,Z1928⟩,⟨Z2843,(R (R Z7250 u28 28) u99 99),Z2843,Z2843⟩⟩,⟨⟨Z267,(R (R Z4411 u56 56) u120 120),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6759,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),Z7490,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,Z4830,Z440,Z440⟩,⟨(R u126 Z1535 126),(R (R Z5749 u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u43 43),(R Z6874 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3469,(R Z7647 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),Z5029,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z6050,Z1750,Z1750⟩,⟨Z2634,Z7026,Z2634,Z2634⟩,⟨Z3671,(R Z7791 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1023,(R (R Z5265 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R Z6602 u99 99),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2945 57),(R Z7288 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4551 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨(R u107 Z2228 107),(R Z6799 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3234 u64 64),(R (R Z7527 u28 28) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4886 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1581,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1581,Z1581⟩,⟨(R Z2478 u64 64),(R Z6897 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3517,(R Z7696 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z774,(R (R (R Z5055 u56 56) u120 120) u127 127),Z774,Z774⟩,⟨Z1818,(R Z6154 u108 108),Z1818,Z1818⟩,⟨Z2669,(R Z7079 u80 80),Z2669,Z2669⟩,⟨Z3733,(R (R Z7819 u99 99) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,Z5301,Z1080,Z1080⟩,⟨(R u71 Z2012 71),(R Z6694 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R (R Z7427 u80 80) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4706 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5684 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2261,(R Z6829 u28 28),Z2261,Z2261⟩,⟨Z3339,(R Z7578 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z575,(R (R (R Z4918 u56 56) u84 84) u120 120),Z575,Z575⟩,⟨Z1639,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1639,Z1639⟩,⟨(R u121 Z2541 121),Z6957,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7736 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5123 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R Z6326 u80 80),Z1834,Z1834⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7124 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨Z162,(R (R (R Z4177 u56 56) u84 84) u120 120),Z162,Z162⟩,⟨Z1115,Z5535,Z1115,Z1115⟩,⟨Z2058,Z6735,Z2058,Z2058⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7456 u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4750 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1443 u90 90) u91 91),Z5725,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6851,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3385,(R Z7601 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z4980,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u65 Z1695 65),Z5974,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,(R Z6996 u28 28),Z2590,Z2590⟩,⟨Z3618,(R Z7760 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z897,(R (R Z5174 u84 84) u117 117),Z897,Z897⟩,⟨Z1871,(R Z6412 u28 28),Z1871,Z1871⟩,⟨(R u62 Z2780 62),(R Z7167 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5244 u56 56) u120 120),Z971,Z971⟩,⟨Z1937,(R Z6534 u28 28),Z1937,Z1937⟩,⟨Z2851,(R Z7261 u108 108),Z2851,Z2851⟩⟩,⟨⟨Z271,Z4421,Z271,Z271⟩,⟨(R u7 Z1148 7),Z5591,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2141 42),(R Z6780 u80 80),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u126 Z3195 126),Z7499,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4843,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u126 Z1546 126),(R Z5819 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2434 107),Z6884,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3475,(R Z7667 u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u106 106),Z6078,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2643,(R Z7033 u108 108),Z2643,Z2643⟩,⟨Z3689,(R Z7798 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,Z5286,Z1047,Z1047⟩,⟨Z1977,Z6626,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R (R Z7404 u80 80) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4637 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1199,(R Z5642 u127 127),Z1199,Z1199⟩,⟨(R (R u107 Z2238 107) u108 108),Z6806,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7535 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R (R Z4891 u56 56) u120 120),Z546,Z546⟩,⟨(R (R Z1602 u91 91) u127 127),Z5841,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6910 u99 99),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3525,Z7707,Z3525,Z3525⟩⟩,⟨⟨Z780,(R Z5066 u84 84),Z780,Z780⟩,⟨Z1822,(R Z6174 u80 80),Z1822,Z1822⟩,⟨Z2676,(R Z7085 u28 28),Z2676,Z2676⟩,⟨Z3739,(R (R Z7829 u99 99) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5308 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),Z6713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R (R Z7437 u80 80) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4722 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5690 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2296,(R Z6835 u108 108),Z2296,Z2296⟩,⟨Z3353,(R Z7584 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4929,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2556 u117 117),(R Z6967 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3577,(R (R Z7741 u28 28) u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z853 65),(R Z5133 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6358,Z1838,Z1838⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7138 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3782⟩⟩,⟨⟨⟨Z166,(R (R Z4186 u84 84) u127 127),Z166,Z166⟩,⟨Z1121,(R Z5541 u127 127),Z1121,Z1121⟩,⟨Z2071,(R Z6741 u99 99),Z2071,Z2071⟩,⟨Z3104,(R (R Z7461 u80 80) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z387,Z4771,Z387,Z387⟩,⟨(R (R Z1469 u25 25) u30 30),Z5730,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u62 Z2362 62),Z6857,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,(R Z7613 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z652,Z4986,Z652,Z652⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2602,(R Z7002 u99 99),Z2602,Z2602⟩,⟨Z3633,(R (R Z7765 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5179 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z6430,Z1897,Z1897⟩,⟨(R u62 Z2792 62),(R (R Z7195 u80 80) u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,Z5251,Z977,Z977⟩,⟨Z1953,(R Z6552 u28 28),Z1953,Z1953⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7270,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4458 u56 56) u120 120),Z289,Z289⟩,⟨(R u71 Z1163 71),Z5601,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u42 Z2149 42),(R (R Z6786 u80 80) u99 99),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u126 Z3203 126),(R Z7512 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4856 u56 56) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1557,(R Z5824 u117 117),Z1557,Z1557⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3498,(R Z7678 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5043 u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1763 u106 106),Z6114,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2660 u99 99),(R Z7043 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3696,(R Z7802 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u69 69),(R Z5291 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1987 7),(R Z6642 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7412 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4663 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),(R (R Z5650 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u42 Z2253 42),Z6810,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3321,Z7544,Z3321,Z3321⟩⟩,⟨⟨Z551,(R (R Z4901 u56 56) u120 120),Z551,Z551⟩,⟨Z1606,Z5845,Z1606,Z1606⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6938 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3547,(R (R Z7714 u99 99) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z784,(R (R (R Z5070 u56 56) u84 84) u120 120),Z784,Z784⟩,⟨Z1826,Z6198,Z1826,Z1826⟩,⟨Z2686,(R Z7097 u28 28),Z2686,Z2686⟩,⟨Z3754,(R Z7845 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,Z5510,Z1106,Z1106⟩,⟨Z2041,Z6720,Z2041,Z2041⟩,⟨(R u57 Z3029 57),(R (R Z7444 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4730 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u27 Z1358 27),Z5696,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2320 u13 13),(R (R Z6841 u28 28) u99 99),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4935,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1657 u80 80),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2573,Z6976,Z2573,Z2573⟩,⟨Z3593,(R Z7747 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z864,(R (R (R Z5145 u56 56) u84 84) u120 120),Z864,Z864⟩,⟨Z1860,(R Z6374 u99 99),Z1860,Z1860⟩,⟨Z2731,(R Z7148 u108 108),Z2731,Z2731⟩,Z3789⟩⟩,⟨⟨⟨Z189,Z4226,Z189,Z189⟩,⟨Z1126,Z5570,Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z6746,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3120 u108 108),(R Z7466 u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,(R Z5734 u117 117),Z1475,Z1475⟩,⟨(R u62 Z2368 62),Z6862,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3428,(R Z7627 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),Z4991,(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨(R u42 Z1726 42),Z6010,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2610,(R Z7009 u99 99),Z2610,Z2610⟩,⟨Z3645,Z7771,Z3645,Z3645⟩⟩,⟨⟨Z917,(R (R (R Z5184 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨Z1908,Z6462,Z1908,Z1908⟩,⟨(R u126 Z2818 126),(R Z7217 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,Z5222,Z940,Z940⟩,⟨(R (R Z1923 u69 69) u117 117),Z6502,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2839,(R Z7241 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6754 u28 28),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7479 u80 80) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4783 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u77 Z1490 77),(R (R Z5744 u56 56) u120 120),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2415,(R Z6868 u99 99),Z2415,Z2415⟩,⟨Z3455,(R Z7636 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z695,(R (R Z5009 u56 56) u120 120),Z695,Z695⟩,⟨Z1739,Z6031,Z1739,Z1739⟩,⟨Z2620,(R Z7017 u99 99),Z2620,Z2620⟩,⟨Z3661,(R Z7780 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5261,Z989,Z989⟩,⟨Z1966,(R Z6586 u108 108),Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z7283 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4523,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1172 71),(R (R Z5629 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6795,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3231,(R Z7523 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4880 u56 56) u120 120),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1569,(R Z5833 u117 117),Z1569,Z1569⟩,⟨Z2472,(R Z6894 u99 99),Z2472,Z2472⟩,⟨Z3506,(R (R Z7693 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z768,Z5049,Z768,Z768⟩,⟨(R Z1789 u43 43),(R Z6132 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2665 u99 99),(R (R Z7075 u80 80) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3713,Z7810,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5297 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z6674 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z7421 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4683 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5660 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u42 Z2258 42),Z6817,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3328,(R Z7562 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z561,(R Z4914 u84 84),Z561,Z561⟩,⟨Z1633,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1633,Z1633⟩,⟨(R u57 Z2521 57),(R Z6949 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,(R Z7727 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z833 u25 25),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨Z1831,(R (R Z6310 u28 28) u80 80),Z1831,Z1831⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R Z4135 u84 84),Z141,Z141⟩,⟨Z1112,Z5525,Z1112,Z1112⟩,⟨(R Z2054 u56 56),Z6731,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7451 u28 28) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4746,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1439,(R (R Z5705 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u77 Z2339 77),Z6848,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z4976 u56 56) u120 120),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u1 Z1672 1),Z5958,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),(R Z6992 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3614,(R Z7754 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6394,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2745,(R Z7163 u108 108),Z2745,Z2745⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5234 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1930,(R Z6518 u108 108),Z1930,Z1930⟩,⟨(R Z2848 u56 56),(R Z7252 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z268,Z4414,Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3182 62),(R Z7491 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R Z4834 u117 117),(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,⟨(R u126 Z1536 126),(R (R Z5750 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2428 107),Z6876,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,(R (R Z7648 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z5032 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,Z6056,Z1751,Z1751⟩,⟨Z2635,(R Z7027 u108 108),Z2635,Z2635⟩,⟨Z3672,(R Z7792 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3895,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5266,Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R Z6614 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z7398 u80 80),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z4621,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1187,(R Z5637 u127 127),Z1187,Z1187⟩,⟨(R u107 Z2234 107),Z6801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3302 126),(R Z7528 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4887,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1582,(R Z5837 u127 127),Z1582,Z1582⟩,⟨(R Z2479 u64 64),Z6898,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3519,(R Z7698 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z777,(R Z5056 u127 127),Z777,Z777⟩,⟨Z1819,(R Z6156 u108 108),Z1819,Z1819⟩,⟨Z2670,Z7082,Z2670,Z2670⟩,⟨Z3735,(R (R Z7823 u99 99) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5302 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z6698 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),(R Z7432 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1279 121),(R Z5686 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2262,Z6831,Z2262,Z2262⟩,⟨Z3341,Z7579,Z3341,Z3341⟩⟩,⟨⟨Z580,(R Z4919 u84 84),Z580,Z580⟩,⟨Z1641,(R Z5858 u117 117),Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R (R Z7737 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z6342 u80 80),Z1835,Z1835⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7130 u28 28) u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨Z163,(R (R (R Z4178 u56 56) u84 84) u120 120),Z163,Z163⟩,⟨Z1116,Z5536,Z1116,Z1116⟩,⟨Z2061,Z6737,Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7457 u80 80) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4751 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5726,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2356 62),(R Z6852 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,Z7603,Z3386,Z3386⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z4983,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R (R Z6997 u28 28) u108 108),Z2596,Z2596⟩,⟨Z3619,(R Z7761 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z909,(R (R (R Z5175 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1879,Z6418,Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z7168 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,Z5245,Z973,Z973⟩,⟨Z1945,(R Z6538 u28 28),Z1945,Z1945⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7265 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z284,Z4439,Z284,Z284⟩,⟨(R u7 Z1149 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2143 42),(R Z6782 u80 80),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u126 Z3197 126),(R Z7502 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R (R Z4846 u56 56) u120 120),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R Z1547 u90 90),(R (R Z5820 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 Z2438 107),(R Z6886 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3477,(R Z7668 u99 99),Z3477,Z3477⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5039 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u106 106),(R Z6086 u108 108),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,(R Z7038 u80 80),Z2646,Z2646⟩,⟨Z3690,(R (R Z7799 u99 99) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3963 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5288 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R Z6630 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z7406 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4639 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R (R Z5644 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6807,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3317,Z7537,Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4893 u127 127),Z547,Z547⟩,⟨(R Z1603 u127 127),(R Z5842 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6912,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3531,(R Z7708 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z781,(R Z5067 u84 84),Z781,Z781⟩,⟨Z1823,Z6182,Z1823,Z1823⟩,⟨Z2680,Z7090,Z2680,Z2680⟩,⟨Z3741,(R Z7837 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R Z5309 u117 117) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2024 u99 99),Z6714,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3019 57),(R Z7439 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4723 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5692 u127 127),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2316,Z6837,Z2316,Z2316⟩,⟨Z3355,Z7586,Z3355,Z3355⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4932,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1654,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1654,Z1654⟩,⟨Z2560,(R Z6972 u28 28),Z2560,Z2560⟩,⟨Z3579,(R Z7743 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5134 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,(R Z6362 u28 28),Z1839,Z1839⟩,⟨Z2720,(R Z7141 u108 108),Z2720,Z2720⟩,Z3783⟩⟩,⟨⟨⟨Z182,(R (R Z4187 u84 84) u127 127),Z182,Z182⟩,⟨Z1123,Z5559,Z1123,Z1123⟩,⟨Z2074,Z6743,Z2074,Z2074⟩,⟨Z3106,(R Z7463 u80 80),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z389 1),Z4772,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1470 u13 13) u25 25) u30 30),(R Z5731 u127 127),(R (R (R Z1470 u13 13) u25 25) u30 30),(R (R (R Z1470 u13 13) u25 25) u30 30)⟩,⟨(R u62 Z2364 62),Z6858,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3424,(R (R Z7614 u99 99) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z663,(R (R Z4988 u56 56) u120 120),Z663,Z663⟩,⟨Z1713,Z5998,Z1713,Z1713⟩,⟨Z2605,Z7003,Z2605,Z2605⟩,⟨Z3635,(R Z7766 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1898,(R Z6434 u108 108),Z1898,Z1898⟩,⟨(R Z2795 u56 56),(R (R Z7198 u80 80) u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5254 u117 117),Z980,Z980⟩,⟨Z1954,(R (R Z6554 u28 28) u108 108),Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7273 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4459 u56 56) u120 120),Z290,Z290⟩,⟨(R u71 Z1165 71),Z5603,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u42 Z2151 42),(R (R Z6789 u80 80) u108 108),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3204 126),(R Z7515 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4876,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u27 Z1558 27),(R (R Z5825 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2458,Z6890,Z2458,Z2458⟩,⟨Z3500,(R Z7688 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5044 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1764 u106 106),Z6118,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,(R Z7046 u99 99),Z2661,Z2661⟩,⟨Z3707,Z7803,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5292,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6646 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1210,Z1210⟩,⟨(R u42 Z2254 42),(R Z6811 u99 99),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3322,(R Z7547 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z553,(R (R (R Z4902 u56 56) u120 120) u127 127),Z553,Z553⟩,⟨Z1614,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1614,Z1614⟩,⟨Z2507,(R (R Z6939 u80 80) u99 99),Z2507,Z2507⟩,⟨Z3548,(R Z7715 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨Z1827,(R Z6206 u99 99),Z1827,Z1827⟩,⟨(R Z2689 u56 56),(R Z7100 u99 99),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3756,Z7848,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,Z5515,Z1107,Z1107⟩,⟨Z2043,(R Z6721 u28 28),Z2043,Z2043⟩,⟨(R u57 (R u27 Z3031 27) 57),(R (R Z7445 u28 28) u80 80),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4733 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R Z5699 u56 56) u120 120),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R Z2321 u13 13),(R Z6843 u28 28),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3373,(R (R Z7590 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u77 Z628 77),Z4966,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2576,(R Z6978 u108 108),Z2576,Z2576⟩,⟨Z3594,(R (R Z7749 u28 28) u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u26 Z866 26),(R Z5146 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1863,Z6378,Z1863,Z1863⟩,⟨Z2735,Z7150,Z2735,Z2735⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4241 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R Z5571 u127 127),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R Z6749 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),(R (R Z7468 u80 80) u99 99),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4779,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u77 Z1476 77),(R (R Z5735 u56 56) u120 120),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2401,(R Z6863 u99 99),Z2401,Z2401⟩,⟨Z3430,(R Z7628 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R (R Z4999 u56 56) u120 120),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R u42 Z1727 42),(R Z6014 u108 108),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2611,Z7010,Z2611,Z2611⟩,⟨Z3647,(R Z7772 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u27 Z919 27),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R Z1919 u69 69),(R Z6466 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7220 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,Z5224,Z956,Z956⟩,⟨Z1924,(R Z6506 u99 99),Z1924,Z1924⟩,⟨Z2840,Z7243,Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4391,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5580 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6756,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7483 u80 80) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4813,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1495,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1495,Z1495⟩,⟨Z2417,(R Z6870 u108 108),Z2417,Z2417⟩,⟨Z3456,(R Z7639 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5010,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1741,Z6032,Z1741,Z1741⟩,⟨Z2623,(R (R Z7018 u99 99) u108 108),Z2623,Z2623⟩,⟨Z3663,(R Z7787 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z992 u28 28),Z5262,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1969,(R Z6588 u108 108),Z1969,Z1969⟩,⟨(R u57 Z2942 57),Z7286,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4541 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5631 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z6796 u28 28),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R Z3232 u64 64),(R (R Z7524 u28 28) u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,Z4883,Z493,Z493⟩,⟨(R u27 Z1571 27),(R (R Z5834 u117 117) u127 127),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2475 u64 64),Z6895,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3509,(R Z7694 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z770,(R (R (R Z5051 u56 56) u117 117) u120 120),Z770,Z770⟩,⟨(R Z1790 u43 43),Z6138,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2666,(R Z7077 u80 80),Z2666,Z2666⟩,⟨Z3715,(R Z7812 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z7422 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4698 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),Z5661,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2259,Z6818,Z2259,Z2259⟩,⟨Z3333,(R Z7563 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z564,(R Z4916 u84 84),Z564,Z564⟩,⟨Z1634,(R Z5852 u127 127),Z1634,Z1634⟩,⟨(R u57 Z2522 57),(R Z6952 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3568,(R Z7728 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5114 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,(R Z6318 u80 80),Z1832,Z1832⟩,⟨Z2706,(R Z7118 u28 28),Z2706,Z2706⟩,Z3763⟩⟩,⟨⟨⟨Z158,(R Z4142 u84 84),Z158,Z158⟩,⟨Z1113,(R (R Z5529 u56 56) u120 120),Z1113,Z1113⟩,⟨(R Z2055 u56 56),(R Z6733 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R (R Z7452 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4748 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u110 110),(R Z6849 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3382,(R Z7595 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u77 Z641 77),Z4977,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u58 58),(R Z6993 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,(R (R Z7755 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5171 u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6406,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2772,Z7164,Z2772,Z2772⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z5241,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1931,Z6526,Z1931,Z1931⟩,⟨(R Z2849 u56 56),(R (R Z7253 u28 28) u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z269,(R Z4418 u127 127),Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6762,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3191 62),(R Z7494 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4835 u56 56) u120 120),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u126 Z1541 126),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,(R Z6879 u108 108),Z2429,Z2429⟩,⟨Z3471,(R Z7660 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5033 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,Z6058,Z1754,Z1754⟩,⟨Z2637,(R Z7031 u108 108),Z2637,Z2637⟩,⟨Z3675,Z7794,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3903 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z5267 u127 127),Z1044,Z1044⟩,⟨(R Z1975 u110 110),Z6622,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),(R Z7400 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4627,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R Z5639 u117 117),Z1193,Z1193⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6802 u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨(R u126 Z3303 126),(R Z7529 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4888 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1600 u91 91),(R Z5839 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2480 u64 64),Z6899,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,(R Z7701 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z778,(R Z5060 u84 84),Z778,Z778⟩,⟨Z1820,Z6162,Z1820,Z1820⟩,⟨Z2674,Z7083,Z2674,Z2674⟩,⟨Z3737,(R Z7825 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5304 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7434 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R (R (R Z4711 u56 56) u117 117) u120 120),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5687,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u43 43),(R Z6832 u99 99),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3351,(R Z7581 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z586,Z4924,Z586,Z586⟩,⟨Z1643,(R (R Z5859 u117 117) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R Z6964 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z7739 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5126 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6350,Z1836,Z1836⟩,⟨(R Z2716 u84 84),(R (R Z7133 u28 28) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3778⟩⟩,⟨⟨⟨Z164,(R (R (R Z4179 u56 56) u84 84) u120 120),Z164,Z164⟩,⟨Z1118,(R Z5538 u117 117),Z1118,Z1118⟩,⟨Z2067,(R Z6738 u28 28),Z2067,Z2067⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7458 u80 80),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4762 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5728 u117 117),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2358 62),Z6854,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,(R Z7605 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z4984,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,(R Z6999 u28 28),Z2598,Z2598⟩,⟨Z3620,(R Z7762 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5176 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z6422 u99 99),Z1893,Z1893⟩,⟨(R u62 Z2789 62),Z7172,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5246 u127 127),Z974,Z974⟩,⟨Z1950,(R (R Z6542 u28 28) u99 99),Z1950,Z1950⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7267,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z287,Z4441,Z287,Z287⟩,⟨(R u71 Z1158 71),Z5596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u42 Z2145 42),(R (R Z6783 u28 28) u80 80),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u126 Z3200 126),(R Z7505 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4847,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,⟨Z1553,Z5821,Z1553,Z1553⟩,⟨(R u107 Z2440 107),Z6887,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3489,(R (R Z7669 u99 99) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5040,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1761,Z6094,Z1761,Z1761⟩,⟨Z2648,Z7039,Z2648,Z2648⟩,⟨Z3691,(R Z7800 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3974,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R (R Z5289 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z6634 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R (R Z7407 u80 80) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4647 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R Z5646 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6808 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3318,(R Z7539 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z548,(R (R Z4895 u56 56) u120 120),Z548,Z548⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5843 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6913 u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3545,Z7710,Z3545,Z3545⟩⟩,⟨⟨Z782,(R Z5068 u84 84),Z782,Z782⟩,⟨Z1824,Z6190,Z1824,Z1824⟩,⟨Z2681,(R Z7091 u108 108),Z2681,Z2681⟩,⟨Z3750,(R Z7843 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5310 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2030,Z6717,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R (R Z7440 u80 80) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5693,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2318 u13 13),(R Z6839 u28 28),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3357,Z7587,Z3357,Z3357⟩⟩,⟨⟨(R Z596 u108 108),(R Z4933 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z5866 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2567,Z6973,Z2567,Z2567⟩,⟨Z3589,(R (R Z7744 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,Z6366,Z1856,Z1856⟩,⟨Z2723,(R Z7145 u99 99),Z2723,Z2723⟩,Z3784⟩⟩,⟨⟨⟨Z185,Z4199,Z185,Z185⟩,⟨Z1124,(R (R Z5563 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z2077 u120 120),(R Z6744 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R (R Z7464 u80 80) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z396 1),Z4776,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1471 u13 13) u30 30),Z5732,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u62 (R u42 Z2365 42) 62),(R Z6859 u108 108),(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3425,(R Z7616 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z665,Z4989,Z665,Z665⟩,⟨(R u42 Z1714 42),(R Z6002 u99 99),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2607,Z7004,Z2607,Z2607⟩,⟨Z3642,(R Z7768 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z915 u90 90),(R Z5181 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,Z6442,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z7211 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5255 u56 56) u120 120),Z982,Z982⟩,⟨Z1957,(R Z6562 u28 28),Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7274 u99 99) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,Z4462,Z291,Z291⟩,⟨(R u71 Z1167 71),(R (R Z5605 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u42 Z2154 42),(R Z6791 u80 80),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u126 Z3206 126),(R Z7518 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4877,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u27 Z1560 27),(R (R Z5829 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2459,(R Z6891 u28 28),Z2459,Z2459⟩,⟨Z3501,(R Z7689 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z6126,Z1771,Z1771⟩,⟨(R Z2662 u99 99),Z7048,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3708,(R Z7804 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5294 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),(R Z6658 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R Z7416 u80 80) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4671 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5652 u127 127),Z1222,Z1222⟩,⟨(R u42 Z2255 42),Z6813,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3323,(R (R Z7548 u99 99) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z555,(R Z4908 u84 84),Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5848 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6941 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7716 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5072 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R Z6218 u108 108),Z1828,Z1828⟩,⟨(R Z2691 u56 56),Z7102,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3757,(R Z7849 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4118 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5516,Z1108,Z1108⟩,⟨Z2048,Z6723,Z2048,Z2048⟩,⟨(R u57 (R u27 Z3033 27) 57),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4734,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5700,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2332,(R (R Z6844 u28 28) u108 108),Z2332,Z2332⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z629 77),Z4971,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1659,(R (R Z5871 u117 117) u127 127),Z1659,Z1659⟩,⟨Z2579,(R Z6982 u28 28),Z2579,Z2579⟩,⟨Z3595,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5147 u84 84) u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6382,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2740,(R Z7153 u99 99),Z2740,Z2740⟩,Z3801⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4242 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R Z5573 u117 117),Z1128,Z1128⟩,⟨(R Z2081 u120 120),Z6750,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7469 u80 80) u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4780 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u77 Z1481 77),(R Z5739 u117 117),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2404,(R Z6864 u99 99),Z2404,Z2404⟩,⟨Z3451,(R Z7629 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u77 Z683 77),(R Z5001 u127 127),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u42 Z1729 42),Z6022,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2612,Z7011,Z2612,Z2612⟩,⟨Z3649,(R Z7776 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u27 Z926 27),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6472,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2825,Z7222,Z2825,Z2825⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34374 ok34374)
