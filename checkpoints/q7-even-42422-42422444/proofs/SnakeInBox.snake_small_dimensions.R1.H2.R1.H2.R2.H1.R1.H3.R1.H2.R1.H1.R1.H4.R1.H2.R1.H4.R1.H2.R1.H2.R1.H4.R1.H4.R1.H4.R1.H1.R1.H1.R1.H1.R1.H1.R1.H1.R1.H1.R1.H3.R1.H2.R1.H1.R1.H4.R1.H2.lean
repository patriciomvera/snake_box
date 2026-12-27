import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s26234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026943867054456856) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 13691240524) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882121) (lf 7453340366678639755276) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (node (lf 20669939732) (lf 136347495776346) (lf 20669939732) (lf 20669939732)) (node (lf 15101321425) (lf 8191147092427720228900) (lf 15101321425) (lf 15101321425)) (lf 3244363)) (node (node (lf 116558232961156) (lf 9150503889449974857772) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 134702523793446) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 1071975465952673860) (lf 136904835899593) (lf 136904835899593)) (lf 3375485)) (node (node (lf 105563720745104) (lf 112163608428616) (lf 105563720745104) (lf 105563720745104)) (node (lf 6375989323) (lf 8191147077034557440008) (lf 6375989323) (lf 6375989323)) (lf 2040055) (lf 868363))) (node (node (node (lf 1597587) (lf 1008892084880736284) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8412724220483030745172) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930389) (lf 8560036929110215540756) (lf 136904298930389) (lf 136904298930389)) (lf 3391773)) (node (node (lf 1695889) (lf 112156226453544) (lf 1695889) (lf 1695889)) (node (lf 12684976283) (lf 126459138850916) (lf 12684976283) (lf 12684976283)) (node (lf 1035953273856082082) (lf 7969786164642314584102) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342681)) (node (node (lf 1261056275853262856) (lf 94566456410156) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1646665) (lf 1103509464806129726) (lf 1646665) (lf 1646665)) (lf 7315742765) (lf 6039994375)) (node (node (lf 1017906985415508131) (lf 109959619231816) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 12396576851988690042896) (lf 7969903241739952013320) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9187586568371679461560) (lf 136347495235608))) (node (node (node (lf 11074117765) (lf 918820091930968092) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 136347495645270) (lf 7449485359) (lf 7449485359)) (node (lf 6510321755) (lf 6493992586751244533782) (lf 6510321755) (lf 6510321755)) (lf 3244331)) (node (node (lf 1187981) (lf 704552) (lf 1187981) (lf 1187981)) (node (lf 1432213954964602910) (lf 1103472077786349576) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1892455) (lf 1044936280029069354) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 10537361557) (lf 94566456573996) (lf 10537361557) (lf 10537361557)) (node (lf 15638012041) (lf 6051198663690790535176) (lf 15638012041) (lf 15638012041)) (lf 16040706222) (lf 1116987274916986924)) (node (node (lf 125355869642884) (lf 954875278302806092) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (lf 69826438225983) (lf 13422362648))) (node (node (node (lf 13422952585) (lf 1008892084881113116) (lf 13422952585) (lf 13422952585)) (node (lf 16040583343) (lf 8456585302) (lf 16040583343) (lf 16040583343)) (node (lf 69825364418639) (lf 972878684917268506) (lf 69825364418639) (lf 69825364418639)) (lf 3277119)) (node (node (lf 10403111059) (lf 136347495776296) (lf 10403111059) (lf 10403111059)) (node (lf 106115557171377) (lf 1103509461450686476) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 936859785516154954) (lf 1908841) (lf 1908841)) (lf 3244399)) (node (node (lf 1302683) (lf 105561572687936) (lf 1302683) (lf 1302683)) (node (lf 51132458688581) (lf 6493992579054663139336) (lf 51132458688581) (lf 51132458688581)) (lf 2007251) (lf 7114244107)) (node (node (lf 26940786647049) (lf 1117004865827717196) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530389) (lf 7453178237092054122508) (lf 119311307530389) (lf 119311307530389)) (lf 3178761) (lf 14227767320)))) (node (node (node (node (lf 286731) (lf 15301640216) (lf 286731) (lf 286731)) (node (lf 59926672416781) (lf 1026937269984608340) (lf 59926672416781) (lf 59926672416781)) (node (lf 66526963769429) (lf 8191264172823892541452) (lf 66526963769429) (lf 66526963769429)) (lf 3277079)) (node (node (lf 112711552835717) (lf 10470015004) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819308695) (lf 136347898544218) (lf 12819308695) (lf 12819308695)) (node (lf 17248821465) (lf 936849888569327652) (lf 17248821465) (lf 17248821465)) (lf 3244369)) (node (node (lf 47830836387863) (lf 8412670155297269645356) (lf 47830836387863) (lf 47830836387863)) (node (lf 97926090784102505085681668) (lf 1103509463195516966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 8781650089261079969866) (lf 136355080093896) (lf 136355080093896)) (lf 3473789)) (node (node (lf 123158188507280) (lf 8265096218100487585864) (lf 123158188507280) (lf 123158188507280)) (node (lf 1712335) (lf 909828288926007304) (lf 1712335) (lf 1712335)) (lf 206716307161192) (lf 16644137080))) (node (node (node (lf 872488965) (lf 7822194192156302082076) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 125358553464916) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159866671304) (lf 8560081965106489327636) (lf 123159866671304) (lf 123159866671304)) (lf 3227941)) (node (node (lf 1433759) (lf 13690830888) (lf 1433759) (lf 1433759)) (node (lf 104466222497946) (lf 136354743648356) (lf 104466222497946) (lf 104466222497946)) (node (lf 57731139018789) (lf 101166210383910) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 10404368998033136959498) (lf 1116987273641672748) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57730333745221) (lf 1103503968992739416) (lf 57730333745221) (lf 57730333745221)) (lf 15906676941) (lf 85770362912779)) (node (node (lf 55528357437477) (lf 8486529204579442917448) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709085573325) (lf 8560226073697495678984) (lf 123709085573325) (lf 123709085573325)) (lf 1007707) (lf 94563771711512))) (node (node (node (lf 319495) (lf 918820093004709916) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 123152416637014) (lf 4228243495) (lf 4228243495)) (node (lf 6510321749) (lf 6494019608349008805910) (lf 6510321749) (lf 6510321749)) (lf 3440941)) (node (node (lf 11879456905) (lf 7114276904) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 134702523547656) (lf 12953575583) (lf 12953575583)) (node (lf 15638257891) (lf 999895880608284720) (lf 15638257891) (lf 15638257891)) (lf 3408231)) (node (node (lf 10537312397) (lf 7822320312737077985344) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 7969660047360073564168) (lf 1663051) (lf 1663051)) (lf 974947) (lf 13422911560)) (node (node (lf 10847144907794660253702) (lf 112156226535500) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14295916691) (lf 7674512144379207122956) (lf 14295916691) (lf 14295916691)) (lf 17249018081) (lf 112155958018072))) (node (node (node (lf 352267) (lf 85770363387932) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 1026943867054456922) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123160269275294) (lf 8781650062872800903194) (lf 123160269275294) (lf 123160269275294)) (lf 3408193)) (node (node (lf 1946329107) (lf 136347898544168) (lf 1946329107) (lf 1946329107)) (node (lf 17248559281) (lf 134702523645972) (lf 17248559281) (lf 17248559281)) (node (lf 66527500755017) (lf 972891881070067792) (lf 66527500755017) (lf 66527500755017)) (lf 3482023)) (node (node (lf 10671579287) (lf 105561572720704) (lf 10671579287) (lf 10671579287)) (node (lf 130306155323595) (lf 8191093033839028895752) (lf 130306155323595) (lf 130306155323595)) (lf 135256306630866) (lf 8456421387)) (node (node (lf 10920688686960707141640) (lf 123158993305676) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 134154915848340) (lf 828753600296828940) (lf 134154915848340) (lf 134154915848340)) (lf 3293449) (lf 123151745466392)))) (node (node (node (node (lf 1138821) (lf 16643981336) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 1117009263874195540) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865689) (lf 828744804740546580) (lf 66526426865689) (lf 66526426865689)) (lf 3490073)) (node (node (lf 7527046280383705464964) (lf 1008900880973791272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104465954029718) (lf 126458870415456) (lf 104465954029718) (lf 104465954029718)) (node (lf 7181475939) (lf 1044925280483311652) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 10671546515) (lf 9150539918246993887276) (lf 10671546515) (lf 10671546515)) (node (lf 15503794371) (lf 134701986119728) (lf 15503794371) (lf 15503794371)) (node (lf 109412288176133265261609034) (lf 8560289168072744091736) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3383707)) (node (node (lf 2885984291) (lf 109957203279944) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 1044936277747367944) (lf 14966972619) (lf 14966972619)) (lf 136905775325369) (lf 954848888546885656))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1117009263874359380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52233044189259) (lf 1071957876316946452) (lf 52233044189259) (lf 52233044189259)) (lf 3227943)) (node (node (lf 1187857) (lf 1008922871206674472) (lf 1187857) (lf 1187857)) (node (lf 1548461) (lf 15436071014) (lf 1548461) (lf 1548461)) (node (lf 13134568224772871192612) (lf 999900283486847014) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408225)) (node (node (lf 711654513434574986) (lf 123156845821996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 57729796874249) (lf 1103512766159634536) (lf 57729796874249) (lf 57729796874249)) (lf 1957999) (lf 327691)) (node (node (lf 88255274378863047984037892) (lf 13422641224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123709085556881) (lf 8560289124092278980616) (lf 123709085556881) (lf 123709085556881)) (lf 208915397443676) (lf 105558888153112))) (node (node (node (lf 79790579942186610048679940) (lf 954848888949997596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 125351439925334) (lf 11879702695) (lf 11879702695)) (node (lf 6241820701) (lf 972878684648833046) (lf 6241820701) (lf 6241820701)) (lf 3211569)) (node (node (lf 14027202705) (lf 15033172008) (lf 14027202705) (lf 14027202705)) (node (lf 175926223028272) (lf 1103500665089097736) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 8781623053369664536624) (lf 16577798375) (lf 16577798375)) (lf 3309929)) (node (node (lf 846763051944411276) (lf 918839884214009920) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 927853687049044106) (lf 6493929528659879837704) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007699) (lf 13690830859)) (node (node (lf 15503581351) (lf 13690912844) (lf 15503581351) (lf 15503581351)) (node (lf 51133264076821) (lf 8781316788803793485836) (lf 51133264076821) (lf 51133264076821)) (lf 3187075) (lf 112157300195352))) (node (node (node (lf 1400971) (lf 1116978477548650524) (lf 1400971) (lf 1400971)) (node (lf 105564995961004) (lf 123153758814298) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690018385) (lf 8560036937906308562980) (lf 53332690018385) (lf 53332690018385)) (lf 3547567)) (node (node (lf 5704458261) (lf 109962706092076) (lf 5704458261) (lf 5704458261)) (node (lf 1728707) (lf 1103509462390210586) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 1044953873154637912) (lf 66527500738601) (lf 66527500738601)) (lf 3408249)) (node (node (lf 14966579351) (lf 12885770304) (lf 14966579351) (lf 14966579351)) (node (lf 114362968260748) (lf 828753600028393480) (lf 114362968260748) (lf 114362968260748)) (lf 2023543) (lf 737287)) (node (node (lf 90068884478223274941366282) (lf 125358016593996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1777753) (lf 8560054939110678544396) (lf 1777753) (lf 1777753)) (lf 3244301) (lf 136347495612440)))) (node (node (node (node (lf 1204363) (lf 918820090991149084) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 116555346821204) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426767385) (lf 7969732111551181389844) (lf 66526426767385) (lf 66526426767385)) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 94566456066088) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135252682260630) (lf 123153758896224) (lf 135252682260630) (lf 135252682260630)) (node (lf 15369789635) (lf 8560289139485441769508) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 48929945346057) (lf 1026915279752052780) (lf 48929945346057) (lf 48929945346057)) (node (lf 126457663258818) (lf 16443179076) (lf 126457663258818) (lf 126457663258818)) (lf 109412288176132714901618730) (lf 3506559)) (node (node (lf 15235063971) (lf 1117002666804428872) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 972852292208853000) (lf 16040845519) (lf 16040845519)) (lf 136904835801273) (lf 10469212184))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 123151745499222) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 7674755343157132083220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408169)) (node (node (lf 3288473609) (lf 116556688949288) (lf 3288473609) (lf 3288473609)) (node (lf 12684992669) (lf 136347898544234) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041039229092) (lf 8191327237512327004198) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539297)) (node (node (lf 1279072873654468628) (lf 1026915281496997932) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15638077641) (lf 6493884492663606050824) (lf 15638077641) (lf 15638077641)) (lf 13503516619794991923246) (lf 94564040146955)) (node (node (lf 125355869642914) (lf 954875276960628812) (lf 125355869642914) (lf 125355869642914)) (node (lf 1008921229322190992) (lf 6051198665889813790732) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2007277) (lf 109956934729752))) (node (node (node (lf 79791760605869320014209030) (lf 116558702215196) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 15435874390) (lf 12819226795) (lf 12819226795)) (node (lf 69825498701915) (lf 828753601236353050) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 1812127763) (lf 125352782102568) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 1103473177566429196) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 114361557975108) (lf 16577847527) (lf 16577847527)) (lf 3441003)) (node (node (lf 6375596059) (lf 954868679890862144) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 7674539163777948139528) (lf 1679437) (lf 1679437)) (lf 679987) (lf 1026937269984591883)) (node (node (lf 57727112241189) (lf 1026932871938129996) (lf 57727112241189) (lf 57727112241189)) (node (lf 12544200349672429731860) (lf 675616914483101708) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3416479) (lf 116554273030168))) (node (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 125352782102618) (lf 105564995944592) (lf 105564995944592)) (node (lf 1585320401457348688) (lf 828759099465662500) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408201)) (node (node (lf 117108525670533) (lf 8265060173910305767468) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530236715075) (lf 1103500666968145956) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282196222757367775272) (lf 936859778536783940) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506553)) (node (node (lf 15101075615) (lf 1116998269160849472) (lf 15101075615) (lf 15101075615)) (node (lf 1695823) (lf 6494019600652427411464) (lf 1695823) (lf 1695823)) (lf 8523800679) (lf 15033171979)) (node (node (lf 11745452195) (lf 13691076684) (lf 11745452195) (lf 11745452195)) (node (lf 48934106603545) (lf 101164465553420) (lf 48934106603545) (lf 48934106603545)) (lf 3162383) (lf 7114276888))))) (node (node (node (node (node (lf 155653) (lf 15033171992) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1117004866230616140) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106505241) (lf 909804095509397516) (lf 48934106505241) (lf 48934106505241)) (lf 3195157)) (node (node (lf 112711552868493) (lf 10469851164) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328146415636) (lf 8456585306) (lf 169328146415636) (lf 169328146415636)) (node (lf 17248821471) (lf 8560081973902582349860) (lf 17248821471) (lf 17248821471)) (lf 3342667)) (node (node (lf 954848892909928580) (lf 918828890439909420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 134701315031078) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117020816129425608) (lf 1044957166320730180) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869)) (node (node (lf 123155906789520) (lf 9150503904843137646664) (lf 123155906789520) (lf 123155906789520)) (node (lf 7449731147) (lf 8560081958509419560968) (lf 7449731147) (lf 7449731147)) (lf 2023655) (lf 1138794))) (node (node (node (lf 1597603) (lf 1026906483658653724) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 8486511196778003169364) (lf 130304007577765) (lf 130304007577765)) (node (lf 136903762026697) (lf 6494019607249497178132) (lf 136903762026697) (lf 136903762026697)) (lf 3440925)) (node (node (lf 1302667) (lf 1008918473160097832) (lf 1302667) (lf 1302667)) (node (lf 12819194011) (lf 15301689444) (lf 12819194011) (lf 12819194011)) (node (lf 1876069) (lf 8191147093527231856678) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 1261056275853246472) (lf 1026915279752085548) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933703852101) (lf 134704670638148) (lf 48933703852101) (lf 48933703852101)) (lf 7315693645) (lf 196619)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 8560199052099731406856) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9445854496202495295672) (lf 864785690750451736))) (node (node (node (lf 11074183301) (lf 8265060165114212745244) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 8456454230) (lf 3154468903) (lf 3154468903)) (node (lf 6241869909) (lf 8191093041535610290198) (lf 6241869909) (lf 6241869909)) (lf 3309867)) (node (node (lf 11879456909) (lf 136347495612456) (lf 11879456909) (lf 11879456909)) (node (lf 1581247) (lf 1103473177297993736) (lf 1581247) (lf 1581247)) (node (lf 61029942616103) (lf 936849889374634032) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 10537361549) (lf 136350985551916) (lf 10537361549) (lf 10537361549)) (node (lf 128107668971721) (lf 6124985639985762959368) (lf 128107668971721) (lf 128107668971721)) (lf 131407076245678) (lf 12885426187)) (node (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529118) (lf 1117002666804314136))) (node (node (node (lf 1138699) (lf 1026906483659030556) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 16643981398) (lf 1450033) (lf 1450033)) (node (lf 15034212558) (lf 936833390257668122) (lf 15034212558) (lf 15034212558)) (lf 3309887)) (node (node (lf 14161207443) (lf 8456585256) (lf 14161207443) (lf 14161207443)) (node (lf 12953559217) (lf 1103473178103300116) (lf 12953559217) (lf 12953559217)) (node (lf 66527500755045) (lf 972888582535184458) (lf 66527500755045) (lf 66527500755045)) (lf 3285391)) (node (node (lf 1302679) (lf 105560230543424) (lf 1302679) (lf 1302679)) (node (lf 42336231399437) (lf 828752500516749320) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 704523)) (node (node (lf 57727649128485) (lf 112158642487372) (lf 57727649128485) (lf 57727649128485)) (node (lf 134154915848402) (lf 7453223273088327909388) (lf 134154915848402) (lf 134154915848402)) (lf 3211529) (lf 1117009263874179096)))) (node (node (node (node (lf 286739) (lf 15435874328) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 1035944469373567060) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332287332377) (lf 8560199054298754662412) (lf 53332287332377) (lf 53332287332377)) (lf 3293463)) (node (node (lf 112711552966797) (lf 918828887084204072) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416508055) (lf 8486529217773582450784) (lf 12416508055) (lf 12416508055)) (node (lf 17248821457) (lf 972878685588357156) (lf 17248821457) (lf 17248821457)) (lf 3342673)) (node (node (lf 10256524826167014998022) (lf 8486457131592242069548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926681079912863791333380) (lf 1103512761730449446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 8781695125257353756746) (lf 136355080077512) (lf 136355080077512)) (lf 3506557)) (node (node (lf 123158188490896) (lf 116561655005256) (lf 123158188490896) (lf 123158188490896)) (node (lf 14966989007) (lf 936849886690279432) (lf 14966989007) (lf 14966989007)) (lf 206716307161176) (lf 1032203))) (node (node (node (lf 1409359877) (lf 8412490002516081475612) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 9150611997831264501844) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 101165002424340) (lf 136354476007636) (lf 136354476007636)) (lf 3309861)) (node (node (lf 1695903) (lf 1117004865827602472) (lf 1695903) (lf 1695903)) (node (lf 12617859226) (lf 15301853284) (lf 12617859226) (lf 12617859226)) (node (lf 13134568226422340206660) (lf 909828290939273254) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3490139)) (node (node (lf 10671595675) (lf 94566456442924) (lf 10671595675) (lf 10671595675)) (node (lf 48933166948361) (lf 1103509466550960216) (lf 48933166948361) (lf 48933166948361)) (lf 15906676909) (lf 6040125451)) (node (node (lf 6778331173) (lf 125357748158536) (lf 6778331173) (lf 6778331173)) (node (lf 123709085573321) (lf 8191327221019652587528) (lf 123709085573321) (lf 123709085573321)) (lf 1007725) (lf 11543085080))) (node (node (node (lf 1122313) (lf 112160655638556) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 15033172054) (lf 7449468967) (lf 7449468967)) (node (lf 6510321741) (lf 828759098526138390) (lf 6510321741) (lf 6510321741)) (lf 3457325)) (node (node (lf 14026940553) (lf 737320) (lf 14026940553) (lf 14026940553)) (node (lf 1564847) (lf 1103486371437723656) (lf 1564847) (lf 1564847)) (node (lf 128108608643239) (lf 7969930285327948841008) (lf 128108608643239) (lf 128108608643239)) (lf 3457383)) (node (node (lf 12684861589) (lf 900825484362317888) (lf 12684861589) (lf 12684861589)) (node (lf 58829979623499) (lf 8559955857719852957704) (lf 58829979623499) (lf 58829979623499)) (lf 974931) (lf 954875276826345483)) (node (node (lf 10847144907794593103878) (lf 1008918473160179788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116562394103954) (lf 7969660049559096819724) (lf 116562394103954) (lf 116562394103954)) (lf 17249018049) (lf 112156226453528))) (node (node (node (lf 614411) (lf 1008892084881145884) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 123152416637018) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123160269275294) (lf 6494001601647080685604) (lf 123160269275294) (lf 123160269275294)) (lf 3440961)) (node (node (lf 1946361877) (lf 8412580083304722071596) (lf 1946361877) (lf 1946361877)) (node (lf 1597507) (lf 1103509461987557396) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 999913478834339920) (lf 66527500754985) (lf 66527500754985)) (lf 3359091)) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082829) (lf 8560027915313891016712) (lf 114912724082829) (lf 114912724082829)) (lf 2040053) (lf 9329164374)) (node (node (lf 10920940892388331913224) (lf 9150593979034708475980) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 52232775720983) (lf 7453232280287582666764) (lf 52232775720983) (lf 52232775720983)) (lf 3326217) (lf 125351037157400)))) (node (node (node (node (lf 1204357) (lf 1032216) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786243596) (lf 116556688965716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769417) (lf 6125057704176870785044) (lf 66526963769417) (lf 66526963769417)) (lf 3522841)) (node (node (lf 253969) (lf 1026915279751708712) (lf 253969) (lf 253969)) (node (lf 135252682408102) (lf 1035951068054077536) (lf 135252682408102) (lf 135252682408102)) (node (lf 6778806339) (lf 8191327236412815376420) (lf 6778806339) (lf 6778806339)) (lf 3473749)) (node (node (lf 10604437650) (lf 954857687458938924) (lf 10604437650) (lf 10604437650)) (node (lf 15503843529) (lf 1103496269726875696) (lf 15503843529) (lf 15503843529)) (lf 109412288176133265261609002) (lf 3408255)) (node (node (lf 2886000675) (lf 1008916274136924232) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 7969849198544423469064) (lf 16040714443) (lf 16040714443)) (lf 141303956185305) (lf 85767678558232))) (node (node (node (lf 4630618117) (lf 864776898818342940) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 116556689129556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133398212635) (lf 909808493555908628) (lf 51133398212635) (lf 51133398212635)) (lf 3260711)) (node (node (lf 1140957193) (lf 1026937269984591912) (lf 1140957193) (lf 1140957193)) (node (lf 1548445) (lf 1117019159881777254) (lf 1548445) (lf 1548445)) (node (lf 13134568226422339960868) (lf 1044936279760633894) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3440993)) (node (node (lf 1286173) (lf 1026915280154820652) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 5460866824533992112136) (lf 57730333745161) (lf 57730333745161)) (lf 69826438324327) (lf 1138728)) (node (node (lf 125905692565667) (lf 136352864600136) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085524113) (lf 8781695088973470040072) (lf 123709085524113) (lf 123709085524113)) (lf 2105589) (lf 12885426200))) (node (node (node (lf 79791760533807327459983364) (lf 8265096193911231774748) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819243183) (lf 15301640278) (lf 12819243183) (lf 12819243183)) (node (lf 6241755165) (lf 909809593067536406) (lf 6241755165) (lf 6241755165)) (lf 3244337)) (node (node (lf 1204243) (lf 1117015860944044072) (lf 1204243) (lf 1204243)) (node (lf 21475369022) (lf 1103509461182251016) (lf 21475369022) (lf 21475369022)) (node (lf 15638257831) (lf 8781695110963702595632) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (node (lf 927853687049044106) (lf 828744803935240200) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007667) (lf 13691347020)) (node (node (lf 126455515504802) (lf 1117004865827684428) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933972254741) (lf 6051207673089068548108) (lf 48933972254741) (lf 48933972254741)) (lf 3227907) (lf 13690830872))) (node (node (node (lf 1663115) (lf 85770363420700) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 1035953265466703962) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332555800657) (lf 828755800930730020) (lf 53332555800657) (lf 53332555800657)) (lf 3195205)) (node (node (lf 5704491029) (lf 7822338316140471222316) (lf 5704491029) (lf 5704491029)) (node (lf 1859779) (lf 1103473179177041956) (lf 1859779) (lf 1859779)) (node (lf 57731139051561) (lf 1071975470918910040) (lf 57731139051561) (lf 57731139051561)) (lf 3424633)) (node (node (lf 14966841503) (lf 105561572851776) (lf 14966841503) (lf 14966841503)) (node (lf 1062963875027697804) (lf 7969741112153366380552) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523817079) (lf 737291)) (node (node (lf 10994736874783047434250) (lf 9150611993433217990732) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348821) (lf 7453277316283856453644) (lf 53332287348821) (lf 53332287348821)) (lf 3260685) (lf 8456421400)))) (node (node (node (node (lf 1335435) (lf 954848888546983964) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 14227816532) (lf 95119232770189) (lf 95119232770189)) (node (lf 103971162662587912732344344) (lf 6494001592850987663380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293467)) (node (node (lf 1187979) (lf 12885426216) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 8781695104366632828964) (lf 15369789603) (lf 15369789603)) (lf 3424599)) (node (node (lf 48929945329673) (lf 94565114232876) (lf 48929945329673) (lf 48929945329673)) (node (lf 15436677314) (lf 134704671424600) (lf 15436677314) (lf 15436677314)) (lf 1941613) (lf 3539327)) (node (node (lf 11476983971) (lf 109959619199048) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 999873890375729160) (lf 1712209) (lf 1712209)) (lf 9445854497302812360920) (lf 85770362912792))) (node (node (node (lf 10000343173) (lf 900805695837372444) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 125351037190230) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825608357357895706) (lf 8191327227616722354196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457321)) (node (node (lf 5435957257) (lf 123151745466408) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 16644030584) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 7969786166841337839658) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3375461)) (node (node (lf 1279072873654468620) (lf 126455380754476) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14027399305) (lf 630578719186059272) (lf 14027399305) (lf 14027399305)) (lf 13503584176538181550126) (lf 1026915279751708683)) (node (node (lf 1026915284114751620) (lf 954875277229064268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1008921229322158224) (lf 6124985642184786214924) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007229) (lf 1008916274136809496))) (node (node (node (lf 9664798852) (lf 9150539909450900865052) (lf 9664798852) (lf 9664798852)) (node (lf 16040452267) (lf 126452293746774) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701911) (lf 7453250302382673575962) (lf 69825498701911) (lf 69825498701911)) (lf 3473717)) (node (node (lf 10134659219) (lf 15435874344) (lf 10134659219) (lf 10134659219)) (node (lf 12953575609) (lf 1103478675124649996) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 118759604551748) (lf 16040911015) (lf 16040911015)) (lf 3457387)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 8559982879317617229832) (lf 44535388921925) (lf 44535388921925)) (lf 13651140118577370775602) (lf 116555346771979)) (node (node (lf 26940786663433) (lf 1035940071327088716) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544182333624451366932) (lf 7453160222693544607756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3449251) (lf 1008922871206674456))) (node (node (node (lf 81000833945388945089052676) (lf 9150593952646429409308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 417827) (lf 15435874394) (lf 417827) (lf 417827)) (node (lf 1585320401323098192) (lf 792723698934480932) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490121)) (node (node (lf 85771907383428) (lf 8412634126500250615852) (lf 85771907383428) (lf 85771907383428)) (node (lf 55530505150531) (lf 1103509463061299236) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835916005) (lf 1044946171204288580) (lf 136904835916005) (lf 136904835916005)) (lf 3539321)) (node (node (lf 12953297041) (lf 7822338331533634011208) (lf 12953297041) (lf 12953297041)) (node (lf 5436465227) (lf 828759097586614280) (lf 5436465227) (lf 5436465227)) (lf 8523800663) (lf 15301640203)) (node (node (lf 783720904639398026) (lf 1117004865827848268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53332287348809) (lf 909828289194442764) (lf 53332287348809) (lf 53332287348809)) (lf 3244303) (lf 737304))))) (node (node (node (node (node (lf 286725) (lf 1117015860944044056) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 116554273046612) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882073) (lf 7674755338759085572108) (lf 66526426882073) (lf 66526426882073)) (lf 3162391)) (node (node (lf 95118293049477) (lf 85770363551772) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669825044) (lf 16643981402) (lf 20669825044) (lf 20669825044)) (node (lf 141302345441489) (lf 8781442902787499622436) (lf 141302345441489) (lf 141302345441489)) (lf 3178833)) (node (node (lf 116558702747780) (lf 954857684774584364) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 1103496269055787046) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093924) (lf 1071984262045827140) (lf 136355080093924) (lf 136355080093924)) (lf 3416479)) (node (node (lf 123158188507292) (lf 954873077937373256) (lf 123158188507292) (lf 123158188507292)) (node (lf 7449862223) (lf 8781442887394336833544) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 16643981319))) (node (node (node (lf 873787397950750852) (lf 10469310492) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 103915728511117) (lf 123159530176596) (lf 103915728511117) (lf 103915728511117)) (node (lf 136904298930377) (lf 828759098391920660) (lf 136904298930377) (lf 136904298930377)) (lf 3490077)) (node (node (lf 1433739) (lf 1026932871938015272) (lf 1433739) (lf 1433739)) (node (lf 12752224426) (lf 1117018059967381604) (lf 12752224426) (lf 12752224426)) (node (lf 59930430971973) (lf 8560081975002093977638) (lf 59930430971973) (lf 59930430971973)) (lf 3391835)) (node (node (lf 1269787) (lf 94565114265644) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 134705744511044) (lf 57729796874309) (lf 57729796874309)) (lf 7315693613) (lf 1138712)) (node (node (lf 6778298403) (lf 9150593976835685220424) (lf 6778298403) (lf 6778298403)) (node (lf 12396644407632368042000) (lf 7969930263337716285448) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040507) (lf 900814488306286616))) (node (node (node (lf 73735) (lf 8412634117704157593628) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1026943867054456918) (lf 4228243499) (lf 4228243499)) (node (lf 6241869901) (lf 828753600967917590) (lf 6241869901) (lf 6241869901)) (lf 3375405)) (node (node (lf 14026940557) (lf 8456421416) (lf 14026940557) (lf 14026940557)) (node (lf 12953575599) (lf 1103475376321282056) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012188368994) (lf 972878686393663536) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539301)) (node (node (lf 12684861595) (lf 11543756844) (lf 12684861595) (lf 12684861595)) (node (lf 128107132035209) (lf 6493920521460625080328) (lf 128107132035209) (lf 128107132035209)) (lf 131407076245678) (lf 109960491614280)) (node (node (lf 10846892702916925472774) (lf 9150539935839179931724) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107619411) (lf 666609715228344332) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529086) (lf 109959619084312))) (node (node (node (lf 106507) (lf 10469687324) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1032278) (lf 35737416605737) (lf 35737416605737)) (node (lf 123160269275294) (lf 1044919782925172762) (lf 123160269275294) (lf 123160269275294)) (lf 3350935)) (node (node (lf 14161240211) (lf 16643981352) (lf 14161240211) (lf 14161240211)) (node (lf 12953526449) (lf 1103478675661520916) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498697) (lf 1044946176573243466) (lf 57731273498697) (lf 57731273498697)) (lf 3309935)) (node (node (lf 1564831) (lf 12885639232) (lf 1564831) (lf 1564831)) (node (lf 51132727140421) (lf 7674584199774221926408) (lf 51132727140421) (lf 51132727140421)) (lf 2023635) (lf 1138774)) (node (node (lf 57727112224777) (lf 8412724216084984234060) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098997070630109332) (lf 7969732107153134878732) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227913) (lf 116556688949272)))) (node (node (node (node (lf 548899) (lf 868376) (lf 548899) (lf 548899)) (node (lf 11068262641749675245580) (lf 116555346788436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426865737) (lf 8781559983183671934988) (lf 66526426865737) (lf 66526426865737)) (lf 3326231)) (node (node (lf 6346382602072256233604) (lf 94563771711528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577405095) (lf 125359358771296) (lf 16577405095) (lf 16577405095)) (node (lf 1153045214564909264) (lf 1044936279626416164) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375445)) (node (node (lf 84023517438318590189256710) (lf 954857686116761644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97926681115941660810297348) (lf 1103478677137915946) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030211084363) (lf 8560289163674697580624) (lf 61030211084363) (lf 61030211084363)) (lf 3539325)) (node (node (lf 1335331) (lf 9150539933640156676168) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 972878683709308936) (lf 16040730831) (lf 16040730831)) (lf 206716307046488) (lf 864776894657298456))) (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 126458065109076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136354006204616) (lf 936849887495585812) (lf 136354006204616) (lf 136354006204616)) (lf 3162407)) (node (node (lf 1695919) (lf 116554004594728) (lf 1695919) (lf 1695919)) (node (lf 12752076954) (lf 15435907174) (lf 12752076954) (lf 12752076954)) (node (lf 13134568226422340206628) (lf 936849888703545382) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3318163)) (node (node (lf 10537361555) (lf 8412724198492798189612) (lf 10537361555) (lf 10537361555)) (node (lf 57729259970569) (lf 1103512765085892696) (lf 57729259970569) (lf 57729259970569)) (lf 15906480301) (lf 126453166161960)) (node (node (lf 6778363941) (lf 9150611991234194735176) (lf 6778363941) (lf 6778363941)) (node (lf 123709085556937) (lf 8560262102494514708488) (lf 123709085556937) (lf 123709085556937)) (lf 1007709) (lf 900825483422728216))) (node (node (node (lf 40133852274697) (lf 918820094346887196) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600047) (lf 1117015860944044118) (lf 7449600047) (lf 7449600047)) (node (lf 6510321693) (lf 8560081966206000955414) (lf 6510321693) (lf 6510321693)) (lf 3522861)) (node (node (lf 1450129) (lf 1026943867054456872) (lf 1450129) (lf 1450129)) (node (lf 1564831) (lf 134699301765128) (lf 1564831) (lf 1564831)) (node (lf 16040927463) (lf 8191327243009885143088) (lf 16040927463) (lf 16040927463)) (lf 3506535)) (node (node (lf 12684861581) (lf 109964048269376) (lf 12684861581) (lf 12684861581)) (node (lf 99739700883462732043010058) (lf 6051207670890045292552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974899) (lf 112156226453515)) (node (node (lf 11745419427) (lf 1026932871938097228) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 8191020978444014092300) (lf 1744981) (lf 1744981)) (lf 17248821441) (lf 1008918473160097816))) (node (node (node (lf 1155211) (lf 1026906483659063324) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 15033172058) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966964382) (lf 828753601907441700) (lf 14966964382) (lf 14966964382)) (lf 3506497)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 134702523662358) (lf 5033730115) (lf 5033730115)) (node (lf 57731273269289) (lf 1044949475108126800) (lf 57731273269289) (lf 57731273269289)) (lf 3252619)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (node (lf 130306155323533) (lf 8781388844198808289288) (lf 130306155323533) (lf 130306155323533)) (lf 2007269) (lf 125351037190155)) (node (node (lf 1400875) (lf 1008918475173527628) (lf 1400875) (lf 1400875)) (node (lf 12618104422856315822162) (lf 7453250294686092181516) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178765) (lf 7114244120)))) (node (node (node (node (lf 1335429) (lf 136347898544152) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1008922871206723668) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287234073) (lf 6272631656766815633428) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 647185) (lf 11543085096) (lf 647185) (lf 647185)) (node (lf 135252682408086) (lf 15033253984) (lf 135252682408086) (lf 135252682408086)) (node (lf 7181492323) (lf 8560262117887677497380) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 13745439023113) (lf 94564040491052) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843523) (lf 1103500667773452336) (lf 15503843523) (lf 15503843523)) (lf 109412288176133265261412394) (lf 3441023)) (node (node (lf 11208532131) (lf 109958277021768) (lf 11208532131) (lf 11208532131)) (node (lf 1827023) (lf 909801896486141960) (lf 1827023) (lf 1827023)) (lf 141303956185273) (lf 1008892084880637976))) (node (node (node (lf 4630683653) (lf 900805693153017884) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 136353669906516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909840411) (lf 936830091722784788) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 3288473613) (lf 14227767336) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 16643981418) (lf 12953559213) (lf 12953559213)) (node (lf 130307766132901) (lf 1071957877524906022) (lf 130307766132901) (lf 130307766132901)) (lf 3490145)) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135754527527676485861384) (lf 6051162634893771505672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826438324303) (lf 918828887084204043)) (node (node (lf 125905692565637) (lf 13422805064) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008921229322191048) (lf 5534689831825006821388) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2105581) (lf 918844280247222296))) (node (node (node (lf 79791760605864921497911300) (lf 8486457122796149047324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468655) (lf 1117018059967332438) (lf 16040468655) (lf 16040468655)) (node (lf 1826911) (lf 936831191234412566) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 1543675923) (lf 15301640232) (lf 1543675923) (lf 1543675923)) (node (lf 21475369008) (lf 1103512759717183496) (lf 21475369008) (lf 21475369008)) (node (lf 16040911075) (lf 972881985465417790) (lf 16040911075) (lf 16040911075)) (lf 3359083)) (node (node (lf 2080595991) (lf 9150503900445091135552) (lf 2080595991) (lf 2080595991)) (node (lf 113263389532298) (lf 828747002958528520) (lf 113263389532298) (lf 113263389532298)) (lf 811091) (lf 1117004867103031372)) (node (node (lf 26940786663461) (lf 112158642454604) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995510293) (lf 6272568601973985820684) (lf 51132995510293) (lf 51132995510293)) (lf 3252619) (lf 112158642372632))) (node (node (node (lf 1155085) (lf 8412724189696705167388) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 125351439925338) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12986944728738600517712) (lf 7969759141945038684196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227973)) (node (node (lf 83418980732527781374738436) (lf 918828887755554860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161633475) (lf 1103478676735262756) (lf 14161633475) (lf 14161633475)) (node (lf 66527500509225) (lf 1071984267011932264) (lf 66527500509225) (lf 66527500509225)) (lf 3449251)) (node (node (lf 12953313437) (lf 136352327729216) (lf 12953313437) (lf 12953313437)) (node (lf 129756131049612) (lf 8191102041038283653128) (lf 129756131049612) (lf 129756131049612)) (lf 8121147495) (lf 1138778)) (node (node (lf 11745468587) (lf 1026932873683042380) (lf 11745468587) (lf 11745468587)) (node (lf 48934106603593) (lf 7969786150348663422988) (lf 48934106603593) (lf 48934106603593)) (lf 3293453) (lf 123151745499160)))) (node (node (node (node (lf 1597579) (lf 85767678656540) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 1117009263874228308) (lf 130303739125925) (lf 130303739125925)) (node (lf 103972048137830297449857048) (lf 828753600833699860) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326235)) (node (node (lf 1302673) (lf 13422362664) (lf 1302673) (lf 1302673)) (node (lf 16644571321) (lf 15033417824) (lf 16644571321) (lf 16644571321)) (node (lf 15504007363) (lf 828755801064947750) (lf 15504007363) (lf 15504007363)) (lf 3490135)) (node (node (lf 1261056275853262868) (lf 11543429164) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15436726472) (lf 118759604838488) (lf 15436726472) (lf 15436726472)) (lf 7315742821) (lf 109960491499544)) (node (node (lf 15235080355) (lf 1008916274136957000) (lf 15235080355) (lf 15235080355)) (node (lf 53331750395977) (lf 1044909887320522760) (lf 53331750395977) (lf 53331750395977)) (lf 9445854497302812360888) (lf 94560953106456))) (node (node (node (lf 11074084997) (lf 7822338307344378200092) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 7114276950) (lf 3288719399) (lf 3288719399)) (node (lf 104576584816600607743361050) (lf 8781623037976501747732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162411)) (node (node (lf 5436219409) (lf 125351037157416) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956063) (lf 1103458883646619656) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008066820260004) (lf 8560081977201117233194) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391845)) (node (node (lf 10478164980977407000588) (lf 11543593004) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15638143177) (lf 7453115184498247565320) (lf 15638143177) (lf 15638143177)) (lf 16040902862) (lf 11543085067)) (node (node (lf 125355399856260) (lf 8265096220299510841420) (lf 125355399856260) (lf 125355399856260)) (node (lf 1008921229187940496) (lf 6272559594774731063308) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1941693) (lf 1026930672914726936))) (node (node (node (lf 109960827576452) (lf 954848891365916700) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 868438) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701855) (lf 101165405077530) (lf 69825498701855) (lf 69825498701855)) (lf 3506485)) (node (node (lf 10403094675) (lf 126452293746728) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 134702523580428) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 122058139484228) (lf 16577781927) (lf 16577781927)) (lf 3506539)) (node (node (lf 6375596055) (lf 105560230510656) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140427) (lf 6125057697579801018376) (lf 51132727140427) (lf 51132727140427)) (lf 2023669) (lf 14227767307)) (node (node (lf 57727649128487) (lf 112157300310092) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544200348022960848916) (lf 7674521151578461880332) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3514795) (lf 1026937269984591896))) (node (node (node (lf 81000834017446539126980612) (lf 1008892086894460956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 417811) (lf 126452293746778) (lf 417811) (lf 417811)) (node (lf 15101321433) (lf 7674638258362913259556) (lf 15101321433) (lf 15101321433)) (lf 3162443)) (node (node (lf 954848892909928580) (lf 918828889097732140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 1103475378334548006) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608659657) (lf 999913472794427460) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)) (node (node (lf 15100780689) (lf 918844280918343752) (lf 15100780689) (lf 15100780689)) (node (lf 6376005711) (lf 7674638242969750470664) (lf 6376005711) (lf 6376005711)) (lf 7986798679) (lf 15301959780)) (node (node (lf 1417261) (lf 112158642618444) (lf 1417261) (lf 1417261)) (node (lf 66526963769431) (lf 936849886958714892) (lf 66526963769431) (lf 66526963769431)) (lf 3260687) (lf 136347495645208))))) (node (node (node (node (node (lf 155659) (lf 123153758814232) (lf 155659) (lf 155659)) (node (lf 59926672416805) (lf 1008922871206690900) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287332425) (lf 7969903243938975268876) (lf 53332287332425) (lf 53332287332425)) (lf 3227927)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819308711) (lf 1032282) (lf 12819308711) (lf 12819308711)) (node (lf 15101272273) (lf 909828290805055524) (lf 15101272273) (lf 15101272273)) (lf 3211601)) (node (node (lf 1237015) (lf 954857685043019820) (lf 1237015) (lf 1237015)) (node (lf 55531042021381) (lf 1103500667102363686) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108541542600) (lf 8560226109981379395658) (lf 128108541542600) (lf 128108541542600)) (lf 3441021)) (node (node (lf 1008911880251736208) (lf 954873078205808712) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14027448523) (lf 101164197117960) (lf 14027448523) (lf 14027448523)) (lf 1693419988264484952) (lf 16643981323))) (node (node (node (lf 1089541) (lf 1116978477548240924) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 9150593983432754987092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1117015867454554312) (lf 7969786154746709934100) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522845)) (node (node (lf 1695883) (lf 112157300195368) (lf 1695883) (lf 1695883)) (node (lf 12752224410) (lf 125352782151780) (lf 12752224410) (lf 12752224410)) (node (lf 59930430971941) (lf 855785095410728998) (lf 59930430971941) (lf 59930430971941)) (lf 3440987)) (node (node (lf 10404098780955983101962) (lf 11543461932) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 44535120437257) (lf 1103509466014089296) (lf 44535120437257) (lf 44535120437257)) (lf 7315497005) (lf 10469212171)) (node (node (lf 3020234789) (lf 1008916276150272072) (lf 3020234789) (lf 3020234789)) (node (lf 114912858317001) (lf 8191291192222633558024) (lf 114912858317001) (lf 114912858317001)) (lf 1007723) (lf 954857684640038936))) (node (node (node (lf 188423) (lf 8486421093999130017820) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1035951066443415638) (lf 7449468971) (lf 7449468971)) (node (lf 6241869853) (lf 8560036930209727168534) (lf 6241869853) (lf 6241869853)) (lf 3391789)) (node (node (lf 1187977) (lf 123151745499176) (lf 1187977) (lf 1187977)) (node (lf 12953575599) (lf 1103478674856214536) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 1044936280431722544) (lf 131407277777123) (lf 131407277777123)) (lf 3359079)) (node (node (lf 86322065875085) (lf 1116987274044571692) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766045320) (lf 828743704423596040) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1007735) (lf 109957203165195)) (node (node (lf 88859811084653856798556166) (lf 954875279644983372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 7453151215494289850380) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902398014) (lf 954875276826345496))) (node (node (node (lf 221195) (lf 1116978477548617756) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 136347898544214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15034212510) (lf 8560226083593100328986) (lf 15034212510) (lf 15034212510)) (lf 3375425)) (node (node (lf 1220629) (lf 1032232) (lf 1220629) (lf 1220629)) (node (lf 141300197695665) (lf 792714906532446228) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498665) (lf 1071967774337515594) (lf 57731273498665) (lf 57731273498665)) (lf 3342703)) (node (node (lf 1826975) (lf 1116998268757950528) (lf 1826975) (lf 1826975)) (node (lf 44535388872717) (lf 7969732104954111623176) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 8456421383)) (node (node (lf 57727649128457) (lf 1008918473831350348) (lf 57727649128457) (lf 57727649128457)) (node (lf 134154714497172) (lf 8560027917512914272268) (lf 134154714497172) (lf 134154714497172)) (lf 3260681) (lf 6040502296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456585240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 14227783764) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972287513) (lf 6124994653782087483412) (lf 48933972287513) (lf 48933972287513)) (lf 3408153)) (node (node (lf 7526974222789667537028) (lf 94564040146984) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819161239) (lf 9150612004428334268512) (lf 12819161239) (lf 12819161239)) (node (lf 6913040483) (lf 1071957877390688292) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681115943860034904068) (lf 1103509463463952426) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030076604459) (lf 8781695128555888640080) (lf 61030076604459) (lf 61030076604459)) (lf 3359103)) (node (node (lf 2617548835) (lf 954873080621727816) (lf 2617548835) (lf 2617548835)) (node (lf 1695947) (lf 999900281473581064) (lf 1695947) (lf 1695947)) (lf 136905775456441) (lf 900805692213133336))) (node (node (node (lf 4630585349) (lf 7822284264148849655836) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 14227947604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354476007624) (lf 972878684514615316) (lf 136354476007624) (lf 136354476007624)) (lf 3211559)) (node (node (lf 927837191354318986) (lf 116554273030184) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1581245) (lf 136354877866086) (lf 1581245) (lf 1581245)) (node (lf 13134550210374361710628) (lf 972878685722574886) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375457)) (node (node (lf 10671579283) (lf 1008900881645305900) (lf 10671579283) (lf 10671579283)) (node (lf 48933703852041) (lf 1103509466953613406) (lf 48933703852041) (lf 48933703852041)) (lf 130307430383788) (lf 9329000488)) (node (node (lf 6778298373) (lf 126457259802696) (lf 6778298373) (lf 6778298373)) (node (lf 114912724066449) (lf 8781623031379431981064) (lf 114912724066449) (lf 114912724066449)) (lf 893021) (lf 954868679756480536))) (node (node (node (lf 40134926082057) (lf 954848888681562140) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 123153758814294) (lf 11879702699) (lf 11879702699)) (node (lf 6241820749) (lf 936849887629803542) (lf 6241820749) (lf 6241820749)) (lf 3178801)) (node (node (lf 1712273) (lf 1035951066443415592) (lf 1712273) (lf 1712273)) (node (lf 1581121) (lf 1103496267042521096) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 8560262124484747264048) (lf 131407277777063) (lf 131407277777063)) (lf 3211625)) (node (node (lf 103914386137229) (lf 918839882871832640) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291179273090748661770) (lf 6124994647185017716744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007715) (lf 112157300195339)) (node (node (lf 15503515811) (lf 112157300277324) (lf 15503515811) (lf 15503515811)) (node (lf 51133264076869) (lf 8559955859918876213260) (lf 51133264076869) (lf 51133264076869)) (lf 141303889002688) (lf 1026932871938015256))) (node (node (node (lf 1269899) (lf 10469720092) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 1117015860944044122) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843297) (lf 7969741127546529169444) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 1677893637) (lf 900814489246040108) (lf 1677893637) (lf 1677893637)) (node (lf 1663171) (lf 1103509462121775126) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 999917876880851032) (lf 66527500738633) (lf 66527500738633)) (lf 3375481)) (node (node (lf 12819095703) (lf 126456722931776) (lf 12819095703) (lf 12819095703)) (node (lf 129756332400842) (lf 6494001586253917896712) (lf 129756332400842) (lf 129756332400842)) (lf 2007253) (lf 7114276875)) (node (node (lf 10994466657705893576714) (lf 1026932872340865100) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 103367511432038939215151126) (lf 7969759128750899150860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195149) (lf 704536)))) (node (node (node (node (lf 1597573) (lf 774704900767809564) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1035944469373599828) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769369) (lf 6493992585651732906004) (lf 66526963769369) (lf 66526963769369)) (lf 3244315)) (node (node (lf 647199) (lf 1116987273641295912) (lf 647199) (lf 647199)) (node (lf 135252279607446) (lf 1117015860944126048) (lf 135252279607446) (lf 135252279607446)) (node (lf 15504023779) (lf 8781623046772594769956) (lf 15504023779) (lf 15504023779)) (lf 3539285)) (node (node (lf 48929945346069) (lf 1008900880974135340) (lf 48929945346069) (lf 48929945346069)) (node (lf 13826064578) (lf 1103509463866605616) (lf 13826064578) (lf 13826064578)) (lf 109412288167125515646877738) (lf 3473791)) (node (node (lf 11476967587) (lf 13422477384) (lf 11476967587) (lf 11476967587)) (node (lf 1958095) (lf 936823494653018120) (lf 1958095) (lf 1958095)) (lf 141303956054201) (lf 85769020735512))) (node (node (node (lf 4630814725) (lf 900805693421453340) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 14228111444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104576584825608357357961290) (lf 1044916484390289428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326247)) (node (node (lf 5435957261) (lf 1117009263874179112) (lf 5435957261) (lf 5435957261)) (node (lf 12953559197) (lf 1032298) (lf 12953559197) (lf 12953559197)) (node (lf 1099008067021611234) (lf 999890383050145830) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3514795)) (node (node (lf 1279038238836817932) (lf 9150611975841031946284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14564335817) (lf 6272523563778688778248) (lf 14564335817) (lf 14564335817)) (lf 13503584176538450182190) (lf 954857684640038923)) (node (node (lf 94569074278532) (lf 1117002667207360584) (lf 94569074278532) (lf 94569074278532)) (node (lf 941365585509941392) (lf 5682263784414951669772) (lf 941365585509941392) (lf 941365585509941392)) (lf 2105533) (lf 954873077803057176))) (node (node (node (lf 79791760605869319544422404) (lf 954848890023739420) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 125352782102614) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034775) (lf 7674755344256643710998) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 1812111379) (lf 1117018059967332392) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421881) (lf 1103463281961631756) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 111063023042628) (lf 15504007335) (lf 15504007335)) (lf 3391851)) (node (node (lf 4228112411) (lf 918839885556187200) (lf 4228112411) (lf 4228112411)) (node (lf 113263322349706) (lf 693629113969360904) (lf 113263322349706) (lf 113263322349706)) (lf 811059) (lf 116554273030155)) (node (node (lf 22542605918217) (lf 1008918473160212556) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544200349672429731908) (lf 6493929530858903093260) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3318163) (lf 116554004594712))) (node (node (node (lf 42334217805837) (lf 1008892085552283676) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 15301640282) (lf 105564995960976) (lf 105564995960976)) (node (lf 1585320401457348696) (lf 8560054952304818077732) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260741)) (node (node (lf 117108525670547) (lf 918828888023990316) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 134702523777060) (lf 15235375299) (lf 15235375299)) (node (lf 13282128667113555558440) (lf 972881979022803006) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473785)) (node (node (lf 15100797085) (lf 12885934144) (lf 15100797085) (lf 15100797085)) (node (lf 129756332400780) (lf 8560036922513145774088) (lf 129756332400780) (lf 129756332400780)) (lf 8121147479) (lf 8456454155)) (node (node (lf 11611234467) (lf 126457528238156) (lf 11611234467) (lf 11611234467)) (node (lf 66526426882133) (lf 8560081960708442816524) (lf 66526426882133) (lf 66526426882133)) (lf 3326221) (lf 125351037190168)))) (node (node (node (node (lf 1335443) (lf 85767947091996) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 116556688998484) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709622493385) (lf 7969741118750436147220) (lf 123709622493385) (lf 123709622493385)) (lf 3375389)) (node (node (lf 1433745) (lf 112155958018088) (lf 1433745) (lf 1433745)) (node (lf 12819341483) (lf 1117015861346893920) (lf 12819341483) (lf 12819341483)) (node (lf 15504007331) (lf 828759099599880230) (lf 15504007331) (lf 15504007331)) (lf 3277145)) (node (node (lf 10330573011789929414664) (lf 1116987273641639980) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15436726466) (lf 134705745166440) (lf 15436726466) (lf 15436726466)) (lf 7315742797) (lf 9328836632)) (node (node (lf 15235113123) (lf 13422510152) (lf 15235113123) (lf 15235113123)) (node (lf 101553310987325458780586000) (lf 7674755336560062316552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445854497302812229816) (lf 327704))) (node (node (node (lf 10000375941) (lf 918820091662532636) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 737366) (lf 4228259887) (lf 4228259887)) (node (lf 104576584825607806998102042) (lf 6272631657866327261206) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195179)) (node (node (lf 9731940489) (lf 7114244136) (lf 9731940489) (lf 9731940489)) (node (lf 11732696719620923834398) (lf 1103466580228128776) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1099008067021611172) (lf 972878685991010346) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424613)) (node (node (lf 1279072873654419468) (lf 1116987273641803820) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14564270217) (lf 7674476113383164837896) (lf 14564270217) (lf 14564270217)) (lf 16040902830) (lf 11543863340)) (node (node (lf 1026915284114751620) (lf 8486457149184428113996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (lf 140753864851644) (lf 109958276907032))) (node (node (node (lf 109960827576452) (lf 85767947468828) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 136347495776342) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451415) (lf 936849887898239002) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 14161191059) (lf 868392) (lf 14161191059) (lf 14161191059)) (node (lf 12953575601) (lf 101164466003980) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394278) (lf 127555697705028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539307)) (node (node (lf 6375858207) (lf 12885606464) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 6272631650169745866760) (lf 44535388921869) (lf 44535388921869)) (lf 2007267) (lf 6040502279)) (node (node (lf 57727112241161) (lf 13690945612) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544200349672429617172) (lf 6272586616372495335436) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3383707) (lf 116555346771992))) (node (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669939748) (lf 868442) (lf 20669939748) (lf 20669939748)) (node (lf 141302345490641) (lf 7969786163542802956324) (lf 141302345490641) (lf 141302345490641)) (lf 3195211)) (node (node (lf 116558702747794) (lf 112161729380396) (lf 116558702747794) (lf 116558702747794)) (node (lf 46734412161093) (lf 1103478676869480486) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 999917870841004100) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 15101075613) (lf 8265060189303468556360) (lf 15101075613) (lf 15101075613)) (node (lf 7449747535) (lf 7969786148149640167432) (lf 7449747535) (lf 7449747535)) (lf 16712130791) (lf 15435874315)) (node (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348761) (lf 1044936278015803404) (lf 53332287348761) (lf 53332287348761)) (lf 3293455) (lf 8456454168))))))
set_option maxRecDepth 524288 in
private def p26234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4047808d03060604296822908cd39ee296822e9cf307541334e778a5a0dba085c1570092042a73ac487030939ce0b3847d030539c623e8d509cdf033c1db46638d5a198a48ac45b12291a0e33286828c2b1bf430a4e6d80ca02d4102803100f139ae11a80c304ed39a60d58d309ccf058c0574e65813a02842364d73807a35ca731c03d00bd39860b38d9e8bfb0e5c05740998bfa026272fc0d1071202ba72ec38b015d396e00a805a9cb302bc00c81129b7300e46dc45f984aa09da2e8c0990ba217e272bc0cd1c85395619c8e5389a60c72728c359076d36b61218dac9c9f0344726467f8dfe19fa726c071049e02ba1aac07306a9392e06680ae9c93011404c85f90dfa178402a80051c4d391e0618e4286af01cc1ab4e4591b6237c29988e69c8709440574e41864e0e7a71fc0a1015a09ca71ec073070e034405741bb894606ea71dc02900f938e605082768bf717ec04c4e37818202ba71ac25b0a8117ee2fd85e500a938ce24383ba8c03180404c4e31813a38be05482729c5b17943444e2b8bf20262714c4c1063d389e0e081c69c4b0aec14c4e23890e0cdc1dd4dc7815602a42a0454589b615126dbc045005e0cb402942bf82a6027405485c1057e0b3c13b4635899e1512005c0451b8e1ab431a81c5001600146db4dc7808a17a43058dc68cc31b8c3304e21815209da70fc2530525190e35686429c3b044c0b782929c37385c14c46758dda19d270cc1970465385e06d8e1582c6044a709c041043638460cb81b69c1f0b9414e4e0d9bea0b52705c0431bc1381e02280b31c0d38262c2829c9c0f01e40298e058bca17c2085c0d90215380e22083c508ae10e26ffc0a91bfd07be03481ee9c03099416a4dff813a09da0c5c03b031537f606682769bf71a2c33285f69bf3094413b4dd980da030c1108dd89bef00f40c54df58de619aa6f9cdf301d603c442b4df38fbe03cc3cb4df18b1237be2d886f10e0a1c0a31dc6e90c7536661e18411088636622eec5dd0d2937b62b985888d4b1c143524deb86720eda379c6f50de517fe2ff80988d1f1c1434745c78af6116c2e345d98bb216c26d5c0c11b5537a61c685408e1f1c443878d908c07180c37f85e29bcf0d0402f4de5871a02ba6e9c0bf1ba5378e13085409bc306540db463d8dfa18f2318c6ed0c61179637685e49bbf011c0854dbf808e02646df810e9b1b033c24381888ca309fc6c685888c7f18fc32882669bbb00ec02e45ef8dfe17ba327c64f04cd177e2ef85c69bb7177c6c84dd9808202322eac0990bf6175431881c89baf1bfc31f4dcf8092373a6eac0b5040a099a6e9c06d007202326e8c5fb0131373e0c981c69b9b05240c04dcb9016204c6e4c5331019371e0288003021537162f786518dfe19426e1c0731b830e1c0574db59b6a0262303c6ed0c0d36fe30386ed0bf536d62fe8d650215195613485d78bae19526d5c06d029236aa302c6fd0c0918663718618948b06ac522462d9b6a18b26dec155021536ee37e862c9b7302fc02d46098c121b8c3194db7821601443028db58dfa17826d9c6ff0c0535660398d589b63175c31a4daf8e261b5e38286d6838318d404c85d70bfd06e60dc8015038136b60c981c48c9f026432786fd0bf136ae01f808c9b5309746d3c19503a5369600b8023036d368e2bc8da18b8a177e38785df0e031c042d84d9f872a11b2363c6ef0bbe1b1c2624d258ae634921f1c56f07c536760ce85689b3715ac21184ff0b3536661ec86950b1617762ee86f89b2f15bc2df4d95889a11da6c9c08106ed36462b98d849b1f0a046c6c6f10caf1c1432b45d18ba21a141d04d87815a11aa23cc5b108f2361c3814d8b8b0215ac2e5829b0b3d06660cc80249b131a3c6c3c7050d6136162d285c69abb0a0432cc5b11aba1962348c6f50d211a8e35187110c3d18462ee86109b071a346c0c7110d451a6638886989aff1bd432c44a1803e00842504d7d84ae07ea6bdc52906dd1ace23a83bd8de61bd435943b5876a02841de4d798ada0f8a6bbc197055535d615382ab00e2065c12c81fa9ae7032402d4d7185de0d426b7c073071e0bbc1ab45a38b92168a6b6c2670c5a1bf43274d6b85620aaa6b4c2b50b7d359e05080ab03050176063805c9acb1b8c3044d638632134626484d10ad1358605380249abf16c435f8d5d8dea1c1a0ccc1990ad1356e1c783169ab30e441ab4d578562250a6aac399015d354e06f83ca9aa3059c2324d4f8afe16820c5c0c700b503f606d80fc830b062c04e81849a9b15ac2d14d4b89020e2c1dd4d498192017a6a3c0cd1a8b0b9413b4d4384aa150a1a8c073071e0d42245c48b0b7d11fe23f85be9a830e2c1dd809d08d1119e2e685be88c7119c05584629a2f0e2468b4d3f890234f61c584689a770e2419d83169a2f0cec1dd45db8b620b4438187050cd1176638385db0cb21c0c2ec86f11a2d34e615c85be9a6f0adc2df4d35888a16a41a5851f086e34ce2d886a30e221c0228ac5a90a3e0d2c28a4d318b1212b4697c6f10d7b1c1435e4d2d841e34ae2d8864b0dd21c222b0c5610a5a16fa694c5a9088a0d2c21e4d27888210e2692c5890b8a348e3778d218e221c3a68fc577080a162a68ec0e50261346e68d8a2507ee292a68dc3fd0812283a68cc3c70792009268bc58b1a2b153413f4d13888216a422b83c5086d) (q (ReplayFast.packedGroup 6 0x3da27b7c34b086d3db62058f6b87860f627b4c10102a13d9e07381509ecb0f041fc83d89ec70d2c28b4f6187b23d7e1408f5d8cbe1a5a7adc011003606da7acc3c51a513d5e75882349eab1bac36084aa9ea71b6c2894f518466029404d82768e7f1e0c290873e9e9f13c43994f4d88b210e27a5c02900a638143734f498bba0f627a3c0a5013609ca7a2cef307ad3d0e12b819b03a53d061288da68417195c35b820b0509368e2d285210a66368a79fc19f0ad13cf62b4819f05553cee35286b108ed3ce60f38cb29e6f15e42e24f35819a3cce0b280ae9e630b941384f2f819a059c0574c2b985a0c9c6154f2d872e0c72795c389076d06ee0fe81ba9e5313bc4d74f2789d2138c4d5470f8e1e1bba697cd2f0b113c9624884b09e47180c057806f05553c861af835b17893c7e5e5811917693c7606780c1179118fe287863e9e37010c080412782aa03640934f198d6a1c1a720c0351c81180e0388259015d03d619583d301ea014a06ac0d501b22eda07ac60301e93c5e1b683b89e2b19a41694f13893a3c462c185689e1f02b405081d3002a017a77cc38f1df13c362898279857607b415240c381860242138c279013e09c2785cd7f0cd53c2616182a49e0f34842e14f05891e12b2781c3c107e60f62780c45b0b8e11dc77fc6b50e3104162e585be81ff041400980fe9dfb3b941f14efb8732150a77cc2ef06313bde141855709613bd606280909de71a543834ef188b23bbe22084769ddb147475e4eeb8d1e1af4255855507ad10fe22f843e9dd317342464ee78dd61b6c28b4ee58ace12da322c6d50c893b8e15d82a68c4b18943834ee188b210ea76fc6f90b153b762b9858a9db70c2c33986869cff15b473f4ed59daa0a0276cc0f907cd3b5e24d849900493ae62268eb89dab15342c54ed3873611d2768c40906ee0e6c23d4ecf856216fa75ac4431d693b366fa82d29d9705f40bb80ae9d930fdc75d4ec78db61baa762c2bb05a53b0e2d885470b153b066f785869d7f065c0fd4ebd80d601a475b4ebb9bde162a75cc06700ca04ea75bc4910a2d3ad61e1843c9c6f01b471b4eb3802606da0c3c0cf030d11961ca81611a3a05f42324e5d82ce033c72e4eb18ada06f2757c02f0172079c19680549d5b14b41ba4eab82b6377a754c0b700660d9c03e4227819a089c6e64ea782ca0622752c3eb021d3886068827289b3008406f831f09ab135426c8568844f36ac0a4803f044e04142b78ea28c5b38840c042f385e60bc42b446098c5a071a085c10b0c120712750cea11d470ba417185be9d430534245827704f202b404583b89d3f0e2418c4e9d867e017a74dc0d104ed1b96372801f01f50b8617085be9d3300a4193836700a63a5e702807a9d2b0acc1554e938c620712748c0a903013a3e16f82531bf91c0e0b28180830f12040c34225844a1c0a746c2d904a609da6aac1731aa93a2e0898021062d3a261ca831e8a7308f426185389aab09846aa4e87872a0c72742c395062d3a0e1b3807a9d030e2418b470381821c0a115c5990a1508a611582290b7d0b7616e85be9adb08f42618d6d038d39061e980f49c7735dc0db4e2b8bca0152713c389063d08c613085fc845b08c42de822c9c0f0cec7314ddb9abe12c2693c5b11a4b19bc169471186fe0e8231fc23b03fe064431f81f08e1b00ec02d470b8e0e1ad423a470981b6044a382c33d06391c0e1dd8e7d076d119e01f814908cd1bfe0248e268bab01242ea45df8b4a177a37ec0bb1c811bd62d28dda8ddb019470346e98b4a3492373c0651c751b9602181b680ab011402a4051808a014202bc04500ad014e022805280b3011402c45198b4e146228bc5a70a2d144e2d385128a23169c288443f8b5210fa21dc5a9087510de2d48436824f019c09341c58092071203ec06500f907c603481f08253019c094407980ca01e21a7c06b069d072e02481ca838f01240e341c980920722087c047021d0436023810c869b01ac1a6407b80ca01ea0f9c06903e5170e2d285c2887b16a421e44398b5210e2371c5a91a4d17162d285c48d371bd434d46bf8dea1afa35bc7050e05191e38286468c431c14310400f8dda003a314c6ed0c5119f637e8e2a8ce31bf433e466f8ce219ba32fc6710cbd1936338864c8c4f19c431346138ce2184a35ac6b70d691aae35b86aa8d3b1adc34e46958d6e1a5233dc6b70cf5189635b86248db71ba436d46cb8dd21b2a360c6e90d81156e388855a8dab1c4436a46658cca1b9a369c6650da51a8633286a08d17199434546ad8d5a1b92368c6ad0da118ae356862a8d3f1b8c34f46738dfe19ca2d8c70d0b611c1e38585b08e071c0c2d846eb8e1216c22e9c7070b61156e375855a801f174c0074dad809236b26dec0d9008e36f272ac3891ca9380e2d48e028b8f16942e34d9b8afe366a6bec0711af9168e2b585a29a9f15ac6a74d178196345a6a5c0cf1a9502460368090897315b425c435380e60d4a0fdc07103f5166e2b5859a811f01b4047408d80da023225bc56d096d12fe2b684be897715b425d44bd8ada12f21f4c56f07d10f962b783e487cf15bc1f3459d8ad616722d0c56b0b41167e2b5859e9a3b01bc68e413180de04c26adc2ef1ab5352601e8d489cff14a42df464b8dd2192a73ec36d0915119e060806d011e02340c084670a5a0ad411744678182) (ReplayFast.packedGroup 6 0x1a542d8855107b9438682883dca103147c8404fe388b63f8c78150df88b63e0286ecd250e35436e16682a4a1b3169c248851d1abe12b286bc2f501ca35841ab50d5a09e1dea869c38707c60f1c1ab50d1870e0eea867c0a106ad43362c98343085d432e22b85a91f01432683f858aa18f34641f150c581ee0092861c45f086d430622b8f80a17f15ec22f85de9dff3bfc23a50bd8b4a3c6285dc357070e0dda85cc45b147542de36c86bf1f2942d67fb84bea09715dc825500fa01e0b52859c021002e0402768c4091da21632858c0e7050142be1d780aea15b15ac2e485be9c1b38342c54d9981e2366275bc51d1d6d42ae14e8af6a153156413f50a785ee0d5a768c6f90d6a3b42852c6950d85428e7cf843c94930fdc52450a1881a268a84fc295213b05a40708130a137162c829c6f10cae1a3c82950998ab20f6284bc0cf07753f9e7f3858ca12b1694832509385761712848c6f10b11423e378858c9ff71adc2e986f11afe3fec2c4508d9a262992803c4fb200d3bce77983dca11735fc14250898a6626ba843c533152142162998a2ca107116422d8a048f3703cc078879aa0b3102c82c5081892a3b9a83fcff10de141f61e18f8c9b070f0c75a8d8307ad41ee07980f10f19174605e85d09cd313c473446af9b021aba83cc017037904162b58104a0ef02a40c443bd877a1632387c70f0b15146624a85330a3141d60cb84bca0e7137c27f8316a0e30eb4212848c8e2f1b6c38b85c4a0df06d425e506d910e03cc51a506b9afe0a02834c161015d419e0d18284a0cb1adc3788deca0c70fcc52f4ee78b4e3b9a7c7c5a50d6e1bc47c75061849e09da82fc3df20bb3d74142505b880e10241f98998a0b3101c1f987b8a0af147454650558a3a28a2827c5a70a3a413a829c3d920a31564140504f89223b9a826c5a50ae63aea6f7cdef0b19412e1fe8eba9c5702ec7154f578b723d5a824c2450581042e124810a89b30e5c26c4d6d83ba35b2816c51d2059402601890089f8311247e04f6d88863db27d3c1591f4d3a960ae8ea49e2f031478b4f2989c63ca2741c0b71d053cae0688f2a9e6b094c79a443f878a10fa770c4411dc13a6605b8e988ddb00a4376502186f640820b6c16d0261411e12a8d469e4b14747924fb781c23eda781c4491e05061e0b381868dcf02cc373504582da3472821c09f014207ec01183529d7b3af43c04ec78732096c0574ebd9d7a169c28d873d0dd60194034864b0422069c3984ebd8b4e146c295877b1d8e3af2820c1ad042140fe2ee8d1ea07b0f9c81dc0e7050940e620f848ca06f03c47b250358842167a819c4e7035214947825031803e004c0de41cb8326072a817c043020540a622190289983339467a850f198140b61828f24a05740ac551852313f140ae28f851d13e140a6228844f10812ace2be85770af62aca813c8090fa60c143f04f27855608546ba49a9935a3c9c4d45025831e09240e25023893e0092810c2ed06b60d326bec19b1af93736138824f0469208e0b180c11b9914fe29f81a7035620aa29fc817035a208a29ec53d015a14fa80fc3f907fe1014513501d830635a40c0501b80c201740509019802e0c5a80bc523095518a62f886290361405622183c307ad3c6678c847aa02706dc25e5011890a16fa807c6b50cd940360a685be9dbf15dc34ec3ed0d3a3b7a805c4b708cf159c1f34227844e36ac10f8466a013081403e5007892e12da173c6f70b190b8617382e0a00b0acc09850038cbe0a12800c5770b15363e6c785889fff0b9474d4dcf8486373a7fec70f1bd92cfe5cf8363167d3dae2218f6a9ff715341404ff9892214742564fcb892e12e25bbcfcb16ed3fde28585091feb125c25e4ff38492002a7f8c65705093fbe2ac854d07d93fb62b985c29fd714b404583769fd3159414c4fe78de23f9632b827e896706b429284b29fc71a3c3588fe1889211da7efc30b1fbb19cc2f14bdd8a4a2f727c4c58105363e227edc52b0b7d3f660788b489faf07540eb8b7e9fab3dcc13f4fd383b6046c60b4b5196a2045c5a24fd18ace0f8a7e7c67306113c1e78386ae9f9b0b44337871a9f9707545c14fc98cae0a027e3cc29168a077c60d4fc583b6075c63c4fc38a5612fa7e0c0f11e053d5e2dd8f569f7f08f437f4fbd8ace06827ddc1fb1f730ac41534fb782d2044a7dac18f0496071a7d9c3e3020138ae1cf80bf9c561a2201cc039017d3ec633a86809f5f358418c4fad89a6369a7d5c0ab014206227d4c2b30b7d3e9e21a81289f4b011c0ae85fe9f470bdc2b441cb8486072a05fc0bf00bd3e86766858c9f3f1b6c3544f9d82260a62784c2af1e111a8e0e9801b015d04ee351813a9f370abc2df4d698b9a35a2713ce27068d3e662c085070b353e5e21183e29def0c0c77b83db0aaa15642588f7305013bde34986970d82197c77b4f95892212aa7c9c54b0a9a3d827c8c1650c053e3e2b985869dd70c0c7754c55892e31527c6c44108b210da7c5c2b90a5a022c1194f898b961672304c60900a93e1e6608bff0402331a7c2c69907dd3e0e22880ed1ec9315627e84b697bb06a42594bd998aa2f741ad8bd898ab0d7c1b18c549f033c6423b4f7f8d2a0f5a7bec44f1d753dee1a58d129ef30a0432f86fb0b153dde20f83e29eeb12b47b9c6c10cb53dc61a585109ed301b400c801100de))) (q (q (ReplayFast.packedGroup 6 0x115c1ff8d350fa9469653083ff101d3c668658a6498d346046b782b30a520dd48d28c69088216a46bd839b1e314696043806d233214a415991a71511460655b91a513c6460453285a722e946061fe84170fe545e6073906aa0a3460428f852111fd3bf61ce899e9b5f414421c48f58896413237ac4950a663c3479b4147886235bc37a8efd2356051c39fca7f0a42249a0a3c51b0ada0acc2df917901f21cfc2d784591b5e12dc25e8593036e0f8c6bb8197077e04940a382a508720dd415d86ab23021c6428f85210b8e23d28d5cab50a42250a480d1ab0a3e148448051ab927e149c4fd4efd9dfa1bd421891ab0b4a277c542844b0e0228fc69090fea35735bc2948375010e01b48cc852905662a148d3cdaf22f212f40a38e3a9dfb1bd42188d6f08b211042d282b30e021c1c6908d810d6a3bf48d3914f22420d2c4ff89f7092e13ec4e884bb1c0604946ba51a7888216943808d21234d46a627d85a0a34f2ad452e90ffa32e171a77ec2b30a5235ec1ba839b08ea31a61f883e307d2159c0a390fe8deb10c46b782b30ada161437a851b0b7e173c77e8c692343460428f89de98d3146c63483749dfb146c77e46f58862469437a89df089628fc1fe904c8deb116422085a5056616c438086f50cbe36048d051a59ade1614294919906ea173c634c0870a5231a277ec2b31df9468e1f883e89dfb11642b98efd0de21bbc32b86a51a4236148d0c2bb2162431437150b1877e1564858443188622a72862c125054d10c62188a6c9f3b0b0c7ce4daf8ace126c24c90c507cd10ce0d3827e88632a542188d6f08663fb42d289e9069611143808a4b1b02430a219c52906ea46647f6843298d301b44998f09028e41d41f381f91a3110ce2d28a9b200e292c29e90871522117c6d791210e261adc2198c69028e45e61f483e70b263b92218c4311fdb148449849ef877e0f8a218cd6f234645e42b9852906ea3bf42d286f10dde1b5c35b8d210a5210c424b91a1097910c68438a911fda10c44f751a38b0a173c8cc91798b4a45e422289e8a2f316c4826909522f2197c1f884e10ace0fa425d80e720cd46867098f089dfb162c2c483f109c23bf28cfc4df233b0e5c18b519b8a5231528ccc56d1f5314a47d451978576464a8a7c4410b4e1c046c086eb0db611647708f8d024a15542a585170bbe07b48a7508da11a2a1a858d0b107cd4656092843ca1870f1486151938b02457e159915ea117422c3244f6788be292a541c5a50b522a0a325c5d30dd635fc3258283042201d47b3511f8b52447a8c8c6b7231f19a416a4fe387e63f8a8c6c4972317138425d515f854e0a94095812d22bd462622484411431461e29484bc827b459c09e50f79e120b0c87b518588b636528c1c205050946064fc8527127945fe226844b109145f655184ef136145ee0928932a2f30f9c1f180e707e241aa8bbcaa30a4a24f28bac5771d7541ae83585470aa63de28b9c28f055945c66f6916f9a621bc42ab8fe49fab15347ea516d807e02328b5c6ab0a461c1a8b4d07f0b19459e31186271afe16c42a98280a2cb113409c50b988b242e28b1c44b08822762448c1ad035622428b0c4592241457e6be8f9c94df160c24f8568912f06b40d5889690f7117c22c8a4c90e321c4537844710f521c6220844d10e145760278122a2b735f41525159810e0dda538c2ab054e09640fd49e394e2110422589e294e327b42228a70a2af32b40ed8b8a93cb27942228a68a2ab15cc8aa514d8a3a12448a651558aee290a8a3c559228d454e220881ea2a307b4773514f85760aa28a6c5731cd2231a8a5c5d3228f35fc8a38282a0d73aec2e9854d20d523360d388cca293440c792514781ce0f9a7bacf750509451616582a4a287114c41046a788b21a9c38a8ee122833644771c1251dc5285e50b8445137d44fe50f8445138d44f62b585810ad141d683a81faa27706ac57b51399a26284289bc7070d56344c5094d2f8a3a34bc7ca5135878a28426d7c9ef1b5e4482899c5250d6d3dfe7ca8f7f0d8544c6221844f13b144be221904ca25b03c41ec512b81e2432283ac49b20e917668958a8312822ae454c85a90a4a06b420485d89a2b197c68a512b888611245355129860a3d12893c443089e278a892c6bf0cd5448e38c91218a6615e42e1511f87863d1288ec1a91a61275e221844f0892275a88dc0f1213544660f68234a22f06b486c511581820232889c1a7116544460f68eb6a21f174c6bf90eca21b3c241618581053643da885c1ab1131442622d85c28d8f13a420086c70b15441e36584c4a20b125429984c4a2073dcc14248b989e222e2880c45b07d943fe6ba84bca1fb160c14b50fb8cde380287ad0f50e0d43e615d85de87ab162c37886bd0cae3c941ea82849e173c2c14250f79afa0a4a87ac695206d3d7e7af9036a1e7049409c46138d2e184c091490b8b4e23cc485851f21dd43c61e98f249f470bd47d15003a00616c2877c6eb0db627ba876c1ad050923ee28e88fa93df1254299851092670abc16182a691fb24cc292852311f924ce499852713dd23ee290851f11f5214e20480f3213520f687690ef107a112c42950ef889a114c4de50ed889e11242288842a1d7010404750e98d861b1432f869521d20a0a84dcf93213543a62ac83dca1cf06ac78250e580ea08da871c65d0cbe) (ReplayFast.packedGroup 6 0x40b23ddc3051efd040601f8100886310c44c983f90f75348e2c58d230b89418e20a898c9edb033c0c480ab07713d7e2158e269d9343ec2d849dd87220d524ddc38706a923e66c0843888630fd420787e883df0054850414783de10c40a38f8888eb16a42d389dc828f07bc21888f9028e172c8cc89bb0a0213ec159905115061adc3898ec91ebe3db423a899f18d226d223ac40708e93db651b8c69143511d61ce85b10cbe1adc35884751eda0bfc88f8f45124e232c2ac84329edb420c51b4f5f945e26c48f18a7e9d9327e450089df22c227da483ca0f07f6262a218cec9086123ce1a5908c8863241c47c81ef11e62a0c828814713761c0436a87070d561adc38982b3086204947af8f67950e1bd453d4f5f94d6453c22c892f069644844df48f3810e14a447991d494d7380c4ea8a6b1425241e47988f9120e07ba764c1ef0afe125c0a382b30ada44f4218812d05e60f2a6d1cd7d152f0a1c1524a15892e242e29484b6920f051c8c48a830566242c82884310e0e0494483490b856614a404391c723b612da483c6ab145e29fc4978ab691e7051c54b89bb142a07bc27d88f905663d7c2d390510e0e1aac4798907140229ac54349079ece244a479c5a70e0e1aac4798da320c523ce7b3890b11e60d2c4834a9783de46642ca85930a02285427d88f9028e0acc54b81251d912a5e0438a969d933b242d791d90ed61cfc290892f08b224ec35591229d93169c7b684490e0e1aac764894520c7112449789269d9309c46d1897711ce3b244da4da38b4e112438086d50e0e1aac6d1892f14f53db6786890f1ecf28dc2d387010daa368c5164f0d8882286a50acf0d20a223e40a38a2f142a3d7e09282b3239a07bc0a38f5e9e1b23e40a381ef2332165451785930a023c327afc2b314e244f400f802307953c36138893d12e2237c4d88ec984ca101c6624a159506112438386ab156e11244978a7e937b03c47af48f983de443454e89bd11f2169450a86b70cd225ac4988e0111a110c62c08a71004610c271dd121152128560a38a14937b021c4de8a97856614a48e68e3b0979275e29e8c84937b2a5c4eb8a95137a3fb438386ab024a29b454e83c31ece10e254bd1cf13ad29f6050846a8b871adc38985c294930e441a94a15944a113c4f4464181e23db20f7d07503de2a140a389bb0c82285452483c314fa0fcc8d289010e0e1aac4e9834b20fa299a53ec9eb153e21ec69a4a49a0c62a5a470c93f054e0aec6c2854d04fe069c4704a158c82051c4dd91a512021c1c34a83c307b2039c3558a9b23c204947864641828e26ec8d289010e0e1aac5138a31138a0d2c89c41efa0ea292450a41918322003c32081ee942b051c4dd91a1142a3b240a389bb14f944de2da84be94fb46842048a830ba61bcc6bf913723d215342ba8a7d092e462a8f4ca831d7544de8d0904c9d93051c50d4a15937a051c50a8ec914713b9e208911a949341d489b8a49028e26ec773518b8b1a462c13f51e5892e12ea773c4091dce41441e185a90e0e1a5435583d901ce3c34092892f1c0634a45304ee7a0a210241e185a90e0e1a5435583d901ce3c340928ee69e1b0acc8f24ee7925e380c4ea4ec98aee3b22524c147137616a447c87070d5629241e182b31e1a0d2c6948125055607b47738557056629c400a8d5d01ce0242786c9ed209a0fdc4e54da39b4614cc24a8f0c94932a640a389bb11f229248265137a3d2275c0a391e70b5226ec15991eb069644dc159914ea3d716a4519857308b21c1c2ef86ab05760a9c0928e03141947a60a389c293af051c51249bb93ae26ea8c5c1a32315478e20391e28d671acc2c551e7a3ce149c28f890ca3cf270429088f2a3cb29c400a8090a3c70bfc88f409182a2030404851e1925e3ad4501834b157129ae1e18d28937b16a42d38a6a937726f42258441137526f64de84451429477e2a58f449e9b15b424b8f1092f725ec22589889507169c5414ec39d86197c13f85530a9a3aea497c3c31e9923e6497851f0a4223e2497c9e70a4e24ba8eec55304fd476e24d8499237547468e891c8a3b328bc290890ea3af16a42d38a18a3ab12dc25f849b036d474e2949158810f14a400b808721754746205840f1349473e2218a6ca39b126c53851cb84ca0b428e4c8050f86101c3f151c587823d126c1c4431b05428600f81008863007c1e58430a0b706840fc80aea03f428482d84130fc6407c50850a1a39242848e251c9940e289c2008988a38f01bc00d8a709b27033c6c951c5934a0fd452651c388b6116451f50758a52404c8cc85cf0a5242ec03680871e1241d40fc91baa027008c00b8499202547061f185b51dc946fe15991a702ca0a9a3fec7fd07fe2902209c41707fa104c3dc51bd8136028c0c451bb856600948dcc12d14e146de8db84050832264a8dbc7bb08021fa28dac9291c06247a8d9c06f00da05428d8c49b034146be2d487011b02380c21e894f069625728d6c3fd082e1fba8d3c151018206228d2c5a90b4e2a028c0c4571a693b0e37d8ec2a17742ec1ba4f19818a0eea0a3c463028d31a61a5914e886315b424d8568828f051c218876b956e14844a24431828e10c48c08c6913c62a1c1598f1907e20fa407c91a507e20f8c2b383bf0b521c046c091a713aa299c3b587f31a52346420a81251aee266c28084baa34f)) (q (ReplayFast.packedGroup 6 0x10ea107c20f0e2a2a5245fcfd509591c5628e8715092222fc2b98e69041e453445d820f0d3a238620288028d3b117c1e285730d3922fe1078a9c893b12748114715841e3b8a34dc7150d360fb245cc3c50e0e42fc35582bb218a10e2447c51d0b4e06b42e98d7f0d7e3b12387c6991a420f1422f83ef1b0a192e0838e24860f117c367420f8566083c32584410e1e0ff418388b908b2246c2b985a90a4a223a45cc307041e1c3c1fe8a60860f083c387864b08820acc18384591172105c1fe87a8917315cc28e85a9111f06b42ef85d30e0e0aec6bf86ab054e09fc092855908710c1e107870f082e0ff432584410b520c1c3d4851d07e206b42e98d7f102b0a1407383e88fcf0f1440a470f8e1e192c1078147088216a43f3891b229e45d23f3c525210d1c3e325820f0fce1c3a40ac6cf0b151f9e28e844120991c3e325820f0a3a11042d4870f0a3a421a387d17512411b8e1e186cf8de21bbc3528d21228210e2289c4910a3a144a326c5730e1d0b9e17384ac8c97083c54385730c9a249428e84910c9519361078535035a2a1c10785730b161bc437786570d3209fc2ac8a3f0ae64402325ce69111d19067898a6f237517667c286ee8a9735fc81e420f8bb211042d4820f010243fc4ae854b1e1224cc6be812502563e742b2864108b21c1c35591b50dc606b42ac914a8c8311042d4864c8a97176422085a9041e020487f82b30ba61c046c0864108b2152c0f6864b024a46d437181ad077e451a325c5a90d6e1c4c15982a7057642fc6c2864b123d190604085d9088216a487f8641024a020422085a921fe19363808d811c06299a320c2b3054e25e415d8d268bb30204542453587fa105c3f3451389e24472183c20f01022a0c45f83070bb214742d886eb0cbe1b0484790b912550c1e45f8913146622e488b420f8102051c5548081153602044a186cf21f2112404090ff234a19041078a810e0236048bd892e841f020487f8641234a04cc78481ed222206b422486eb0d823c9418382fd06061c0436a85b10c9a124482785132082083c29a80b500f617b42fb86710d160d341d0845908f1190622491a51512174c348864110291b3e04090ff234a0acc36789471252253c48f46cf810243fc8d290f908921c046c085b10cbe1adc38982b30d9e2ae45408459125e049447046cf8566020487c90ff157644448d284490e021b5435b87130dea1bac3608d810b621934099910b024a24bc4b381ad222e3c9418183070d9e07b415282bb0b8e2902367c1ad12c2410410784f9016a01ec2f786cea217020487c8abb21fe46948855111889206b47bf510b88920acc15581ed0d6e1c4c15382bb0b8e290422c85df0c97153432550ff8a4a147449f50f9810228d2878c147151943760408aa8a17314940d690ed21e23b0a847c40908923b0c35b911f0952423a85bc0bd0741421e0d68ec285cf1b041734fcda16e44421eac3d51ef70f3c1e891489dc7020454d4ec59e4a0f4c1424c69860a0c0c4c04a1f83da145a4e6d15b05250206886808092e70d2c86140818102464c15d896b14da2a74525857b08be25a686e8d8492bb0acc00f91b891fb29b42218a2491ef01cc05748f3a10e2a72471c1ad221502068868080917f11242208a1e9143115c5324081828e0204450916311f62a0c47188f3217222fc15986b718d21c4c87f8a50917f23ec45f89cc91e727d455388fd14ad238e53c8a3b217222fe2bd90f89143051c04088a1088223ec54182b311ee25744718c690b621c043268d8111e6152c0f688bf123625860d6896091e7110435b871321fd238e2208a830e02360447189411ef62482471c44115061c046c085b10c9a23cc53081ad1c06049415588e303da2586132820e92bb23ec220895d150623ec35b871312c1253e22087011b021adc389894e92c343fc4e8495d950625a247bca830566258447b8441056631a435b870112ba1c4c6c0894f8b8e3b8c70148f788b211044a7857b078a177c77191ae9143051c0408a8312ca2a1c450844b11f61adc3348ec5232522864e488f723260aec45085c704ca3f324b4c44113aa1f5422b8f808a97116422082a505560aec09285df0a961b8a4b0c95712c225a447e89728103051c8a78080a133102c0788d5d8ba635743489098a2c311240789002a29f45dc290851d126941ce8cb8d849e0f3c1c23b4081a0e60204092914f22c2110451f919323030aec86e85c6a2c32a0c3808d8123864584371854b21f343e48c951618ff628fc7c0c3ff1f01453e4af89651c061aac38c90fea0e70204092907315061c046c09139950e380c532464b835a192a48ac4591229448e22c845b0fcd41ce2208a8681030acc53882ab033e020489e47178e2e4442040c2b314e2008c040856506360acc53882ab033e35f40118fab20e544462488512a0e738d483940819f560acc5388023054e0aac1668080a11714cc49d4211835a422c1084f3d9e7a29c2786c4491e1943060d681ab112942be2d485a714e93d4e37584911ea5428614286570c1d423622090c0a0fb0e9c8574d8389c212b2040c3570c0602041d783708d870c0c88f467b8d8619ec19a469386960c1480a8d830d26049436d9111055541d618291c491fb0f148c048fb91f623f279fca710556007c79f502d85e60c7a79fc02307963cfa7bfc5a71abe) (ReplayFast.packedGroup 6 0x3a0a537c01f1d65297e24c84bc94b7143c0f84a5185ea0d4a520ce1d052d28ce2b384bc94632e3466281db195d289e12e81d2943b335467785c119e5283601580529237246c5b18fc518d9104e20991b693a70a5c4a5c0e30ad1246e4a5891a932b265465181e716e926560ee81df1701260e12f81d292cf15cc691495d995e322c0eb8b8c92b347448e49063144d252e0f081d516e125265c88cc703b632ca4a3c08b06e5249689187f508be1fa2483d059120d1ffe3ff891f88ae1fca48dcc9f1f8a2dea488c0df0ad124360788fe28f5b1eb464f81df16f5223e22290be8fdb15dc4ea47b18aea296a3d6c1dd03ce2dc23d3c3f71ef911b63d3846d081e0fd43d847a792b2252420187ae8e2f449c89f469b8d362572236c7ad07f2252a0a3c5df024e0fc40a380810ae2453c23687a51226144c49186408a27299420089b488db020409383f1028e15c423689b314c6100c408446d824e0fc438b43e1835a3dd20a3d14f024e0acc236814707c21f7c2894147950624344a08925028e246a289ca8312cd11b6093846d0f4e144c34d8443111d1a6e1fb8a3e8a27244c28988b488db049c8a78a8305661a6c2368a85128e24440a3891e88db0204159856b0b9216048c98f3f059a243c23685028d37453c1f0869a8fbf1f7c1fb84110fd91a6e2d382b3146a2a14221869b157525763ec840514090f868a7812707e202042e485812326166c15d84e112ba0f844c181ad1ef6445a4c1c491035a12b43628d2512b5257615980810ad6160479f85c923260b3423643d586920dca173c3d505ce103c1fc899891df28d440883f914c51ea620684190fad1e963d288ef08321ea23d2c401080a1e923d3c7a707ee10443d447a7920a10143d345178f7e145a3efca0d080a1f7a28bc517141d1efe1fb84110fdd145e20287e087c328bc1f087ed07ea1efa281c5030f520fd43d24503881e0fe447743e1881e0fe44ca43d594221f8c201898c85cf1f0c1fa87f0824f02040bf83d5024e453c1f0849121820b9a1f0c3d5229e140c09343d5824e0f541f0914f0a2e0fa4073895d0ae641ac86481ad124e111447f495da2f228042228a86922715cc2bb8a648a2f049c1ea83e1010215c428b469d88be34d22b8c3ad07c60fa41e385710b6a05241bb4571891a05246ac837087c30f841ea8081083e453c093857122fa140e28189128c8306b48b845718922145c2c682e70dde06b469083e70aca457c15d88e30ae63614493845f1239145e2778997133e1a744da43e187aa020420f812707c245f407391690a0706b449e43e18922049c2c283d501020f8407c841f229e15bc28b82e7035a02041f080f9083e15bc320853d0a060a7467a908b1289145e3208f2884eb07b428b419f878e42ea093c3d5033e15c414e895d010205dc089817d18a2260c15981331aea0a9c53882ab18c2322c165818d1afa049c0d58275195e185c662823d1d25067e2b883d50372020415990ad0a5e464c16685c90b02167c0be8d9f01020acc24689830752067a38bd19301020acc856852f05960b348e385c9041e3b2c1ca848c8ae30acc040857107aa10844ae8717054d145e1a485168e2f04ac08982a51afa0a741484571810212242b846418566471c320457185660f544e98571055605041f3457185960aec040842121fe15bc15981ed054607ec79e8a6f0ae22ad455d87170a662aba4e9c3d50ade0acc2df852f01020f54210856513a604ac6c6814313c335bc1b849d392ba020415982ab1afa05dc089829d052d260e0a083e892f331cc647850f190d1446248851089cb1394557470f8af61c3a494c4451a4d248e27784f11139177e0bf808087ab177c8a78a831252248c1ea8ab7225e29fa491c9450ae6248a1eac1ad1d86110c8aa83d49253286c51b869d141d248e49384431d75244e7f3855705cd22e62c184de8fcf286c22289c28e2b0c14491419fa38e0a9c53882ab050e067c82d469384ca31fa2efc5df11f61f9c8d282b3146a24a445c8715234a25e4349891292f3280c0a389d292c3197c85445df8bbe25824b3ca3114be2ae40a38a8091f323e438041478886051a4b0cabb234a43fc1598a35150a110c34dc14714c5177e88685df12c2110c51b8a0f0af6117c1e2869b141e15ec839496194fe020450d896112ca249c4cf830323260aec0d68f251a4a1b124b0c5c91cc241c2495c67f0d0d1b0e2bf89608bbf16041598081229e177c495856b1e7e04ac4b389790d8616a40a3899692f31b0c4da49678b9211b61d6907108da050c1c8837092c31724212894f89fe166a495c5a9056628dc0a38a0e8bbf02048a78a1b23260aec54185c9150e28fc2bd83c10bbe3d1422a830320e2267a494c929088611144e24929943a113c4f049238606260a490c30109e62f72489ca31225227ea45cca4120ea27823f3c2b3010214bc8564715878644d2107c3b1075202ba0a3c45f1171020610790f1041e02040a38715154a244c3f3844114e9244e1fe8a508fcf051c107871514a2051c040820f0e2a2a942bb90af229e3aea38ac715041e051c15987e70b5e110453c8a3b0ae60ff42c586f10dde1b5c69086f50b8e29cc15d858322bd1f9e38a820f028e0acc48985211272246449189150ae60ff43f349138e2a169c10781472096294a38ac147041e437221dc5111f3e)))) (q (q (ReplayFast.packedGroup 6 0x2ee2620cc41179e07646b98bb898830d043b24bd78a4a148c4814a218822105c510416b856205aa5e9cbd3040607fc5eb4bd397a608046204c6b8f361f9261acf21186930e66358c3906c62f22635c36706b62f1a05fc0bb017e2242610c6071b792dde2158b1a96df15ac2b7842a96c702cc7a54b5d8ad642aa081c03f02052a3e1ad88910a1e22f6343867f069d22461ad8f248beb15b42b588910bea0fdc54781ab11a522462b6856b0ade0fcc1fe8890916722cc46b83f711792b261cb831e937f37ec1d049498ad60a7456447ad8f5a323465981d717211eb63d681df03b22d8a3d6cc6d03ca2dc20b5cd6b02d60a923d3c7ad12911e0e7e387831696076c61047839f1207745a1477d96ee1e0c635877d16ee1e0c6358b608f072ddc0f181e503b22dba3bec1dd16b91dd680784768ecb0324030475388a2114c4df47258aee1e9a053c3c107ee0f62051c0a321f21df2051c0a3013644040c080a701ce0acc8d940a78eea1d4c39284450f06029c28f906b080a1d927a7c41f07d11df67a7877ca223028c04d910103113d3e7a780a6a21b0a7414a40a7814e1e227c4c1df03ce306a053c4e11f12029c8de510b8406080460b40a7814e00743c483170d860c7a880c2af150134e62968d38a1ff11346934c6b83be079c0f28c6aa1f314a45f750f180e201bc6b54b39889e43d259bc4971ef92cd659b90f1166a07fc59c50f18402080c5b050dd977212a45e250cd814e028c2354b7980e201bc5afc2af05512cde59b8b5f040a2de2862c277045942e621183e8a153119c8c350a38b4e147c22986b6a0ef16bc839c4f120e5067e0cf8f96a0df14ac837503d893606cc8c34fe58ada14ac767808b1fd635648698485217643345ee4b1984fa03a41404acb889a1ada32ac56d0ca92afe0638e62948b0c9c59249599fca155c257492d8a4622fa466c0bb01722c4a45bce4309bd224651581ab116d1f8e44888cd12591f5e52288ba8cab08840dc42db8aae09fa077c56d0ad6142a05ac7ef214602d4208841701de0b6c2fa87d7018e01842b5817f053a0d0458f45f58ada15bc51081ab11610b6e06390a900c103be3f790a3016a104420b811b0ad615bc564829d0fae05fc50340b58236045c2b5856f0fc62c64078895901de41dc167856f0ad615b451588b7035616ec8548ac915820b6c1728acb016a050c7098abf207a2b1205acac7047e15b42b7856b145622dc0d58ac1037207f40998abd016a01e432a85f4a15337dc1a08afaa0ef15ac14e8aed1ef62b2258cc56d0ad615bc0bf8b19053a0f4c56488b7145637dc89d47e381e21f8a58cc56b02fe0a7458c485b8a4a41da3ebc56f0fae216c20880eb109d284619c8b2490cf02ec105485b8ad615bc50880f310cd1f8e2b5856f0fc603ac42d50a3918215ac531856d09e2294a492c4110fd51f5e2b7879301e61f5a3ffc9250ffe201a28ac583053110ee21d834b0a2a1554851443b8a3e0d2c222843aa11f15bc69c41a983523fe2845c2f506ad421e2b789d385260a5c0b789d3022541de0d688bea0eb07dc6b55073835622fa652c52b097131c6063818298a30e646284b7798e22ddc5b54c7198e2076c0eb8c8298e331c40f08ca4a0e309ec140506385660a92320c5730a4a19027d8c2ed069e3ec4185505b80823bd27b7c3c51edd12fe29484be98eb01c412d8c74a09715941494fdf805e0bb41b18fdf209302cc02a503d83da0494154502387120c7280bd017191a331c0ea8cb2a02f405c0f181d9193d405e63c81dd18d9402618090169fcf033c2464fd588a21ada7e9c5c90842166a7e2ce811f3f005c02f44e389c63e7c47244e39f8a235427188da9f8b13ac2788aa09f3f2aa42738aae8c5313cc5544031806208143148d00821b074c1468d9c81b303640864f958052014a7c2c4211b153df629584b69b9b166c2da85b71b9a09da7bdc0c702c606227bcc49709f612e26fcc0c91bf13d760b191a69e93031c0c44f3f871e0bbc18f4f3d89863ed431b86d309ed350e12a8e391a8522fe79e8549117d3cf68b785889e5703cc228909a9ddf115c7774f2586f60e82309c61307bd3c4e22990949dc71724212859a9d9b237c765c51f11513b160fa80809b83058403780cf1b8117ee02285fa9d6701c412b80ae82db03840b640f5805603d2750cf5d1e053a5605c80549d2714ac62a4e838cea0c2a730c2b3054d357e6af90169c4b3d242c34e1d8a56119c25e4db589b6260a113c5b9044d367e0ab90489ab3022c75645118a3a1442692c52d20dd348e28e8f949a0302d48044cf786723caa5bac52b16e90afe12682be99ab011c6da4cbb818a3a82651c1d71fa5082e193802f00a5082665185ab0412082c8c74ca38d6e174c3348d7f23060b52137c26f04da02ba647c4450ba5321e01d805e98eb033c6f24c739d9a1622630c0eb1ef1314612a8f2e985f2ad428f89fe97eb30bc5c6811518a12fbe036807306e92f9603780711d292f7624c84b69703158c14a4745880a10643a2497f87860f724bdc97b0892113c4bf4b75893606cc25c4ab981be0542559c09f20ed2a96012812d054d1ec655987b08e17116c3854a89878e0f9a47ac51f11e92a060378071055529d653a8cf694f329e465d8bf5040631fa53cca7903fe08145f74a7997ca080463a4a7599fe17046804a738066) (q (ReplayFast.packedGroup 6 0xd5c5e3461d87122f222a2c383225d137607082bb003e3eec156439389ae13742b4428d872615141468bd08a8b0e5c1c982390a890e667dc8d7d05590e4e00c8bbb049208f45e18bbf1e6a2eec1258bd107262f1c1cc8bcd0d0e2f241218bbd04922f0c06982a3176e10d47d3861d0d0640845e2468784962f44003838d1c9d19fe0af8289178519960ae8159222d0856022847106fa012433e86850dfa3d2c10a466186fe0e6c5e38c39042a143c17688bc88bb008c18f8f3f15920c6c1bc8395178e2f445e6806b08ba2eec0cd8bbd0a1e198419e834117962ccc5e28f2108e20bb445e86fc8cc3066c5de8247032a2ee45e68049179e067459981e5005a37340ae815f1e4911761ca8bcd06f206343308bcf1e7a071e261824b03be071c31b868b0cca1172330c321067a0d045e58b33178a3c8423882ed005e1bf4715868703ae19fc5dc834f032e143c5de453986723a0218cc37f07062f2471e8bc6849b0dfc1268dd086172f0c0ad8bb502ae396a15fc007022508ae0ed8e94842b01241cd8bc718720dec1cf420b84aa37920a9c24714b5042e8238bc0800f042c5998007064202ac04e8d9e8217001c0858bc9064e2f12003c10b1792001c1be8d6c81ab082c5e2400782162f2402480070a722eec0a98d7302c605840b28b33176a2edc06a8bc300ce09247248cd503b62f0415f8bbf208e2f42024c0bb1e79001e79e84c102162f2429c8bbb0092054c0558661042a0c6477c82eb178e2f140358f21005e001c6e885fb0cea077c1858bc1179e128c11546618a723ffc5dd4215898208545e280078e0a042c5e48539177601240a9820b0bc2181433e8067000e2edc6ef81691769085629c8bbb02a60cf45e78bc503be00bc2fd806b225d042e79e8fbf0cc2042c5e780ab013a08544628704842b1c6c29c8bbb0152182c6d8821503b6422c5df42158a722eec0a980a91fe640946d680b917722ef45df82151c41042e29c8bbb03be058c0b08165176a2edc5e1911d0e36042c6b280050bce36f288ec0ab013a388c3824fff84923efa6dbcdb717893efe0b28bc29b9b0cc46e64f9181723cf60ce8b329d6709041354dbd9d4a015a38dc16302c22ed46de8bb68a731c6c0ce85389b6b134c0e945399b6a2f445da8539166536d66da819b02c205941564dfb866202ec6e6c37d0bf5367e80c805e9adb059c5e6428d849a0a3215fc2bf0e0b058c78f42bf9ada0afc5e78045015205840b38165176e2f345e18bc10e0a02e405d8bbf1ffe2f22382c24d0b82019c0a980ab0c02199429d84c10e090afe0b18f1f057e2f026b6c3851a8a2f340b88f1e857f351415f8bbb0a7244726a2c37f07062f245e383371ab50afe26181df057d19860b18bb4857f092c0a9816102ce05945db8bcd1786019c0e485d50c6602e433082bf177d14e65e08047013a02a46a280b90a7135160b28bc3049a059c5e685c1070a05845db806702a6026430086610cca14ec2608f431b3e2ef2462c3431c6514e66a28bbe84b308541394231814602bc301823904ba094c5de8bbb177e01a40c98231038e02e47df863704b2199419885391792143c6b68bc688bb092c0ef8379072a0e241c7853b179a2f245e383310176403c22e83a2851b14dc5e1419d9ae63e445e780c7033a2f046fb806117720cfc0f18bbf05ca0a346e6829c833b067438d8d72833b3e445e78d73018e06745e6816701460e547218bbf1d6645020cec8c51ae606746da48c597a235cc29b8bc30b822ed489f8bcb07d623126b9cbbb1f222f3c0638dfb17a244d45df8d7300c22ee419081d91e7944d67c88bcf03ba031c0308df7064243765dc8f3da1ba3cf26fdcbbb1f222f3c89a8bbf03ba37ec8a0cbbd1bee2ee411681ff112944fe063913b867e018289ac255018e39e413b4f918682406a752c32d178937ee1cb80c700e23e4412d8bc3015e399c124816702c22ed45e680d51d4a182c6d88dfb031e07140ea8bc1208e2efa752cea517960cfc02e8017233908c605184c304622f42897cf3f178d44a629b8bbaa24f025404b837b06fa0dfc5e38bcd17a201cc79f8c51074a2efa727c23d04862efc7278bbc9a770bbc69d512397820a2c5dd511f805e2f1288ec28b1769445e5da8e5b9f6e2eda0cec1951772396c0ce819b177a068c05080c9177e08b40ff911706822f3c25d90dd03c6224a88bc023062d42ae128908b9bfa39e61728bc09cbb02ec02a4e0783fe39e26c8c15b176a1c6e1458bc08da70e448454537850e2f0212cc093098607746e786370cca09642878d6f178d096615d84c3014608f429c853706fe0e145e48bcd0da6064c5de82591cb91b4e26181dd047a071c31b86d309f2364438d866f0c62194c169826a9adb0e3c26181dd0c062ef40c98dcf1ada36ec0ff85e117722f147578e07166541ae68d88e49f8f0a245e046099792130411e80011c920dfc1be8bd1074a2f32000c001001218221d2c4c102ce0e5426d84cd17762f3c11e81dd01460e9472e80af1792031c5998331201e2f1c7e38d5aa01f01ac1bd8e489f8f031c26683951ce20d1a1d2c4cd179e136c5dd81dd047a130412d8bbd00d2064c6e786ff0c6e1a2c1d28d4b17920dec7c4cd5b178d0e960b38395064211ac237848117920dec1d28bc71e970d646b8400b976a3c7c0054f2597860a3c5da4dfb9bee) (ReplayFast.packedGroup 6 0x19fc7d28bb483832ef4039872d03822f1a10acbbd00d201240ce8b33008a09541298bd117860c2c12641c1899a2f44287872e836309645df40bf805e02fa0a9cbbf000e000c5e7838903822eec0d88e4d177a064c19c81c917a2001413881fd039618bc6eb81531f11070612884d30d4506c60018bcf071207245e880071c9a2ef467b8359000a06c41b48bc7178a0e0c28782ed069e1a0431881ca83632b5c1708bc0817f0c9c05f40058982000c5e78e79000a3be40d88bc919ee3ab413841b19cf241840018bcf1cf217e45e884c1000a3be45e3819d16662ef45e281598a1e0e6c1c1802f064e30e47d884a30a0d001619080051776000c5e78e790bf22f44125833917922f140ac80071c9a2ef42608f3f1792001c330846f031105661ca838f179a2f1c035810b978a0cf45e58321033a2ccc332821480b3075c0c7802d1cba06c431585e8800b1304003825100b21a8a001c0a3000613040028bbb057e0166128819d16660bac30e40058006028c00384c317a209542fe4003833a2ccc00181df21562eea001c10b17a2028c0ce8b33000e00145dd824b02b239340578bbd0006094c6e78bc31b7617840e0805901262ed478f815b1a8a1c120e0c19d1d4a2cca002c1c10146001c7218379000a0e5418a8313179a13e401381cf1ac113e60ce8b3304a2028c0038e5f17920cc40248e5d0bd217ac368868b09f20e8c2c2846f08e210bc5e541c181460674599800703822eec1288e5f05d62f220e3cd9d03a507060858bd10146067400381591c9a02bc5de80031b9e36ec2f0819d16663a940ce8b33223e01520acc24b014606745998007015a070472f8395071e2f245e68bc70662403c0e3815902be064c5db8bc309bb0a8c5de41c1833a070459944d5833a447c599446b977e2ee412cc24f04b1119613981fd02a511761a084d31e1e0c721c6cbbf1f220e5c1c78bd1178e074c0ca819b17722ef40f1863e85d73d045dc802d05d60e3c5e382ef179e0cc40f280bf17890bbe22e8db485d7033400386a2851b0e5418f828d17960cbc024802305d60bbc5e28bc706f63d0c4c18bbd151e2f42146c395051a3a1c5e2831f1e7e0cf4017801d178e2f3c15f8bbf03ce02fa15fc0071cad0a361908331179e134c743422b847a1794318822a84170e6c0ed8f910c11002e5da815b001507260858bbf179e0e34003819d019e2ccc0e481db1776097c26786a283930afc5e58f91071a07241468bbd0bc2082c5dd825f0c690afe067838d11890a360ce8b33000a001c1f8828d00b2044c78f428d86562f12105cdbb1b5907260038c748383028c7c88bbf00922f24003804b1cbe000e59980030127001415f40039f222efc0248bc9000e2ed45e082e50006363478f40039f222efc1288bbb03be09545e884c3049e2ef46e78dbb0bc218cc6b280931bbe000c6de41bb81a2082a069c0050036004400e80a3179e133419c8fae812b07040e5405f81ca0e4a002c1bb176a011c1468021000a0de41ca838f07122f345e38bc902ba01ac02486010d16017c18d832111222f1202fc005072a2f340dd8bb506f205741c48bc90092034c146838f178e01ac6df83eb1796011c300868b0bfe1ab41cb8bd10142004c260831300be2ccc5e08095179e166421680d587920f9a04ac3310746116c29d400580420c5c0dd81c91aca179c0ce8b33000a2eec04a8bbf1f220c645e480d51e3e0cf426e8bc481ab3e4406a4319866e0ce478f8db7179d025600f80070a8a094418c4005833a2ccc0e48d650bce182c6d88321051a08ac0028bbf012a1512002c32103760a3400281df179e0cf419c8f1f01aa2f22002c00500a908ae0ed822b000b00140e241c9864206ec5da8021000e2b5c38d8bc30e62024c04b815d02aa15145e68bb7177e06740728b3308ca2eec0ed831f039213545e48f1d17a20ce41188bce83930a340108007063e13040e486370d160e8c237846a88cb097423247318e362f0c19081bb176a0a3406980211bbe067418f8b3309823c7c19b833d17822f245e78049224e1c141438bba8e370c840dd8bb5051a034c0ad8ddf033a2ccc78f8337067a2f145e48bcf224e00bc0248545177e079c39885fa8e0b077c00085d48a8b06ec5da8047051a034c010870504aa0944129824f17a22eec5e18bbd02b601a42a28dd100922f2418b833706722f3c26181cb1b620cec3058b331e3e3aaa382c019000e392a232c019000e02bc0dd8bb5003e2b5c0ae8155179a2edc232839303a50c6618c8bd109b6074a2a2c6311c52072a26eceaf179d06ee01081bb17a22b240dd8bd101c62b5c26a41bb89ba038c56b81bb177e093c1288bbd1776151431787050982373c6208b3303be13445e7470589ba02b4341c021063d151626e81bb177e093c5de82511776064c056828d0042375c0f9850f0d0506ee89184dd013e004c0dd81db03ba2ccc6f38bce89ef447c2fd41bb9f220a340108013003e1c141bf83830a8a2f245e384c11d0234ec29c8321178a2ccc5e78eaf21ba17a42eb86d104ce06ec27b47059f223cf438280e1176e019c14684dd015a008418f831709820c84724470589ba02b404f80e1176e038c0108019012e05640ab8bcd178635540ce8f3504ba2f445998bbf1776076c0038ad704622f3c268831e8d0f2f1c2608f3e89bb13747e38bc28d07))) (q (q (ReplayFast.packedGroup 6 0x42621d0c00b09bd0e5e1fe9000871f31a44c5830113850e3607580f1105d0e165cb835f17290e0e5ec8c5286f301d45e98c3f040a31221b4c2f3062d0d3e04f8e90863317347cd430d83ca12a402b8fdd061903d606b80f4862b010c02081508617174c2a784aa860f12dc24c90ba85ef037409842ef81ba0bae0b08130857f0304047c03f011d0af6179831a851b06ac2788f7484d71164783426788ee1abc21b42618882116479d843884bf3bf44ef40038006097c27784e91541097e2728aa8846306ac118828484b33b5c25d425785ee0d42126c51d1ea5092e4998f09058603847a182988487125c27e84ba84633dcc257422b9afa145210ac2ad200a0a92105c021002e03ea101c0f101d621620f9c0f101d62142002c00517ee2f9c0ff8bf0839303ac44341c5875a0dda0e0cc4f185a04545c541b193be148c53b419d88b2292a0c9ca6d23862a1a0c7c16118e1061e5fa81871822046c5a941878232045c5a3415f8aca0a520accbab175e17045c941538b02042e7db829481a714b41db40978a5612f204ac3c5060d024e296808080a3031404640498566365a00ec52d128d002e2b1829280130df40af867c800f00ec74e4005800a32f41018c82800b08141008c76800726a479489b28003000c0668bbf000208fc5e1823d225100060009127000d00060028bbb0a6e0002002c005000606745998f1d001217840284009800206745998093176a001400180b1008a36ec004867d02aa36b426e8bb6801300240e240058006067459981db001500065e1800117762f140018005001703345df4005800a01ac5e38069177a000c78e8003016206745998327001617a42f585d70d1600745e781e70742099c1ac81fd208500760cd8003013e36d2005c003013e06740058b32800b024c5da815b000602c404f819d1666011433e85e1000e00145df8bc50017012475781e1179e3eb45dc40079e3a000a002c0cd000500060498bb51786056c00180b1033a2ccc78e80cd177e076c00040038016000c1ca86651799000e0ce8b33000600145dd81db0016024c5da815b1786001c3018bbd047a3e4400e85e10bd236ec2eb8dcf04ce381c26081fd1772369418f401d803a2f240ce8b33000600145dd81db00a301245e2400b803a2f240058003000a2eec11e819d1666076c7c88001978a00bc19385fb000201ac3434049805e0c9c72e401d8016000c0028bbb047a06745998f91008a001c1c4801d0392028c057825b177a01a402880491ba1014600e8389000e072405180af04c20c2a00ec01d012e35bc5e38bd10712001c00e809500a2180c5de850f000a2eec0c98003047a067459981db1b9e18bc6eb81f2812b35bc5e3806b012a007404bc4c1204502560058003000a2eec11e819d1666076c7c885d480a32f0c0af8d4b179900766b78bc700d62f441c4800b000600145dd823d033a2ccc0ed8f91000e0c8419c822b09ee2f3c32986e1098608c4759853b057a2f0a005c003000a2eec11e819d1666076c7c8800706f2024c00e800b1e3e2f0c3018bbd012a2f2404b80d317a20e0c5e28bc7005e3be402883390bc22f3c6dd84c31b9d025604a8bcd000600145dd823d1f22067459981db012600740058bc306fe0dec5e88bc700e63552069c007012e2f441c18bc706f2000c0028bbb047a3e440ce8b3303b6024c00e800b1786180c5de84c11b9e356c6dd85e10631025e04a8bcd000600145dd823d1f22067459981db012600740058bc301a6355204ac003000a2eec11e8f91033a2ccc0ed8093003a002c5e1800706fa0e141c08bc917a22f1c1308dc2803b0de400e8bcd06fa388c5e4401d9a8a2f4404b80031f222f1400e8bc9066e0e94796401d833a2ccc04b8003000a2eec1bd8327178e082c79f4005803a02545e4800504ae2ef412f8bd1033a2ccc08584d3178a3be40ac8bc6821700740018095179206745998bcf03ce0cc444e401d800a097c5e88003012a2f2412b8bbd00d209745e1823902160c841bf8f91033a2ccc26a801c821706745998003000a08e412b8bbd012a2f2403481e7179e067459984d302160a345e64095800a000c0ce8b33012a054c0f38339179d054e11c825f17a2095c5de825d178606745998f91064201a40228bc5005e01542f085e90bae099c13581fd17820b3c1458bb502b619f41c28bcd090202040c340498bca012204ac0031caa2f3c0ce8b3303ce2f14196889c80933abc5e2401d9b2217ea002c0051792001c1c480af003a028c5e784d306723a7a002c00304c6001c0028bcf014602bc1c6819d16662f3c198800303ce0c4c44e400589a60bba001c19d16662efc0018bcf02a62f240028bbb04a2134c175400582a62f245df8007036200141bf837b17a22f1c12a88f6800b07040c78bbd048601a40ce8b3302a62f240248bbf000a011404a41c197822efc746830a8363063c5de8193048606745998bc102a62f240248bbf008a02b41bc8395071e0e5c5e68bc717a206c433f815d176906c603485ff0c8611920c7c19d1666063c0eb846a831f054c5e48049177e00140038bc1038239340d88379072a0e3c1cb8bb9179a2f1c5e8818f00d63ed41258db1049a1bfa0e0cbc102a62f240248bbf000a000c5e7819d166601140038bbd00d2090c6e786311b6208540e080af06f20e542ff8bcd049b) (ReplayFast.packedGroup 6 0x10241fb8a4709d622ea504c49b03a6002a458ca2309d622c2456ca0b09d622b2492cf3f06e10e861d089251411211e22788469b3b147c1a590ee9003200420487dc838f057c0e34a7d8892113c45141d1858602040e8422b813a29f20e8c9331e12427411541118b060a4c14a81d1022239626cacd75010234726c8c56f1a323c426bcc34700760fa26b9c2cb1e6535b61a88d5f811242ea2fdc5670bf60f926aac583233e2f661e383e291c30a4c1ccc10b07311ace1178b5304651a4e2b9844108b21aca0ccc19907cd193e2288ee689e30e241b4417382e602ba053c0a709e20fb6460879f1a3e101448988cb11ce1bbc34c83ec8c9b0b0c84f893289ab46b44708a4a887308fc32743978a4e1352053caab014e294c326880910fe29dc22383c508be2f6437886a522f610e2053c64d14a60e5c2c2862910fe202455580a71452101420f8a77088e25b446a8edd012a0ac449a82710372069c34943a1880a0fdc3ee42538b06094c12a83a08c9b161432684e29a8b0f1c744464d94a60e5c0bf8585155615dc2c18809080a347c377869914ee0f1422f864d07de0aec083910c9a77117c1e283f708861b3c8004397872e2a32695cfb705310e5e52983fd072e1be435a8eef14ed340e224911a99f743cc7dc4cf78b4a3682164c2c9015d33564d884911cd2227229bc4110a6d264e301845908be264a65ec44f212931a663489aa97f70e6414c443d8a4a3b2209dc13b08792fe62028996899f146c6cb44c7899e131c8434b3f814202ac0c0435f997a2cfc1af835b17f12cfe66b836717f50e161c28b3f06b60d9c59e4cbd97fa33841b18cd892fb10144be498d85722632647ce6b045d31de7db8f5c8bbb3f042ee839698eb15dc6f84c71a0ba40da635c3050f6931a629288f098cb13e40a34c5781163fac6ac8dc102a1314e28e89b0935b0ae40458d5902a20d248ca498d8a5a022c11a49079a0633ec21a8c648e2b263438a89ac8f871f0c4834ab98b4e26c231fc1f7011618fc17a8eac8c7f0acc31f802505462ae2624c16102820602623c06d218e040a620c14901f703ec07f80df07c52cee06690609173073c45c494b9296044a1c2c385167530fe28f8f709837076c6234b4f83aa2b0a5a6c56d0a5635a259acc1b168a075c60b4a79969e07545a64379966a29e408c837898230aec4294bf78a56423a5fac56d0a56122a5f8c5a9191d2f9e15c808b0a5a08da5f0c2b90a5642b25edc523091e357a5b9c1e116e52f662028edc97ab03840b48f9c97a714a48054bd1a1c60a042a985591de52f3e28084232382166a5e6c5af20bd2f2e2b284231af121f624d8195097121ae435886108be21f25e4c06f20d1248e22f86868c5318a449189ab09ea2352314c9b30c5223925e3c06500d62f82528c39114a12f164a2826512ed2f0e15882a4978309944a14bbf80d201940358bec977b34641f3405f8622017c012438397b20e0c5ed836718ad2eee29681c49773220c28f884a87470dfc1d14bb7807a06f25dace9b015a24ba5cbc16709192e4e81784bc96a701040de4b338896450a56bc41908021fba552cd1b1536298c1f98a34951f2a34529845b1555296e22880f32005281e4798a9493531b4442589a5889a27a24cec0711d8d266e1f580d89333027405583ba9323116422b899a9313080c07987988ba30dfc2e84985a21600024a3c271198524be06883ba8f87104c4d283ff0f85137626e8aba8c4b45942268624920f104c3f88999082a293247bc08b0a5a42ea462c3c901f522f61f18567230d214e2bc84591b09214620a915c880f102c203878e905f34046e28dd48ffb0b5470686690a9a3f223edc4fd1f951f66517851f13851eee6458cc503aa32ba3dcc497012d1ec624882308f530b4c6fa8dec8e631e6c63580eb10b91cbe0b187048e5b07cc07987d88e37111c09c86230c3e35fc6c08dae8e0b3f9c0c046ff85a619a433586570de63b52370c45101e6459c27241c983922042368c44b08a621e2363cd211e6d1ab655b851d15550926404851d10190916124824519390fb61e2845f07d91a8e2bd91088d0f11147b7468186fe42da33fc52906ed051e2518146824f128c0934571883e15c233dc1db1e7117f62af85fc8ccb01b4723466181663e52321c029209118ae2c2862a857f052415f42ef82820bba31fc2b3154918de28e87ba8c6b148c7bf46338aee1b1a317c5252081084629282108a6b14d43fe462b8ae61ec2173c4af05cd187628e8fcc8c17110c497460988a2214a301c9911342116c4ce41998086066206cc15501b1180602190c71e35096e12d8ebe8bff10842e4848c8bfb158c15e45fb81f203dc24e45f98a520eb41b745e9868a3faa1dec417077a36522eccd390101175e80483010cf517567a182a48b4740cc8928e008343073c0d0454f8226036c07183e48a8b17642c3453b892e461a29bc0ed1c4913e62968ece89ef15b47ed40a788a203b481f80a689cb03cc228813889bb2abc2998ab489ab01dc2298d2b042512be25784010f5112be257840508222612257c7b707ee1ee2218c907086226243ed8403140d0de61bc8bd317a912b6066818888d7440c782425d852a0a5c12e81c688cb10842d144378356048637585b10d82197c09043b78a4a06b435e865702430b6c2564047808e011409043a58892)) (q (ReplayFast.packedGroup 6 0xbcc6b083688c07264c3018991134d2016463880506620c945c3480597220c9c66f47f1900a10541fd87f0900b20142018a4c914314a46cb41939142064a6d0c57b2209367e84489b48327292c54e845f032522868e188a10325366631d81ea918f33b45c5832d19b11d1631c81ea8e3f286c223885887730ee43f3471d8e8a1c7c200871c903f2724223883e818b42a487c8529151242ec0208bbd207a023405080c506ae35ea3f5c41908021faa40dc81f0886206a410c821088e231a24ec49d1e2129a65348e1c8617162437886f30d7a0c2a6cac07100da3d426c8c55507b9357e17f8ab8959742a481e8a69836a2ef24d6cf6b01ce26b2288c49115963fe2123c34b03233bb42888eb7048e064243aca69088e21d26aaca21080226024f7c5a7092227bc2ad4aad8b4e2ab2464c5290f933fdc25f47b58f9210043da478f8f2610043c748a7914e2fc44644d37a39624f262ac0eb18aa0a12681d0fb0df531560f081229677099448e47af97ce2cec4c6438da0f60e343d74bf981f203dc76b49898a4223b2101c98904061f825e3c51f0fa52cce1a78e369597068c13a4aad8a422b2a421cd1903ee3ef2420c843108104be5ec831a80330064097425384a2094a1d1c0bd074522e624f88b8954f12644854a4580ce2f1a31bc4491da1054e14d8152861b00b418642678882099a135c44104d5174612085d0860f14a4183424d8b4e093207ac11b01e918d61988a448877111421d44ab889e18da249c44f0c6909d64c682751ab10be617c8493095512e629484b894fb15941b44a479ab60dba4f2c0171abd22168b189e48f8f0c0c18087c68a6f15442d391d7110a14dc4074a05909e111c502486d8882113443649e78b4e475c1fb8a6090ef45fc43b845313cd270672682a4914716d42db822e8773110c1dc47819496112c4e842218f023bb43bd40c38442030a422d055145d1efe42284530f7d211e28f8a7e90871104421475391461d4c42348499382215c22788489383114422989c09447114c43f4a2193a2147c52e4a09a052270c229885893b3010c1f4412f85620a9415381f5025e02ba451c75310a92006510880090bb228c42e844f1099228e2288453138d206659988a3089a20624bdc521154d21de8bf887692cf1b5437a48f58b0a407a46ecbf90f8122ee2968d96909722b4425844510dd22b6229844713bd2116436844510891efe22389d88e4b26c429088f08bbb15441eb44f5857213da275cf431a0513a63df87d888cf2ab428f89f6882312fc50043fd8b9a34da16ec80d0a421eaa086c5a7156d029e270810d05ba029c27481999e9e107c7bb83c70316389a053c0a705ba0434208852b09c206647a791e51c1617720ccc0a705ba104429585290b0646342338da514de0fc40cc83bf07fa13d44da899f132e26c434e898087fb239c46083fd1195119e295849709c246344bd8d5487fb117c76f43b9889e277a16ec3b909d60b745168ab10ae613ac4058d9914f50b7605384110a3614a416e87e1141e347c37983fc85bb0b740d187bf1226432407887ef10261f4c2d287248823282c05343fd93861f645f88a1a8773029c2708467116a1e7c20880f111be18ac86481a3097e3b2c1fe83b888cf0ff423345dd892e160c2b684df0626288a233c0a7092e138425b890b0a360ee21fec8b507ee23021dcc8a911ce22d4227904c821b04346fb80a709c20ee408684bb0ace062c1f343b987720ff452385dc821b0ee427480a7021a0fc41fe84e105b222b471342d99fa212ea086c3b9014e22ec2c284e1021a0b6414e862b0b16237447a8bd308ce13ac54889f714f62ac452c82af08960252233c0a709c20ee44b382bb08ce12dc29583e714de159470a829891eb029c05184e100863c241618e111efa158c62a8ed691bb0ee416c8585053a3d0c78442d9821a029c27083b9117605bc16c88dd09d62a4455689f711ea2ac246ec3b911ba365482583e691bb0ee46ca8e1705210b660ca88ad1b22074a0b7c90b01b62f4a086c0a709c20ee445d85850976159c2b183e701b60a7408682d91c35043625d84990ace15b46c8810c81b7158c2b3856d04ba036c08980a902de28222eec8d10f3e177445a48bb8772291c45d45dd8bba230245dc3b911be169c45d84e90b0a029c27088dd14fa12da6cac2bb12cd3646056831e98ab036c14c42d985760b643be896691bb146c62a88dc92cf239c7228966915b008400b8da50a5622b2681c1d304a208ba62ac4eb209a2ac246ed04d1d7615d446e48bb917613ac516844915212fee1288e2094fb12647af4a4789d6202c5168d03152122ee4688449116913a6274889d09d626ba274c4f509d2236a1dcc0a71176138424b85830ada0c4c1dc8a2309bd0ee645d80a70772138418884970976315429585bd0b06028c0e78d7d1b22004c0cc90db1b29288e2c18dc71bc6252c28a43b9814e0ee445d84970b0a138425d842b1bee0d1a45dc0a7092e13847be8585085e029c24b858309c222ec8c68da5233e25ee70583e89177029c24b84e105ba068c25b890b1176104c28d8ec285bb463405341998ada028c0cc42d785ae0b7245dc97b09ea29f445a43b9814e0e2445d919b019e0ee2505c49709c212da45dc4e1142a0ed2458c0db01ba2fea456c0a309c23b5c25b43fd917622b41fe88b09177) (ReplayFast.packedGroup 6 0x27e2274c17f08cd131e02c902a88cf01648158467098e41cc45444c7a0e64254229882488cf27c451185730b4a40ac6f8439987361a4a0bcce071025036e02c817901b627d4053885b20e6226206dc17900b2036c1cc808081b70e64053846701b50e66053817f0c820e64445846791f641ca1ccc6410a460e6478988168733148c839417980b22aac05385730b4a01640bc88fb02fe22146f8417980b2029c2b985a511f61efc6f840db9032224a03bc2bb1cc1016602c87b900b2090c02c817901b6029c828839907e2161414e8583092e3d34843871d0a26073c68c857307d203e401f8076873301642c180db0b0a05e414e8497210e0e6415d8f4d078e0d446be81cf014e163437d866f0de641448f284bd098e16f4538812509d2119c4bc81a71c51119e82884671a6e229a274c58d0de21a94713893c81b7016412180a7095e0ee406d43d7889e103417f85dc81b7414428a858d0de21a3c56b83d680b313a406d858502f201642e784f48a4f069c63c44e980b2020406d446792a22fc44b1405982f2016406d84671bce3892233c0a70c56162437b86cb0de6119a23acd2b054d119e82884750a4e2fc453d910514fd016628b8058839b0734275405988ce0c8406d8179014e15b42518585056613a40fe852b1d9e025c2b1849b053a13ac3a98d9f1f6e05445fa84891b720162233c4af02f2029c2c2842d08cd149e50089f9220a27da274ca8320a20ee46f74475950e28042938bf088cf14241f2c29d19e1036e27480a708ce1e3c31585890de2036c5418df10da211d206dc3f102f2161428d84bd0ace0f9414e80da8f1f119c27480a70c561e3c54187b5909637c23c7c51b0f1e28cc7bb478f9aaa147c51084011361119e27480a70b1a1bc423387b50f1e05e42c2851b20a212f414e8d9f1c391ed623380a70b1a1be435a862b0f6a20fc2d389a4907f21dc8f447b58a3e388c5108bb9230a2a523c7c9a913f9119e05384e908ce3ddc2b3862b1506025c8288e3c88cf1e3c500846710964132233c78f08ce27e424a8533144218cc4c0478f814e1634378878f156e428c444478f8c561614053858d0dee1b2c3c7904d08a6220c88288808f1f146c85a447588ea21023a9c29d04b901de2c2829d0f6a1e3c3d2807708a62b7c6f845dd8bba1bc42c3854723bd177634785dc89d3029c31585890de21bdc3658b9309d21f644f388490ea6441442e44e9972618ac05385890de20fdc27489e7089e114441f4b93814e14de29b85af1725279e35b909513cd14566f785470b0e1bc476089fd1abe475a0bcc515048605e2504c56717f20f9a0bcca0902f23c24499812b1e8604b404b85631f3928262ef8179858605e212ec56704b905e628a817904860abc5048243055e24cc54b8fb70532159417783e6907b3c244998f431c3505e60bc8d1b02f2029c41e853694133c247a187f0907b20f43ec8f2b22361e6229bc5370a8e2f520bcc51502f2145c28a8a0902f33ddc2b2824302f128265a68515048618ac82880a70a6f28245ea8f8f0a6d05e6499824b02f204c25c9c7d91c423b9c3cc491192222e4a71ec84b1d81386e84e829097ab28246f7497d885e20d61f480f9218d145641a8497012e20d42c182c31e1224cc6be8bd50a2920d62c285fd1c351e3e3c78419080a20d23dac7b5083225f2293c527128938be7158ecd1be138ae468844b115138a64658bf11151389e47f89271eb22472712c09717f23872711c51f156d38860798f9320a6161a56bc5511bdd26964d48dee88eb11d44d286b693fb1adc7c785a713f9237656b88dc80b3322c6578ce900b22e321ebc3d723ce3e3c51b45dd8bba1ada0e6cf43039a323a54bcf43152d386e28484ba9c23103480a48938ae616946f68df10de2224c89985231115382e1ff9184914b0c1448c48939126149c4524e07880a29925e0cbc111c915162bb85449beb415c54a4dad9b5a237a6f3c07100da026c05290c497832f044ba416b82d604c2061c041018537566ea88d49bcb0d2c4f44ddf85f60642255c3c107e612aa6ebc52313852f6e1828bda9bab148c4544dd1912a149c454481b9036111c22888ae90eb1eac29387d290db21b443a4dcf956a14745544dc79f460dd250bc26321c927ce50b848c8e2b27cc38a4c39987227fa60ac52713fd1f0e3e187c0811b42ec01f8051011a0dbc05090a697af261460a47f18fe20a9a4facbd713e9285e7328dc693b7285c221844f13b51c7e38f8451088621ba30ac6150251373679f836e91fb3c3447e4c6b8a4616c24fac9f50a4e24e217bc2ab21b60bda5a1c0a903f6436a1c1cb43070a04541c148ef8a2e23ba61acc3512851ede3db8c6b0f79371e5cb8180868b0d141bb4dc58886114442f4dc3a1a20dd26e0d139153936fe51b8dbda10a28ba6dbca2b1551150e04f80a10a85170e2d285c291e723cc54c4a2b8a4627fa4f9cdb714560bfc18189f29b6f0c0418189c49b6b17242cf4c39860a28d261ac5251551272e2028417139530ce22b89d4974710d45d14b43987230d46194b41968207545a14db19df20dba6d6c51d11a9367e24b80da8fe33edc14847c38fe2200a209c4130f8535866cf89b08fe30e743e9441388261fc2650ccaf02323112637cced19be0d9c5ff4b7396e63f5c5b381db18fd2dce6508b7318dd264e7178182918f))))) (q (q (q (ReplayFast.packedGroup 6 0x22740a9894c913b2ce441c8493052626ac3e080eb113a0b4c0d58f0a967315ac14989ab0b92319452bc293135626042918493136a265c447899e89270aec14989ab15721f0444e81ab14ae262c07882850cb61b6c59c8bc31362314c0f684931d6e296c4c083491ab220e252bc153129a1f045ba8125052626ac44e81ab0b022ae44d88c530922295c41c80eb0c4a0a144d1865b1fa61b046c14a578b02054c4a687c114ae2dd47db829916722f0c0cd89b10562265c4da8749133e0f1422f8d35130222ec2cb8834967316040a9894d0f822dd47db8299167220e4159915a96eb3ee47308839167303ac5ed4a578b022382149c2930f81171e2bf8a56852726d459c89a302a6253414982bb05370b4c3338d210b8e265a149c29b0b022b7c2c082950526295c7a18ad6967315ac2e48b3913162dd4078829b132e160452b889d0e3a069c4788be10a7a358407f8c3096eb113c22889811f5220e259cc8d305370a6c5ba80811b86304427d87c10b022ae42e48fd3215a39fc4cb898b0a362ce44c04b758536304424b913d09f61f044da874917122dd45f081b51a32268c4c5890d132d0a6e6088497227a13ec3e0829b129a1d2441c80eb17b62e245ba81a3036a34644c589970e3e1c725edc89d11e22f6c6f3c1a71e15370e60885bd200d304614d894d0f8222746f388f104ca069c60882b31b3a20e2608cde71822268c2e489b51b8626ba608c29b129a26d444e88f1034e26bc3e0858117b619a433386571a420a14075883905662a5c4cf8c1108e9379e4d7829b129a16044da89971bce268c15891811b51379e4da85c90562370e73f8981133e1b3c4d84db58cae1a3c6da4cd5936a15cc4d58c5319a9131e299851d098d36d61408559225936a654b84748c83029c3204d9d81d634b678582d484f309e46964d8b814e425225cc4b900b1290e521896c89e3362c27f83c70aca15bc2788317072a17fc7d5479d8f3a20226c7c92704ca232a5edcbdb1139362e1f485651fa63eac2b7842306d136260da81b3004935b62c0829c9abf0d6c44882ed1db535562da83769a5716042d044c38986077446d4ca58b6e16d41388dff1c9a08d25c4c4fb194924268898908893b2a0424e4b5597122e3c21a8b549a3f029c8324d1ba2b206f2367c4450d9d345e2e68e7e994731c4495902098eb13347964c7186f60d6c37e4c578ce24082620cc4118ae1e8a607c11b194604646074c5784ca1eaa623c90f04ca256a620c2650f65308e246839520592fe61ff88c08447088c1384bf591822cee59d895e97b738044784bd5815a38e24eac9d502a12f3e6ff84ac96873eac84b4a71968604c45384bcb863a0c6c0508f9e977716046da4b938b6e05440b08f4895bf16dc0854ad79f6e45ca43cc56510f1295e27d859c948723541328934948305fc552439784ca0e5a519c49b13ce3dda0d0c1f70341288e2118d8a93fb38dc11b49f59e86289c152476788b21d9a24dc52b093606cc25e49e78ace41bc68c498993123bc24eac161095926266c48f6a930b16042e4859c91d33cfc811836e91a716044c248c38082445241ec5fd096d209e4c489708217042c15347a18f42234c47488271c16230a357ce030d5e3bba326c2c3107a160c32649a5835a45824c2c5c9206925e60d590d892c73c0c6c48e0a92af29046d48da7052a02a408949519b860ed2481c5251129071e2c0856b038e0a42462c001130a081461148a78b4a437a3cec1ad03561e7244cc70918ed12864a584a10225054e16181531265224e1058a8891173e8c1a84413885e104c68848798ace274a43bc44f17b51c2e2d2870a80a30104028485d9ab60dd2426cfbd07c500666b980189093032c1bb484183ee418a41fcd1706e120860448bba90330f8c46283e8902f42cc85d47dd86863faa3e7c02320f11b4e1d690391eee3d3c36987c79b560dc23dfd0771035158615a85cd0ac23dda3dec821089a454a3dbc7b70882111c43c47b794da1134437476788b6217a363c3031c21131e78286c70d7503a602c80e913e20f76074805914460f72233c29d11c10f7623380a7098e31d41ee446781d2016485743dd814e131c84a80e900b2295a0c8c3490321069618283dc81d303a406d805908ce40ac83980a710b6255c426890313aa1f542bb8d1f080a1d9c37886f90df609f435e86210c2219bc0d247679b1e03ac3ea4467814e119a185c84b2129069645f81a5035e216c0758fa1008e0b5409182bb01723ee4092813700ca1b9c2f885e5001e0be402a40e9861603a22a4d1551a5d0c2e222845310dd091e13e819081d3029c291909510b622fc396830b035e0bec5418df10e0215dc36a88690ece298452180e9048d0c2e18585490a8e3d523c7c7cf0fba0bfc3de47538f8e1eda396cffb0a8e154c6c7471d81e231c224fc2b918ad068624f81a08dc72f2c5e746d188861b8a367c5a71b39017e037805e8d27005c6b6413b888e04ea31fc03f188d18ae038863e8bbb00fc620451582661cb2186c32d061913a62068e2081b7029c27480db0a2641cc47345138a462802274c0db00b22aaa06dc4e91bda1bc435e80db056a016481585150a2615cc2d285dd092239a471745dd9bda15cc54a88df089639a42aa81930d9e29fa28ac9f11bda1be435a8a8d10122a3c225841708ed144e45481ab1ff2) (q (ReplayFast.packedGroup 6 0x107c07f400d800e03642378009011e219c71686fc800f063c6548007016605b2003c0d90136003465780070266002407e4245871237aa07ecb711d3201ee2438cac801b0034019ce171889003600683eb1962050403a80d9006612044f0403398b200cc099800901fa01ec61085f0801b00cc099800d0be601ec1ac80fd86c603f2006c009001908e62408cb0801b05046b2800c842b19840598e9684032dc400480570cc21e9c3d68dd917d1063e0a48be8811f026c1ac8367011e2fa20b6c18b16e10446088829282bb321c5b8403f88e200fa0abc70d16e1044604d8327000e2dc2084c09b0e1903f66b88caa81c7219c1ad82ed1f9e178a06cc00908c61ffc658400d81b23162004c0e316e200340048cad090e026c07e8389077503f600483371959038e0048cad01830cec058403f88c632c2004c0091b7200241cd80c1183a00fc6ad80e2807f00240608c1d1b5600fc0a482bf013604240b1882301fa15840c141098012030460e82bf1b5614b40fe814916e232a401780bb008a026c5808c45194239cc19e8cb119660df40ae901d02c2059462c8ca700ce042464f87a7087104266ec82170f5a09146fd40e39b5639dc15f40c196e232a419380bb022a311470a8fb7004231640608e891e7e2b246588cab196a10d41ad902112561c42060cb71022a31140b18ca91c2a0304004806d01360c4c6b9811081833edc62c83271ab63a2c4cb8cab072a32c421a89a108b6328a004c009195102de0278292814b0cc4149400d995e328408d8e171839002604d800906420c9c0308b7080132fa400680c1001202947478b791bf900260638b71008a0d9c747800903fa3aa42fb868b0dfa11bc5e782e305d207f475485ed194e031c58080b7048a08642df40b7994e02dc032867d02b6055c4cf40099d1e329c0638b71008a02dc032809b001204cc53985ed04e638c411c824f0cfa056c0ab8c4518b2038410a40099d1e329c0638b71008a0d9c05b80650136038c3428273047219f4004815b02ae32c4622816d18b1038e37e846f132503060068b71193e2fa406083670be21a243738d010d0207f41008c6d04b632d2060cc9f16e20d9c03285e50c86030460e8e17008a3114650833d01c6174463a8cb481c704244cb40c19602046c08a8caf188a0cf470a802101c6134418d400d97d20d9c01980c1002200f401d8c6d183a19ec65984a90162063c64f90171a0200c42f8800d1d05063e1b38033018e063c33a833f061e0f4c657418f86ce02dc2f8868914e60e7c099813508de063c62c467b81360d04030460f8c1e048a063c37f06fa32d46288cb08183026c02d40b180c2026e06080c716e226c4657809d134619ec04d80a10162027c7978c9f018e2dc44d789b316c5268e650811b134526c605880a11ce102c604e809f0142033c6568cb11c6e2fa44d8809d013e028471b8be9019a327c4d9809d013e02840678cad1c6e2fa40638b7106fa26bc05889bf0dcd19ee06789b11959190e33d8642818303045f449b383fa08141008c6d1d7e32724d8c367195126be0678cad064202846548317064e005c02e8b7093572d8c68081fd040231b412dc25b1939268e3848c1c933f31647db8c4493172bac2df49879b4a29bc1e54981a24a40ca4bdc0a71ff91f760dc8271190509be2bf859a815f02bc15c852b0ada122c7f540af815e3eac6ac8357015e3564045852b0042005c55382f51fd6364c4a881890fba02a47d9849e815f25ec6ac8feb070e05ec0ba826f015e07d47c5497b80e635624a6c66f0c4e0b5450b813e926f07dc0a348d7853a21e2462d07d1fd5007683e801c85070a0c874865d0962227634a8d908d5f0ffc35748978cae1a946d7483781e22f3477b45438a860182351c98701e620da1c5c45b1dfe1a8a0b9c38b02e520e621283ad068d1fc64628bd68f533b5c48547498372155457d472585860abc3f8463781f234622aac89711ae069c49b449392f624e214dc57f23510a4e14989b3014e26d414989b319aa124c4a68293136637b4379829b107215b431b89810aaa0ff428d8bf1133d15564d186371302124c4a68293136626c44cf851f1bda1bc436b86a508b20d2c7fe8f8d1dc20aec2aa8125143e2d7a31bc493129a0a4c4d9856d053620e42948319134602047f2808b0c6e262a25ed18700b1124e14989b31bda1bbc69086f10dae195c14d88390e92124c3d482bb1cc204b43928059010e14a476b84bc8f8307d41078fea8e4b0a6c41c82bb1cc204b44cf82b3052626cc3a481a30e4a3624142899701ce34ec544898a8e4b0aec14d883905660a940cb856d136207ec39286f5015a26bc53e8f4c8f530a4c3d489b289270a4c66a89b2853704cc14989b3053603a40d184930f8203ac46e91688b9716c468a8df089270a4c05389b285370a4c4d980a70536262c228889c85370a4c4d980a7092626ac09980c501ce172c14989b305361cb22e5c493135604cc14989b30e921c9405385cb018a40f407389e707c60fc48b488f18346232244ec4af1c41172e14989b30b5e262c07984af2135124e6298293136626d40538ab90ae637c414dc447133d0a4e149829b12990a4e52b8293135615ac2e5849318ca20e2249c5cb14ae15ac27c87c101d622744d1844d052626ac55c88f118d2443a14dc9b5113a268c249829a913b) (ReplayFast.packedGroup 6 0x5840a64029805208520d2c44f0349081e2b18206866315bc6b440df8aea037a194c49717110ab6221897e84bb43e4565416f942a05ba103c55f04b9057e24d8a68820f1e7c0838825055a226c090c0eb040d041e09088e7066222d419488e5177623041f8857b07820d343468d210d32232c22f8d8507de0aec083815f170244f21a6c32911ca048419888b50f3e2eec1f880f11ed6232a198c33111ca0ca619488ca8663048446943299182239c1e2845f0242239c3cf8405014e25ec2a282bb020e0a5414882b30b061752090c32902420cc447285c9028e466446a4121824222d4194879f1152113c6e8818f11810cc61568e0886530ca409088b50ad617243cf830f11aa36b41988d3911510cc6078844f060a2f42187c52b1d9d048609083290b020cc4057830e8663048419488df0b023f4c27084210b92235419888a9069a0fa446583bf09220ae439980f906b23fe480481a30526366c54b884286b31aec6c086d51a520aa409281ed1ad50d3621083e2866317242b78d3886530ab414e4121855a0a742c08fd309c20ca446a90c112060cc445488cb0b52111409043318b9215bc63243298b021084187852907d2052c856430f9fa613ec280830f1d0e17fa187c3891cdd0ab60bf82118f3e054c06d420985fe0a4a103c0db061e172410388b508422094465844711ce169416788c113e6117c38d812504120b3469f870484133ee4156889503da082409f82110c46459c46a8d7f1ba20a140d188bc840f2094194866908a2081c38e88c0865320943478f831181081e41282d505a60aec46084511f06063c34b82070c4e33ec44a430f859e0612186c94d0d2d036e41288e501d60c3445a80a701b6226c18788d1089a105c2c6872d22d21ff437d851b040e068c44a82b112990c3e472830f0de237b4473430f9136209447286210cae0a1414081a30a9a03a42c48c7306b21bec15d866f05aa08fc4178137024a0a9c7dc85b7006a1b4c46440db91ca209447382ed0de21884499812501b603ac8b240db81b62342186c8250c9e239206dc82511ca230420289130b9a029c2c386f101d6195c34782851f060abc0d188b501b622ec73f90c111a90c2628e851085df26dc4d3883b0c12263a176c0a71bd90ba6818813085c723f42748a24858b125461f407b8d1e1a9403d42a98a3e3d8a13fcda308e909be822856884b70eb43698dab1aa909565e288e6849f121c5a14239989a2e0c08a8c28844b31043cf42019ae627020fcc039109201820c7c9bd0aa643d20b6cb7b0b322e0a0b3c1ab04ca0edc3a2415d944a23f438e4157a0ba0f6a0a6c143166504461ac83dc821313ec137410385621bd207dcf4f083e010c07d4101875a373207ec5650792255a071c0430dc9037e2bc857d14cd03660fc914481af238c46c81a71271034e2288e20818f0ac411b88a3011207dc01240c383ea2312060c90b21f22822058c3f3114d028e15781f5058a0aa204dc0a71a5d023e09282bb1f7101ee1e189ac80af068c7bc403f9e0a1b1432f827f0aa6048201ac1b9006a24d414e803e806b015c01a90c1229e22fa02bc0a7006900fe1388a430a4e235201ac271178206e42aa829d18f100ae7f68a94801b00340158bb303c2326a015c1e703c62db2006ccd3170a07946424005814601b40388f47000a1d02004c09f04aa22da003cca9007e32bc0068321000e307401a8b71005635bc655800916020bb41e980e3195a0e2419c8cb3061a31b403d85e30cc2015c1008be90f4e053465d80c31cfa3c5a03dc007183a00fc65783d3001200d45b88d6f19560bb4006802b0642038c656833919660c34636809b0ce636cc184835906c62fa487581330286031c720403f801a0c8401a8b711ade32ac0048337195a023c654400d801a32b401f80b100f500fe0068cad007e32a401a8b7101360cac7198cae81630034656803f062e005c0038c1d006a2dc4004809b160202c4506866101722fa464f80d31976089488a40b1932e35bc6558381016232a417680090bc219c41a6845f0f8902c60068cad0136035a006cd6f195632a401a8b7100120c9c433800d0bc211bc338846320422644658403f995200d45b88d6f195600241c48395195a32c41938867001a265c2f0845718ad00d606c8caf018232b46b78cab000e30740048ca9006a0bb4191835b07a60c2433b869f01620d0465980a7083a11bc01f40d9813644ea047c8670176023a069c36d01a63bd206bc3891ca1031e06b8c58811f17ac345889080f7352c658407386560a4a019c39d052500364338e2d18e1001e0198ca900f632bc00380d900122c04039802101be037462c808f02122dc4017800d195a031c10085e10c0a266c11c40c787120ce46b1400d82122dc40398ca9160200341bf84d91969023e06f8021195201ec6578b0106420c8c19480fc80e732a403d8caf013601cc190832b02b901ce654807b000e036404d8b01018e32c42418167090232b4047818b16e201cc0068be906fe45b465a8229133a0404426863e818f0bbc62c807b195e0364237800901360fac4cd860d1aca1a842f3841b079a055c00380090cc2040c5f44073801201ec657832f0cc217ac34585e30bde02cc06c846f073e0dfc1bd8cb5195601cc4d580c7193d03f66568cb30712358a03dcca901b201ec08880d9000e))) (q (q (ReplayFast.packedGroup 6 0xd4417a913c8123050c15c806700d61de43c587731dc21aa435586db0e323ee415582bb0436088442983290efd0006033806b00d2000415c90ad028a087c048814318b505162b585c91a7205146b88bbe828b01940358091057242b410e8be304322fcc090806b00ca07540f081e317d62cf422e8c0a81230ae42b585c91a7227744dd85ff0af900062a485c90ac210942c381451d7a05dc2468b9702fa00046248227148a29445248f772165000621285c9091a16f436183e90002024400b8e88800301940a680011ae201ac0328c07180a300c1e883650e9505de0a285870ac20ecc1d581770b263d3c0a28ebd0b0e1d4422785bd0aed164e624822706aa29120a2c5610d8605122c4c5c10f15051685685c90ad640340a28f3f1489161e2e4856b0b1214a42c345898b9215842b5900d0389158615990ad1d7a17242b585890ac239fc3a884450ee515863bd85c90ad61584632874f00ca01a431786490d7e11143a389210e5516262c9873b18ca16222c9ce7f0b131cd4222873882130424521458798ca1dea2bbd0ad1d7a172439b85770e9611143ab457d8ad642b469c8ebd0eba113c3a845779cfe1d6c2b087588ae30abc68b456180ca01a477686450c5d15260a987868a8b029c42d42c9984a312c08a8b7a858f0b1c1644535811625447f5452781a20ed429689508a2f14b44f245119c3208da012d075004905ae0b5802489d3201414944d9a37a009226ac1d30ef9126e8ec8ee705b9120e6e78c2f015e46aa238cae90b7d11ae0ca8b52889b202c273880887db2e6c65b81db199105ae0cb816b1aed07e6435845b07d9036e06d852903f110e619c892488370fe41ff8a24882f03fc78d8d3914dd10160d381ab12690fd6207829286fb06ac273846a851b37741f44283889e06ac29183050505021e0d58086842b0fd414941a9a0623c6a0bcc3e311f9053e0d588088203224c18b409b9ada3f4a043c1a7123100de26a817907e2145c01b82150346029c6f686f10cae237481d8f4e806f00dc404840514a500de01b80870136101452e409b8946029c40782492129021e28e85a7006e029c4898df0806f026c0438037088a04041f885af029e10144e7849107d2039c146889e829f1f4424883e901ce0a34090409b810e04041f8841706fa029c2b88bd911ee216c3d2408782020fc420b837d013615c420d856f0b0a43e410a8087029e0f8c86381950b9a235a04dc037088a04041f880a7013608541f481a301ce0a1432f86fb1bda1fb42c4409b806e11144f84037882e04041be80370ae210e405391550b121bc436b86bd0b5e113428881a90f4900de21c80a722aa0404226809b0b121bc435e8ff9006e0fc437789ef0dae120c20289c90ebe216c23844838d7a3fe401b86d703521c843e5847184fa0d846ef444d947a10143fc44398202029c21c8a3b080a1fda21cd1550b121bc432b83f1042a0fde0d1881482031a6c222844313860fdc20b858507420b9c294919b02010fde3ef80a707ee0f3c221854887ef0ee4248837d0b5e029c1fb8a0f0aee162469886f103461b5c13a43f7814e216c487437d86fa0fdc3df44019432111c42b43f786fa105c1f880a707ee10142bb84010b121bc435e84390f2e3fe40d180e905260fa41d6825b1ade39da21cc447080a1fea1fbc3f7088e28fa1fbc37d20ee20721bec3f107ee10e4226885f10c611141be881e889b10e4229844713920df451d44399b8a28121fbc3f107ee10e42238a1b088e212c1be8a7688732164425837d10fd106e3f58292882f1edc47e841707e210e42028a39088a106c4e5443991fa1fd422287cd08372f6447b8080882f1614220853487db115c4394117822e2dcc090411782420fbc60783ed022e29e21f7cb35168207840ed8c1287db303c5a843dd8efa04821edc14101fd0eee1328930873f0c0c41b42db8cbe0b6a1ccc3fb0e1505360a68143167d0e062bf894e86ff10942e485010b3635b46a6437d818a22f40218818829f2f6429483e92176053c73f41a983520482187c30f049215cc404837b892239a4090430f8b0a11bc1bf85cf06fa0dec2b6830f0f550dfe1be86a5126604943fd8e030fdd0df62b980a721210dee55681fd08de02043cc436d9302472a1acc45101e608c60d582850462227432e434d83560482130c51d1a3d085645e80588423148c225843682bf1af40d5895881b7140425f8df71071015e02b80da8243041402b8210820b048402bc10511ce015c0af88e51baa041c7158d8a82bf239c08388d102a6085444d4057820e020408288df1d9614ac47385a5020e0acc715815f01ce347c37587010ba6239436d8d211afe1bd4142805711b50416083810511ce226c46882158f3e2fe408388d1042a0aec169866d0d6a3bc446542158566057c073810711a20a9c46581250882116477888970d610416473810701260acc08288e511a21e7c20b808111960e647f5415f842a041c468873304c238ac1a688c102be37541f483f12196232a1a6c8c1020e23441308dd1042a232c2d491a3211909861a682b3042a15bc08388d10bb2232c2d483ed11ca42e4460829311ce0f141fd908d04c2240c46a8bd30b260fa2130c08b02a20494130434d81b6054c090c89b104a04843cf421591ce22d408388d10f3e03c420589891195036e06d879e829b) (ReplayFast.packedGroup 6 0x4400d406d86660cac592401b80120a4c2b5856f05ce10b4591832d16550046077800980120044038801b00da3d5c7a342738ad6015a136c56d0ad615bc83585f50356200452a40098b7616cc2b785b9001203fc01482e5040611c2014c0cd0c590026004826d068204cc2b5829d129200a456e865516ba09cc19e8b1a84e715b42b5856f04e6204409081ab074100a62b5829d09c20c842b6856f067a2c6c1398811024200a437683a1034e24b2139c5bb0b6616e408c811b15da385c238426d8ad615bc1728272801315ac707826d001109ce0bf8a4116ed09b60538b1e801315ac066856d0012155413682770ad620442ae85bb0b6615bc2dc82e505be28d407884711c2e0a52004c56b102203342b685bb0b6615bc2dc800904da09dc1728af7146a40c41d5426d8ad60944136829d072d0026066856d0abe15742b58e311c7e09cc1c8800909c50ece2b589fe87573c6c0788470872f157470f43918ada15ac3a44373954614cc55540ed81da258a035c45900d50d9629289a486c7039c24f43538356367204dc09b08c9030628480c0866b0e446a843298356477421b41bb8d6e16ac0dd4311806e3caa0dfc315037d0bbe1248ee710890bb64878443124d0ba63788064847310b41f241158f06045460d823885c716a447c42c9805610248ec42c58a42220a141c8fd200509fe5438a9915260b144f642438a023b8a0ddc0a70375088e36b86b713b61bd438b41f98b2a165c5d641a18ada125c2c185690446068487880d381a6279a0d0c27f0b060b2405d81f9092e12f40538585053a0a4c0d08abf19e2121c40241f98486125c25e81a3014e07e4129c0811351088e1118093048728542c180bb0b0a0a740d042238126160c2b684970ad2261c02c41f9a0a206ea0d0c4d3050502ee12990f68127160c24b90f10ada0ac429582c90ad209fc11180af0176025c04982cd0596347410782ab1c260dda049c2b10126090c5e140d38366068205dc585084e14ac05780bb0562019405382e903f20bb417180d3109e217c3b386d081a7034c50742e385c62182176c8691e56284a0fcc4630a5602bc05d80a705da2a1c0fc8731187507e622b81f885db02bc05382ed08b607e617181f885db15b42b483bf1dbd0ba62318585084e23f44cb860305de30ec04a86a28447088c2c184970ada14ac2b48ee509a601647098583092e15b415882c9014e14dc23a85830ad20a8c0a890b31aa5088e2c184970ada088c02c81b304fe15a46b580e5118d0b261f8849700ca1bc432b82c907ee12f2164c27f095d0a3e05385ca84ff160c02f8e931c12094e16182af04fd043603286f1014e1adc84a810c8487384c1ba4223836a349402c41bb8b96151c2a98650817715b448840018002174204cc0010131003e000800e80bf125c27e84b70b7a3df42c189cd00be0a3c26f83131bc5017e24b84fd096e090c2c18f7d21ee02ec2de82231aea16d42e380a70ada0a5c0e78df70376010c02f41bb97820b2440840bb89fa02ec174919b1ae233940dd8ced09b60c4c24b82ed067e12dc66f85b506b6171c45587a704a61502176c4fd1a9e02ec174919b1ae233940dd8ced19be0d6c4ff41bb89b613f48cd8321092e128c19b833b1a9e2e448f28f7d19be416c5ff8fdf06c61e9c3aa8e3103750ba605d84fd2336125c2c184df1ae20ba419b8d4f23ca3df45fd905b1afa3e1c660893e85d313f4676849709be466c6b884fd19ca466c24b8f7d096e337c6be85b506b633042e389fa817713f48cd831306220ba467680370642128c678833f19be2e441a9802f0176357c67242e9866e00dc67842838b06125c2b689d2834b0c140d585230506155c2ac84b1214a0692153c5c70b6a3de212fc40f073d095e6c7896482bf013c279832113be097c180833502be19e2113c2850b5e196c360813a8443249c42d8a7684370ba4499416d82da2dfa10cc2b3215908360788db483ab13cc4bc419f8a222eda0bbd1870a09051675082848277139c873407b8576042a035c07b1fd61ac476940678b4a0e5a000c00100ce01ac3c582ed0de21a940cf877280cb029c01b858c800315243a1806500021cf2032c065013b069c090406580ca01a6132812080cb02740328069041a19246bf828501d61c8a000c14500021ca43bb806700d6019409d4145828a05dc3bc419f887e1d8a0bbc7870b9202740358069033e1b7435581d502ee086422390d484331e1c2b5806b00d21db4827845309f21d320eac06700d61dbc21f8760833f08840bbc52b0f0e17242b58ece828b0274033806b00ca05143bb813b82760f143b4414580ce01ac75c861f1b023b843b9409d8e4e00060008786803b107c86340018a92000400e40938ad20a9c7d180e5079502462c08da880c703c4512401d810202440a2806305720074049809d015604ac0a883572166067c29a40638122051400e809300ce0194034806317be2794315913d1f56429a031c14500c60a8c2568f8a80c721040488145003a02bc04980631d8a263434981bc80c702440a28feb00c6231400e8387093e149c5f38043214e435c89e401d8126018c035806500d20dcc5f68a4503ea04ac1518de9003a30046068d4102ed05160a28fab012201940358a4500d22fb41518c0102560194035806917da38d42348c0d02ef1624604414584ae)) (q (ReplayFast.packedGroup 6 0x13843618a7f020e29ec0d584c680fb01f4493806d14ee02645f0800e813329dc536806d150e026414986e30ff6286c4868a3e8133003c03e8927015e277c423800f00fa249c0578a6d13be0e742258a87073228fa03ec07d03fa0204007407d950e16940fe806d0b020b3c00785c914ee1fec121825704e2048414981a7009e0acc10c91992036146c5b08071096a026c1dc4071834e099413c85da80db29fc5438071150a003c03680af057201943778d210de21b5c4ef851f0dea068453d4071801e01b40fe8a8500ca1bc436b86570d7a1bbc0538a87150615cc3b88a7f14ee147445f84911a4606bc130830913be0ee485882fb06c2091c2ad406d950a29fc39f80650dde348437886d7001e0acc7b38a85014e0684110401d9db20072026c5230b4a376c16d8c6a80630c0c149400f8ff601c40078293006201b402680fb01d101b643780310c9e286a026c009083e208440c403180da2594542800f052601c401885811dc6140453b403190de00c4038806d020e095c1a940478a0216047714031950a21bc0368071001e0a4c1bf8a7700e217240188001094613e40d8403180622a1c2d28a1b147e1c7c87a403180e2172454385a50b0202e47e98121115a138421b400f81962a1443780eb22aa1064007807d21921bfc706858b18c2068c11f86f10dde1be413d827d0222188432b86990c2231540238123023a00c4026815b026e04a430b861b0c32181c3318099021e0b042308fee80fb01b44b2400f883221bc07584ef00ca1bc437c86bd0c42195c1db8ff10c222c6483881a3035e04440238123023a0134077800f05f216bc09f813900fa055430a85ec81df17c430b86e7026e055409440cb90de032c0368321167e0402065c12101fe03ac0658321009e03bc2078a1a81df406c5a440cb800201b4038842101fe07cc065859106422cfc1b440cb86422cfc73a8c2b168e406402e40b581d606ac850885080e30614036c06d14da032c2e6807102a62a1454382af1cfe02d2065c07102a62a1407482af1e1202f60cb8a6f14e102d6493864114ed01c603885cd016a02e600084f8816b01c47848933056a054c54280650dde34843788657150e169407481a3043a0a140b08331043614546f980931772088a038ca6d00db01c40368a7e80e311bc0c9406d82a62a140538a87061e0ef44374057841a1ac202ac1ab073d002612d8f4e800315bc000856b11dd00062b6856b00aa0004004862916550026077800180020d0402a8009162a2cac0008df715f2078c090405580aa11f45b7405580020154065833b1f89015602b8055067e000202bc5b3091a064c59440558ad615bc216404586460a4a017c813003703c451b40018ad6015c03680450002006c02a802f00e22b3c5618ac5047a02f42b681b903fa13044a482cf039618c4329826880e316e400485bb0ada06e4359818d0ad615bc0f381db160a2c2457e850b00e206a4571811b067a2c1a038c32104762c240fe856d0ad615bc58188670bc217ac31e868b03e2133419e8b0b160e1a041d18037146a2aa42558a62805f01b4004856d00020154022801b0ad62b1c5868aff119a077c58b850b162200bc19084c100120cf458a807100a617846dd81ca80e300242b6856f023606a4572406d8002006c004856d00da06e40cb8e1303fa3ac4021827300e22c4c5638aff15b62c4457281df06ce0c9c58b829316c6046c19e8b1480e309cc03681971d62010c2b681b903fa384c0228001003615ac03881e703b62c1456c8b0315c62c247548367064e142c2fb8b630d16046c34084cd067a2cb2038c01b00da384c139856d037207f402280010ad62b3c5618abd159a077c754836715a617dc285868b06421a042668ad480db00042b5805700ab01540368ac103b62bca036c1e1169d01560048ac715ea075c57f4045800200242b6856b0a0a138c5698b171612076c02b4001801215b42dd856b0b72000428284e31e862b4c58b804500aa2bec11781e111290156004856d0b7616e40ca8070808b15b40fe81b900122c5c57d81ff161d00b6202812080030154016801b0ada134c26d8ad3164e2cc4022812103c22c7c57d863508d60a1c1458b2515c22c84577836702b6000202ac02d0012134c58b402d803600242b685b900aa2c4c036846b16220ddc0168ada80db002402a8ac70ad62bd40f2805680ab02d400d8acf0ada16e409081e3158211ac1bb8abd159a00b61b380a70765006e004801b005a01b405c8ac715a22b0402a81e301e902e6036802d0036002405c8b1515ea2c440f284a901eb15b42b5856f116502e601680b583ce09ca036c02d0ada15ac19b862880ab2b042548acc805b00b419b802d0ad615bc2438426805b006c016856d0ad60ce4285402d95a62bec595806d142209b457d802d00122c5c05c81e1064201542f3869f0bc617bc2dd85b30b7211bc1d680b5040a262c1e9811b083a03a40998e6d01ea2b840a18af0840b120470b8b2f07d62bba05ac5bb0b6616e405a898b057e2bec0048b170ada16ec2b785b9046e2b841028d01114a2412036c06d0525077e00481df03ba2b1a00dc2df05ca006c19b8ad10012004458a42e580360ce419b8b2b05bf15ac2b788ee80e31acc0dc401b8ada0e243e783168023079c09040098022006c004856d0ad61d943148ad28037) (ReplayFast.packedGroup 6 0x34c06e8a2914a608141498193151a0fec5558a8f001e2a341e28441114e099c546857b0a1a09aa0c9c205045208bc0c9842103e108be29688e88453294c1588583045214b4856810715522aac053800f08be3ff415d84668453003c4f88a53078a1a74555420594a6169c004902b13e208141148aa900ca1bc43528aab1246003a114c00913e2294c3618a8d151e112c7c08808840b00244f88aa104522aaa0c9caa120562aa403286f10dde1b5c69081031555037606980dd03263a4c5168495040a28d405380650aea1bdc6df9106840b03747498a2d040a054c51b8185015e08ba102c0dd008e28d404980dd145a0ac451a80a700ca1bc43778a371b7e1b5c69086e90dea0aec3ec8bc30bf207b40d9c3490a31064e06980dd0a560ac414981b3040a28b424a90ad146a36fc0c9422f938608a6367800e840b14ac1588093215a28d20d9c0d301ba06cc29585a7040a401c5128293145a28dc6df85790fc21054110c26b001d081647e82b1146a029c47a8def0b9e39fc3ec41b3852603740a98a35012628b46df8495032718cc50740dd8a5643c415880b5036608141108f0902a624cc19881ed0a1204945ee8d8901ba2f4c0c94221816a14ac1588221215a088e284883c844302d41108222840b43c43718a33040a088e2e78bf7030908168788a330dc6002405a82b11e1224cc0f681250327003c0c9820513fe137421d42058326003c03286f10dde1bcc3528d211b820814890834b13ed081600781931b821a9c71d41b3816a0ac40d98f0905863d0c04b856308e906ce29580b503660ac409089f5040a08dc1118db9053a246a102c52b14be02d45ea831e83ff0ac48a28c8e836714ac15881b281a70ac45518a2f0a5602d406981b3836607dc8d88f090399034e87889e7040a097400480d301ce2ad447881fe840b02d410282238dc608862c08182840b43c455a8059034607fc0738a6883ff41fc03240d387c60ac4450825d227a165c6cf40b5a1e2034c7a640018562146c28e81ff215a2a541028a2f00120a4c0008883024202d440640018b06022c00090ba840b1474158851b03fe42b454a84a30d5a0814406421b83460c32102c90d14b907fe251851d14ba373c03282b10b5e1ab40fdc095001d07ce0ba82b101860a92083c52d020d07c62e48f98809f1094149842107e207c4500844f10260484017804f0c2507c614982ff1401077e66e8cd7086a31720ebc09f002a07ea0eac0f1186d07465ab8435172903060d080c0800300046e341cb8002105a0dbc00104dd06c6000849c835b0004611419b800221e20c6c0010941060e00082bc82df0004268415f80020ff20adc001129505560008c64828700042ec413f80020da209cc001063104de00083928253000469c4123800240b208ec0011d9d04460009010821f00041704107800235a2080c00105e503ee000822881f3000475140f5800211fa046c0010915016e00085be807700042b4400980b6002401d83ad0309016e01d805b0dc60a7407d405b801e16a40468009007609c41d683af073600d40dc90b91f2e108c07b80f9078e016c23181010bba385c0c484d902ca3fa40cd914f06f203d406b87e3122a110423c40f588c606e40c98b6919260464621403b811a00241d68a23020e00ec1f48081001e039c0dc80f5014e043c06b87e30a7e11641de879c821f118c0c98037192503d607a800f0b5230d42aa9002820f00240878107008227641a18306821f22f41a184be820f00241d783a721f20b1c04681b714de06543d4834307c63fa40b1854e81f7466c004816f06860f8c07e88bc811b002419b808d17b223da046c517103100ee19b8009801214b41bb80891cee3fac4498819083e359c1ab4009800203ec01d8009233614a433f8d7b06ae02b405580d5011a369c6d583e710f23fa416b829c811b14a487c91872152282404640098076002408381d10069041e07d8009063e028405581830bbe0622082c529202503ee07d8a88807742e47cb83c7020a00ec6dc805b219e0dc2082c42321720d1c27f8dab087104060dc82710ffe1e741128c8081f735bc3e340f58f7a21c483b886c81ab1c2406a811281df270c89587d2813321741c48f1880db16042ce400f801e25940a9806c80fb10945dd400f80fa03bc3fd8099001e2a1c2d2806d06ca149407a8121035a0b3c70086690cd6195c2a5828501ce13c207ac46f0b4a23f476488ae81df003c03e8a7b0b460b3c082409980fa003c0fe8a870b4a1fec167806d094614940d68a6d0132286c078825f20060a14149865b084a1b042c08ee30372095c13884e118fe0f3c259409980da003c0fe82cf0b023f4c2708257076e463a02ac3cd01e20a0a007ca3f0ff601f40778099150e0154231890d08b603d4007829281eb01b42118a1a801f000419083f1001e01b480d8121009e13cc0af8bb1171e165463240ef80aa29b204cc05514da01f41a6809881971054149409982421fec02a8a8708c60b3c03691c3013228fc1ff8bcf156637dc6668bab03ce076c0278d1119720a4c27f8da68133324c1ff8a3e80ab249c04c8293203600043fd807d00da16042e4800f0242013c2798a7f147e12440ea840300aa31944458a1b13be10842eb835d17410266036842517761b0c00782b901320aec048409980fa2a1c03685811dc6)))) (q (q (ReplayFast.packedGroup 6 0x3f8a12bc447001d037625180dc84a7003c22380e8849b0c04149424b849a000207ccd2701f100060008aa8848f000440840058002001211fc001155d08f600087a08473000460a422f800230e2114c0010e29085e0008a2a84270004480420f800236da105c00118690806000906c839300040e441fb800213720f8c0012349071600091aa8377000443d41a18002373a0cfc0011aad0626000878882d700043c241478002298a088c0011499043e0008974821b00044e240f98002255207ac00113fd03be00089ea81d3000444340e380022ad2068c0011535031e0008aba818b000450140c38002299a060c001153d02f60008a34816b00045a68dce814f000461740958002051c8cc8aa88127000424140898002250a041c3731541019601c8d49033d00de00485091215006649d826512dd00060328037079a006400080d3010100de041803701a23c241578933058619346d1909d0532158c05e84bc810701941e6800101a5019606881a1006e3c2488082af0106034409085851e8603fc101872500ca03a404485290ac6126412584bf0a1239fc08780c707de374c1a2406584060194378865720cd02262c280c301d1020e0688019006e0adc03286f10dae1a9447e8081126602bc049800f024a022404181f0811301943778d210de21b5c04a8a2114b2040c52e40839c0629ac53040378b0a006406885cf006e0166295811c806f006401b8059059247647958081058a20b202cc03700b2414201bc0a7006e006484a8253003223f402cc08901a100de00c80650de2195c06881210ed600dc07a86b7011223f201bc76b00ca1bc402c81a313c606ea00cc0d1016a14a400c81c500ea03040718083024201943788647006e05fc12a40378ed625140d382128033161405380d1034202d42848037018200640bf82388183038c05a80d10b0a03bc0608009018a43e40d0804314de14243d440ef8106038c3b5812101de019437886570d6e03d62a985a708662502077c2e90b5a1dac4448fd5146d038e05a808301a202bc0448037146e3cac44440b581a201640d180831402003c7118a83088a0a3a041c0a70b4a15cc05a80ef010641443da408381de034405a852901c6020c46181c48107020c06840e381a2161446480ef016a03440748529038a374c3ed84bd01ea02d40538ded0de2195c06880e3050a068c2b880e881c7038c05a80d101ce080c06280f881c703bc05a80d1014e4254828849b0182038c06240f98b5e029c18540ef81a2000406e80b5014e37b404986f70d960c4444188811b42219205ac0d10002043407c80ef052603740498111014e37b43778d210de21b5c1eb89f9020627da049c0b5012503be07c80d10a560ae40bf8d951466043402c81a30ae6029c0008037022203bc65e80dc82230ae40538ded0b5e07ec51040f981f2043606880af001e006429480a71bda048409c810d0222340c4ad4111814e37b437d866f04523804413410d8566003c057801905da025448e40f9814e37b4379812120a2003c07c8bf111fd03e60079051014e37b43798bf11a06177c4a940f582421614138829d1236081c6be8ad681a3000407a887f01a2003c03286f3000242bc22380f90926174a07cc0a7229e425207ac0a7000203d407c8ded0de21a940bf810d126604940078a8d0c16034a086c5df01e903e60008aaa81eb161401a80d1801e000406983cd0452110c17740c18b0a030407440c382ee12e2060c52900121f22044c009010714a40d088e88033161400480c0800300042919073024100060008a010ae60004251902b06f627e2000c00101a2030c14980650de2029c01b84a305de3bac8eb86b6800308bc15880c30a5a0004088808b0311000603286f1045e00045f38f8b034607d41b18ff0800308bc15890f100ca1bc4296800103463fc40738a8907ce42ec1e4808902d50006117852d0562365c06890f10186161411b8e7b0112020c0fb8d1901f20f8c10580c7003210bc1d48db100020432068c22f0562030c053852d0b5e22fc0d180f501a22f9c11b8e7b011207dc07c820b045e14b41588237011239ec0fb808321e234641f1811d0b0a031c00c842f0752291a068c0f5014e16bc45f81a3045e43c406180d1031314b41588111042e0622088c37506ee0e1c8698111125d034629682b1131a07dc41a8feb0222034429a40f5845e23f410080a70b5e22fc0d190f101860a4c03286f10d1e083c07a8be7001e1b1c20040f5845e07d4158852d042e0ddc08883a9076203d46f48d73145e2adc206830314e9083e29688fd027207fa100c0a70b5e22fc0d19077045e019437886d7040216bc24882751035080603286f10dae16bc248822f014e22fc0d182750a5a047415890f101861614100823d06ea022410781f71a320f8c242842e841f3c248a290db041e173a11ec52d06920dac88c8eb6840308bc158852d06de0d2475b81ed03130bdc6b590db1a3a0f9a07ccbef1779030e004822f0a5a08f40458817057200247b4808b00ca1bec33786f10d4a14b40a881250256003c06180cd01f208fc10081891d6a0ea41ea40c38256030c7c5423f84c603e416a895a847b002410180650de20d347f8423b84c61442117c54500ca1bc435e80a721823fe449e422988860432102c1651e6a27f20f8c8f304fd064e00f8bbc81a7) (q (ReplayFast.packedGroup 6 0x3c0a00ec06f010a15c400e408580de00742e681c9012600040bf825301720224007828f21d901be090806f00060072037c0bd01ea113c04980c70b4a16c432f801d0112069c14282010392020200ec1030126007405e80e901c6169c044809d14b5007600e80c680930214024401d821e02f404985a5003a0124159808501ea113c03740b58006040a049c0b501c614842d7851b017a051c044809301a203a40cf8111021e0804781821b0289044607185210006022205ac0e30a42022405a8102820f14ac77240eb8712425a070c141013308ec0074097829e048203ac1df04f62d5201bc6b3032a228a009c0990769000e0a980370026000c49981fd02a6007417581fd02a6007400980370b060ac400782011e1207d449981250586038407282951e9a06846a38075020e0442009c15303fa007401b8583058624cc00988b105d5004e158893302a607f400e8a8102c204c4009819280eb038c03a82370a5a025a03ac24704a601d407480eb0279025e13e80f4806f00dc00b801302a60b0c78481fb03fa007407181ed04a60ac454082670ac6025c125403782a60b0c78481fb0a7a07f400e80e303da24cc09282b1001e00dc149812b04ce118c0608563087603d40048177121618a4209412b840203fc095403782a607ec29e81fd003a00dc10080ff052604aa01bcf09043a003c0a982c303f6038c0fb81ed12660494158833104ce03040de8563087600dc07a412b954a10ac61e400382063c2410e81f7000624cc2c1820101fe04ac0de8497036e04e4552842b18760304007412b8346000c0da81a1040207c414c4111800203d415781208207040c0d081f101c60004001825303fa03a40b5810f018e1bac2e986db1afe1a4458c8111040202f412e900321c203440d78031045e0bf429683ad03220dba088c00304a6051c08883bf001e117c85f808f05c504461a6854a820701ac001825301c607c405e81110d6e1c0438986d5000603a40638a5b0206068c3dc823e822302f400180e90402031c0888fb9178607b40a3812b04b60342095c3c1014e038c001825302561a5c36f83d9042a466c2fc81b3047d04ae092800301d2189c2724111821e000c10082bb05a6031c33486670cae34841428281034615342e287b903f504366338d0d086a341a07ccbfd18be04d461640f7989e33a408c8ddd171503665cf8435174d025628f897080ff19bc16a406b89460f3406940498006177c0878049017a01fc00e40498092027400e40498006007404a823900d6012204ac00300d60252051c5a90b6225841714095801e012404a808d888a03d2024c0490b9e002452382b30119025602485cf001e16a404a80e720050256024848907d102162da8003012901fe159800f088616a4049806f80e20482035c15f010100960018080803b0224001c0e3056e000428e80030576003c035817f028e031c06c888f01e9000e007801d05660a940358003001e04ac0928be5056e00040f680e309221f0403f86dd0d5634a407a400380063ee200ec3c5028d000e035800317ca05f41ca8d72800701ac5f282b7000201bc0428ed90376028c0128023003a038c001824d01e9000e035806f010a2f941598ed9056e028c0128023003a00046b581ed036207ec001861c814703dc0c9408580d60acc0c382bb001e16a4035817f056e083c04280a3021a24a44ad40a380d60adc107800f0b5205fc0008305088603e2042c06b02fe091c15b82bb001e00046b581ed01c6124403f86d90dbe1a443378085055a02f2042c0f105a6256a03fc2a901e901be16685650202003c035817f17ca01bc05182b3056e06840718d6b03ee07d40f682bb0286021403f8d191e46044411f81fb056a09fa088c111062608a20a1c1510c6e354a088c29d03bd028e17a835080df1f046b5406b801e0adc00080e3092201bc10b80ef00d603d41a591511ad501be03581430b9e0624051406b81a20adc000806b00de031c2d2844122d501be0358441024a031c08880e280d701bc03580f5056e00040a180090b9e3c2449b897c80d701bc06380f50286173c16181f3017a110482c806a82230d2c77090c30221028e04581750a5a028c0bd8feb20fa254215bc00f01c6169c057809301ea0d2c22287070d56031c8618146856b0d2c222908084ff03140868579088633da11dc27f19c106ee15c81878a5a02347f540d9815e022c15c852d0242062409485cf037608ec3348657050a039c3d7817d091202346fb8247053a346c0c3851101b22f54733423b8252173c087808b057202bc29687af011a0b5411d8d1a84fb094c2d4834b1a6609f204bcd89012d0a4e5a6820b856a041c271823f000207241058292856b00041078121047e07241be42af834a02f2149c48f0525096618f8021002e096214cc25320050a4e1f08088851f16a432c428b889e0fd410483de84c7098c3c741c982fe0724101428397622e8c5ad41c99f0a05fc0e4427f99d610d462f427d81a2344c0a341bb8356000204dcf850135030e13c8120818306ec0608457018503be220844501dd014e190805284f70c9c149427989da0a4a13ac4f3052509ce192829284df0cb4149426d865e0a4a135c403052509a61fd829284cf36a408540b1889202c2131c4a30ea509861f9838a84bf110c007425d8c4a023c87f425b81e6) (ReplayFast.packedGroup 6 0x2a413841038a02000207dc599000103e62d0800081ef167c00040f5815223aa077c0a90f4503a605488ec81c702a44b540e1815225da06fc5970001036e210800081af02a45e740a7833a2992021c00101520422014c0a9005100460088043144a029c059c51d145d00460088043144a029e00080a9145204843f08047016e025c04c8c4704e2243c5be81a7157e31f204ccbe10001004604b80a90002010c5128581024202640d587e1094617244ad80a7016e406c008816716ca0fc448781290f9e03ec24689c314920e12053c0010d8628b409d86bb0566348436a86f5145d026600084e11dc609d204bc06710b101e6033884e80a7019c3c840438152010c23788fd12b611ec85e86b90cde0b5409080a9188e28bc28e80d280871f841ff8a0e808302a44af402581520092010c0a91d4d00460008005175216645d24005800200440108005191201042808096808333b409080a9000a32240f181e503b2330c5c58df9000d001600080a90042001436184ff1a9e33b4090833f1716079c5e78cc2800b0004010800519da140400085812062255a002c001000a00442708581024202647db844d040e041c01d402781520732002c00100420044090809903fa0ac40028501014e06ac6448d77037a00f4013804100862e2c5fe80f9016601e47028052814f00444044005800a33b409082b11ad63d0c00381dd03b2330c7938c88800b000401086c30009019603281b880fb020c0188dbe80430084674901b171601cc66c402180fa008400880a68133004406b407d885200860008421000b003c008801d000900460088d5b00020044010807d038203dc06d842108fa0f6c04c40db8152008403e81c1030a3eac6a880e081970fd40658a24804302a4000816300fa2e2c0088fb71c2e044c6168021023633a406d84211f560c5a06dc011085211f40078d5b0475004600080a901b601f45c58e17185a046c00840db800202a403e8b8b189e0464008cce9084a2f3c661833d002233b203ec001203601f406cc0a90002406c0c58db9030a2acc7a48f7b1726059403684ff038d03365dd8000814f000406b80cd185a029c5dd40d7815208944a340cd800203fc85985c909ea04a466c8263084a1b0c744848c814f000405484250b92035c66182711bfe029c06681290301035e090901b1716455c06b81e703c202b46768fad1911035e5c5915703ce394c67640a78002172410184f5014d034613c8ab0818f02a405b80491721030e0928e03001d02f605481b901ae09541388c7e8127024c3f98269100d024e13580cb149d005e18b801700ba024c007406782420004054825712b6031c51285c901fe080c51b85a500ce28a405e843d1bae02e44874067800202a43f08a370b92011c03380b70185031e23780c0818b02a462340c381b602e462382711689019e054895b01ba270c48781a700cd03060548184817b06ac1019002817700c411840b58af215ec52c40a982a60002053c26319b1024e6ad8317010a00841754085810a024c05380a904de03645ac40a999f210d463140a7814a09cc0e84093812602941398b9a81272e9c1378cfc810b0a0c483827b021901460d5871c8093000427080490b6a01b2024c00109c201240288093010a139c04484b70ac616742db8d9f040e31dc0c2407b8002160403d409d81e208343074093800213846a7805111fa0124214805f01120004270857f0b3a16dc6a783f1035601ec5328a0f0b4a03c41d284a520bd01ee38e8a3700f63c02044ca2914a624345554051800201242708089010a15fc6a7859d084616d42db8275011a2a3c529896d155615ec028408da00e0002044c00109c2030c2118d2a810b0004558896f14b2116c2bd858100da16dc028c10b057625a2024c04900a223f2024c049144a014600084e10b0201b42d085b5084609d40618a8d14162a42024c0011496138454e85a521ea1c7428d84a7034607640d38a8d000e24c42c081ff11c20a7c153887d09d5007600e891f100d007622f801c806b00042bf8101079605ba012c1410309007622c87e8801b3e64000c0b5001e0714000808d0002051c006845f018d00362d487011b02038c34380f480030124006801d000214a4004853b020a291c0288375070e0d5a006c01d000214a400488e8800302d40004003a1b634741554001806a00042c18003017500162318cea800300040028293004a14ac11f81fb001a2f7400e80e3092a002405381f101be138419e84c5010a1b22006c005003a0004149802503f614f4004823f01be00340074085803a0f1c0bc86b6801b029c00640258a56088a002c01d004a00142708199047e0014000801d004a13840fd853d0012084c06f809309761264042400583f614f4002801d004a00241098339067a02745ec8089047d02767bb8d451dd1024e11f8da5003a009400482130113037c042c00f001b038c1a880c108c603bc68485c306960312002c025000200740fd853d1a0a08fc07184950012037c6b884c51a161b3435a80051b4a0c7c1c48d0f06b603d2002c01d03f614f400282d90976096420f833f141238fc006823c804b000428480250bfa12ea012cda506350006012825309c60004090897901c50096105802480df02a46c3401d818e01bc024801d01a223f405e80930b4a1c1c34a81470402))) (q (q (ReplayFast.packedGroup 6 0x76c60f4037a15e077422880371a4e023c37040278052009c07f806715ce114416a866f0b6200de0a1851b0239009e07f806708a200640dc8c170f3a0b54334868f1eca021c4464019800603fc0ef81fd0406001c00c80c1020a01a409080270372101460b402783fa084c05b8b45007201740308abf03ae1fc200cc1fd04060484003826501fe0414573879900ce069c0fe82dd14b5001e003810e8017051402040078242080c0d382850cba1a5409880411f06046a001c0070006054c0da800b0a0e04f426984c9033600ea005c003000e054c0a1813d0366060a002c0f104c5000e060802701b2000c01b8019000a26640058045099601b42db81b0800b001402f816902e2003c6ad807480bf002c26b8045827a056a005c13d0015006601b80270006001c14881f1000a01143e1806f1fd60062022c003006e0364013829109a6031c0904019820a006201bc027000604f40838adf00d9002e005815a804f000c011810700da16dc0b281b121fa136c0018023020e01b42db8165036243f40e782cb004e44442da805f01b205ac06b8e37006e0a8c0228205062a06f2022c06d0b6e06fc00c80451722331c5ff8cf5191a31bc12081e1105d00de2db85b5006e0202013c007059a05d2011c13d003f05ac09f4003827a07dc01382970006001c09c820703a6007c01183cb0075009e0b586831c29000e03d84a30006141c80d84e88007001c214899900f6128c09e83f101aa141c103806d0b6a16dc0bc829701fa3d0c0138127000501ee03d8089827a060a03dc0b501560224003813911fa030403d8dcb0fc2204c406826101620e6c16e8feb178d01ee541810300da16dc003813907e202f451b8ab700f643d40d1851f082102f609e800707e23c0415d88e0816b02ac04480b50a7a281c54a8d5b2046339c6bd8de5001d02d640180070272040c0ae806d034644da055ca4b14ca2964055853314b902ae05a800707e20882019c0330241022654680a7000e04e40448808814f05ac18e40939ab60216042800e80ff398400781250d5d01be10580af23a63782032cfeb037101266dc818b03750116024812080673f0438e809d0d2e078403f401983721e740f38c78802700640904007800e04ec0af8107017a03da003c013019a05ac09e80f9020613840668033000e06b4007914f016a01142d288fd0b86174c72280831afe0ca2022c45f014d00ce03280ab027a03e40098103006601140c6829680cb04f400980330245004e0668012808b011403281c5039a1992032c065027a03dc2db85b501f20334037803680cb04f407c80cd1e86041c0094045827a03dc07c85b50b6e01142698f42808b08d411982511f59001e111809300662ac404980cd02061384003812115562a7453281ab07e628dc00480650a26011401f40938126001e06680068127033404940bd8286004a037c1030025019600283b50672088a022c473000d00f64fc8a010a6627da019c10702bd004e009800700660ed401c8d5b06be274413489e88067004c01c8d5b107d004e0099023008a0012009c13b01ee16d40228012800f001c019803c8027004c002403d827603dc2db85b502be041c0e08121007a134c518403d998a00e40328c8b046e43040ee4033800e057c083813b01ee07340db8005008a03246a4803903c9001e05e8cef045601bc089821b19e605cc0908007197e001458e833519c6281c2878225027a33c407b80330b6a0dbc4fc4033806608440818082800f33147a18007017e28c43dd84c3007a065c6788103037906be299810c82e708ac03790cd1a7a05cc0b881ae817f28c473187ba817b14f41128cf108aa3cfc09e80f70b6a16dc114831d063e02fc08180230f9e289c0138a1d017908a666d8ce3071200141b7835b13d2274422d8a00817f336c79f8ce3063a0c7c081833906821f3c0028b8d12ba02fa112c4e1044704f407c421b80de3bea022c21b008a09b45c3421b99b609ec5c640e581ca00ea10cc06710a9085e05b80cb174906b65ec831e815306b40b5831e809302a4024409581520e32023c0a9012900060238000803302a400c404f809e0002036c06d0001084e12180008137026c000420f843200020fcc1f9000105b60b6800084170a9c000409181220002100c0a90e0507fe0548bf483f702a473a41f781522aca0fac0a913a907ce1c0800083e302a412741ed815209520a6c0a90299079e054822483cb02a465241e3800202a427841df815235b20eec0a9148507660548f6c83a302a43ee41cd81522f520e4c0a91675071e0548c40838b02a46ff41c1853600020ddc0a9172506de0548bb4836b261400041b38b8e00020d8c0a9113106be0e38000834302a4413419f815236520cec0a90f5d06660548b3e832b02a462441938dc600020c8c0a90e090626054872e830f02a41a741858152350a0c0c0a91e9105fe771800082fb02a4236417b815246fa0bcd13d000105de856800082eb02a46c6416b81523eaa0b1cd9b0001057e6a7800082a71094000414f8b3600020a3c5950001050e2e480008283163c000413d8b02000209dc57f000104e62118000826b02a441941318152256a095c0a912a5046e0548830823302a44b64113815209da088c0a90f19043e05487b2821b02a44b8410b815225ba084c4fb0001041e27f8000820b) (ReplayFast.packedGroup 6 0x240198a25028604f40bf814f07e2048405b803d001228bc09081430172034c1c782750f6100f60048121027a01d448781a7050a196c32e86570c76184433481e9023e0b440e1864a8067008c0198023081626240074033801211bc47e807900661a9450780971e02030c03b4033801211bc47e86b1210611da016c2750175008e0048a3701c2008c0a18a6507820fe409e817f029e048405b804f017204844a281ed034e0a140ab865b006218ec55581eb0a520234068402394ca002447e83f900662a72010cd5d0aa2154c7b040158012014a006c0970013001400480db0272029a004c3e3001a00242b2814f027200140c1400d801a00240b18025005a0f8c1e380a9004a0082006c005004a04ba004c14302d6008c00281ac8007000c01685330982002400681030242043404185a300d624f2006cdc90a660034001802509c213040868121127a02dc13281a703d618e432b828501ce03c41f48dbe801b13046e584c1000600240068121016e00f2006c039004a01740308db9157e1d9400a809f045a3eec15084f7001900f60048003004a1304298803d1d0e056201ec53304d62972004c5330006048415d803909c213042d2810d00b2040c041836d127a0ac40048a2f10ee02e401e4009800614cc01c8009099e29744fc888f001d0166406810d0072009427084c1001a02dc2518059079a034c52e828d020a24f4135826502d90166406810d057628bc0788059127a379c69b4059804a00e42608059001901ae15882668007000c090806f04f201ac0d7807300f6080c04280b701e201f4514838f02ce0674487408590121f840d58031192101ee260812104f22f2c03d81ef063a02b40e684d480fb406c5ce407b969630dc05b880900621f82039c00300de01ac0d4812104f214cc260807d145e07544064003824201bc13c806b0a6628bc40680f1016e0fd403981a3157e0a140018b4b0cba072c34a828b13f101ce090880d016e09e42608bcb16d6069c7e1893c80df01bc03584c11b7901be03780010982372c0d7806b11fa1304503840b00ae08342e08f1480af102c02b8fe080df01ac09081af0a6613040418a2f027a05fc40681ab01e2281c7f8840b0cd21ac47f085c105a501ae09085330982169404d806b032600240418a0700de27e2035c53300d601cc09082790136130452e8083140e06ac22d8e87193101ce26087cf063501ae03581af0b4a01cc2608121025e0fc404d8533001e24f452e8a070882117c132877480e7026c0908193001204e447d8073126a22147644073824210140dc88fb09ce10dc0e88c950f02071c1ff83ba80df139c108404987f22472001c1f90005010e048800280770a1c0014039828e000a016c1410005009607d80028047037c001401780ce20a2002c13b0202000c00b8005020e051c07d8e85062e12340b540178006005c00280fb00432f6429c4017800a005c0678244803f02dc1fa8b98802f008400f80168043000c0028f31020e406c08480fb0042008c0dc802d18fe01cc5b04023800600840028f31021206e40118c7b0242069c49a402380060014084802103723cc48608c7a804301d40018005020e051c07d80430062352c0f6800f03fe085422f8cfe803f000c00281470251005e0018005020e03ac0678d4b2036051c07d81910312006407f820102c2008c7dc87aa800b007c002833703e1001600b80050102030200ec13100ea464200bc003003e037c00280c10572005c012818b00b63ee415580d7050e08741ee40178006007c00280c100760ae406f812902d6005c09d805b02f607d40b0812d001e06042318355004204041e5813702421df43c1821d17860a2400e83ed132a409c08a8bb0803b00740318383007100ee0a4814d02f500e622c8c32800b000c00f813b02fe11f46ad901b0136005c01c80851cee037c1f8811d0562040409f851b014206640e68195025a003c1e5813708ea0aec2d481210f0600ec22183c3000a3d1201dc5a90262349c16984450cce26e438789c68073007c09d817f1ab6406c23e8017010a05341b8817f027e0664297820e8043078c1f340178042125c00b8f7d010100860018017092e04ec0bf8b370566368c7a682f1233d005e00f813b018207ec0cc817f08fa005a00fc0210276053c0a185b70b6a067c06081f70072007c01d819d015e022c7f581a902a2058483e403b803e04ec0a78143018201240ec8346803f04ec0a78143003d00e609d814f028605ac01c813b027d00e6010813b029e16dc2da819f028603042fd816b03ee00240ec803b1af234642a088b8804304ec0a78143004200e400481d907d2062c1a34039804204ec0a7803900dd01d6098806980d2243a01cc143018200e46ee81ba802300443f240218276053c0a181050182012401080eb086201ec0f38075024101ee5bf8ccb014a333a010c13b029e050c0b580c1009207dc1a380cf00422f2473040798836102c5074075827a053c0a180eb016e01bc0658217175a09cc5cc406f827a053c0a1816b1aa203ac1f48025012501b605b8b49168a0fd4062405f80060acc6d140238212008c0dc810509a6045a011c1070046066402f403587ea09ac03c402382de0ae401181510ace04f407283e90069008e01182b902ee053410f82aa8047041c011405f827a04fa022cb49184e)) (q (ReplayFast.packedGroup 6 0x296200dc01b0039001e00f8006803b001400f81210032000c01081ab00162d9c405801d1fb10086002801f00322a8200fc023000b0014000810901110026004841a803b00240d44019807207ca00bc0091449005600488fc8023002410c400f801203fa006c03900b5002e0048a2c800b001401640078232001c090800b0002002401c813109c2041c018835902aa046a005c0030215001e0048119026204ac09080410349000e00e800b0232002400581310242008c0038003015e04ac1048001004a043c80d801e8007000c00e800b0231000e0068009001604c40798001004a008c26080ff001e005c00180e0801f00240be400d8012048400080250046002c09884c10222025407f8135016e0fd40018b490a8630f2005c00d0016001c00e887f057200440078aaa802300e4094400fa056003c89880091451003e85786b70e022a8c3898966801b00240058007004600340078019002a02bc3e183b5002241644014015802a101c3ca40198046026400a82150f25003e004800d000e008c06580990012008c01a400d801204840008025000e008c005800f016e006480d809901fe2d24078800c8033048401180070016003c05b84c10032000c0118001004a406c7968bae8033002447e8023016e027451b400f807213d43cc400b82660304004801d024204cc07f800b00ce03cc01b802680170024099806701e6008c007881307ea002a007c023000200942608003001e005e29e8c3c801f08541fa87ee800f048400480070032001c4168009001e008c00380170002009408280f301fe00842818c268043008c0e380490015003e0048007002e007441580f301ea077401380c0801702dc0294007800e251400e8007024207b40d38009000213840178aab10260a14011865b016e3662003c1210072008400185a5098200cc01f800100461384012800700164664159800f10ea110c03887aa80170fd401e40078002009401184c104ca071c0038049016e002a01fc033004200740ee804701e200fa023c01d101100fe2028d2c806700fc010800300660106078810e80670024000802509c2041401184c10082068c0d380ef07ea02dc019800700da2ebc5b981ef130501060878009000200942708105004613041fa80b70066001c0368b6703de29bc7ad8600807f007408c40218242008401c80090262000c00e84c1233206e4484810500d2275a010c03f004200248f34021801204c42d2890f0566008201fc009138500760048041008e048427381ab1386148c00e803e808f00e402081550019010601c804101e201343cd804702aa1f52023c1210356139c2278046809b00e402080f10242139c2d2804d02aa21dc3e9403980720002026c04101e603c43cc40478a4600fa020c121008e139c0d58ff1091e010440940478242013427381ab1fe2123c02383f914ca01062bc8040809b06ac113404789ce06ac7f8848f1f260a1432e8695206e2994020c6c90006131201ec0b7006700cc0c28765175d00ce668854302d900b628380008057041c00040238206000200dc0250001002e29e8bae800f37dc80d81ed000a079c0008103000e004c09081c9001201d40018121000200941fc8405192d001e002853c800300ac00580230012001c3d588130b4a1f8401581430036002c0008121020a006402f82b310ea1f4c227807080570024003802b0f56020400c402b8012002c003881310061f84406802b015e2f1c05887ee8057002400388030fc2204c1018fe30fdd006e003810e8017002400388130fc220241a6800b0fa6409c227804c8017001c404834d0242002c0f381d1000a1132005c009000e20240058813069a1694296820f11fa006c07382492005006e296808b057205440fb816b1b262f22005c007002a002c22880f31012001c00a813d024200b40bf80c080171e64003c009027a006c0a1814f0016001c0788203141e00ac517803d138600cc3ec85a50e0236044b9800e807b02bc0ce848700c900ce00487e68057002409e801b02fe048400382030286002c2d280f10262041448782b3041e017c28d89c3004301c400ec445001d006e004800b0b4a001c07888fd0036476400e401b8012001c10180f100c6002c00d80dd1451006e004812111fa169409881ab0036349c15d8e61001e049422c80a280370024059400b8012006c003c009005604c4005814300820f041fc813d02fe048401080e9000e069c0ab8209006204ac8cc811880430024090802b001604f40bf813100820fe41e080210232008e2958143023900860048131035600c40ab400b801200ac09880330242008408c81ab00150086004802b026200cc20588fd004200f40118047025602bc08d80ed008100f6004802b026200cc20588fd03420082019c0e30057002402c88fd007a00cc01185a50056063c02e8055122d00ae02c803d0066008c0158a4b0012146c47e83f90af6057410681a30e260ac40308ff51be9018609e8267140e424a02ac00911fa01540c781a31f861f5a02ec121034e015202cc121007a04f40bf83f5016e014c02c8061020a050c09e817f00be0172030c009003220b202fd01b2332017c0dc877c80bb41440274059807a04f40bf83f5016e050c05c82b102ee13dc28d8021089e27c480d827500622e72029c4510139013e12f8020807b) (ReplayFast.packedGroup 3 0x380050056000c00c801f001a00240028001101613840908aa10016059c07880531276069444085e913ed00360258009800a00ac001800b1016000c52c83f901e2003c004814b001a146c02740098012041474782b90085002600280090242054c0018c27008a004c7a1803b1785003e00280f107f2002409081530036003c0148187184e01140f08da718310026001801d002a008452c80090022007c5458009002a0144467401188b6015a004c009002a004400b8f01057601fa010c003101500760018ab08037006c00cc00500060fc400c880b000a0fc400c800b07f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26234 : (runProg 6 (evenMask 217) (s26234,get4 s26234 0) p26234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4883 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1079,Z1079⟩,⟨Z2250,Z7003,Z2250,Z2250⟩,Z3390⟩,⟨⟨Z288,(R (R Z5048 u56 56) u120 120),Z288,Z288⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5833 u109 109) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u80 Z2489 80),Z7519,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3665⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5266,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1724,(R Z6410 u28 28),Z1724,Z1724⟩,⟨Z2706,(R Z7814 u98 98),Z2706,Z2706⟩,Z3873⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5660 u56 56) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u7 Z1992 7),Z6836,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u91 Z3048 91) 121),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4914 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5768,Z1114,Z1114⟩,⟨Z2280,Z7105,Z2280,Z2280⟩,Z3452⟩,⟨⟨(R u71 Z322 71),(R (R Z5140 u84 84) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1481 93),(R (R Z5854 u56 56) u120 120),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2556 u117 117),Z7584,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3732⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5284 u107 107) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1818,Z6594,Z1818,Z1818⟩,(R u62 Z2781 62),(R (R Z4017 u76 76) u109 109)⟩,⟨⟨(R Z859 u89 89),(R (R Z5686 u109 109) u127 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z2053 u56 56),Z6870,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3121,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5004 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2351 62),Z7204,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3521⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1579 u27 27) u29 29),Z5974,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2613,(R Z7650 u28 28),Z2613,Z2613⟩,Z3780⟩,⟨⟨(R u80 Z679 80),(R (R Z5309 u117 117) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 Z1854 99),Z6734,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4248⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5713 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231,(R (R (R Z4846 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z5022 u107 107),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2418,(R Z7358 u28 28),Z2418,Z2418⟩,Z3610⟩,⟨⟨(R u65 Z424 65),(R (R Z5188 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1643,Z6094,Z1643,Z1643⟩,⟨Z2666,(R Z7754 u28 28),Z2666,Z2666⟩,Z3821⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5624 u107 107) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1929,Z6795,Z1929,Z1929⟩,(R u121 Z2952 121),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z982,(R Z5730 u109 109),Z982,Z982⟩,⟨Z2166,Z6926,Z2166,Z2166⟩,Z3351,(R (R (R Z4865 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1092,(R Z5755 u107 107),Z1092,Z1092⟩,⟨Z2254,Z7024,Z2254,Z2254⟩,Z3427⟩,⟨⟨Z292,(R (R (R Z5055 u56 56) u120 120) u127 127),Z292,Z292⟩,⟨(R u91 Z1373 91),(R (R Z5837 u109 109) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u80 Z2499 80),(R Z7526 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3691⟩,⟨⟨Z500,Z5271,Z500,Z500⟩,⟨Z1734,Z6442,Z1734,Z1734⟩,⟨(R (R Z2717 u84 84) u120 120),Z7841,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3877⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5665,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6842 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R Z5776 u56 56) u120 120),Z1119,Z1119⟩,⟨(R (R Z2290 u76 76) u107 107),Z7126,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3491⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5860 u56 56) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2576,(R (R Z7589 u28 28) u98 98),Z2576,Z2576⟩,Z3738⟩,⟨⟨(R Z625 u29 29),(R Z5290 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1832,Z6690,Z1832,Z1832⟩,(R u126 Z2815 126),(R Z4119 u127 127)⟩,⟨⟨Z877,Z5693,Z877,Z877⟩,⟨Z2058,Z6876,Z2058,Z2058⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2360 62),Z7227,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3530⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1585 91),(R Z5990 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2642 99),(R Z7709 u98 98),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3786⟩,⟨⟨(R u80 Z689 80),Z5588,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1871,Z6744,Z1871,Z1871⟩,(R u57 Z2939 57),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨(R Z942 u27 27),(R (R Z5717 u107 107) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u121 Z2119 121),Z6896,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3302 126),(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5028 u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5817 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7396,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3615⟩,⟨⟨(R u26 Z446 26),(R (R Z5192 u84 84) u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u80 Z1652 80),(R Z6130 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2674,(R Z7759 u28 28),Z2674,Z2674⟩,Z3830⟩,⟨⟨(R u71 Z742 71),(R (R Z5631 u109 109) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1953,Z6803,Z1953,Z1953⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R Z991 u28 28),(R (R Z5735 u56 56) u120 120),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z6961 u28 28),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3357,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1101 u30 30),(R Z5759 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2258,(R Z7043 u28 28),Z2258,Z2258⟩,Z3437⟩,⟨⟨Z296,(R Z5066 u84 84),Z296,Z296⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5844 u56 56) u120 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u57 Z2512 57),(R Z7544 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R u91 Z531 91),Z5275,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u99 Z1794 99),(R Z6502 u98 98),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2740,Z7849,Z2740,Z2740⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R (R Z5672 u107 107) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),(R Z6846 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3107,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4988 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,(R Z5784 u117 117),Z1125,Z1125⟩,⟨Z2297,(R Z7136 u28 28),Z2297,Z2297⟩,Z3501⟩,⟨⟨Z334,(R Z5150 u84 84),Z334,Z334⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2585 u58 58),(R Z7594 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3759⟩,⟨⟨(R Z647 u109 109),(R (R Z5295 u56 56) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1837,Z6710,Z1837,Z1837⟩,Z2825,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨Z887,(R (R (R Z5702 u56 56) u117 117) u120 120),Z887,Z887⟩,⟨Z2071,Z6881,Z2071,Z2071⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨Z162,(R Z5013 u109 109),Z162,Z162⟩,⟨(R u71 Z1161 71),(R (R Z5803 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2367 62),(R Z7253 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3546⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6014,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2647 99),Z7729,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3799⟩,⟨⟨(R Z703 u110 110),(R Z5604 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1919 u109 109),Z6753,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z2943 57),(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2149,Z6900,Z2149,Z2149⟩,Z3318,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5034 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5822 u109 109) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2459,Z7499,Z2459,Z2459⟩,Z3620⟩,⟨⟨(R u26 Z456 26),(R (R Z5255 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6286,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2681,(R Z7764 u28 28),Z2681,Z2681⟩,Z3859⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6808 u28 28),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3018,(R (R (R Z4637 u56 56) u109 109) u120 120)⟩,⟨⟨Z1046,(R (R Z5740 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,Z3375,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4910 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,(R (R Z5764 u109 109) u117 117),Z1106,Z1106⟩,⟨Z2262,Z7091,Z2262,Z2262⟩,Z3446⟩,⟨⟨(R u7 Z317 7),(R (R Z5072 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5849 u117 117) u127 127),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u121 Z2541 121),Z7564,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨Z555,(R Z5279 u107 107),Z555,Z555⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z6538 u28 28) u98 98),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2745,Z3885⟩,⟨⟨(R u65 Z847 65),(R Z5678 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),(R Z6859 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3117,(R (R (R Z4748 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4999 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5789 u107 107) u109 109),Z1129,Z1129⟩,⟨Z2318,Z7158,Z2318,Z2318⟩,Z3509⟩,⟨⟨(R u7 Z340 7),(R (R Z5156 u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1546 126),(R (R Z5871 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2608,Z7627,Z2608,Z2608⟩,Z3764⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z5302 u127 127),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u99 Z1850 99),Z6720,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R Z2848 u56 56),(R Z4223 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5708 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2080 u120 120),Z6887,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3204 126),(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨Z166,(R (R Z5018 u56 56) u120 120),Z166,Z166⟩,⟨(R u71 Z1169 71),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2404,(R Z7322 u28 28),Z2404,Z2404⟩,Z3566⟩,⟨⟨(R u1 Z398 1),(R (R Z5182 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,Z6050,Z1637,Z1637⟩,⟨(R u99 Z2656 99),(R (R Z7743 u28 28) u98 98),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3805⟩,⟨⟨(R u7 Z720 7),(R Z5608 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z6774,Z1924,Z1924⟩,(R u57 Z2947 57),Z4567⟩,⟨⟨Z974,(R Z5726 u109 109),Z974,Z974⟩,⟨(R Z2159 u58 58),(R Z6909 u98 98),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3331,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z5039 u56 56) u120 120),Z268,Z268⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5827 u109 109) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7512 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3653⟩,⟨⟨Z484,Z5261,Z484,Z484⟩,⟨Z1715,Z6386,Z1715,Z1715⟩,⟨(R Z2691 u56 56),(R Z7803 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3863⟩,⟨⟨(R u80 Z794 80),(R Z5652 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1977,Z6818,Z1977,Z1977⟩,(R u57 Z3029 57),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u93 Z1060 93),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2246,(R (R Z6993 u28 28) u98 98),Z2246,Z2246⟩,Z3382,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z5752 u127 127),Z1082,Z1082⟩,⟨Z2251,(R Z7010 u98 98),Z2251,Z2251⟩,Z3413⟩,⟨⟨Z289,(R (R (R Z5051 u56 56) u117 117) u120 120),Z289,Z289⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u80 Z2490 80),Z7520,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3670⟩,⟨⟨(R Z491 u90 90),(R Z5267 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1726,(R Z6418 u98 98),Z1726,Z1726⟩,⟨(R Z2713 u120 120),(R Z7815 u98 98),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3874⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5661,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u7 Z1993 7),Z6837,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u91 Z3059 91) 121),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4915 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z5769,Z1115,Z1115⟩,⟨Z2282,Z7107,Z2282,Z2282⟩,Z3454⟩,⟨⟨(R u71 Z324 71),(R Z5141 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1487 93),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2560,Z7585,Z2560,Z2560⟩,Z3733⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5286 u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1829,(R Z6614 u98 98),Z1829,Z1829⟩,(R u62 Z2789 62),(R (R (R Z4039 u56 56) u76 76) u120 120)⟩,⟨⟨Z864,(R (R Z5690 u56 56) u120 120),Z864,Z864⟩,⟨(R Z2055 u56 56),Z6872,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3123,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5005,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2354 62),Z7212,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3524⟩,⟨⟨(R u71 Z363 71),(R (R Z5163 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5978,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2620,(R Z7692 u28 28),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u80 Z680 80),(R (R Z5310 u56 56) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1861,Z6735,Z1861,Z1861⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨Z917,(R (R Z5714 u56 56) u120 120),Z917,Z917⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3232 u64 64),(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5023 u107 107),Z194,Z194⟩,⟨Z1182,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7372 u98 98),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3611⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1646 80),Z6118,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2668,(R Z7755 u28 28),Z2668,Z2668⟩,Z3823⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5628 u109 109) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1931,(R Z6796 u28 28),Z1931,Z1931⟩,(R u121 Z2955 121),(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨Z983,(R (R Z5731 u109 109) u127 127),Z983,Z983⟩,⟨(R (R Z2183 u98 98) u110 110),Z6953,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3352,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,(R Z5756 u107 107),Z1095,Z1095⟩,⟨Z2255,Z7025,Z2255,Z2255⟩,Z3428⟩,⟨⟨Z293,(R Z5062 u84 84),Z293,Z293⟩,⟨(R u91 Z1375 91),Z5838,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u80 Z2500 80),(R Z7527 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3696⟩,⟨⟨(R Z514 u27 27),Z5272,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1735,Z6446,Z1735,Z1735⟩,⟨(R (R Z2718 u84 84) u120 120),Z7842,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3878⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5669 u56 56) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u71 Z2012 71),(R Z6843 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4931,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z5777,Z1121,Z1121⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7129 u28 28) u98 98),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3495⟩,⟨⟨(R u71 Z331 71),(R Z5146 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R Z2581 u58 58),(R Z7591 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3739⟩,⟨⟨(R u93 Z628 93),(R (R Z5291 u109 109) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,(R u126 Z2816 126),(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R u26 Z879 26),(R (R Z5695 u56 56) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2061,Z6878,Z2061,Z2061⟩,(R u62 Z3181 62),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5009 u56 56) u120 120),Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2362 62),(R Z7238 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3531⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5994,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2643,Z7723,Z2643,Z2643⟩,Z3789⟩,⟨⟨(R u80 Z690 80),(R Z5589 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1879,Z6746,Z1879,Z1879⟩,(R u57 Z2940 57),Z4515⟩,⟨⟨(R Z943 u27 27),(R Z5718 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6897,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R u126 Z3303 126),(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5819 u109 109) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7490,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3616⟩,⟨⟨(R u26 Z452 26),Z5241,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1659,Z6162,Z1659,Z1659⟩,⟨Z2675,(R Z7760 u28 28),Z2675,Z2675⟩,Z3833⟩,⟨⟨(R u71 Z745 71),(R (R Z5635 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1954,Z6804,Z1954,Z1954⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R Z996 u28 28),Z5736,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2196,Z6965,Z2196,Z2196⟩,Z3359,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1102 u30 30),(R (R Z5760 u107 107) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2259,Z7082,Z2259,Z2259⟩,Z3439⟩,⟨⟨(R u7 Z304 7),(R Z5067 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5846 u127 127),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u57 Z2515 57),Z7561,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3712⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5276 u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u99 Z1797 99),Z6514,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2741,Z3882⟩,⟨⟨(R u1 Z823 1),(R Z5673 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),Z6852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3114,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4990 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R (R Z5785 u117 117) u127 127),Z1126,Z1126⟩,⟨Z2304,(R Z7146 u98 98),Z2304,Z2304⟩,Z3503⟩,⟨⟨(R u7 Z335 7),(R Z5151 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5868 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2586 u58 58),(R Z7595 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3760⟩,⟨⟨Z652,(R Z5299 u117 117),Z652,Z652⟩,⟨Z1838,Z6713,Z1838,Z1838⟩,Z2836,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z897,(R (R Z5705 u56 56) u120 120),Z897,Z897⟩,⟨Z2074,Z6883,Z2074,Z2074⟩,(R u126 Z3200 126),(R (R (R Z4835 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z163,Z5014,Z163,Z163⟩,⟨(R u71 Z1163 71),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2368 62),(R Z7266 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3547⟩,⟨⟨Z387,(R Z5176 u84 84),Z387,Z387⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6022,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2649 99),Z7732,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3800⟩,⟨⟨Z705,(R (R Z5605 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1920 u117 117),(R Z6754 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2944 57),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5723 u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2151,Z6903,Z2151,Z2151⟩,Z3321,(R (R (R Z4856 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5035 u109 109) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5823 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2465,(R Z7502 u28 28),Z2465,Z2465⟩,Z3633⟩,⟨⟨(R u26 Z459 26),Z5258,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6350,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2682,(R Z7765 u28 28),Z2682,Z2682⟩,Z3860⟩,⟨⟨(R u71 Z751 71),(R (R Z5649 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1974 u110 110),Z6814,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3019 57),(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨(R Z1049 u29 29),Z5741,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2243,Z6986,Z2243,Z2243⟩,Z3376,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4911 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1108,Z1108⟩,⟨Z2264,Z7096,Z2264,Z2264⟩,Z3447⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1427 91),(R (R Z5850 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2542 121),Z7566,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3719⟩,⟨⟨Z561,(R (R Z5281 u107 107) u117 117),Z561,Z561⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6554 u28 28),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,Z2772,Z3886⟩,⟨⟨(R u65 Z849 65),(R (R Z5679 u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,(R Z6860 u98 98),Z2030,Z2030⟩,Z3118,(R (R Z4750 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5001 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R (R Z5790 u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2319,Z7167,Z2319,Z2319⟩,Z3512⟩,⟨⟨(R u7 Z341 7),(R (R Z5158 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1553,Z1553⟩,⟨(R Z2610 u98 98),Z7639,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3775⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5304 u56 56) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u99 Z1851 99),(R Z6723 u98 98),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R Z2850 u56 56),Z4231⟩,⟨⟨(R Z913 u84 84),(R Z5709 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2081 u120 120),Z6888,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3206 126),(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5019,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5810 u107 107) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2407,Z7337,Z2407,Z2407⟩,Z3568⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1638 80),Z6058,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u99 Z2658 99),(R (R Z7744 u28 28) u98 98),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3806⟩,⟨⟨(R u7 Z722 7),(R (R Z5614 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,Z6777,Z1925,Z1925⟩,(R (R u57 Z2948 57) u58 58),(R Z4575 u117 117)⟩,⟨⟨Z976,(R Z5727 u109 109),Z976,Z976⟩,⟨(R Z2160 u58 58),Z6911,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3333,(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z269,Z5040,Z269,Z269⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7514 u98 98),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3658⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5262,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1718,Z6394,Z1718,Z1718⟩,⟨Z2694,(R Z7806 u98 98),Z2694,Z2694⟩,Z3864⟩,⟨⟨(R u80 Z798 80),Z5653,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u7 Z1981 7),(R Z6829 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R Z1072 u117 117),(R Z5748 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2247,(R Z6995 u28 28),Z2247,Z2247⟩,Z3385,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4887 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R (R Z5753 u107 107) u109 109),Z1088,Z1088⟩,⟨Z2252,Z7022,Z2252,Z2252⟩,Z3422⟩,⟨⟨Z290,(R (R Z5053 u117 117) u127 127),Z290,Z290⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2497,Z7521,Z2497,Z2497⟩,Z3689⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5268 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,Z6430,Z1729,Z1729⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7817 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3875⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5663 u107 107),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u7 Z1997 7),Z6838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4721 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1116,(R (R Z5771 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2285,(R Z7118 u28 28),Z2285,Z2285⟩,Z3456⟩,⟨⟨(R u71 Z325 71),(R Z5142 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z5858 u117 117),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2572,Z7586,Z2572,Z2572⟩,Z3735⟩,⟨⟨Z599,(R (R Z5288 u109 109) u117 117),Z599,Z599⟩,⟨Z1830,(R Z6622 u98 98),Z1830,Z1830⟩,(R u62 Z2790 62),(R (R (R Z4040 u56 56) u76 76) u120 120)⟩,⟨⟨(R u26 Z873 26),Z5691,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2056 u56 56),Z6874,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5796 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2356 62),(R Z7217 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3527⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1581 93),Z5982,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2634 u35 35),(R Z7693 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3783⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1863,Z6737,Z1863,Z1863⟩,(R (R Z2877 u117 117) u127 127),(R Z4480 u107 107)⟩,⟨⟨(R Z938 u27 27),Z5715,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2095 57),(R Z6893 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3233 u64 64),(R (R Z4848 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1193,Z1193⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z7375 u98 98),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3613⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1649 80),Z6126,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2669,(R Z7757 u28 28),Z2669,Z2669⟩,Z3824⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1935,Z6801,Z1935,Z1935⟩,(R u121 Z2956 121),(R (R (R Z4612 u56 56) u107 107) u120 120)⟩,⟨⟨Z986,Z5732,Z986,Z986⟩,⟨(R Z2186 u98 98),Z6955,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3353,(R (R Z4867 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R (R Z5757 u107 107) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2256,Z7026,Z2256,Z2256⟩,Z3430⟩,⟨⟨Z294,(R (R Z5064 u84 84) u107 107),Z294,Z294⟩,⟨(R u91 Z1376 91),(R (R Z5840 u56 56) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2501 u110 110),(R Z7529 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3707⟩,⟨⟨Z515,(R Z5273 u117 117),Z515,Z515⟩,⟨Z1736,Z6450,Z1736,Z1736⟩,⟨Z2722,Z7846,Z2722,Z2722⟩,Z3879⟩,⟨⟨Z811,Z5670,Z811,Z811⟩,⟨(R u71 Z2013 71),(R Z6844 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4934 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,(R (R Z5780 u56 56) u120 120),Z1123,Z1123⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7132 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3498⟩,⟨⟨(R u71 Z332 71),(R (R Z5148 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R Z2582 u58 58),(R Z7592 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3756⟩,⟨⟨(R u93 Z631 93),Z5292,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1834,Z6698,Z1834,Z1834⟩,(R u126 Z2818 126),(R Z4172 u84 84)⟩,⟨⟨(R u26 Z882 26),Z5696,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2067,Z6879,Z2067,Z2067⟩,(R u62 Z3182 62),(R Z4826 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5011 u127 127),Z159,Z159⟩,⟨(R u7 Z1149 7),(R Z5800 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2364 62),Z7246,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3534⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5172 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5998 u98 98),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u99 Z2645 99),Z7727,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3791⟩,⟨⟨(R u80 Z692 80),(R (R Z5595 u56 56) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1893,Z6750,Z1893,Z1893⟩,(R u57 Z2941 57),(R Z4523 u109 109)⟩,⟨⟨(R u91 Z954 91),(R Z5719 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,(R u126 Z3306 126),(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5030 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1210,Z1210⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z7491 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3618⟩,⟨⟨Z453,(R (R Z5244 u56 56) u120 120),Z453,Z453⟩,⟨(R u1 Z1666 1),(R Z6194 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2676,(R Z7761 u28 28),Z2676,Z2676⟩,Z3854⟩,⟨⟨(R u71 Z746 71),(R (R Z5640 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1966,Z6805,Z1966,Z1966⟩,(R u126 (R u121 Z2996 121) 126),(R Z4627 u109 109)⟩,⟨⟨Z1023,(R Z5737 u127 127),Z1023,Z1023⟩,⟨(R Z2210 u35 35),Z6976,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3372,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4903 u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R Z5761 u109 109),Z1103,Z1103⟩,⟨Z2260,Z7083,Z2260,Z2260⟩,Z3441⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u57 Z2518 57),Z7562,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨Z548,(R (R Z5277 u107 107) u109 109),Z548,Z548⟩,⟨(R u99 Z1803 99),Z6518,(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z2743,Z3883⟩,⟨⟨(R u65 Z840 65),(R (R Z5676 u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6857 u98 98),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3115,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4993 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R (R Z5786 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2310,(R Z7147 u98 98),Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2599,(R Z7596 u28 28),Z2599,Z2599⟩,Z3762⟩,⟨⟨Z657,(R (R Z5300 u56 56) u120 120),Z657,Z657⟩,⟨Z1844,Z6717,Z1844,Z1844⟩,Z2839,Z4211⟩,⟨⟨Z909,(R (R (R Z5706 u56 56) u120 120) u127 127),Z909,Z909⟩,⟨(R Z2077 u120 120),Z6884,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3201 126),(R Z4838 u76 76)⟩⟩,⟨⟨⟨Z164,Z5016,Z164,Z164⟩,⟨(R u71 Z1165 71),(R Z5805 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2401,(R Z7267 u98 98),Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6026,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2651 99),(R Z7737 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3801⟩,⟨⟨(R u7 Z716 7),Z5606,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6769 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z2945 57),Z4548⟩,⟨⟨Z971,(R (R Z5724 u107 107) u127 127),Z971,Z971⟩,⟨Z2154,Z6905,Z2154,Z2154⟩,Z3322,(R (R Z4858 u76 76) u127 127)⟩⟩,⟨⟨⟨Z247,Z5036,Z247,Z247⟩,⟨(R Z1232 u120 120),(R (R Z5824 u109 109) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2475 u64 64),Z7508,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3635⟩,⟨⟨Z462,(R Z5259 u107 107),Z462,Z462⟩,⟨(R u65 Z1703 65),Z6358,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2686,(R Z7768 u28 28),Z2686,Z2686⟩,Z3861⟩,⟨⟨(R u80 Z787 80),(R (R Z5650 u56 56) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6815,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u57 Z3020 57),(R (R (R Z4640 u56 56) u109 109) u120 120)⟩,⟨⟨(R u93 Z1051 93),(R Z5742 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2244,Z6988,Z2244,Z2244⟩,Z3378,(R (R Z4876 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4912 u84 84) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,(R Z5766 u109 109),Z1109,Z1109⟩,⟨Z2268,(R Z7097 u28 28),Z2268,Z2268⟩,Z3449⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z7568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z6555 u28 28),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u62 Z2777 62),(R Z4004 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5680 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2041,(R Z6861 u98 98),Z2041,Z2041⟩,Z3119,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5002,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2320,Z7169,Z2320,Z2320⟩,Z3517⟩,⟨⟨(R u7 Z344 7),(R (R Z5159 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1563,Z5954,Z1563,Z1563⟩,⟨(R Z2611 u98 98),Z7641,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3776⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u99 Z1852 99),Z6725,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5710,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2082 u120 120),Z6889,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u126 Z3208 126),(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5020 u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2411,(R (R Z7354 u28 28) u98 98),Z2411,Z2411⟩,Z3569⟩,⟨⟨(R u65 Z418 65),(R (R Z5186 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,(R Z6062 u28 28),Z1639,Z1639⟩,⟨(R u99 Z2659 99),(R (R Z7745 u28 28) u98 98),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3808⟩,⟨⟨(R u7 Z723 7),(R (R Z5621 u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1926,Z6793,Z1926,Z1926⟩,(R u121 Z2949 121),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨Z977,(R (R Z5728 u109 109) u117 117),Z977,Z977⟩,⟨(R Z2161 u58 58),Z6912,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3337,(R Z4862 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z5041 u127 127),Z270,Z270⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5831 u109 109) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u80 Z2487 80),Z7517,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3661⟩,⟨⟨(R Z488 u76 76),(R Z5264 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1720,Z6402,Z1720,Z1720⟩,⟨Z2695,(R Z7809 u98 98),Z2695,Z2695⟩,Z3866⟩,⟨⟨(R u80 Z799 80),(R Z5654 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u7 Z1986 7),Z6834,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨Z1076,(R (R Z5749 u117 117) u127 127),Z1076,Z1076⟩,⟨Z2248,(R Z6996 u28 28),Z2248,Z2248⟩,Z3386,(R (R Z4881 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4888 u76 76) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1089,(R Z5754 u107 107),Z1089,Z1089⟩,⟨Z2253,Z7023,Z2253,Z2253⟩,Z3425⟩,⟨⟨Z291,(R (R Z5054 u56 56) u120 120),Z291,Z291⟩,⟨(R u91 Z1372 91),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u80 Z2498 80),(R Z7525 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3690⟩,⟨⟨Z493,(R Z5269 u109 109),Z493,Z493⟩,⟨Z1732,Z6434,Z1732,Z1732⟩,⟨(R (R Z2715 u84 84) u120 120),Z7835,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3876⟩,⟨⟨(R u80 Z808 80),(R Z5664 u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u71 Z2007 71),(R (R Z6840 u28 28) u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4919 u84 84),Z35,Z35⟩,⟨Z1118,Z5772,Z1118,Z1118⟩,⟨(R Z2289 u107 107),Z7124,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3458⟩,⟨⟨(R u71 Z326 71),(R (R Z5144 u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z5859 u117 117) u127 127),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2573,(R Z7588 u28 28),Z2573,Z2573⟩,Z3737⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1831,Z6682,Z1831,Z1831⟩,(R u62 Z2792 62),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u26 Z875 26),(R Z5692 u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2057,Z6875,Z2057,Z2057⟩,(R u62 (R u57 Z3129 57) 62),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5797 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2358 62),Z7225,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3528⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5165 u84 84) u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1584 91),Z5986,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2640,(R Z7695 u28 28),Z2640,Z2640⟩,Z3784⟩,⟨⟨Z683,(R Z5312 u127 127),Z683,Z683⟩,⟨(R Z1870 u98 98),(R Z6738 u28 28),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u57 Z2938 57),(R Z4483 u109 109)⟩,⟨⟨Z940,(R Z5716 u127 127),Z940,Z940⟩,⟨(R u121 Z2117 121),Z6895,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3234 u64 64),(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5816 u107 107) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7390,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3614⟩,⟨⟨Z440,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z440,Z440⟩,⟨Z1650,Z6127,Z1650,Z1650⟩,⟨Z2670,(R Z7758 u28 28),Z2670,Z2670⟩,Z3825⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5630 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1937,Z6802,Z1937,Z1937⟩,(R u121 Z2961 121),(R (R Z4617 u107 107) u127 127)⟩,⟨⟨Z989,(R Z5734 u117 117),Z989,Z989⟩,⟨(R (R Z2187 u98 98) u110 110),Z6957,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3355,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2257,Z7040,Z2257,Z2257⟩,Z3433⟩,⟨⟨Z295,(R (R Z5065 u84 84) u109 109),Z295,Z295⟩,⟨(R u91 Z1384 91),Z5841,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2509 57),(R Z7530 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨(R Z519 u27 27),(R (R Z5274 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1738,Z6486,Z1738,Z1738⟩,⟨Z2735,Z7848,Z2735,Z2735⟩,Z3880⟩,⟨⟨(R u1 Z814 1),(R Z5671 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6845 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3106,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4981,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1124,Z1124⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7133 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3500⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5149 u84 84) u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5866 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2584 u58 58),(R Z7593 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3758⟩,⟨⟨(R u93 Z637 93),(R Z5294 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1836,Z6702,Z1836,Z1836⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u26 Z884 26),(R (R Z5699 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2069,Z6880,Z2069,Z2069⟩,(R u62 Z3191 62),(R Z4828 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z5012 u107 107),Z161,Z161⟩,⟨(R u71 Z1158 71),(R (R Z5801 u107 107) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2365 62),(R Z7252 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5173 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨Z2646,Z7728,Z2646,Z2646⟩,Z3794⟩,⟨⟨Z695,(R Z5599 u107 107),Z695,Z695⟩,⟨Z1894,Z6751,Z1894,Z1894⟩,(R u57 Z2942 57),(R Z4539 u117 117)⟩,⟨⟨(R u91 Z958 91),(R (R Z5721 u107 107) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2147,Z6899,Z2147,Z2147⟩,(R (R Z3315 u120 120) u127 127),(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R Z5821 u109 109),Z1222,Z1222⟩,⟨Z2454,Z7497,Z2454,Z2454⟩,Z3619⟩,⟨⟨(R u26 Z454 26),(R Z5249 u107 107),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6226,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2680,(R Z7763 u28 28),Z2680,Z2680⟩,Z3858⟩,⟨⟨(R u71 Z748 71),(R (R Z5644 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1971 u98 98) u110 110),Z6807,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R Z1044 u29 29),(R Z5739 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2212,Z6978,Z2212,Z2212⟩,Z3373,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4904 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5763 u109 109),Z1105,Z1105⟩,⟨Z2261,Z7084,Z2261,Z2261⟩,Z3445⟩,⟨⟨(R u7 Z315 7),(R Z5071 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5848 u117 117),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u121 Z2535 121),Z7563,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩,⟨⟨Z550,(R Z5278 u107 107),Z550,Z550⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6526,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,Z2744,Z3884⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6858 u98 98),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3116,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4994 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1128,Z1128⟩,⟨Z2316,(R Z7150 u98 98),Z2316,Z2316⟩,Z3506⟩,⟨⟨(R u7 Z338 7),(R Z5155 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2607 u98 98),(R Z7609 u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3763⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5301,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u99 Z1849 99),Z6719,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R Z2847 u56 56),Z4215⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5707 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2079 u120 120),Z6885,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3203 126),(R Z4839 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z5017 u117 117),Z165,Z165⟩,⟨(R u71 Z1167 71),(R (R Z5806 u107 107) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2402,Z7278,Z2402,Z2402⟩,Z3564⟩,⟨⟨(R u1 Z392 1),(R Z5181 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1633,Z6030,Z1633,Z1633⟩,⟨(R u99 Z2655 99),(R (R Z7742 u28 28) u98 98),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3803⟩,⟨⟨(R u7 Z719 7),(R Z5607 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6771 u98 98),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z2946 57),(R Z4559 u109 109)⟩,⟨⟨Z973,(R Z5725 u109 109),Z973,Z973⟩,⟨(R Z2157 u58 58),Z6906,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3326,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5038 u117 117),Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5825 u56 56) u109 109) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7510,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3637⟩,⟨⟨Z473,(R Z5260 u109 109),Z473,Z473⟩,⟨(R u65 Z1704 65),(R Z6362 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2689 u56 56),(R Z7772 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3862⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6816,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u57 Z3021 57),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5744 u56 56) u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2245,Z6990,Z2245,Z2245⟩,Z3380,(R (R Z4877 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4913 u84 84) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,(R (R Z5767 u109 109) u127 127),Z1112,Z1112⟩,⟨Z2279,Z7103,Z2279,Z2279⟩,Z3451⟩,⟨⟨(R u71 Z321 71),(R (R Z5139 u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1475 93),(R Z5852 u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u121 Z2548 121),(R Z7578 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩,⟨⟨(R Z570 u28 28),(R Z5283 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z6562 u28 28),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u62 Z2780 62),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2052,Z6869,Z2052,Z2052⟩,Z3120,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5003 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2321,Z7203,Z2321,Z2321⟩,Z3519⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1578 u27 27),Z5966,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2612 u98 98),(R Z7648 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3778⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z5308 u117 117),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u99 Z1853 99),Z6726,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),Z5712,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5021 u107 107) u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2413,(R Z7357 u28 28),Z2413,Z2413⟩,Z3570⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1640 80),(R Z6063 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2661,(R (R Z7746 u28 28) u98 98),Z2661,Z2661⟩,Z3809⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z6794,Z1928,Z1928⟩,(R u121 Z2951 121),(R (R Z4589 u107 107) u109 109)⟩,⟨⟨Z980,(R (R (R Z5729 u56 56) u109 109) u120 120),Z980,Z980⟩,⟨(R Z2162 u58 58),Z6920,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3341,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨Z287,(R (R Z5044 u56 56) u120 120),Z287,Z287⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2488,Z7518,Z2488,Z2488⟩,Z3663⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5265 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1723,Z6406,Z1723,Z1723⟩,⟨Z2700,(R Z7812 u98 98),Z2700,Z2700⟩,Z3868⟩,⟨⟨(R u80 Z800 80),Z5656,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1987 7),Z6835,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3046 121),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z1077,(R (R Z5750 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2249,(R Z6999 u28 28),Z2249,Z2249⟩,Z3388,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26234 ok26234)
