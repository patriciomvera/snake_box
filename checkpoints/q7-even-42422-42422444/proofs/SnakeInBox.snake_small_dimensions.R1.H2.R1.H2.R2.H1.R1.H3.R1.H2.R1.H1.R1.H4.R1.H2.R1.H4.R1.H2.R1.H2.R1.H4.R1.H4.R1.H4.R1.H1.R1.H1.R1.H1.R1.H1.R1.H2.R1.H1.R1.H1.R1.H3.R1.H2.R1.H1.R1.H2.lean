import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12482936890) (lf 90117) (lf 90117)) (node (lf 2031801) (lf 1035937872303784008) (lf 2031801) (lf 2031801)) (node (lf 50033349713947) (lf 1103509464806129726) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 94568470126724) (lf 1053936877918650412) (lf 94568470126724) (lf 94568470126724)) (node (lf 55530505150531) (lf 9371999951612480929882) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616163) (lf 6051198665889813790732) (lf 61029942616163) (lf 61029942616163)) (lf 10469212171)) (node (node (lf 15944663597068) (lf 1144024264971190324) (lf 15944663597068) (lf 15944663597068)) (node (lf 119310502109321) (lf 1130534357749841932) (lf 119310502109321) (lf 119310502109321)) (node (lf 1067481769849749676) (lf 972878685588357156) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1035913683047514136)) (node (node (lf 15772000427) (lf 1035947767908483126) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 1130507971215212582) (lf 53331750395977) (lf 53331750395977)) (lf 141303956185305) (lf 128653330300956))) (node (node (node (lf 1089541) (lf 13422461000) (lf 1089541) (lf 1089541)) (node (lf 12685107373) (lf 9371981927318366765128) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034719) (lf 134703462727750) (lf 53332690034719) (lf 53332690034719)) (lf 3211559)) (node (node (lf 1543675923) (lf 8265042159511796252716) (lf 1543675923) (lf 1543675923)) (node (lf 918844288368394372) (lf 137997836271624) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191)) (lf 94563637493771)) (node (node (lf 6375596055) (lf 1035947767908483124) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 1130531059751780372) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7382827056) (lf 936849889374634032) (lf 7382827056) (lf 7382827056)) (lf 16643981336)) (node (node (lf 103915728511141) (lf 8043645209526441345082) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 1130534359494672422) (lf 6107586627) (lf 6107586627)) (lf 2105589) (lf 1116978477548601372))) (node (node (node (lf 13221601413) (lf 15435874388) (lf 13221601413) (lf 13221601413)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1103509466550960216) (lf 15101305041) (lf 15101305041)) (lf 3178821)) (node (node (lf 46732801187861) (lf 9150566939844758159404) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 1130512367248523272) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 936849887495585812) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1116994970222805003)) (node (node (lf 11476967587) (lf 981886979388424246) (lf 11476967587) (lf 11476967587)) (node (lf 43985633099844) (lf 1130493676758532122) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023651) (lf 1044942878038360132) (lf 2023651) (lf 2023651)) (lf 109956800512024)) (node (node (lf 1564839) (lf 918839882737614912) (lf 1564839) (lf 1564839)) (node (lf 7986733127) (lf 1103489672657010736) (lf 7986733127) (lf 7986733127)) (lf 69826908110910) (lf 123156845821996))) (node (node (node (lf 13422895236) (lf 128658162139236) (lf 13422895236) (lf 13422895236)) (node (lf 1597507) (lf 1144037459110920276) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 936849886690279432) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 50031738724379) (lf 136347495350324) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729796874249) (lf 1130488178260787212) (lf 57729796874249) (lf 57729796874249)) (node (lf 60480320978986) (lf 114361557975062) (lf 60480320978986) (lf 60480320978986)) (lf 136347495596039)) (node (node (lf 125355399856260) (lf 1117002666804314166) (lf 125355399856260) (lf 125355399856260)) (node (lf 8117504253868195217548) (lf 1130500274499485732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040503) (lf 7969885260326791331908) (lf 1040503) (lf 1040503)) (lf 1117012562409111576)) (node (node (lf 12550824083) (lf 8486511185782886891584) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 134703463465030) (lf 66526963769429) (lf 66526963769429)) (lf 3187075) (lf 15704342580)))) (node (node (node (node (lf 286731) (lf 128655343566906) (lf 286731) (lf 286731)) (node (lf 34638576115739) (lf 8265123239698251857992) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033282596890) (lf 1103496271069052996) (lf 50033282596890) (lf 50033282596890)) (lf 3293455)) (node (node (lf 918828892453707908) (lf 94563637575724) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 55531042054213) (lf 9371981940512506298464) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 828743704692031500) (lf 61029808365607) (lf 61029808365607)) (lf 1053928081825431563)) (node (node (lf 10537361549) (lf 1035940071326974004) (lf 10537361549) (lf 10537361549)) (node (lf 128107132035209) (lf 1130496974890811412) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 855785095410728998) (lf 7449960527) (lf 7449960527)) (lf 426008)) (node (node (lf 1417261) (lf 1035951066443415606) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1130512369261789222) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445854497302812360888) (lf 1026906483658752028))) (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (node (lf 12684992669) (lf 981896874993287244) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 1130534361642156102) (lf 69825498701855) (lf 69825498701855)) (lf 3326247)) (node (node (lf 5570256915) (lf 8265060173910305767468) (lf 5570256915) (lf 5570256915)) (node (lf 1026932878649892996) (lf 1103473177297993736) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 101165002047508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1144008871808172043)) (node (node (lf 1835164) (lf 1035951066443415604) (lf 1835164) (lf 1835164)) (node (lf 129207314784459) (lf 137999715434518) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 8781541988576371720240) (lf 974931) (lf 974931)) (lf 1008900880973791256)) (node (node (lf 8707709976289488486564) (lf 981886979388637242) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860928987282) (lf 1130507971483648042) (lf 119860928987282) (lf 119860928987282)) (lf 2007261) (lf 8634112140179386712092))) (node (node (node (lf 73735) (lf 123159932829786) (lf 73735) (lf 73735)) (node (lf 106115691389105) (lf 9150639015030982262860) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 138004682096734) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 10470203538) (lf 9150593961442522431532) (lf 10470203538) (lf 10470203538)) (node (lf 44535120453641) (lf 1130517864806744072) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 1071957876316946452) (lf 136904835899593) (lf 136904835899593)) (lf 1053947873035026443)) (node (node (lf 29140078338083) (lf 1144016568389681206) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912724082885) (lf 1130507970409906202) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 1044943977549987910) (lf 2056403) (lf 2056403)) (lf 1144024264971190296)) (node (node (lf 1450033) (lf 9150503900445091135552) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1103492971191943216) (lf 1777753) (lf 1777753)) (lf 1153061709118619886) (lf 136350985551916))) (node (node (node (lf 221195) (lf 136354877866086) (lf 221195) (lf 221195)) (node (lf 6644359235) (lf 1144040757645852756) (lf 6644359235) (lf 6644359235)) (node (lf 57181383442468) (lf 1071957875511640072) (lf 57181383442468) (lf 57181383442468)) (lf 3228009)) (node (node (lf 85232590957989897477251082) (lf 918839882200645684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 128106595147973) (lf 1103478675124649996) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900137643) (lf 130854232637462) (lf 130307900137643) (lf 130307900137643)) (lf 1117012562409111559)) (node (node (lf 1324087979878400006) (lf 1008918473160097846) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5436465227) (lf 1103490771363348516) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 8560262135479863541828) (lf 974903) (lf 974903)) (lf 1117015860944044056)) (node (node (lf 29140413874196) (lf 9371981922920320254016) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769417) (lf 134704671424600) (lf 66526963769417) (lf 66526963769417)) (lf 3260675) (lf 12885426230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119859653066816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438948806682) (lf 8486511190180933402696) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101305051) (lf 138001863393348) (lf 15101305051) (lf 15101305051)) (lf 3277079)) (node (node (lf 9961593097067841011718) (lf 7527109346167288709164) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 97926681079912863791333380) (lf 9150621013826612281444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 4353927054535982596166) (lf 7453151215494289850380) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 13690830859)) (node (node (lf 12684861589) (lf 119852807913524) (lf 12684861589) (lf 12684861589)) (node (lf 8560226109437932765320) (lf 138001058529300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718443) (lf 936849888703545382) (lf 17114718443) (lf 17114718443)) (lf 13422362648)) (node (node (lf 26941055082509) (lf 1035953265466703926) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027423944) (lf 1130517866820010022) (lf 14027423944) (lf 14027423944)) (lf 2089211) (lf 1035913683047727132))) (node (node (node (lf 4630683653) (lf 125358016593996) (lf 4630683653) (lf 4630683653)) (node (lf 69823350956087) (lf 1117004865827668044) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1103509465611436106) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309867)) (node (node (lf 12013756563) (lf 981879282807242796) (lf 12013756563) (lf 12013756563)) (node (lf 13423403202) (lf 1130500272620437512) (lf 13423403202) (lf 13423403202)) (node (lf 7047274597) (lf 6493992585651732906004) (lf 7047274597) (lf 7047274597)) (lf 136347495333899)) (node (node (lf 2617548835) (lf 1035953265466703924) (lf 2617548835) (lf 2617548835)) (node (lf 128657491853515) (lf 16443179030) (lf 128657491853515) (lf 128657491853515)) (node (lf 679987) (lf 891817192172601406) (lf 679987) (lf 679987)) (lf 128649974415384)) (node (node (lf 8707709976289488437388) (lf 8634112156672061128762) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734747664404) (lf 1130517867088445482) (lf 46734747664404) (lf 46734747664404)) (lf 1810621) (lf 11543150636))) (node (node (node (lf 40133852209157) (lf 136354072559706) (lf 40133852209157) (lf 40133852209157)) (node (lf 106115557171377) (lf 1035947767908483156) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 828743704423596040) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 3691192343) (lf 9371999926323713490988) (lf 3691192343) (lf 3691192343)) (node (lf 48933703852101) (lf 137997836861448) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117020816129425608) (lf 972862187813158934) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1117002666804314123)) (node (node (lf 55528894275589) (lf 1008911876090232886) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713566560397) (lf 1130517866014703642) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 1044949475108126800) (lf 2040053) (lf 2040053)) (lf 1144026463994478616)) (node (node (lf 12953460909) (lf 1035933474257272896) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 1103500667773452336) (lf 5973385241) (lf 5973385241)) (lf 17249067257) (lf 12885426228))) (node (node (node (lf 42334217707533) (lf 139654620758136) (lf 42334217707533) (lf 42334217707533)) (node (lf 13624713411) (lf 8634085152666482901082) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 7674737322161552801800) (lf 130307766132933) (lf 130307766132933)) (lf 3252619)) (node (node (lf 120409073885339) (lf 1053947873035026484) (lf 120409073885339) (lf 120409073885339)) (node (lf 114912455614601) (lf 1103490769752735756) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224435015574619766954) (lf 972891874627551254) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1117015860944044039)) (node (node (lf 15503515811) (lf 1144026463994478646) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 134701181026340) (lf 5302214727) (lf 5302214727)) (node (lf 139654621749478) (lf 8781695123058330501190) (lf 139654621749478) (lf 139654621749478)) (lf 1117021358502264856)) (node (node (lf 34638307581975) (lf 8043699260418551283784) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 138004682702958) (lf 136354476007624) (lf 136354476007624)) (lf 3227913) (lf 14630469686)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (node (lf 9224227824150620029082) (lf 8486529204579442917448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 1130514570432561222) (lf 15101304989) (lf 15101304989)) (lf 3244315)) (node (node (lf 3288473609) (lf 8043645201829859950636) (lf 3288473609) (lf 3288473609)) (node (lf 125907840344261) (lf 9372063010803357253738) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 8559955859918876213260) (lf 131407277777063) (lf 131407277777063)) (lf 837764092583575559)) (node (node (lf 2080595991) (lf 128649974677556) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944113) (lf 1071957877524906022) (lf 7449944113) (lf 7449944113)) (lf 15033171992)) (node (node (lf 26391299260428) (lf 1144040757645852726) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 137999850127398) (lf 6107603027) (lf 6107603027)) (lf 2105595) (lf 8633995046589074866204))) (node (node (node (lf 11074084997) (lf 139651667968076) (lf 11074084997) (lf 11074084997)) (node (lf 140200686117051) (lf 8634058123372137234508) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510329944) (lf 138002668699728) (lf 6510329944) (lf 6510329944)) (lf 3309873)) (node (node (lf 46732801122323) (lf 1144008871808499756) (lf 46732801122323) (lf 46732801122323)) (node (lf 15436669122) (lf 1130507969201946632) (lf 15436669122) (lf 15436669122)) (node (lf 66527500755017) (lf 7969759133148945661972) (lf 66527500755017) (lf 66527500755017)) (lf 864793387331960843)) (node (node (lf 6644097059) (lf 1117021358502264884) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 138003205521430) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1071961177267748926) (lf 2007267) (lf 2007267)) (lf 123151745204248)) (node (node (lf 1958065) (lf 7527172407557188288576) (lf 1958065) (lf 1958065)) (node (lf 6376071191) (lf 1130531061228175402) (lf 6376071191) (lf 6376071191)) (lf 69826975227967) (lf 109962706092076))) (node (node (node (lf 9740205138888510980100) (lf 128657893703776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 141300197695665) (lf 1026943867054456916) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 7969759126551875895304) (lf 15772459235) (lf 15772459235)) (lf 3293515)) (node (node (lf 48929945346057) (lf 5637586996) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 1130534357481406472) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 972870983906312214) (lf 61030076801099) (lf 61030076801099)) (lf 119852807913483)) (node (node (lf 125905692565637) (lf 981894675969933366) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 1130494776941264932) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 127555697705054) (lf 8121147495) (lf 8121147495)) (lf 128649974677528)) (node (node (lf 3959857203) (lf 8265123235300205346880) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 1103512762401538096) (lf 8120901705) (lf 8120901705)) (lf 17249018049) (lf 14630469684))) (node (node (node (lf 81000834017446539126980612) (lf 94563637559340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 14161633475) (lf 9371972930014716657754) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 8560226073697495678984) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 196615)) (node (node (lf 981886983818403986) (lf 981894675969933364) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 119311039013061) (lf 1130517865075179532) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726061) (lf 936849887898239002) (lf 15906726061) (lf 15906726061)) (lf 1117019159478976519)) (node (node (lf 10994520700901422022666) (lf 128649974677558) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449731143) (lf 1130496976098770982) (lf 7449731143) (lf 7449731143)) (lf 8121139288) (lf 10469670940)) (node (node (lf 531454995955236886) (lf 9150503904843137646664) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 136354476007624) (lf 1130512370872401982) (lf 136354476007624) (lf 136354476007624)) (lf 3178765) (lf 15704342582))))) (node (node (node (node (node (lf 155653) (lf 119859250413626) (lf 155653) (lf 155653)) (node (lf 16644571321) (lf 1053952271081701448) (lf 16644571321) (lf 16644571321)) (node (lf 51683154083914) (lf 1103512763341062206) (lf 51683154083914) (lf 51683154083914)) (lf 3211535)) (node (node (lf 112160656171140) (lf 1144008871808237612) (lf 112160656171140) (lf 112160656171140)) (node (lf 46734412161093) (lf 9372063002007264231514) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135)) (lf 85765396856843)) (node (node (lf 1946370060) (lf 112155823800372) (lf 1946370060) (lf 1946370060)) (node (lf 128106595131529) (lf 137998641578004) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1044936279626416164) (lf 1957999) (lf 1957999)) (lf 1116978477548142616)) (node (node (lf 129205167038635) (lf 1053962166686400566) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448841) (lf 1103489671985922086) (lf 5436448841) (lf 5436448841)) (lf 141303956185273) (lf 7527046286976412385308))) (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (node (lf 12685107357) (lf 9150639012831959007304) (lf 12685107357) (lf 12685107357)) (node (lf 6510338127) (lf 138001997611078) (lf 6510338127) (lf 6510338127)) (lf 3227943)) (node (node (lf 1812111379) (lf 8633977040986658373676) (lf 1812111379) (lf 1812111379)) (node (lf 8412634141899923931268) (lf 1130488177992351752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 936849886958714892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1008900880973791243)) (node (node (lf 6375858207) (lf 1053962166686400564) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1103512760522489876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7382630448) (lf 972878686393663536) (lf 7382630448) (lf 7382630448)) (lf 17046683672)) (node (node (lf 103915460010125) (lf 9150449853951027707962) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1103478677137915946) (lf 6107586579) (lf 6107586579)) (lf 2105581) (lf 1144000075715477532))) (node (node (node (lf 11074183301) (lf 15704342612) (lf 11074183301) (lf 11074183301)) (node (lf 4362584112) (lf 9371954907919625748556) (lf 4362584112) (lf 4362584112)) (node (lf 15101272273) (lf 1103512765085892696) (lf 15101272273) (lf 15101272273)) (lf 3195205)) (node (node (lf 46732801122309) (lf 9371927868729675431980) (lf 46732801122309) (lf 46732801122309)) (node (lf 40136939708425) (lf 1103492968507588616) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 972878684514615316) (lf 136904835916005) (lf 136904835916005)) (lf 918839882200645643)) (node (node (lf 12013838499) (lf 1035930175722176566) (lf 12013838499) (lf 12013838499)) (node (lf 43985633099788) (lf 1130494776270176282) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023635) (lf 1071964475802632260) (lf 2023635) (lf 2023635)) (lf 1008916274136809496)) (node (node (lf 1958055) (lf 8043699256020504772672) (lf 1958055) (lf 1958055)) (node (lf 6375923735) (lf 1130511270421233712) (lf 6375923735) (lf 6375923735)) (lf 69826907979838) (lf 125355869110316))) (node (node (node (lf 13422895236) (lf 136354743648356) (lf 13422895236) (lf 13422895236)) (node (lf 4765294659) (lf 1053967664244621396) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 972878683709308936) (lf 1876069) (lf 1876069)) (lf 3277145)) (node (node (lf 50031738740763) (lf 139646432886836) (lf 50031738740763) (lf 50031738740763)) (node (lf 57730333745161) (lf 1130493675819008012) (lf 57730333745161) (lf 57730333745161)) (node (lf 60480320782378) (lf 118759604551702) (lf 60480320782378) (lf 60480320782378)) (lf 136347495596043)) (node (node (lf 1026915284114751620) (lf 1144024264971190326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 134702523777060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800631) (lf 8560181070686570725444) (lf 8523800631) (lf 8523800631)) (lf 1026943867054456856)) (node (node (lf 102266595197074) (lf 8634085138372831739968) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287332377) (lf 134703731900490) (lf 53332287332377) (lf 53332287332377)) (lf 3195139) (lf 16643981364)))) (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (node (lf 34638576050203) (lf 8634058121173113978952) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020867820241098) (lf 1130517868833275972) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3277077)) (node (node (lf 253969) (lf 981879282806997036) (lf 253969) (lf 253969)) (node (lf 55531042086981) (lf 9150639026026098540640) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671)) (lf 1116978477548142603)) (node (node (lf 12684861595) (lf 1053954470104891444) (lf 12684861595) (lf 12684861595)) (node (lf 128107668906121) (lf 1103478675661520916) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735143) (lf 882806693175001126) (lf 8523735143) (lf 8523735143)) (lf 442392)) (node (node (lf 26941055131685) (lf 1053965465221333046) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 1103492970520854566) (lf 123709085556937) (lf 123709085556937)) (lf 9445854497302812229816) (lf 1035913683047710748))) (node (node (node (lf 1409392645) (lf 13690896460) (lf 1409392645) (lf 1409392645)) (node (lf 1564735) (lf 1008918473160163404) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1103496271471706186) (lf 8523604059) (lf 8523604059)) (lf 3162411)) (node (node (lf 10403094675) (lf 8633995055385167888428) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 972858889278242836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 105557411659787)) (node (node (lf 1835200) (lf 1053965465221333044) (lf 1835200) (lf 1835200)) (node (lf 129207314768067) (lf 137999849668630) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 8781587024572645507120) (lf 974899) (lf 974899)) (lf 1116987273641295896)) (node (node (lf 8707655931444491223180) (lf 8486484160886587736122) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1130511270018580522) (lf 48933972254741) (lf 48933972254741)) (lf 2007229) (lf 9371981903129110954012))) (node (node (node (lf 188423) (lf 125358956118106) (lf 188423) (lf 188423)) (node (lf 12953575609) (lf 9371999943915899535436) (lf 12953575609) (lf 12953575609)) (node (lf 6913040483) (lf 1103512766159634536) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 10000416900) (lf 9371954890327439704108) (lf 10000416900) (lf 10000416900)) (node (lf 57730333745223) (lf 1103500665089097736) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 7969885233938512265236) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1008916274136809479)) (node (node (lf 55528894275619) (lf 918839882200645686) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323595) (lf 1130511268944838682) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 1071965575314260038) (lf 1859763) (lf 1859763)) (lf 112155823800344)) (node (node (lf 4362477613) (lf 9371864829330008408128) (lf 4362477613) (lf 4362477613)) (node (lf 6510288981) (lf 1130514568956166192) (lf 6510288981) (lf 6510288981)) (lf 9445881521099734106302) (lf 139649520484396))) (node (node (node (lf 352267) (lf 139653412798566) (lf 352267) (lf 352267)) (node (lf 5570650179) (lf 1117021358502264916) (lf 5570650179) (lf 5570650179)) (node (lf 55531914428452) (lf 7674728314962298044424) (lf 55531914428452) (lf 55531914428452)) (lf 3309929)) (node (node (lf 85232590957989897410068490) (lf 105558753935412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 110514274869385) (lf 1130500272888872972) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 972881979022753814) (lf 131407411765419) (lf 131407411765419)) (lf 1117012562409111563)) (node (node (lf 1324114368157466630) (lf 1035940071326974006) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436465223) (lf 1130514568150859812) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 7969930297422576746566) (lf 17114800375) (lf 17114800375)) (lf 1144037459110920216)) (node (node (lf 3557064724) (lf 9371999937318829768768) (lf 3557064724) (lf 3557064724)) (node (lf 53332287234073) (lf 16845832286) (lf 53332287234073) (lf 53332287234073)) (lf 3318163) (lf 13422362678)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (node (lf 105015911276715) (lf 8634085142770878251080) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 1103509465208782916) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 1140957193) (lf 8043618180232095678508) (lf 1140957193) (lf 1140957193)) (node (lf 97926681115941660810297348) (lf 9150639029324633423974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643239) (lf 7674512144379207122956) (lf 128108608643239) (lf 128108608643239)) (lf 15435874315)) (node (node (lf 12684861581) (lf 123151745450036) (lf 12684861581) (lf 12684861581)) (node (lf 8560262138234951729288) (lf 1130507970007253012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718439) (lf 972878685722574886) (lf 17114718439) (lf 17114718439)) (lf 13690830872)) (node (node (lf 26391299309604) (lf 1053967664244621366) (lf 26391299309604) (lf 26391299309604)) (node (lf 15034097868) (lf 1103500667102363686) (lf 15034097868) (lf 15034097868)) (lf 2056427) (lf 1053928081825644572))) (node (node (node (lf 4630814725) (lf 126457528238156) (lf 4630814725) (lf 4630814725)) (node (lf 69823216705591) (lf 1144026463994544204) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130531063375659082) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 14161240211) (lf 1008900880974118956) (lf 14161240211) (lf 14161240211)) (node (lf 126457260597442) (lf 134702523547656) (lf 126457260597442) (lf 126457260597442)) (node (lf 66527500755045) (lf 7969732111551181389844) (lf 66527500755045) (lf 66527500755045)) (lf 109955995058183)) (node (node (lf 2885984291) (lf 1144039658134208564) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173263995074) (lf 138001460477974) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 64877763379250) (lf 936853188446388286) (lf 64877763379250) (lf 64877763379250)) (lf 136347495333912)) (node (node (lf 1450155) (lf 9371981919621785370682) (lf 1450155) (lf 1450155)) (node (lf 48384216432660) (lf 1130522265135022122) (lf 48384216432660) (lf 48384216432660)) (lf 9445858999802391134396) (lf 11543167020))) (node (node (node (lf 40133852274697) (lf 139652607492186) (lf 40133852274697) (lf 40133852274697)) (node (lf 12953559225) (lf 1053962166686400596) (lf 12953559225) (lf 12953559225)) (node (lf 7181459523) (lf 101164196741128) (lf 7181459523) (lf 7181459523)) (lf 3162443)) (node (node (lf 84022336846697872777953286) (lf 9372062976718496792620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57729796874309) (lf 1103509461182251016) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 101166075904022) (lf 136355080093896) (lf 136355080093896)) (lf 1026932871938015243)) (node (node (lf 10773132750418740527108) (lf 1116998268757737526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886871693) (lf 137999044821018) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 1071971072872398928) (lf 2007269) (lf 2007269)) (lf 123151745450008)) (node (node (lf 12886352044) (lf 1053947873035190336) (lf 12886352044) (lf 12886352044)) (node (lf 6510288969) (lf 1130522265537675312) (lf 6510288969) (lf 6510288969)) (lf 17249067233) (lf 13422362676))) (node (node (node (lf 42334217805837) (lf 94561624293420) (lf 42334217805837) (lf 42334217805837)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7969885227341442498568) (lf 128108474179749) (lf 128108474179749)) (lf 3187075)) (node (node (lf 102265051635858) (lf 1144019866924613684) (lf 102265051635858) (lf 102265051635858)) (node (lf 128107668906183) (lf 1130512367516958732) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444022773874507946) (lf 118753564753942) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1117015860944044043)) (node (node (lf 15436406946) (lf 119852807913526) (lf 15436406946) (lf 15436406946)) (node (lf 6375989323) (lf 1103509463061299236) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 8560262142076933308496) (lf 2039929) (lf 2039929)) (lf 1144042956669141016)) (node (node (lf 65425170161703) (lf 8265060189303468556360) (lf 65425170161703) (lf 65425170161703)) (node (lf 15034163400) (lf 1103489673596534846) (lf 15034163400) (lf 15034163400)) (lf 3260681) (lf 15033172022)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 9224227824150619963546) (lf 9150611991234194735176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832738461) (lf 1103496271203270726) (lf 14832738461) (lf 14832738461)) (lf 3277083)) (node (node (lf 5435957257) (lf 8633941012189639344172) (lf 5435957257) (lf 5435957257)) (node (lf 125907571875973) (lf 1103458883646619656) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608413863) (lf 8781316788803793485836) (lf 128108608413863) (lf 128108608413863)) (lf 837764092583575563)) (node (node (lf 4228112411) (lf 136347495596084) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 1103496267847827476) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449747505) (lf 1044936280029069354) (lf 7449747505) (lf 7449747505)) (lf 15301640216)) (node (node (lf 97318390292621) (lf 1117021358502264886) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 1103509463195516966) (lf 5704933443) (lf 5704933443)) (lf 2056429) (lf 1026906483659014172))) (node (node (node (lf 13221568645) (lf 14630469716) (lf 13221568645) (lf 13221568645)) (node (lf 17114341567) (lf 9150566957436944203852) (lf 17114341567) (lf 17114341567)) (node (lf 6510329936) (lf 1103509466014089296) (lf 6510329936) (lf 6510329936)) (lf 3244351)) (node (node (lf 29139004497941) (lf 8265123224305089069100) (lf 29139004497941) (lf 29139004497941)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 855785094202769428) (lf 8121032805) (lf 8121032805)) (lf 918836583665713163)) (node (node (lf 3422904355) (lf 1144042956669141044) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 16845094934) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 891820490707484740) (lf 2007251) (lf 2007251)) (lf 126450682740760)) (node (node (lf 1400999) (lf 8043681241621995257920) (lf 1400999) (lf 1400999)) (node (lf 7986683975) (lf 1130534359763107882) (lf 7986683975) (lf 7986683975)) (lf 69826975096895) (lf 112161729380396))) (node (node (node (lf 9740205143286557491204) (lf 136354475212896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 17248559289) (lf 1035951066443415636) (lf 17248559289) (lf 17248559289)) (node (lf 15369789635) (lf 855785093397463048) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 48929945329673) (lf 119852807667764) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259970569) (lf 1103463281961631756) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801067) (lf 101166881308694) (lf 61030076801067) (lf 61030076801067)) (lf 123151745449991)) (node (node (lf 94569074278532) (lf 1008916274136809526) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 1103475378200330276) (lf 121509793800333) (lf 121509793800333)) (node (lf 991351) (lf 130854232637534) (lf 991351) (lf 991351)) (lf 136347495596056)) (node (node (lf 3557187603) (lf 8486484164185122619456) (lf 3557187603) (lf 3557187603)) (node (lf 5973286937) (lf 1130534360165761072) (lf 5973286937) (lf 5973286937)) (lf 17248821441) (lf 15033172020))) (node (node (node (lf 81000834017453136398098442) (lf 981879282806980652) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1613893) (lf 8634112174264247173210) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8560262102494514708488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 196619)) (node (node (lf 119859250946194) (lf 1008916274136809524) (lf 119859250946194) (lf 119859250946194)) (node (lf 128107132035269) (lf 137998105296908) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 828753601907441700) (lf 15906676941) (lf 15906676941)) (lf 1144040757645852683)) (node (node (lf 10994736873683535806474) (lf 136347495596086) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (lf 8121024600) (lf 123155772080156)) (node (node (lf 1573049) (lf 9371864833728054919240) (lf 1573049) (lf 1573049)) (node (lf 1794139) (lf 1130514569895690302) (lf 1794139) (lf 1794139)) (lf 3195149) (lf 16643981366))))) (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (node (lf 16644571321) (lf 1117002666804412488) (lf 16644571321) (lf 16644571321)) (node (lf 51683154083866) (lf 1130534361105285182) (lf 51683154083866) (lf 51683154083866)) (lf 3244303)) (node (node (lf 112161729912964) (lf 900814488306368556) (lf 112161729912964) (lf 112161729912964)) (node (lf 55530505183301) (lf 8634103170363527299168) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103)) (lf 85767544340491)) (node (node (lf 15944663597068) (lf 981896874993221684) (lf 15944663597068) (lf 15944663597068)) (node (lf 128107668971721) (lf 1103473178103300116) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960551) (lf 828755801064947750) (lf 7449960551) (lf 7449960551)) (lf 1144000075715018776)) (node (node (lf 12550758563) (lf 1117012562409111606) (lf 12550758563) (lf 12550758563)) (node (lf 6510223437) (lf 1130511269750145062) (lf 6510223437) (lf 6510223437)) (lf 136904835801273) (lf 8633850931400998748188))) (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (node (lf 12953559213) (lf 9371999941716876279880) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1103509465343000646) (lf 8523620447) (lf 8523620447)) (lf 3260711)) (node (node (lf 1812127763) (lf 9150485875051465343020) (lf 1812127763) (lf 1812127763)) (node (lf 1026930679425286276) (lf 1103472077786349576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 972878683977744396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1026915279751708683)) (node (node (lf 15101075613) (lf 1117012562409111604) (lf 15101075613) (lf 15101075613)) (node (lf 120410282221763) (lf 1130534358286712852) (lf 120410282221763) (lf 120410282221763)) (node (lf 6979977264) (lf 1044936280431722544) (lf 6979977264) (lf 6979977264)) (lf 900814488306286616)) (node (node (lf 130303739076749) (lf 8486403096093294919738) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1130500274902138922) (lf 14698569923) (lf 14698569923)) (lf 2105533) (lf 8634085118581622439964))) (node (node (node (lf 13221666949) (lf 16643981396) (lf 13221666949) (lf 13221666949)) (node (lf 532542) (lf 9150621000632472748108) (lf 532542) (lf 532542)) (node (lf 17248821457) (lf 134705744511070) (lf 17248821457) (lf 17248821457)) (lf 3227973)) (node (node (lf 83418980732527781374738436) (lf 8486511174787770613804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 48933703852103) (lf 1130514566271811592) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608659657) (lf 101165002637332) (lf 128108608659657) (lf 128108608659657)) (lf 981890277923356679)) (node (node (lf 15235113123) (lf 1053944574500094006) (lf 15235113123) (lf 15235113123)) (node (lf 42336164282380) (lf 1130496975293464602) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023603) (lf 936857586492899398) (lf 2023603) (lf 2023603)) (lf 1053952271081603096)) (node (node (lf 1958079) (lf 8265060184905422045248) (lf 1958079) (lf 1958079)) (node (lf 531476438982475846) (lf 1103490772168654896) (lf 531476438982475846) (lf 531476438982475846)) (lf 69826371108926) (lf 126455380754476))) (node (node (node (lf 1638537) (lf 139653278580836) (lf 1638537) (lf 1638537)) (node (lf 5033730115) (lf 1144039658134208596) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 101164197330952) (lf 57731139018789) (lf 57731139018789)) (lf 3277151)) (node (node (lf 85231410240267290920763402) (lf 1026922976333217844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 114912455614661) (lf 1130494775330652172) (lf 114912455614661) (lf 114912455614661)) (node (lf 58830449360938) (lf 12348801046) (lf 58830449360938) (lf 58830449360938)) (lf 139646433132555)) (node (node (lf 125355869642884) (lf 112155823800374) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854107422429315212) (lf 1130507971080994852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974951) (lf 7969930296323065118788) (lf 974951) (lf 974951)) (lf 1035951066443415576)) (node (node (lf 3557179428) (lf 9371954901322555981888) (lf 3557179428) (lf 3557179428)) (node (lf 66526426865737) (lf 138002266783818) (lf 66526426865737) (lf 66526426865737)) (lf 3227907) (lf 17046683700)))) (node (node (node (node (lf 548883) (lf 112163071557696) (lf 548883) (lf 548883)) (node (lf 32439015923739) (lf 9150566955237920948296) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241050) (lf 1103500669115629636) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162391)) (node (node (lf 647185) (lf 1008900880973873196) (lf 647185) (lf 647185)) (node (lf 46734412128261) (lf 9371999954911015813216) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780391) (lf 7231790286609372577804) (lf 65428391780391) (lf 65428391780391)) (lf 11543085067)) (node (node (lf 86322065875085) (lf 1117004865827602484) (lf 86322065875085) (lf 86322065875085)) (node (lf 8560262142083443769540) (lf 1130500273425743892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438324327) (lf 891813892429758502) (lf 69826438324327) (lf 69826438324327)) (lf 12482723864)) (node (node (lf 26941055131661) (lf 1117015860944044086) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734856) (lf 1130514568285077542) (lf 123159329734856) (lf 123159329734856)) (lf 9187586568371679461560) (lf 1116978477548339228))) (node (node (node (lf 2483134469) (lf 119860458373196) (lf 2483134469) (lf 2483134469)) (node (lf 35738356244535) (lf 1035940071327039564) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 1130517869235929162) (lf 69825364451407) (lf 69825364451407)) (lf 3195179)) (node (node (lf 12013707411) (lf 9150503889449974857772) (lf 12013707411) (lf 12013707411)) (node (lf 6912811079) (lf 1130496974085505032) (lf 6912811079) (lf 6912811079)) (node (lf 9076870067985174806694) (lf 7305604288900155785236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 5637570571)) (node (node (lf 15033958556) (lf 1117015860944044084) (lf 15033958556) (lf 15033958556)) (node (lf 119860459299010) (lf 138000118136854) (lf 119860459299010) (lf 119860459299010)) (node (lf 811091) (lf 8781623053369664536624) (lf 811091) (lf 811091)) (lf 125351036878872)) (node (node (lf 8707709976289488486540) (lf 8634058113476532584506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48384216547396) (lf 1130512369530224682) (lf 48384216547396) (lf 48384216547396)) (lf 1941725) (lf 9150638988642703196188))) (node (node (node (lf 319495) (lf 126458467762266) (lf 319495) (lf 319495)) (node (lf 12953575601) (lf 9372062994310682837068) (lf 12953575601) (lf 12953575601)) (node (lf 7181475939) (lf 1130534363923857512) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 85771907383428) (lf 9371981911925203976236) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933166964745) (lf 1130522262853320712) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 7674755343157132083220) (lf 136355080093924) (lf 136355080093924)) (lf 1008916274136809483)) (node (node (lf 29140078338053) (lf 105558753935414) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912724082829) (lf 1130512368456482842) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 972891881070067792) (lf 1728691) (lf 1728691)) (lf 1008918473160097816)) (node (node (lf 3288702993) (lf 981890277923520576) (lf 3288702993) (lf 3288702993)) (node (lf 5973385289) (lf 1103496269726875696) (lf 5973385289) (lf 5973385289)) (lf 1153061709118619838) (lf 442420))) (node (node (node (lf 614411) (lf 136355146301546) (lf 614411) (lf 614411)) (node (lf 6644392003) (lf 1144042956669141076) (lf 6644392003) (lf 6644392003)) (node (lf 57181383196708) (lf 7969876220142187741192) (lf 57181383196708) (lf 57181383196708)) (lf 3285391)) (node (node (lf 102814874558611) (lf 981890277923356724) (lf 102814874558611) (lf 102814874558611)) (node (lf 119311039013063) (lf 134702523580428) (lf 119311039013063) (lf 119311039013063)) (node (lf 9224444023324234498250) (lf 972885277557686294) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1026943867054456843)) (node (node (lf 1324114369164140550) (lf 1053954470104891446) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 6376005711) (lf 1103496268921569316) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 8560226107782356140102) (lf 16712130791) (lf 16712130791)) (lf 1144039658134208536)) (node (node (lf 34638307680295) (lf 9372062987713613070400) (lf 34638307680295) (lf 34638307680295)) (node (lf 103972048137830297449857048) (lf 134705745166440) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3178761) (lf 13690830902)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (node (lf 105015911211163) (lf 9150593976835685220424) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 1103512763743715396) (lf 14832853149) (lf 14832853149)) (lf 3162395)) (node (node (lf 3288473613) (lf 8633913990591875072044) (lf 3288473613) (lf 3288473613)) (node (lf 97926681115943860034904068) (lf 9371999958209550696550) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726957799) (lf 7969660049559096819724) (lf 135805726957799) (lf 135805726957799)) (lf 16643981323)) (node (node (lf 14832345229) (lf 125351037141044) (lf 14832345229) (lf 14832345229)) (node (lf 1663051) (lf 1103490770289606676) (lf 1663051) (lf 1663051)) (node (lf 139654017663206) (lf 101166210596902) (lf 139654017663206) (lf 139654017663206)) (lf 688152)) (node (node (lf 26391299309580) (lf 1144039658134208566) (lf 26391299309580) (lf 26391299309580)) (node (lf 15034097864) (lf 1130522264866586662) (lf 15034097864) (lf 15034097864)) (lf 2056411) (lf 8633941003393546321948))) (node (node (node (lf 9463472261) (lf 128656551526476) (lf 9463472261) (lf 9463472261)) (node (lf 11732696719620923932702) (lf 8265123241897275113548) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 53332690018385) (lf 1103512764146368586) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 1220629) (lf 1053936877918912556) (lf 1220629) (lf 1220629)) (node (lf 126457260597442) (lf 138001058430984) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121032807) (lf 828753600833699860) (lf 8121032807) (lf 8121032807)) (lf 109955995058187)) (node (node (lf 2886000675) (lf 1053968763756265524) (lf 2886000675) (lf 2886000675)) (node (lf 128657491845314) (lf 138001997414422) (lf 128657491845314) (lf 128657491845314)) (node (lf 2023669) (lf 972881985465417790) (lf 2023669) (lf 2023669)) (lf 139646432870424)) (node (node (lf 1450151) (lf 9371999934020294885434) (lf 1450151) (lf 1450151)) (node (lf 6376071239) (lf 138000118562858) (lf 6376071239) (lf 6376071239)) (lf 2089087) (lf 102266124582956))) (node (node (node (lf 9739988966106397196292) (lf 125359358771296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953559217) (lf 1117012562409111636) (lf 12953559217) (lf 12953559217)) (node (lf 7181459491) (lf 972852292208476168) (lf 7181459491) (lf 7181459491)) (lf 3195211)) (node (node (lf 13745439023113) (lf 109955995058228) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120437257) (lf 1130531058946473992) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 972867685371379734) (lf 136355080077512) (lf 136355080077512)) (lf 1053954470104891403)) (node (node (lf 10773348923200854310916) (lf 918844280247222326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323589) (lf 1130534358689366042) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 118759604600920) (lf 2023543) (lf 2023543)) (lf 125351037141016)) (node (node (lf 1466419) (lf 1116998268757901376) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 138000521216048) (lf 8120967257) (lf 8120967257)) (lf 17249067201) (lf 13690830900))) (node (node (node (lf 80999653353768227677749252) (lf 837764092583641132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 14161600707) (lf 9371954915616207143002) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 8560181037701221892104) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3219847)) (node (node (lf 119857237680274) (lf 918844280247222324) (lf 119857237680274) (lf 119857237680274)) (node (lf 119310502125705) (lf 1130514566540247052) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726117) (lf 1044953867785797654) (lf 15906726117) (lf 15906726117)) (lf 1053967664244621323)) (node (node (lf 1400875) (lf 123151745450038) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1103512761596231716) (lf 7449731147) (lf 7449731147)) (node (lf 66528373178456) (lf 1071971067906211920) (lf 66528373178456) (lf 66528373178456)) (lf 94568469331996)) (node (node (lf 65425170161687) (lf 8486421118188385828936) (lf 65425170161687) (lf 65425170161687)) (node (lf 16644833497) (lf 1130511271360757822) (lf 16644833497) (lf 16644833497)) (lf 3293449) (lf 15301640246)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (node (lf 9224218816401005428890) (lf 8634112164368642523208) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338139) (lf 1130517868967493702) (lf 6510338139) (lf 6510338139)) (lf 3195173)) (node (node (lf 5436219409) (lf 7527172396562072010796) (lf 5436219409) (lf 5436219409)) (node (lf 125907840311429) (lf 1130480481410842632) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 972854491231731724) (lf 131407143526599) (lf 131407143526599)) (lf 864785690750451723)) (node (node (lf 6375596059) (lf 139646433132596) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 137998642167828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047094321) (lf 855785096081817648) (lf 7047094321) (lf 7047094321)) (lf 15435874328)) (node (node (lf 95119232770189) (lf 1144042956669141046) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1130531060959739942) (lf 5704933395) (lf 5704933395)) (lf 2056413) (lf 1035913683047972892))) (node (node (node (lf 10000375941) (lf 15033172052) (lf 10000375941) (lf 10000375941)) (node (lf 17114325179) (lf 9371927886321861476428) (lf 17114325179) (lf 17114325179)) (node (lf 6510280784) (lf 1103512764549021776) (lf 6510280784) (lf 6510280784)) (lf 3277119)) (node (node (lf 46731190542357) (lf 8486484153190006341676) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120453701) (lf 1130511267736879112) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 882806691967041556) (lf 7047258185) (lf 7047258185)) (lf 102260219002891)) (node (node (lf 6644129827) (lf 1144050653250650164) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 134705744510998) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 936856486981271620) (lf 2007219) (lf 2007219)) (lf 139646432886808)) (node (node (lf 1564843) (lf 8633977051981774651456) (lf 1564843) (lf 1564843)) (node (lf 5973270551) (lf 134702523875376) (lf 5973270551) (lf 5973270551)) (lf 69826438225983) (lf 11543412780))) (node (node (node (lf 9740205143287027277830) (lf 139653010145376) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 17248559281) (lf 1053965465221333076) (lf 17248559281) (lf 17248559281)) (node (lf 15369789603) (lf 882806691161735176) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 48380189523988) (lf 126450682740788) (lf 48380189523988) (lf 48380189523988)) (node (lf 57730333810761) (lf 1130484879725854732) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 972874282441244694) (lf 61030076604459) (lf 61030076604459)) (lf 123151745449995)) (node (node (lf 125355869642914) (lf 1035937872303685686) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 1130496975964553252) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 1071984267011932264) (lf 8121147447) (lf 8121147447)) (lf 139646433132568)) (node (node (lf 3959873587) (lf 8634058116775067467840) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 138001461477438) (lf 8120901657) (lf 8120901657)) (lf 1157564758855778496) (lf 15301640244))) (node (node (node (lf 112710479093893) (lf 1008900880973856812) (lf 112710479093893) (lf 112710479093893)) (node (lf 42336097181763) (lf 9371981937213971415130) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074085041038983332) (lf 666609712141336588) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 5637341195)) (node (node (lf 1286173) (lf 1053952271081603124) (lf 1286173) (lf 1286173)) (node (lf 114912455598217) (lf 1103509461450686476) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676909) (lf 828759099465662500) (lf 15906676909) (lf 15906676909)) (lf 10469212184)) (node (node (lf 10994736881380117200906) (lf 139646433132598) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 1130500274633703462) (lf 1712209) (lf 1712209)) (lf 141303956300009) (lf 125354795368476)) (node (node (lf 16644571321) (lf 981894675970031688) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 1130517868430622782) (lf 52232909905947) (lf 52232909905947)) (lf 3244301) (lf 17046683702))))) (node (node (node (node (node (lf 548869) (lf 126456320278586) (lf 548869) (lf 548869)) (node (lf 1531963) (lf 1144024264971288648) (lf 1531963) (lf 1531963)) (node (lf 51683154018330) (lf 1103490773510832196) (lf 51683154018330) (lf 51683154018330)) (lf 3260687)) (node (node (lf 112161730035853) (lf 918828887084285996) (lf 112161730035853) (lf 112161730035853)) (node (lf 42336097181701) (lf 8634112177562782056544) (lf 42336097181701) (lf 42336097181701)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (lf 1008892084880637963)) (node (node (lf 10537361557) (lf 1008918473160097844) (lf 10537361557) (lf 10537361557)) (node (lf 119311039013001) (lf 1130494775867523092) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523735147) (lf 828759099599880230) (lf 8523735147) (lf 8523735147)) (lf 11543085080)) (node (node (lf 1053944578930204834) (lf 1144034160575987766) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6510223433) (lf 1103490771497566246) (lf 6510223433) (lf 6510223433)) (lf 9445854497302812360920) (lf 9150359765465805717532))) (node (node (node (lf 2483101701) (lf 128656283091016) (lf 2483101701) (lf 2483101701)) (node (lf 12953559197) (lf 9372062992111659581512) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701903) (lf 1103512763877933126) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)) (node (node (lf 3422773267) (lf 9371846803936382615596) (lf 3422773267) (lf 3422773267)) (node (lf 1026932878448541828) (lf 1130493675550572552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 1044936278015803404) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1053936877918584843)) (node (node (lf 1573020) (lf 1144034160575987764) (lf 1573020) (lf 1573020)) (node (lf 129206375243971) (lf 137999044263958) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 1071957878195994672) (lf 974947) (lf 974947)) (lf 918828887084204056)) (node (node (lf 6936768500368374268044) (lf 8043699252721969889338) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 134702523826218) (lf 14698569875) (lf 14698569875)) (lf 2007277) (lf 8634103132980131954716))) (node (node (node (lf 13221798021) (lf 17046683732) (lf 13221798021) (lf 13221798021)) (node (lf 532528) (lf 9371981929517390020684) (lf 532528) (lf 532528)) (node (lf 1153045214430691536) (lf 138004279394398) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3260741)) (node (node (lf 85771907383428) (lf 8634085127377715462188) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729796874311) (lf 1103496267042521096) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1044936278552674324) (lf 136904835915977) (lf 136904835915977)) (lf 1026926274868150283)) (node (node (lf 1351717) (lf 1116994970222805046) (lf 1351717) (lf 1351717)) (node (lf 43985633050636) (lf 1130500273828397082) (lf 43985633050636) (lf 43985633050636)) (node (lf 2056419) (lf 972886383511928902) (lf 2056419) (lf 2056419)) (lf 1117002666804314136)) (node (node (lf 1071961176731369638) (lf 8486421113790339317824) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 531476438982475798) (lf 1130512369932877872) (lf 531476438982475798) (lf 531476438982475798)) (lf 141304358953151) (lf 128654404042796))) (node (node (node (lf 106507) (lf 128658296356966) (lf 106507) (lf 106507)) (node (lf 5033746499) (lf 1053968763756265556) (lf 5033746499) (lf 5033746499)) (node (lf 57181383442500) (lf 1044936277747367944) (lf 57181383442500) (lf 57181383442500)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 900825483422728244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119310502125765) (lf 1130496974353940492) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407546245323) (lf 127555697704982) (lf 131407546245323) (lf 131407546245323)) (lf 1008926169741606923)) (node (node (lf 1368103) (lf 981896874993221686) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 1103489671851704356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798647) (lf 8560226106682844512324) (lf 7986798647) (lf 7986798647)) (lf 1053965465221333016)) (node (node (lf 3557179412) (lf 8634112159970596012096) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865689) (lf 134704134553680) (lf 66526426865689) (lf 66526426865689)) (lf 3252619) (lf 12482723894)))) (node (node (node (node (lf 548899) (lf 12885590080) (lf 548899) (lf 548899)) (node (lf 34088820293674) (lf 9371927884122838220872) (lf 34088820293674) (lf 34088820293674)) (node (lf 1126020867820175514) (lf 134703328510020) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227927)) (node (node (lf 647199) (lf 1053936877918666796) (lf 647199) (lf 647199)) (node (lf 97926090784102505085681668) (lf 9372063005305799114848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231)) (lf 425995)) (node (node (lf 10537312397) (lf 1144026463994478644) (lf 10537312397) (lf 10537312397)) (node (lf 7969930299079227113608) (lf 134702523645972) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503584176538450182222) (lf 909828290939273254) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 12885426200)) (node (node (lf 24741897609229) (lf 1144037459110920246) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329734856) (lf 1103496269055787046) (lf 123159329734856) (lf 123159329734856)) (lf 9445854496202495295672) (lf 1144000075715215388))) (node (node (node (lf 4630618117) (lf 123158993305676) (lf 4630618117) (lf 4630618117)) (node (lf 69823350956091) (lf 1053954470104957004) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 138002266046538) (lf 69825364451359) (lf 69825364451359)) (lf 3244331)) (node (node (lf 14161191059) (lf 9371864818334892130348) (lf 14161191059) (lf 14161191059)) (node (lf 98531217785703672605851654) (lf 1103478674856214536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 6272631656766815633428) (lf 1908841) (lf 1908841)) (lf 119852807651339)) (node (node (lf 1335331) (lf 1144037459110920244) (lf 1335331) (lf 1335331)) (node (lf 128656552321218) (lf 138000520839190) (lf 128656552321218) (lf 128656552321218)) (node (lf 811059) (lf 882809992917844030) (lf 811059) (lf 811059)) (lf 126450682724376)) (node (node (lf 8707709974640019669132) (lf 9371927876426256826426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48384216547348) (lf 1130514568553513002) (lf 48384216547348) (lf 48384216547348)) (lf 1941693) (lf 9371999917527620468764))) (node (node (node (lf 581639) (lf 128657491050586) (lf 581639) (lf 581639)) (node (lf 17248559295) (lf 1008926169741606996) (lf 17248559295) (lf 17248559295)) (node (lf 6778806339) (lf 5460866824533992112136) (lf 6778806339) (lf 6778806339)) (lf 3293511)) (node (node (lf 10470203524) (lf 9150638997438796218412) (lf 10470203524) (lf 10470203524)) (node (lf 57729259986953) (lf 134699301978120) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 909811792090447894) (lf 128108541542600) (lf 128108541542600)) (lf 1117002666804314119)) (node (node (lf 55528894341157) (lf 981890277923356726) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849541) (lf 1130514567479771162) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 114361558089808) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1053954470104891416)) (node (node (lf 1369129474381414416) (lf 1008911876090396736) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8120901717) (lf 1130517867491098672) (lf 8120901717) (lf 8120901717)) (lf 1153061709118554302) (lf 12482723892))) (node (node (node (lf 1155085) (lf 139653681234026) (lf 1155085) (lf 1155085)) (node (lf 13356277955) (lf 1144050653250650196) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 8560172030501967134728) (lf 128108474425541) (lf 128108474425541)) (lf 3309935)) (node (node (lf 120407060603027) (lf 1008911876090232884) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107132035271) (lf 1130507969470382092) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234498218) (lf 972886377069330454) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1053965465221333003)) (node (node (lf 10847144912192639614982) (lf 1117004865827602486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449747535) (lf 1103500666968145956) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 8560262136579375169606) (lf 17114783975) (lf 17114783975)) (lf 1144040757645852696)) (node (node (lf 34638307680279) (lf 918844280784126024) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930377) (lf 134706147819630) (lf 136904298930377) (lf 136904298930377)) (lf 3211529) (lf 688182)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (node (lf 9224227824150620029098) (lf 9371954905720602493000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037)) (lf 3195163)) (node (node (lf 5435957261) (lf 9371783753541599313964) (lf 5435957261) (lf 5435957261)) (node (lf 125907840311491) (lf 9372063008604333998182) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 666609716973174796) (lf 131407277777095) (lf 131407277777095)) (lf 94561490010123)) (node (node (lf 8117414155484147122316) (lf 126450682986548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979623499) (lf 1130512368053829652) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449944145) (lf 1044936279760633894) (lf 7449944145) (lf 7449944145)) (lf 14630469656)) (node (node (lf 24741830492172) (lf 1053968763756265526) (lf 24741830492172) (lf 24741830492172)) (node (lf 696403) (lf 134701315244070) (lf 696403) (lf 696403)) (lf 2056379) (lf 8633977032190565351452))) (node (node (node (lf 10000343173) (lf 136353133035596) (lf 10000343173) (lf 10000343173)) (node (lf 11732696719070832541726) (lf 8486484170782192386124) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332622901328) (lf 1130534361910591562) (lf 53332622901328) (lf 53332622901328)) (lf 3244337)) (node (node (lf 29139004465171) (lf 1116987273641623596) (lf 29139004465171) (lf 29139004465171)) (node (lf 15436677319) (lf 1103486371437723656) (lf 15436677319) (lf 15436677319)) (node (lf 7047274569) (lf 6494019607249497178132) (lf 7047274569) (lf 7047274569)) (lf 5637586955)) (node (node (lf 3422871587) (lf 1144040757645852724) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 138002265882646) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 1044939579503476798) (lf 2056437) (lf 2056437)) (lf 5637586968)) (node (node (lf 1564849) (lf 9372062984415078187066) (lf 1564849) (lf 1564849)) (node (lf 7986733145) (lf 1103509463463952426) (lf 7986733145) (lf 7986733145)) (lf 69826975227999) (lf 105564659515436))) (node (node (node (lf 79791760533807327459983364) (lf 126458870415456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953526449) (lf 1144034160575987796) (lf 12953526449) (lf 12953526449)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 48929945346069) (lf 112155286749236) (lf 48929945346069) (lf 48929945346069)) (node (lf 57730333745221) (lf 1103512759717183496) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 101166210138134) (lf 1925227) (lf 1925227)) (lf 1144026463994478603)) (node (node (lf 125905692565667) (lf 109956800512054) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 1103473179177041956) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 1071975470918910040) (lf 8523817079) (lf 8523817079)) (lf 126450682986520)) (node (node (lf 3691421747) (lf 1144019866924777536) (lf 3691421747) (lf 3691421747)) (node (lf 6510288921) (lf 1103509463866605616) (lf 6510288921) (lf 6510288921)) (lf 17249018081) (lf 688180))) (node (node (node (lf 81000833945388945089052676) (lf 900814488306352172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235342531) (lf 8634103167064992415834) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229092) (lf 7969930263337716285448) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 85763786211339)) (node (node (lf 119859250954395) (lf 109956800512052) (lf 119859250954395) (lf 119859250954395)) (node (lf 128106595147913) (lf 1103496267310956556) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 828753601236353050) (lf 15906726093) (lf 15906726093)) (lf 1144039658134208523)) (node (node (lf 58827831877675) (lf 126450682986550) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1130534359360454692) (lf 6375989319) (lf 6375989319)) (node (lf 8121139304) (lf 1071975465952723032) (lf 8121139304) (lf 8121139304)) (lf 10469408796)) (node (node (lf 531458844581576726) (lf 8633995070778330677320) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 16644776136) (lf 1103490773108179006) (lf 16644776136) (lf 16644776136)) (lf 3326217) (lf 15435874358)))) (node (node (node (node (lf 106663500726404) (lf 112163608428616) (lf 106663500726404) (lf 106663500726404)) (node (lf 12953559227) (lf 9150620998433449492552) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 1103500669249847366) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 1204243) (lf 900814489111822380) (lf 1204243) (lf 1204243)) (node (lf 1026932878649893058) (lf 1130484879457419272) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805726941383) (lf 828753600296828940) (lf 135805726941383) (lf 135805726941383)) (lf 918828887084204043)) (node (node (lf 4228112407) (lf 1008926169741606964) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 1103509461987557396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7382827088) (lf 882806693846089776) (lf 7382827088) (lf 7382827088)) (lf 15704342552)) (node (node (lf 130303739125901) (lf 1144050653250650166) (lf 130303739125901) (lf 130303739125901)) (node (lf 745555) (lf 1103512761730449446) (lf 745555) (lf 745555)) (lf 2056381) (lf 1053928081825890332))) (node (node (node (lf 11074117765) (lf 15301640276) (lf 11074117765) (lf 11074117765)) (node (lf 139650863194298) (lf 8634085144969901506636) (lf 139650863194298) (lf 139650863194298)) (node (lf 15101305049) (lf 1130534362313244752) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 46732801155093) (lf 8634058105779951190060) (lf 46732801155093) (lf 46732801155093)) (node (lf 48933166964805) (lf 1103490769484300296) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 891813891221798932) (lf 8121032777) (lf 8121032777)) (lf 1026922976333217803)) (node (node (lf 11208532131) (lf 900822184887795766) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 138004682096662) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 972885284000301124) (lf 2056439) (lf 2056439)) (lf 1116994970222805016)) (node (node (lf 1958059) (lf 9371846814931498893376) (lf 1958059) (lf 1958059)) (node (lf 6376022087) (lf 1130507971886301232) (lf 6376022087) (lf 6376022087)) (lf 69826908110942) (lf 119858310889516))) (node (node (node (lf 1122436) (lf 126459138850916) (lf 1122436) (lf 1122436)) (node (lf 9445602264933595545776) (lf 1117015860944044116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772475619) (lf 891813890416492552) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 1269787) (lf 128649974431796) (lf 1269787) (lf 1269787)) (node (lf 48933703852041) (lf 137998104707084) (lf 48933703852041) (lf 48933703852041)) (node (lf 60480320979018) (lf 104465953177622) (lf 60480320979018) (lf 60480320979018)) (lf 128649974677515)) (node (node (lf 1026915284114751620) (lf 1053952271081603126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 1103478676735262756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800679) (lf 7674737355146901635140) (lf 8523800679) (lf 8523800679)) (lf 1008926169741606936)) (node (node (lf 12550824099) (lf 9371927879724791709760) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 134703329247300) (lf 53332287332425) (lf 53332287332425)) (lf 3162371) (lf 15435874356))) (node (node (node (lf 112711552966797) (lf 1026915279751774252) (lf 112711552966797) (lf 112711552966797)) (node (lf 46734412128323) (lf 9150639022727563657306) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (lf 119852807421963)) (node (node (lf 15944730714125) (lf 1117002666804314164) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107668906181) (lf 1103512759985618956) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906480301) (lf 7969786163542802956324) (lf 15906480301) (lf 15906480301)) (lf 1026906483658555416)) (node (node (lf 12550774955) (lf 1008926169741606966) (lf 12550774955) (lf 12550774955)) (node (lf 6510223439) (lf 138001058676774) (lf 6510223439) (lf 6510223439)) (lf 136905775456473) (lf 126454307012636)) (node (node (lf 16644571321) (lf 1008916274136907848) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 138001460740158) (lf 52232909840411) (lf 52232909840411)) (lf 3326221) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p22738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a46f6c09b059237b2758c6050be20162757c44307293ab662483c3167d3aae57d8de118713a2e5ff8bfd15de0ffc7454ea9976a2b9c5d883ff1bc22eba753cb3f180a029410580ea9d4b0c6c1914e7b8b7a39ea09dc20b0b22164c2cb84dd080226d40be85b902753a8e59d83ff166d3a8615d82b09d3f19c42f24dcb8b2a164c6e54e978b2a164c5fc8bff18e60ffc5fd4e5f9bee0ffc5da4e019c0216542c885971d2e26bc07580a51cbd3a5e1058e969d3b0cdc19843c1878214ca74dc2c300b13a661e18b369c9339647248b54864713741914e97965a3a561e18bb4827b17c432f413b827a04ec299431b8416003400780eb063605f2749cb2f07862f52748c2cf1c3f012470f41f58316225a0f7c1f503de14ca747cc73185d17ae2f58c2906e230da746c60101213a2e6f08bfa9d1338045a28e87826a09b2707c5950b260dcc1bb8e0e9d0b16542c9837306ee2fec73ccc7317f138467088c2e84d7123c73c420d89ba26b45408323041a16dc1354e838b2a16442c985970b7a082c4d78237136a0ffc1fe84db171a07cc0f685329bb713744d6426d9bb605aa135c26b04da14ca740c22f0fcd39fe22182ed072939de2ca85910b2e39dc1168231135d26862ca85910b2e253c4ef8233134139f6024805c9cf7137461740f98046009457280f9160d391e2ca85931c8d39e616182ae8c1b012470686670c4e05a400580050c19383602485f50c2638326e6c37b1b993816702816c9cef16542c88597130e08bc4a046098c1205e4318c6670c61191633886449ceb05040d6465183662de231fc63f0ca1380e70180909ce700fc0ce8e718282056a6f5c20b012237ac0724e6f974a082c5df4e6d8be217f2735c06b02f139a62cf859b0cc306c40d7c1b3035d17fe330863f0bfd399e13782b09ccb010c0654e6385de0ada6e2c5571b8939860db8b469cbf2cec2de8b3e9cbb155c2bb4e5b8c12024272cc5930b2e20242c8886f1cb208cc3fc4e598b261654427859110de395e2b0842b0b8539560ec81e69ca705f431786710c46394670a8e4f88fe1452726c561084a170a725cbfb06ea3012086c5930b2e061c00c8dc681f316542cb80ab021a03e2724cb4509ba2d3a6cecd9d154510be071842f16a5391e1bb83731c752d760e28b5c9c7f092c0934dfb83b207925aecb5d02ca164c71f462b8ce618aa5aec5910f952b8e5ae8ae315cd37de2ca8593175e31cc5d645e7809a024430285e70c46164c2c88e151bee11fc6fc8dfa95e716542c9833115e60cdc01180769c8b19c43114e4381aa034a720c099012a2a7271fc5070f8d2d760c8818d16b917c633885f09c7b16542c98ac518e62b02719c04d1c6538ee5c68c73171138e61e18b989c6f110c0954dff813202546ff8de115392bce2ca859318e60cc4579834d18392b8e0c58ae29c6b00dc0304e33804a0152718cb8d091e3062717c6750bf538b62ca859316862d3c2478c73169938ae2828a809c5300fc0404e278cea18b2702ce050c4538960268e149c07180433985f89363165c2c985911366141c4d8464f8b3e167401a8037022d17ae1ba83791831178630f86270bc217ac2f6864f1c05388e2f38e218c0a024270fc0910c0218142f085e70bda1934701ce0300b1387604882af0c0a386e338864c9c33189c333864e9c2f37645f54e15826a05aa6f0c5950b263782709cbcb18e62f1a708cc731845383e5a68c73169d383602a800301a5382e03a81cf0bf6382633a86349c0f141c3914e058ce2181231cc5eb0c71380e00382ae9c0301a40358b449bff027404c8ac89b9f043c6e74dfd80aa37460488dd10bd9186e336861a9bf7142c4374df98b2e16440bb880b0a1a201a124c5970b22092411f4df7809a165c2c88dd3048208fa6f2cde50c3d37d60848de89be719cc30f4df1836e37be2cf859b037a06b2324c6730c9137b61b5804f023a024430085e10cb610741c44deb8c2e19d43014de98b2e165407b4de78c2219b4312460d81a601543068de58ce617b26f1c337063937861a683309bbf17ac3134ddd806a017a6edc627012217ac30441659bb22fc20aec15d002a05926ecc5970b22375e125823e9bab04d40b44dd3839e02443198dd18ce618026e7c03d010137362ca859306ee0dcc6e5cc2918e630da6e4c55f0b81371e2cb859501f537161f484bf0ae912e62ac84b90ae915962b282ad0789370e2b185c283ef03440fb4dc18b2215ac2e543c78ad20f5c06883c69b1f151c29c8d8e9b7f17442c44dbd879a36ee1cb83ac9b73004c00d82a08287050c0a0821c9b6f08646dac1bd043936ce11c821898e709cc19a4c7198e231dc1638c728b1f175c2c74c7198ea31e41658c70843b165c10e4db18b2217546d7c2250b6531d616e82c518e936b633686109b570c1c0304da98ada1632066c01b01990c0618080609b4f105c1b34da58612018a6d1c5510b1d36862a8856b0b15367e2c885930b2e26d2222c30300c5110622284410b65367656283ff15a1364e1388d929b370b946ccc26f0565365e17882b29b2b0bf40304d9386920cb26c8c41b045216ca6c7c2271b1b106c2d94d8b862e100a6c4c31709c515262a4853b09fe361e20b85b29b0b0c5c2044d838aba15e2295c5790a5607926c0c1cb0a4935fe20e8d7d873e100a6bdc1cb032535e61c183871481) (ReplayFast.packedGroup 6 0xb246088d93187104de11a807b189201a4617813701322f540db8bff03662ed426e820b036a16442c98597136a02645ea81b3176a31245cc813502fa18bc33886230a16012470a4137846a01ec6248c2f06ea04dc5ff81bd176a137409c81c1173104e611a807b189206f45da806901be16442c98597036e2f5443785e7085e202209bc23500f631241ba80690092046c04886030cea18b409b81bb02762ed209bc23500f631241ba80690236012404886030cea18b45cc8137176a1374105813502f904de03d8b99046a31241ba80690236012404886070cda18f420081b317aa146c28c8c39188e04dc61182ef07220cdc09c81ef046e367c0f981ed04d7136429941ef86ea024430186750caa141c285831f001e09b209cc06902360824741848d091214ca09bc37500d2046c04886050ce2188c247826d02da04dc09c815f8ad214ca03dc07b04d6057c0f780930136070474541ef80f608d40f7826b02be09a46e6811d00d201242ca85930122180433985f907fa07045df851b07823a2a1fec1b504d50f060c68e9d09b509ae03d81ef02be09ac04c809301363a2c0db83c084d708d40f7807b02be09a42ca8593066a09c41308c731b9a0474034804901221814338864d04d606dc1fe8b85091e1eaa135c23504d2012474b8b8104d62fd23d5cdd916fd0ff61348bf91712179c5e3415f841610ac2c88597101501ee03d815f037607045d4415f846a01ec13481ef1b9a047403485950b26057c0de81b3066a3a5c5c08bbf04e2123c04c8ec517e909a60b28c0482bf397c0f785950b260cc419a833704e23acc743407b83de08d46e6811d00d201242cf85950b36164c1988335066e007400b826104e201ec0dd81b51cbe2eac5d28eb300520b0c04c8ea9012201bc30081ad0ce617e4320807905222b8c231815e80f707bc2ca8593066a00742cb82690366061c03d809901360f067588de1179d01ee0c482350a7e164c2ca81ef18e6151c256833504e20cc41fe8dcd023a01a402485910b2e024430086730bda30b42de83c106fa37843d580690092024430086730bf2164c2ca8331066e0384104807b15e62b942478e82878316742c8859b0b26165c1b3807f136616442c983c0985b01246148c1700523a6a134c1ef0b2a164c1988337046a397c5dd8eb304d2024c75449b381c21eae4da85051365136e011807887831ebc28287aa84d316f411a8dcd00d2047402480910c0a19c432686010ce617e429f85930b2a07bc6398547095a0ff42c885971cbe2de424789b301c208241348ea900463a7403b42699c4609a41e041ef87fe08d46e6811d00d230dc6168baf03de2fec0e081b71bda394a0f7c3ff185a2ebc11a8c3707fa373408e8069009216442c98597041616f44da84db186606d45e580990122181c336863d046e07bc7514c33846a0ffc61b85bd185a2ebc1058b8d186616442cb8948985b08d41ff8c371b9a04740348049037a06ec0d98bfb171a2f2c2de80990122181c336863d185a08dc619c1f11d4530b611a8dcd00d2047402483ff03662f2c04c81bb171a30dc0de8bfb185a0ff41048e8308fe12147188e6318653a0e04886050ce2188c136816d027207cc2994ded81323aea616c23507fe30dc6e6811d00d20124616809b0122181c336863d1d062ebc6f68bfb038206dc729cb8d0bce2f2a6f6c3ff185a30dc6f681b51ca537b61ff8ded186d3a0e6168c370366394e28d8bca9bdb0474741423580d201242ca85931bda08d47298c73037e0cd46118bb504e2304401482c31d7230e46f08afb012606e40e18bd51732063409a817900b23b062f8862e9d7301a4024809b06d607145ff811b1839394e11a8ded00d201242c88593185e06e40e181c5037e2f545cc8bff176a026409a811b1d220c647294e91809216442c98ebe98170da402482671815388e0248c0b85920aba11ac0690b2a16442c9811d07fe06e40e181c5037e302c11a8ba91d2e2fec5df833106920cd404c82611c9e2e1211acc0b06fa06fc0e181b907fe04746f680690b2a164c7488c73066237841a4833504c23a1c75880490b22164c28a847f170a2e2411a8bc6970b01241bb8e2317093ac604c809315d52e16024864d0c460abc1618e1517093a1e1ff811d00d201247548df71756024c01183771d0d3a460df81c3037201245d78bcb171a026411a463b81320ddc2438e90846b04d42c885930a2a11fc0b5826d0c4610b4338862f0c7605e40e582349817070c0dc83ff023a01a42ca85910b263ae47608c7306620cd419b82711c9e302a743c2c3183b3ac40484c0b823a01a47438bcf183a302c04c83771d8b0b0c70f4e87823a01a4024809b06da3acc7438b889d8301242c88593185a2e3404d836d026a3afe727826c9d7306fc1ff8eb89d7706dc5e54eb99d7237da6f6cded038a3afc5ff4ded81c2038c03480491d7637b41be81b9038a06fc7458ba91d0a2efc0498023031a380c03a4ded9d7601a42ce85950b36164c7608331066a0cdc138836700de07147458ded1d2d3b0e0c58b5c9d833aec1ff81c517f53afe10581bf17693aee1058ebb037e397a75ec47f04d93aee10583ff01c2038c03480490b2a164c1bb8eb906fa06fc5d78ea90662024c01183371c0601da75cc3ff0b2a164c75a8331066e3acc75bc1bf17613ad60df8bae9d67)) (q (ReplayFast.packedGroup 6 0x6fc5d4811b0122311c30182bb058619d45d586170caa364c2448eb5046f0c7419b8390826f017475b40a9814e01ec2ca8593046e10bc5ed80a9026e26ce0de8c11174902a60e08b7d01522f6a217c2370456140c217423780ba029c5e7807b00d201245df811b1bb62f6c04886030c0e19d433686170c5a19543328237178e04dc4d981bb1d4a2e924d9cbbf17b6046c03d8bd5086316f421884330b2a16442c98a810a8e14fc1ca850505de129453e4237814e2efc08d80690092376c04886030cea195403d8d9f03762e945ce813a80bb26cc02e41378b2a164c709405d826e2bcc0b2851b00ba029c09b8af302ca08dc60b81bd1749305e2c9859518e62f2c03d8c1189ba213a579c5bb026e2bcc6118af30a3604dc03480490122180433985ed00ba2bcc6088dcb0112016415d82d51cce305a044c0690092024430186750caa185c03d8021000e000c011831d01ce3814580833701fa06240444e0580d2012403d8e771ba5304628d8c2895e7029c09b805d0b2a164c5df8bc717b631cc5e58bd5023601a402480910c0e19b433286030cea195430086730bda01ec2de8431070e0e145794137838a070c2dd80690b22164c09b8b81037e37645d4413780d2012402e80910c0619d432a86170c0219cc2f6807b0b2a16442c98515026e082c60880eb001a002c1c181ef063a38ea09bc59100ba164c28a81bf026e311c24b82e11771376e05380690b22164c5df811b037e070c5d28b7d1bb304d4328c1ef0a290176053807b0b2a151c29f85910b260aac02e865103820594256851b0c5e2df2328c5bb00ba37640dd807b014e19426ecc0a700ba01ec6cf851b1d59367e155853f0a8e12b42ca8591177e2df45ed8bd50b7a123c53e405d838a070c2dd82c900d201246cf80910c02180c30286730cea19c42f686170c4630441058b811baa01740688b329b3f0b240df8c4780d216442c98b791c9e367a602c1bf1749194632882c900d2012404886010c0619cc33a85ed0c2e3014608820b1847146c1344c1180f601a402480eb00060162328c5950b22164c2cb8e6f0ca22f6a602cba50a362eea5cecbbf135e2f6a5bfc20b1005029e0da80a693670dac5bf49ab935626be2ca85910b2e082c2de89ae935716542c9859718462ed46248c730416376c617413b80f601a46248bb5027630bc3d5c267064519464d68507135d18f602280c68b77046c08e8bfe841b381404840a7836e01ec2ca8593014e08340dc8e4b0b7639e2106c0a717fe029c03d8069009216542c885930b2e04740dc82690122180c33a86550b762fe46398bfb036608345d445bb84d22e04054c5950a8e14fc2c88593055618f2053c07b014e16542c981b91b9a31241bc83751d1e3762053c07b0b2a16442cb81b9014e2e645d085bd135e082c32840a7823601a402487ab03720244303866d0cca180c33a86550c0219cc2f6807b0b2a16442c98597014e0aac63980a90b76082c4d68e7b135d16ee1558b85180a046c03d85bd086210cc0d98bb10b760aec1ca45bb886601ec03489b3063a0c6e19b83928153046c03480490122180c33a86550c5a185c03d81ed1b96082c09a831b063a03a40bc833700e603f40c480871601029e03d85950a8e14fc2c88593095a376431786030cea185c08d807b00d216542c88597189207b410589af01d626ac2dd80a9014e122c2994b958b7a29f41da82ad09062e54507830517392fc633a865495e726cc18e47ab80f601a402485950b261eac5bf8af317fe2fe408e8c7317f606e413480910c02180c33986750bda195462382611d4226ca5bfc5950b260db41b48e1095e71eac03d81b91bb2164c2ca8c7300d2046c02480910c0619d432a807b0b22165c5798b7f1822082c4d78bf1023601a403d86030cea185c7534c118c0e19b433286030cea195408d807b00d230440f64b7f857609841584af38b26165463986030cea195430b811b00f601a42c8859716fe385c10589af01d203f45798bf1864630ca579caf317e1385e2ca86070cda199430186750caa046c03d80690b2207b45c285bd0862283c21a81b31bee2ecc18e82e706722eaa6ecc5950a8e14fc2c88593184630a425685bd1c5629f26cfc0490122180433985ed00b200141364c4786461232619c5bd185d30465c285bd08620e0418e8c05836637da5c2c1b317692dfe30086730bda26ca579c257024d26d62de88529367012400380588f5701ec2ca85470a7e16442c982ab037212b43d58809970218bc13447ab83720dac03d806901be012408d80910c0619d430b81b31c0118f6256862f891e29f42838a7a891b06cc5d44489823601ec034800d04ce03ac1058eb4885f071413443fd8b2a164c19a42378a362f1a11ac1b3176107ce16a838883df012475e41ed83662eea09cc1f10c1904de0df8bac80f708d403d8137027204ec70b8bfe827707b4034811b027507b6049809b1d5504ee62485930b2a31cc61183790092024430086730bf204ec5ea851b187237841e08afa8277164c2ca8c731892308c1bc8049012218143388623036a31246118049173204d4247816f03e22cea09cc23500f631242c98595026e31cc611837900d22ed40dd8b99091e04ec0de8bff023604e209dc07b176a02640d98bd4827304e42c9859518e6387c61141398b2616546398c230586) (q (ReplayFast.packedGroup 6 0x2c72c8049164e07c4282820c81d307bc07481bb1cb210c40f68e9509ba3ab20f6c1ed167d17ae5e58ba509ba2f6a074c00d0c7607bc054862f0ca2193415585eb01d23a4c08681890c65194603684308c670aac29f8547095a01247568dd3091e26c4116820c81d318bc32682ab0bd6012431980e9026e01ac09a8e3104d918be155853f0a8e12b40058b551686123c005859116a616f443541ef838600340f746278f6e1ed411787ca83df02a4328864d0b2a165c07d80ab037e01240f78b7901f22cac5838b9900d603547238dfc83df02a431786510c9a16542cb80fb015606fc00d87ab0c4e0ae40f786648c4f2cd432a8b1683df04d4035804908fe07bc70a83730c4e2cec58e866703e2035470647ab96121954596465180162d3c5a1800b037e2d1409a806d168e02642c88593001a2d4c70786508c5f070c317800d015219342ca859701f602ac0df86330df72e34332cb37163219560f880d50c1919366fa8eb08c67099c1b8806d0092024430086030c0a19cc33a86710bda178c311842f0c6618ee71c8b2a8c6716542cb80fb0156027c02481350022009458181f11ba910be2ca859701f602ac5848b2d085e2de2317c00b169e070c054800b168e002c5a181bf168a04d41b8806d013201242c88593001a3afa217c0d51c6502a60058e590b2a164c2cb81b901522d2413480fb003610bc26e848d866a2fea217c48d015306d400585950b26165c054842f18e6184619a8b4d003603ea217c0a9037210bc0d985950b2e03ec055809f1cb2012400681370c0e37dc5c68b37163204d40f880d501a6184433686250a0a05ba303c5950b2e03ec055809f1cb20124036837509ba2de45848b2d01aa07c406986110cda181c0488093091337d45734137801a16542cb80fb0156027c0248bbb18920c8c0358dcd0c2219b43038137012102a629f81b90a8e0aac256800b009216542c88593001a122418a8335003609841388dc716962d545a98e2d05860de42de82af0df6193433886050122024c0548de115c112260dc8e59036603a475684dd08633a646174137812604da217c1b30783002c72440e98a7e151c15584ad176a03ac074432380922cfc592813b174108d608f8b3f166e07b626e8b2c827707c472141379bea2c02075cbbb091e2de2074c59117762de459685bd03e22662054c00b0126026c57c8df516a101ee32485ec801b047c0918b3a801716542c9807b0016026404d800d01523ac45e78de11bda07144d98164815306dc006405d8b2e02a2006c0e900f6002c04c80930136003402e85950b2603ac57782691bc230445fd40eb8b2e165403d8b7f01d301ec0058099001a16542c880e9177e2f6c4da8bd481d3123400681ed00f616542c889b5170901765e78bfd187e08d44d78c38801b06e400580990b2e165403d8c0516fe2efa005c07b001601740e2800b801600347428bfe801b0034105859700f602a62ca8802814f063444940899cee2682006c00b001a3734624837906ea16542c98e10801b002c0df800d1bee0dcc5da400d86ee2ed2005c07b0016003402ec1650b2a16442c988530a0e213a006c1c5001702a403d8069009216542c985bb011206ec04886030cea185c3168655014e04dc02e800b04d22fe46398bfb09ba0c8c190800d001e0cdc073817b01fa06240c6808715dd002e2dd8069041603ac074800b014603f40bc8189031a062c4d5842e80bb04dc053805d0b7601a402480a90122180c33a86550c0219cc2fc807b0b2a164c09d8bfd04d21eac5fd8de107822bba09dc137014e16ec0348049015202240dd80910c0619d432a862d0c2e01ec10580eb01d2002c05180fd02f206240c6818b085e26bc09d442f964a2c045bb8043010104de053805d015202240dd8bbb176204dc5d682370a322ee211bc2ef09360ada09bc08903762ea405385bb00d2012404886030cea185c03d80df1c01029e0e18089846e01742dd8069009204dc04886010ce617b403d85950b2602245fe8bf9170231cc5fd80a71b362fd4014862e814f024430186750caa151c29f847f094a09b41778488811308dc02e85bb00d2012409b80910c0e19b4332807b01122e845c48b9108622e62044c2370b7601a40248137015201ec2ca8591014e10bc23f80890a16214a044c0a900d2012404886010ce617b46e58c29011218be02c81c785760ada053c137014e071a217c0910c0219cc31985930b2e09b40978e77030e06240e742378a7e04dc2a382ab095a01ec2ca85910b26202403d805d026e10bc29f8547055612b42ca8591046e2e845ca8b98846f04dc2dd853f0a8e0aac256807b0b2a16442c9862f00f6017421782ab00d2012404886030cea195430086730bda02a42ca8c2d1892364c31d8c37189a099c17d8236885f14fc2a382ab095a16542c88593172218bc61f41378b7601a42c88593026e10bc6ec8b80885f01a402480910c0619d43168617015201ec10580eb01d2002c07e8179031206340c58e9115c904de09b85bb085e06fc6fb8b79188e0aec03480490122180c33a865500f616442c9851503de12261c8800f1bc510be21780a900f601a402480910c0619d430b862d09122e0410580eb01d2002c07e8179031206340c58ae595ca38a45ac44898c0a19c431180490b22164c728442f80f601a40248595026e) (ReplayFast.packedGroup 6 0x166c135805f16ca06a401b80350c9e00ec0c58b1315de05e45fa405d80ba05b40f780a9011107be2ce85370a7e1664032805f0c9e04b410283ef0b0e0c24223416d80ba00340b6859f0b32097c032805f002a07bc29b85470a7e16641008173098e161c17a84a283df070c006405d80ba07ba0fac00b1b3907be00681bb02da002c5568baf174a167c2ce859b04d6017c0d48037006a193c01d8b0915ce2b8c5d5817986ca03fc19e878282db06d400640e98016095c55a40a7827e0582006c0a7169e01b40748b49168600345a3800b1546167c2c8859b0b2e09ac0f78b41168a06a40c58626801b2d240068b47009a2d4c707800b154609041358b4102f2377457040a781d2029c5fd8bff07fe002c55c826b03de2efc5b2859f0b2a166c5d481a903161efa07cc03900c503ae2008532814f03e4074800b014e2b1461b8c2f0b7a07bc0058ac504d605b2053c0eb0016029c11a8ad103df164c2cb826b04d2017a075c0f901d2046c034800b048203ac5628b8d179630bc135804d1b9a2dac0bc8ddd15e905b65b58bcb0b3e16442cd8597175e06a410581f481d703a407c80a702da03ac6ee800b1b3a2b442de85950b22214a075c59f0b36164c2cb80eb04d606c40f7818682f3064404a8dd282db05e4120811b00d2002c56c8c4904d637340b68ddd160105b65bb8095032205b20bcc00b0b26165c558826b02f209a600a80351cd2061a0bcc00b00be2ac20b6cba1009a374a07cc1bf01d2046c034800b014e2b145c68baf009a04d41058ddd175e2f2c2cf85950b22166c2cb81ad15ea063404a889302f2225c31686750c0602442168c2e814f03a40b680f904d2029c6ee805d80163674105805c814f082c074811b00d2167c2ca859b0b26165c0d680a70646063404a88930d3222541ff83191732024409a8608814f002c2ca85971b3a029c54e426984161654005859f0b36165c5588bd507fe09ac0d48b611126063c57580351b9e36546d58b0d17862f4c1d589a881f3002c5568bb501f204a42218bb307722cb211ac3ff011105b607482351bba167c2ce85950b36165c0d6836302da082c1918269179e30e40c683ff11250c8e2cf859b035a16542cb8aeb15f60ffc4498ae304d700e402f42698b2a165c19d8891134e06341ff8bd482db16542c8859715ce2ed45d883ff02d908d608d806900162aac5648aad1562013404e8369041604d404886030cea185c3168179031206340c58a9d154e00fc6e78a9f0102028c07e80e481d7002c2ca859115562a8456c8d9d15a207c407540e9836603a2104c3970a6507be00a805e83db004474f85fc82db0cec4d38a3d0466259a0b2ce0300f103a600581b91c9203a40b28ab917ba095c07c812682cb16442cb820b02ca2e3459b8c3703e230cc4a44165841616542c9859702ca05b44d681ed09ba07c45d0416d82ca0ffc75181f11731059610585950b26165c4a0894507fe137462440f98c9e017a074c1b91c922ea45d78b79165a2eec0f880e9055616542c88bb51cbe03ae2de898681d32eec2ca85470a7e16442c98597175a12b40758943130226644cb8209080216e413540a997ca0ffc5f5400b815207042ca85930b2e05b409d80a9001603a40de8b4481d303a40058b430b2616540b68c73169a0c5407c808f011602a472c80490a8e14fc0f78165095a38b46fc87c51c2a37bc2f08de105922d420b6c0a9037a16542cb816d01f6004c00c80e9015239640f785eb1bea37bc5ae815b15c50676336860a81f302a40ce81c101f1067611a80a881f306742ca85930b2e04ec0ce80e90b26165463980a9001601245a18b4d01f205941bc848f037a3a220cec0a9038202a40ce8235846a06dc3264235813202a40058e60833b06740548e5903de14240b241ef838a02a20cec0a9037a0674035806d175d067672c80e9015205b40de81c50bd6059402480910c0219cc2f6842f09ba179c5c6416d815206f40e283c081d306dc054c00b0b2a164c2cb80e9169203ec00d848d01d239640548b8103762ea426e81c304d102a60748b33015204845ff40a9815203a40058b33169216542cb80fb01562c4c06a864d1c6617b4339860100da0124048837317fd03a607485930b2a31cc00585970c22164c2ca85970276002c59383c316a504ee07d813780360cd207cc5930b2a31cc00580490b2206fc1fe801b04e2371c5a58b47169a2d0c5a280290586026402c85ed0ce6187c72840e99cb207bc07c81bb046a07bc07c81bb078216542cb80fb0156006c054864d01d2012409b8c19166e2c645d7802501aa01ac09d80911b9a30ba09dc0490c0219cc2f6816c826f07bc07c81bb078216542cb80fb0156006c054864d01d2012403681370276024209bce59037607b402486010ce617b409b84dd175a2c2401280d502db3a8402b41378c0219cc2f68049164a00940ce40f9801a02a40f784310b2a165c07d80ab0c9a1bec0f780a9086204dc07c813b86e60dd462440f9821a01b42ca859701f602ac04f864d0092024430086050ce619c42f6860f064604ec0b680f916562c1c0cec0d500a905b603680490122181433886230c0219cc2fc81891cb2374c2828e7704da05b418b8005026207c403c8b29033a2b7a09dc049165e2c3409d8b7c826f181c09b443180162d545a38b4f168601b41ba800d0132)))) (q (q (ReplayFast.packedGroup 6 0x3b0c28445eb8c1217aa255c4ab05be0b846b744ab9ad60b8c6b644a7895615042534c2989fe01fc1b34c23829e11b260cc00f000a26d2306c56b0c19305e1568cbe953f2a7c03b4c1189fa16ca4d6c263135930166328ce501aa33125ffc5630b7d2ff628585be97f708c46e14bf9882a16ca5fac457095115961cb856497d702fc57d4be5861601922f0c5e102d52f7601a8062922b191432b479b84e20cb23c4c2231b191d561258253042d1cb602282a68dff1cb43aa86ff017e1e6a3aac0bb01821d52396c72d0f1202f448a4bdb8b2e087c2d94bd58ade17225e9c5db1b5d07a629781e8979f0a245e5c44d08cd2f1e29483ae978711a42938576977f2ed429684de9777155c2ba4b9188ae2e425dcc44d09bd2ed620f84029767141422884de976308a427f807f03592ebe1188244975b097c0e485209757140c2904ba98ada2e962ec85889743225c02c4b9d99b6341c0f88d1c973315ac2e64b95817a2d025c8c4c508e92e362b384510a652e2611585ca970b06e412f4b81870a10da5bfc3c908712df605a83b096f30a2c2334b778196045a5b5c14f1bf52d9620d836296c30f842ad857896b3075c05d81e696a7075c0f34b51889a11a25a5c0bf03cd2d261f18b4787320eba0fbc56903ed2d061cb83d1075d2a761b88a9c967f107c2024b3b80820212142c83f10560a144104b378a1a372259ac177041d224613788909667048c7104b2f994e00ac6634b2d87321012235c44d08d52cae0e582429327112c22889929653325406c8c7c964f07ec2c54b2580460cec03b4b1d85be0b546764b199cda01d258bc04708e60582589c5d30b9105e60e781791cd52c36099818b02f52c261bc8483055d2c1e270822b02ea085a581c7e309761f72580c339086d2bee1cb83cb075d2be6225846895e717642d940c9819e004c06442a984e60aca14fc29f002e0aa2577c06700d62b32575c50709c52b9e20a80f108192b9622e801e880f107c2034ae380d201b45534ae18aae15e256fc6110cb92b662a0847a95ab01b403584e295a308842d94acd83960652564c0c102092b161e785789583060c2774abd8306085a55cc1d904212ac6036806715612ad6036806b15552ac61c28342955b01a40338102955711342724aa787321022551c04101052a86198833504e2369a54fce2f0c952a7613382cf136b0abc4d9c07b00b126c62a98160935f00a404c82db00b1117e22f84ec935b00a416182af00f6015a4d5c4ff06c9111601d84449353047c0f880d2815702ac08380f2934f025c017833f00f1268607980f70166102a4a2c5bd0a45134e1838064893f0c14269449d804e016213bc49d093e153a13ac27704ea153a4a0c06b1bd5225e6f2816a912b110c1c6425d83e202843078de701a5095612e82550b65224e17a806291230ba4159425184a216ca404c02305aa0cfc02b88039cda01da3dac4f709e11eae22c84748f07006406541a5867e01da0d1c1a5034616ca37dc14302b506760ce80108d3309bc15c467588fe0ae22d7c1c50b9106ae13182ae834f06ac2d781a68ce713dc2d94671853213ec6c784748cdf09bc152466d9d820162335c11d0c4519a62e88da08ccf075c0f24665806e017a331c095005a064432646558732194e14183ac89a7161426946519c320aba326c0671c150596033816484db0134136420d809a08322f0c04f0bc107ce04d81f28c8712bc638463b8b2e36da26dc06709b518ce16f8c748c5f165c6d940598092016202ac04900a9016e024805a80af012402b40e580d203920b4c04d02d101e6033807882f701ac0bd40e780d2039a157c04f055d01d60338074863f01b418f416f809a05ba0b5c04d02d5034e02580d2863b01b418e432180da0c8203bc06700ed18b61c2834082fb01ac0be45e58ce21792313c6710cd1188e3398e8c8bbf19cc2ef461f8ce6194a30ec6670cdd185e333866a8c2b19b433145e38cea178a308c6750c8517a633a861c802317a400845e58bca00422f1c5e30021177e2ef80108c1f01346ea460d8aa236fa2c7c5510b1d182e2a88da888ef154c23b44ef8b2613ba2e7c5910b9d172e2c885ca8433165c10c45c98b2217222e6c5910b99161e2a88586881b165420644f18b2613c2207c595081d102e2ca840a88eb154c23a447d8aa611f223cc55308f111ee2a9847a89e7164c27944ed8b2613b22c4c5510b1116362a8858c8b1715442c5421b8b2e086a10bc597042d182618a80a88017002c71e460784e60ac2180c03b060118160058ad88c07002c568460180162b322fdc00b159117ae0058ac48bcf002c56045b980162af22ccc00b156114260058aac891b002c555443180162a9a217c00b154110060058a9e8783002c54e432380162a8a18cc00b157109a60058ad4846b174c2d941ef89f616ca0bcce090c5900f6087803d019d05b608f860c815306dc00640918ce6185202ec067012a06440168074801b0174006800b0b2a165c07d801300be2b1455c806d1bd2041c07e8df500162ac45508e41153a2a7c025811f005602a403a85fb0cea180c048837315a102a60058189031a0434556405d836600342ca859701f6004c02e8e588113002c55a405d80be002c5628aad09ba06e456c400d801a06ec02e81c31c91017602e800d036a2efc0058ab903762ea45fd859f0b3a) (q (ReplayFast.packedGroup 6 0x148a737c0c11cbe1ea26fbc7ad018237da735c4fb14da29ac12c8e5f14cd398e5bb89d29ca7387c723ca5d0f4a03045a9898a9bc3394c5368de10f5d387e1118e471c3e084620a82109ca3153431d4e1f8662382472883151c3e13ec73183e11cd615e42ac857b14f62e4450e4e6b862a35fa731c3151afe294a730c4af08f1394637b88c713c6072c37b824713c5391e7238e4f882a380c3444e479ca20cc472382230aa6165c27d841b0b660c5472785d9169a29aa727c3150bba09647278e59101229ec72fc42515f139665298e4914cd39467288e469ca713ec72e8ae1096a28741f08b4f14cd39461ea831515c2393e6bf8a809c8f0c547238a709c9718b43cc4a1d895e12fc25a847508ae2872720c8c7150a053c7204e49883e2be26f5c5d11bd5391e1cf8a8d0856100a704c5d1047a2e6237bc21f0dee17547044e43917e29dc6f389829c83199c4c54e3d8462393271dc14f0f8138e64608de7130938ce20f8bfa9c63053c3e44e2d8a8a08626afc22b04350b2e16e82d70596357a715c54b042d38a605d81049c47053c41f4e1f951635fc53f47b7829e1eda70cc9710dde291a3c4c5970f11385e2868e158abe16fa5e3c0bf178d384e00b805e9c23037c10d4e0f829e2d42706c5bd0485382e05e8734925314d429c84a28d1b1a3449088091251382611c8dae95cb075c2b3853288fb11f423b829d15c9381633389788c4f189c71046338ac20e5c21286329c07088c209821181e20844206854d037a0862700c54b0c7537f60a384769bf30e5c1d74df795f62a2a6f6c92f0a1a24a26f5c56b0b9112ce2ac84b29bcf053c3334211882a088c1084b77843e1bd2346c4510a1a137a344cde70d121a3411180f116ed379e00d832e9bc701cc1a24de187c2376e0608bc69bb30f3c5e3cbc70af137561458dcf818237360f385310761372e1be84469b8308ac1214dbf828e0792259c4b30aed36de21284389b6709cc1974daf8d4617326d4c1d7073e14ca6d0c9730462295a568c59715a135d620e84388aaf141c215855698eb089437a4c338ba22e62614c01b002e032a4eac9d5139a275c5ea86a7139d2f562a885d70b652f3e2b182310b812efe2e98bd489d313a42724145828a050423b4af392222bcc48c4b5587c20f945094b4f85322e4237bc2390ded2d3654c880914fd2bce579891c968b12ec2bd4b438a5a1392558c4c308ae2ac2599c44b0962119a12cc4c304b12be62af8bfc95e71a9c4894ab994da2fac3b94ab58f5e1b7c5364ab18ada128a4f3c50b13cd1c1606080bf0e09250620f83871ae920261cc8bb48c670eb41e282bd086d12ae25586328dff005c0b046f78baa1b2237ac55115e51bbe0eb8b8c8ddb0e1c51246df81822bea36bc38b07de111a36ac0c107651b4e25e8bce894f0c1425346c9837e173a253c2ed094d1b1e1ef83e111fd1b0e1cb8b8c8d7f046c4a0464d812a1932248c55f09211aee0268b3284bb047c12e46a989f231d2062c0a3018901e601680788d4f141c5df41a5812e0692352c0971011138e20a84e2863b0da418e46a1883630a234fc4b115f1136e04984da8c5f087c317410380d2164c2ca806d169e31cc5a6806b168a06ec5a181bf16aa151c29f81028d3b174461946918ba23702346c0850d13005c19745e1891e1782274c52d0811138e078840e842303c4206854d0439065e034806b1571040e24784ad0d25021e347808709c601a40cb821100ce2ac4346812502061a22043c68f032e138c1088ab10d1a0494347821109ea019c036834509f20cdc064808709d21bfc1458685017619f20cbc4e3042201b4033819709f21a441a2828b0dbd065e0cb84e3042201b40338aef0d3e0d1414586a0832f138c36484f909ea019c035869d032e1b1a351c545042d13a6036806700d632142748c908d3f1a4435284f50d4d1a4627e84f90de91a36033806b0dde13e427a86a3032e1bb2271c2110d1a168c036806b156a138c5758bb30a061a4c5ea86a909fa1bda346c06d00d6138c036806700d6065428d83428423168c036806700d6084427a84fd09f61b5434f84e315d62ecc27285030dae1a4c297856f0b96065411581cb0d862cd435d42118d1a168c033806b0da613fc27b86a50dea06540e586c700d201b403584e315d62ecc27285030dee1a4c297856f0b96084411c86be8d1b368434684ff0d2136860358067032f053c0cb4d9f817e2d0235dc6bb04721b5a6cec5610b7d365600c801302c1364e09f8172983302642f0cc190bc1363e09a816e9b1b174c2e64a1f897a287a548c4bd096e12fc5484c398c8628842828a248c87142c2838a1c895712ac3214633895631e43198c7a895730e42554d1d9046287e25f8862903f0a2c144881e943712c425e84bb143d286650d84b51431155e2ab85be863b099419c831c99cb125c1594cdb89ee118419384ec98eb060c0d44adf86d6098c168833f005e025c1e883d7051e2b7c1c44c7187a20f5c1ee8a5e98cb075c2994c4d891e05aa624c3990759311e0ad847a987f0d241c841138396091a07fc1130b65031601580ff018901e60c8807884b3115c23a425184b20942248c50b0921176e2ed8c5f05b234ea2edc2cd057e3172129c5db04a616ca61cc2cd05920b3c6b9426d826a09b261bc14f03d530ce2b58586985f00bc0c68164985b) (ReplayFast.packedGroup 6 0xeb41d98347086e0d041cd839d018601c41b9842903ca05242f28e2084b7387c075825b08ab0f7c32a425b944e296c51140eb949229344b784070ac6107c0eb80eb09b216fa127c3e11b06093c5708986849f0f846c18c49049e0a0c4b18a5b12bd093e4b889551776107c16984368057088c53080fd040e1d844c68a41142a2a3c37986f104b629cc5458e8303ae0a0c2b18d8b0a660c5c1a2824f023a1154229802b01720046072861b00211d863b0895b07ca2d544f9834f1411256e6c1896912b619544bf4a6194c22a1452b89fd1b8a2952542cab51cba0fa45428a06956b29ac5188ab514dd397672e8d8312f22ad44be4e5d950a28ca530ca2b14be25d453089ff149e297418b855d0af23974199c2d706653a16481891115e7246418b8af29d07290412d8a731b0a2a2a72cc085022d387e5008aa7149a0c5c54c47ad9482285454582830f59311e1cc8d848543005400e82a0967f26ec14189c2950b2b841f489ef13fa2ad45014a5b862e20223b0ca1714ea1d841f28c4894030e6459f476194860a0c50b46c788ba116c72041438446380427d847508ee0a5c0a18e408d4728041f48a5a8bbb106c27d801700fa0a746f145579ce2056c0ef821687e3396453643a9844608640ef8e4084b729cc1cc8a5e849f0ec452f4211842223fc1e9892c8423084436383e911ed084647d83e5122506164ba83e512b5051670181850f0a05142ea81fc830b05140c28297053a0a642ba83f11c820ea42b782b519c635541e18d46828b061414c857507e21e140a285dd04b6155a0a2c185053a0a5c3c28c47028a088c12781071c8d05166238185053a0a5c3c284fb044608440a2824f0d462a120a2c1451c810846623878504b606142578223188e0a6414e82970f0a15d41278761150a15142aa821901be04241084a859c820ea600c83a915091d860dd85c79c22085a2bac57507960f54638875a8aeb3a0c1e78e1e8423061414e829908360fc403084fb0b8e08441b1837d0879084618a8211154e15d45f587609d07297c1ec89fe988f17743c245578aae392c6aa418589f63a0c623818482db338c6898c631a46330c69a81f101aa02640b64e1f879a28522e3cce31a26318c6618d3503e2035439c41858f0a106c27d82231bc6387c03e85450b8e061410b4e1f883613ec6f18e1f00fa2a147204e8389f6311c3c2841b09f6088c6f1807d030a39042ee81df049e085a0c2c1851c81387e111854d1c3e0ea2623c01d002e116c6234e7b8ad6357a73cc8df1afe236a729c73111be394c731c39f078d34ae228850509c1248643d892311da23e449081cb070e14146954e53883a248a725c425083a249a2abc91f125624bc2ab892c9c8f384410c4e4383ce14c40eb8e049c83088c708801f1c3f03b431d47ad8f5a29ca708c1df03c2007a704c3871b0138164c2896f133637de20e8d8a9aff0c5c6bf4de3866a0d926edc5d1164d37664468b2b12a1373e4638b2b13c536260df85ca9abf175411c85cc976b25fc6c28968969f141c5ff4b0784e20cba55ac317080d2a162a9859703be11742a747ad94821eb450a46a7862e1a9a531c41d086d275621285610a0e16fa4e2c4510a1a2c1c6e447af8a5208ac270840502ea38423d6c31707060d023d3c1d503c91e9606f82188f3f10ac6ce434f8a0e0c5c6c4834f09be05d4115852d04361e6606f8d848f2f27145e789688f2736fc23c46df9c0211d2293c2b109510cce16e83408423393c108831518e61b7c1998793176629a42b685268f27088c18a84070a0e18b44e685d90f0a0cc2316cbcf12e50cce10886df062a0ccc6bf8a568667084436f8223062a101c52a879308ae18b44fe84c50f2a0ccc00e801704e2056c23c479589f62d3a3c9ca51096a39723c2c55309f61e2236fc2230b2e0c545308507066213ec20d86df0dea15cc4ea8bcf12e9149e22b84c30a4d1b7e5308a5f09f62ecc52d8b4f13fe18b625f8e5c8ab312bc2904407883e101c5da80df0a5a14a427285c302ea357a293cab1038612a21a7c50709be149c2e0421184220d3c2ac862d0f261b7c3c24793869e08442ac862d0f2a053c36f86670f251e5636f87a68c5b231c3d28a85018230da108c34f0446390410883151afe390a2acc8b514c610ee0a78e04869f0c542ac827b0f5e0d3c723843b0f3e1b7c725443b8dee0a646ec86f7087603045a9895f070e1a2221dc7850f2e1e541c381cb137a1eb46f585030a450d3e3d7855904f60c541a7843b0f3e1e643168a4a8877231c3d28de3147d0d3e3d7855904f613ec1a78299156a10ec1e5827b1b7525161ef8c488877165c45a8a6d14060e1c6e28a6b1cc6072c121894508752ad652e8dcf0f4928762ad8576937b12fc292494187d2360a3d7c55904e20ccc701827106691ea64f589dd137a279c4a04781896e1492344c3df08790cce19984150d11156618a8e1f0f5e2ad42ac879f0dbe1e022bdcdc11731156637b8e091bb215643d680c116a6266a2acc3e11bb613ec2bc85590af61ea45a78a1c9bb322d408989d2956b29743d280c11bb2382454547af9c3e0c547298ab50f3e1e6446887af1bee292a3ccc6df0f3239be1c283cb1cd7109421b479f916a28bc3cf8df7870a01cc1a14de1879636da55ace531c3e2ad47298e1f1bc239ac27d8df704b239bc57d4e778396))) (q (ReplayFast.packedGroup 6 0xa5c1d4822b0327064c45f889b11a238cc4474193832609fc2b185c113ce3824321427f930639244cb419d833a096e0c988d0833b280442741938dda36044f540eb8a2a074c4e988b514da299c0e5850b1a4d03160a280c51cf6051406285d10f0a088c075869d079221640c9841501e238041f9819d03ae079c0f280b5028e396414d8478833b25d46fc80bf0e71064e2e8878501d61a741e482230326075c0f28147033a20bc4248c49188e09ec06f8e0108f106764598113139d064e6ec8185845630ca075c5d10f0a12bc26484c310b220bc14685250a420e0c2828a10818b2174111814501d617643c28859018a0d3c072827f03390316111814504b603ac2ec878510b2141c51589690ac62d3c2e0822b01ca086c51a8175018a0ffc57540eb81d606140c980e50446141c3cb834f06810676515834f149d065611184af01ca141c290828711520d3c45d4193830a096c0a288c7147e278c0e5819d01ca231c4f181cb14ba088c7008a7107320a740ba8193032a051c037847708f216b413d8b7d022d0a7610d822b1b9d067625784c90a4a0e0c509418584b6051414e818513ca232c0a181cb095e130c290850515110616701825b028617740a2825b053a088c20d84fb06661e1470084c30df6141c23d818504f60a5c1cc83b1075202d411581171b920d444f0819d11890cce45989cf0286141c0e58558853b231c54689e30396050c25784c3150e142c290414389f6088c36f829d02850a363e082878396204a12dc14501be03c412d85d90f0a0a1c14680df0666031413fc97f03ae079c05f875e84b703c406f825b050e0a3413f83339486311c53a427f84fe27645d7897e84ff0e645538d85080a2ed43cb85b704fd0a365278a2b073e3612143ca5d14e22a34062c3990189096e07881450f0a20f412d83330a0e0a1c146834193b22f3c4bf428d8a0e03c411184fb0bba037c5538315051a25442b186c70b8211dc1158556851b106c5e7828d111906760e5819c850f037c0c28aa7062a0a1a199c0f10bba106c27d80df13ca232c53a81cb0d8e2a9c18a819d0a0a13745448d7b098637f2149c50708360a360e586c703390a1e20d84fb095e147c1be810906c509fe26c8c6484b7106c07885dd01be29c44638a8d13c60e6436381cb0812101418a8e0d033b13ec291852106fa12bc1b1847700de051c0cc4185917627640e584c30b06074c28a8d26829b0e1421e4149850636f20a2c0e5002103ae4f281131195039607884151c9e103a008c01101ca2494108891081cb0044072891b028a243449683991bee24e2072c145002203940758149029a0f846c18e78829b0f840c241499afe240a08ec5030b9103ae48c83e11b06237a072c2111225028e495834f120d00ae05f8b488023051401580a300222142061c627098100461438399018603940088837062e362c21a83410756390a008c287018603941cc80fd040e290437986f11192362c4c6866703ae05340a481e7076e0042072c3cb1515030e143839918920ebc05c80c301d621b408e80e51afe22b2072c39904f6067407e8207051a2e341498d8504fe362c06f80690842093c07285450c32096c5c885a30a26172212dc6f904b50a4e5228457098a1e4a146c3991c0906760ea81d7049e1e644b7411d873203f41038a410de61bc44648e8304fe362c06f811d049e03940ea81e5033a1862075c28704460a341498e1f1afe03aa149ca41069e2a3a146cc4915162a645248b4d083e2c02143ca5f14d635fc51840a381460a1c5b0883a850f0844527427d87ce2f1a051c14500560844051424f844618ea108c55b1589031621584048147028c4158d7f1085028e15d80fd08c6081c36e86db11662974515831712ea075c2ae81e703ca05340a480110a5a0e841d184e50bbe063c3208293068900466c585331b0a047422980a3002100ae0a2802b0422031448688ff1236195449240c58056051410880c5049e360c46d424f830a19546c188d4830b360c46b40c5805608446c188d880570514015407187be194a015c20701fa00ac03880c5030a093c5068a3b07be0e0421e424f81fa093c2ba8399040e0ebc62480b901860a0c13f89610da21b3c4528a231b16361421080e50c32096e2f281490ccd093e1cc88ad149227e44b783df03ae31245c6827b148a15bc22b8d791abe27243338d81028e39820c2c3e1030a093c6c183e112b20a0c1d685290af1093e0c2839907c2081c6248d83051a0a0c13f86b50d66257c44283af1b0a362c05c842101ca1864295819d829217920c2c3e11b06221c4aa84b912d615bc1c384bf1b02357c4a540c58f5a256c1f28b55030a27cc50488a10d961b3418b81d70aba0e6455381e703ca362c29980a30186052408e8453002101c6038802b049e25ec52a8a0514d61b8445b86e31462075c1c0831706820d0c143827d087a0fac0f381e50292063c27480a3033a0312127c24f04b625cc4a089fc84b7096c1f48957113e280c0eb855d062e07942bb8147095e0ccc13d847908ae2ecc3514333862e0d041a28435031e2d0c201425b9b06255c4448381097225dc2b78d5f129a072c4de424f92ca25044f740719456297c4ba89ff149e29742ae83170af20ccc2bb402b844629840158223049e096c50689850dd21bac4608a3b15060f7c141838103ae) (q (ReplayFast.packedGroup 6 0x242c48c83850e620f8c53140a38186028c48f80a30186249c28388db084a2ffa051c071022603140618223014624ba062c071018a044e14c85dd09f600442648340818b0314061891d01860e644878e4b1b1503160618e850732107c6c58b4f11ad01c600880c3018a130c03885d90f0a3a1408989071256247c49783170d19044e089890b11fa115449141138fb2044c4808455121d044e283841f0226115470a890882271a9c47a4071818a130c25780c300e21e142c08113125623bc43e8ded0325044e08988eb10f2382447b411383a614540a1811311f223b4491887b07be141c0e58d2c8287145449d8883120223cc49b83df03961414696411383a6145420f8113110223f4478893507be072c2858d2c82271454283811307be35da089c8770536239a038c0c5098612bc061822300e224ac0ca892e80e30e340e98515124201c4474819d1215031606180c5022617740e6892f125623bc489887d123e050c06f8aa7062a0a4a0e6c0c50186073443c891911ee247413f88ea839b0314089838104f6030c0e68923124e21ec47c88ed04ff0e1c2838e76839b251406189010286107c06f8b2c8227044c06189070226030c4828113018a030c48788e9083e2fec46b41138186088c089892f12560d3c48f4113822601c6579845500e223f2089c92712220dcc47c40c5818617643c280c511f6241c489891f05060f3462440c5818a243c46b89050666242a062c0c502261154579411392021a9c47e40c59222052447c4071862e0e6420380711201030e0728145018639ec0e6814501860d14062834302260a1c52941138bb21e141cd81130b0e15542b68ab9053a075c13f439b9cde2a021b9c3df0c650d0e0e680c51afe275442941cd828a030c1a280c51cf617643c281cd149628bc4b68a390ac6075c14ec41f0732088c29985c3089208ac50080df1c5a0dca0e6c5d90f0a088c0e6834301be0e6c14e8965084a2d3a1cdc39b0a0e0e7472f8a36873b088c700841f06e615542df439b92e228f452381d707320e820e6c5d90f0a115c2b68587105a0f240e68399075e0e6c05f80df06e61d421cdc399075e280405f875086870e6c4168399068638621cdca33068628a21a2c1450186031407285d90f0a132426184af1cf60d141cd83850a3e141c282886a87370fc41c2851f0d1230e21a2c835068a0e1c28f85070a0a291a1a2c9f113f62554199c41f169d030e06180eb95ce03c41118e508187051406185d10f0a0314075828d83f618320e6c96504b61d2a089c3c9039a044a143c9790eb2096e1cf841d078d044e0898a2e839b0e14531411397d61d3a075c4af0992130c07581cd1022044c1c2851f1b02141445e41cd833a203418b8bb3102d06760898317070a2ecc6c087c482271eec0e58d810a420e1c28289f481d7206407583851b021f1a075c8ab1c1227da061c0e501d603140a2819d051a11fc22b856d04b6030c429847f08ae15b40618d7f1396044c45740c38ae6118c14383330a0e2b541cd82bb068a22644a789c30d8a2d3c1c28429084e147c29181cd01850e6e2838345113226ec4e18b3f07be0e1c1a383ad0a4614b40c684e0868b2f3c445839b12cd0cce4e685070c590a1e111828701be0dca146c19d018a0ccc1a2829d073a0e6414688cd022627a2146c3a103ae0a321d0cb8d051b0a344b8434584460e841d4855f0a1a11442e084e1045605d410d80df06890ea64c089db0747141c5e743a1880e107c18b8e17138e2fec4b5439d947a29f446189df070a141473b439b870a39da1a1c407083e280418b8e1714590cce0ce80eb018a13ec2ee83430286037c1c0827b06660e6c5078a7d1186277c1c381cb0f010e6e2ee814301be0e0413d8333052e03b470884fb044611f40a38667138a2602199c39b06660e6462483df12c61bbc510433394d2275c45c8333140d0e6e20f8a011c2e141c4bb8bcf13a10e062ee84fb06810d1614383450702075c71e86c313b50e064c084251c2d0d1652889cd1b422cda143c4071402107c18b89c117f625920cec0eb018a05140ce828713d6044c46842878ada115c14380df068a0dce111841f06e6168c5bf858686e718ec23b81d51b7d096e0a2856d08ae088c27d85dd08ee11d414b8e410aae04fc0e284a4833b096c1f8819d13d623445258a95150226740e583850ace0e642928523090231920cec19d068b277408988be833b107c0ce425b89f617740a180df04b60d0e14c83418d8e11d212dc3f1068228045128a95096e096a1a0ca7b13ba282c45f8333896e0a6a143c2871402277471e8982850f294c4e98e3312f103ae0a2828701d6130c26484af018a0ccc40e829b0f950cce283851f070a0e1c4dc829b11390a765198a5714d20a3618b8bb2850f380c14385dd09f6088c70086fb08f60a5c1d48e11044636d2143c0c50bba051426484fb01d6130c257822301be0a1c2a581df02b611ec14b8e10850f0a1c14687cb14021efa146c28d103a0a6e0e58d810a420e1c61c428d938a280442642878f7a0a1c53489d70a0a064a143c9c50a0e27440c9c1cb0a4103ae0728145099203ac1c684c3095e031412d81930a2a09fc11887a881d7380c075419d833a158c5fd89e70b7d067657c899681d703140a284c30f0a160c07584fb099212bc11185dd033a037c70086fb08f6) (ReplayFast.packedGroup 6 0x10645ea845909e2055c0ac819d08ea09c4196821303a908266fd89a2833b0674195820904270e9c00f42098656075620c801f01de10320cec4590aa6164c196801b04f2078c2a784950ae1057e0dc8bb0828b116427c818309de06e40c1845909f213bc11481ad038a042410d4143873e1022089c4251b3903ae08983cd01d5044e3ae83db140d03ae1e88748805705d401540e584860f44109402b876e00aa06fc3d907ba1c92015c0e5005603ac06f844d0446044c71c820903aa075c1f2899e822724940af893d03aa0f92015c143005603940a288b502260f344514145889a0514089829d10f222e4444834511610516008824f0a8a09fc1cc414381ca00ac0a2814302260cca0a1c1450022175c1e48419022606742a28587095e383c1e68142833b05140898223049e0f7c0ce83cd07ca24020cec3cd11f10516089829b028a24740ce88f6828b0dcc1ed8de70e6d044e202801081cb00ac072811301ca0044015814507330a743de40e580560394008839907160e841f8854d03aa2b9c0af8b4b04250e6600885d307921064223433387a20f343a240e580220fa407285d3044608f46d7429d87a20f3439242438eb60f6c5024213879a1d1a089c8b707a21caa06fc3e1119d00ae5a280df022607542a6802a841338e41cf85330ac2084c469402b95ce057c01581e503ce053c05f872a82bf249449c88e1073e11340af411382260ffa0ccc14f0f79044e0088125022600442a2827f05360e5c0cc411380220494008854503aa044c199820904fe090c1cc814f0f4d09fe2eb83ef164d0826226827f080a0a74104888a84ff101413f41438286239a1ccc399089a3124144839d1109090e1cc844d0486057c46a429d8766256414483e684ff1b4c47c411383aa0ccc3de844d04fe0a7408988d886e7379c4ab427f853a24420cec4bd0a0e0ea20ccc3ad051209fa0a1cdcb1b01037e1f880df07fe088c0cc824f028606741f28a4c8333088c537819907ca29520ccc19914d5037e1f8837301be05d6092801081bf088c06f8a9907ca093c53f40df81be088c2b085070b8208ac10b81750681066611180f1043a05d427183151555037e537839711a627b400884190396093c54183eb01be10240cc814f12790e6e2b683a286e7004409283730736088c00883b1080a0f941218a2487630f94536439b86e60e6c0088419044618ec06f840507621b4c20188a6880b175c20c86d688071b4c2eb86d7073226fc2048199029e24021d1c5d707de131c2c3439b8762211a1b9c011024a093c4088373117e2a044c1823116550dce22680110832093c408840306e60e8c445814f0a0e0e6a201c7f110220e8c49343e9844600442e9856b07d105161f781448287050c51d43ff8446004420c85970a022f521f8c0110ba6088c11e86c9042d0fae1118dc104310fa611e8d89042d0f9621583e487cf053c23543e5873e395c11587a508090f7e0a783de8703075c2b18532842724f46f3899e8057084c45b4011870200441f2802b042229621f2c02b00220e045b0883e80570e04008802b10c50f8e2ff838887c324e46f3899a87532d44290818b06810e061c0802b07520844015885a87670e5c226839c87530edc52f438187520ecc1d480eb07960e021efc46b075607aa1c0c02b070235d471c4381870224921d9c3e116890ea601583b307510ede25d8a1c87670f545a2424f81e2093a1d4c8b70743246c109c14f0cce25ea015c2130056004442a42138056084c495898b1bce231a1cdc1991771084e01580eb042639ec1cd83b1089a247c4bf856103ae14cc1cb8a4e87370ea446542138056084c075839b0742232c1d1888c87430e841d483b18a0e1e7a1d4c98f1bce24ba1d0c91f1bce25fa1cdc9e513b225442158b4e868b15846d44213805611340758213068a21f445d888d07320e721a2c02b068a12bc14643459c1e0d0c47742138426244a143c2ad19dd084e4598de712e903160a787ca80570d14008802b01d60314109828714ed084e008802b01d60d144ea80c594f210741cd8a648057031401580eb04260e84143c41f07360a1a1d0c9831bce22fa1a7c3cb1b75084e1118213084a0d3a015c0c5068a03ac0158a8114da0e0620e839a805711341c0802b06e50e6e1e5843880570e6c1cc802b0e7a0e760eb815e873725f4731875c8703113420e8373930e295c104c1d70ad208221b0c14f0d3d03161a280c501d6392c2b085bf0a0e394c49140c5868a03ac493839f01890d3e5a7834e8427107c22685070b8a1ebc2df4199862a072c0cc806f1af611ac26e827b042639da1a7c5610b7e141c4c143459cf604aa1a1c1cb165608ac5d5869084270df41b040e5842603921a0c44d09c10cce2a68ae6862f00543c1429d829e079214dc919087622d2149c3c91b7509fe4af88a31bce23f2121c2891891073605f8b52833b0a2c6244195870a14920a2c56b1bb5050e1458dba82270e7c0af40e5837e1a42062c73511c6392c1e340c387a60f5c3a040a3879a0f443a1401181ca0042038c4c90d39004603880a30f0a174400840a380e2030c0a280a31cf621f42e888ef039615ea051ce7b018a242c44080a311e10316062890510f623b4051c385014503166bf87d48147072c73b82430a0608ac34840718186028c49580710226028c06189230186))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40db81bd190e3214378826c8167023c250849b036a1be2058c0b10d9e324a058c01b18fa0ac41768c950772325a04fcc8b037a3212047c01b0571001600d82b10576023c6d685f30d66313c0028c83036a321c04f8b2905ce0bcc3828c8c813f1bc473e40058d66313c0478dad0be6184c6ef82bb013e0014643808d0ce9001615d800500b1027e1ff8005800a05a2047cc7d00362b7456d87431916027c047811918fe02c405982b90d8609dc6498c9b05de1b6c64c46c38cea321c00d8add15b60ae413b86c8813f1d0c6458c7d013e034c3598c4f16520bb41798c93193206dc361474398fa027c08f80d30d66313c59482ed05e6324c64c86cf0cea1b0a39bc001041919d663e804b013e006c0dc81b5036e06cc64d8c831916321408f806b0cea38843778c9305620bb41778c99090a363c6ef82f10c26313c59489a88ceb391433a8d8e8e0b26bc64c4651992211fc23c436f86de0df4648865d0e0a137413286508e6b0bbc158473186de3882392c00919151c16377837d192219741b48388800f18a46f9863f0bda0abc003805a8e0306d464146fb8372326a37ccc871932146464d46ef81361bba379c2ed056d1bc604c86ef8d66313a376c2e101360db420446eb86f20dbc1ba8c8f19263244374c2ed0c0d1b861828eae8db706dc36d46df81361022359c6b3192d138e17884e31b2d1ace63e86b30772325236dc519190d1ace36d8c9909a61acc64946db8db61b763628c8e8db70bdc03246d7834e062c3dc4133826605aa369cde500b11b460358e208d9f0db464b46cd804e1ad2365c25719111b2628d8c9a8d8f146c64946c598fa0f0c64b46b38d661b0e28e8c868d6b026c02c46b38372145c64d46a98c0e323a353c2eb00c109b6035826c8d47146464c4691859213aa346c349160d00260918c96800300040048ba08d13181c648413998fa2ca409c422d85d233920eac1d5045919be30d875c8cbb1974666833d1925197619f83391921195655d80411585029e2a980a687eb0fd45f44653989630942478b9a86a315441028aec808301042a983508ca319745f8831e86a309c41a8464d8aa2081458746438e121c5406086fc8c8320fc1e788628c7718ec2428487184d18ee5cf8483170d18ce2a88205156518b61a68db28a9f01042a746278e021e7405f878a8c371c14705878e84bb035412e46198fa21edc40a45ff844e03222f0c2d31ad5177e20c81da831f063c0c68cb08bbb13fc6c845c581aa32ea2e1c0230c99086e10f821a88fb13ec23e423589f611d20edc591046902de0ed80b703cd16de56985b7187515c616482d50ae230922dbc2c91849160e04d8099179916060da84a482df04c40b7457d9c7621520f2c52f03c915ee3de85531c4515e62a9855109a915d65f38adf17c115ce1a683908ae3304c023854e8ac704c40b5435186a20a9a2adc3571545156617282ef18250ec604d83b08aaf00ec337454f8aa619ba295c55103fe2f7a294c7a1017e1e32291c0c10ef5148668b8ce703e234da289c503171114061b5836f1a510a06132831f122a0a420aac27f04e20032007c191001e001c3108e2f0bd201e40aa844f0502119a057c0af081913ae1bc85e089d3024c02c44e584761732271c01700c512d625a8863096221a226cc8631c621f8a25ac4bb096a217a262c02300e9039e05280e6842b08544d044bf85ca399a25cc26706e20aba02bc02300ad05e6099818b02f1125611484f90339120622b84c308ed11e613982b8880f13d4203446b8822103222ac59309ee1bd2229c22b175911262508312887702741b68dd288730d341c944318bae0fbc2c34429830a0912213c48f090a352207fc11501fd107e27f81d28813012460e440788b213ba202cd1303e234d2201c22b0b990ffe04c805887fb30cc1fa43f189d60cba1f5c0c116a50f161cb83c487d334341e18d1487cf088455e418387ca060c71543e589f22b021f0c4170dad057e03f815e87bf08843544079812a01e21dbc2ef07210ea62e883a883c710540f1439989fa0e621d9c48f0ca231321d8c2d50052015a02ac055000a05aa063c0451b72031a1d4c56b0b9207145cc43a38ade144c2e543a19986318c06a8ce2873f07440d8439d883e370a030c03b00c10e6622e815708ed08b611689ec86e7007c0768e468657166419583c0868b1f5c3e982830fa90a6e2cc800d053610c2199c1b3037213ba196c04708e90cae0de8b5d031a14220d2c02f03490a76138801e853706f4616417b89ba05ea13fc3fd0019051622c8144845b26dc116899e8487123c43441d583aa090a13cc7fd101608b440e424f849e3a043f44145828a13ba127c23104661ffa121c9a30466254a117cd530b7a34ca109c07f16c9030e1e580c28413011406541d5846208bc4a3419d88322f52056c0ad015e153a0afc41b1355051627c845909e2051423a8477008e055c0af841504e208220afc27102be0cb20a2c4f903aa05640ab819d08b213e427881b9028a10541958209803e078e0778212828b08a427c81ad176211642788315028a164c196801b04f2055c257855303c6153c2aa82090afa068e08a81a28413051c121857710a221c410487fb1c66216a121c7db0fb21f9440487d6833b13e40ea815f0339084e1d3840c83ab08a40dc81a8833b05142c984f90452) (q (ReplayFast.packedGroup 6 0xa862b083c482a7141c2858a92816f2a5c2828a98809b104c27d8325052e0d92007c131009a064401680670c42003c71785e90bc6017405b8152850b13c40df84ec81870f641ee83cf0e81028e06180a313fe0f6c3a94283808a0a920fcc0d103f10a06068817c84eb11c4267426d89ee1e22106c55d0aed05a627a816883cb07942344207840e08344184251808a30a41524237812e008c54f8c0a8427006400e82a108fa0a92106c285040e0a0c4114207903e0a120e4c627039202f4060872e83931d5c05d8916834316bc2e64179841605e20c3c1771a5505f605d80dc82f709d415a417182e212c425b882282e3209425e885e800b2a4400241398a6a14fc1d94135803a061c0df8cda81c702f41d740d399c2330406a8c60816302c43b483cb0eb502ce1d080b31952036c62940b381b2035c62840b187aa0f3c3a9409f86521ed2047c4ff042500261b681230c45001e01b8892800b286c50c400389ee117a000c009000a324c04786c5191e000c0038c830d66313c378809f191a00a416a8409000201b4328409f8162321404786c5191e000c0038c830d66313c378804904de027c710806d192206fc64d80b308fe000415d860681671b1464780071906224434984851931027e3628c8f013e0ac2058c0051926023c3628c8f0006001c64186b3189e1bc4024806b04da388423f85f1011a323413782b3013f1acc6278003000a324c2f8808d191a1b1464782bb05ce034a046c02905aa1ad2002c08f0d8a323c001800719061acc62786f10092001404681bf190a01ac04f8e2104da17c423f89af1b36323204fc005038a1c92002c1390d8a323c0bd80b11922326c09c809f0e4a06f464284dd000e320c09a808f000a38943108e2717e205f41038391066e0c841fd80e30165027e0588c9100da023c001800719061bc40d0826d02e2027a0d0c6c5191e04e40bdc47f056d05c60478003000e320c378820d03e231f209ccc9b0d8a323c00182ef0d4502c63628c8f08f2001c0018c9b0162322c64186b3189e1bc40b884a7027105c636286a881631b1464782730db61cd464c408f992e000c0038c830de21acc627808f0272322c1bd81c51935023e3628c8f192e0db473f8c928013023c63e40078006070c64d86c70006001c15d81bb190a01ac0e08c8b0386326c37886b3189e146464c82ef05f6323c64683790052002420440078386326c00186a3000e08dc64740078376321403581c11916070c64d80030de21acc627804906f2001c0588c910d1a09c41a484d7080e0a8c00480471cb632043188b0c816306ec64281c31936137400380030d66313c0b88c81091e02c20b8c13f162d001e3598c4f191a0b0c00381bb190a000c0e48d930dae3202099c44307f1001e0e18c9b06f206ec00186f10d66313c23f849302e2001c64885f3191a00a413182c31369001e64d8c8503921acc627831509ba13cc41382c3191a2c5c64081a703161f1a001cc870e02321c0d980031926321c1408c851c4a3914642806b0dde1acc6278049037206dc64d87250e61000e643800319320dbc0da8c8304a206cc642813505de0e54003808d19360edc14081d3083e062409986211c4e05ec344413383a62b740998c81034232245ea81fc84a3000c64c836f05de023464d81b3190a001c1db8337050204d40db825119160d2c1aa8c91191a0dd426e8265063e195c32c8e450c6218746c7817d0466143a1b7c6cb06dd0ece27f8bd286df1c040018c9906de323c3598c4f08f632442f98c8d0586323c0018c9906de11ec64885f3191a098c04683b3193517ce17d8c3e88f7323c001836f011a326c1bc828104ce123c157864b1c4e074c0d98189190a04d40bd43b386f20ecc09a847a891f1acc62782bb059a0e542218c9488f706cc642436f992606d46418c8f0df61acc62786ef0d21094656e8adb04a23222154c2c90d690a060da8c8308fe000c64c86cb0372326c2478c8f06de0aa41408c93076e366c0e9800713550a060d98003193206e464d81b51906123c647847f06de0aa464886b3189e32141408d9919190a0626e837d06ea00a416a865d0502118c267436f8576000c64c86cb0372326c17782e9191a06cc642847f08f2324c1b7843302550e3e282886e80071c0400184850df505be0b78277804e1b4a001c1b919361acc62781b5190606cc6428003036e01ac7128c8b1c8a37cc2f682771cfa31f4594811f03e21bac39b42778d66313c1718c950dd61aec64b422d8076017a0d5c36b057a06aa069c6f10be2034a09ccc7d023e04e20b4c45908f502c601386f100b217b43158b0d09d632140dd8c82811b06e46438c990dc2325437881bf016232142f6808d0386320a058c6b3189e0f2405880d3965239f2058c2d9059a32340458c8e811b37cc3078c7d03e20714645408b84de08b2003c391082e0e52001cc4f0de2321c3778c93011a06e40da81b31936320c64284851c4a18a431f8003191e0b3c058800704ce098c6488c8d06922ca422182f9071d000e62786f1190e1bbc6498c7d1912095c0018e371651000e3788c87036a320c0db8c8b03e206e464d8485036632147128df30bda18946d6808b01a6000c02d82bb05b6399c64640b381f631fa058c2cf1611001636e8c7d000a023e0908c96800b02cc6418c7d000a07c4645808f08fe) (ReplayFast.packedGroup 6 0xafc134849f0c01046e0b9801700c616542c9801b003a06ec0da81c10a12166418c800d038637fc18a8c73053a371c198860500161a4c2dc8323066e013c1bc8573023630bc1e04173802e018c130801b003a12940f881bb02e6070c0da81c10936142423f86050b3216bc2f3806b1bfe371c29885bb064507c62cb801b091a09cc0e281bf063214246e38323041624fc0f8842e84e702242a3853f0b22164c2cb8605187212b413987319bae0032252c5470a7e16442c982690e620e7c30284a518711cc60da85990386146430246eb844e154c2c885d503dd149e22b84c30ada149c0e182b115611b2637588148b4b05640ab801e848734446a282431aa50d5619f8291857a17f43228e1b04c606ac148847f06a9003e098800f02d506be2d285a3035e074a27bc4f70d911bfe2a986fe8e5f0da419c81f28e4b187c18e470587a20f5c41e42a188560a82381ccb918b2035466c42a580260a92380c0d10fe51bfe27d8d868df703443f446f99cce351a378c51d1aa51bbe20a840c8dd7072c3e146df824a02c22c4c4c90b11116e1cc801f02b2116a209c5950826189a36ec5510b2217442ee452d879a0eba08ec11d032511f625b847c82f705ec6cc847483df106c0f74363853a0d8a1d6c0c11089054e1d6852d08cd00060008153032232da36dc71305161c5236bc6d70e0d0d963038e6706c91b5e0a7870883d3053c0f443a38b260e8a076c0ed043911a673683d483d307a4234432b803a1bfa0fac3cf108d02a600680a9065637d40fa448f86d6123a1efc1d107bd1b4e26a8bec8d9f12ec3e146cd844e080412f46cb844e0c9a151c229054516c62d881b08d930ca414246c78e3e1c1c38e81870e191b1618886248893126422446a3870a1c4a071c8b70f0e038c395425d9a36331c6738d1718ce097469b447b883611ea350c1b70b9d01ce45b8a3100e61e82154c027055115de0a98cae8abb0ab41ed8d46864f16545fc413588c204d419342cb8aba0b2c3508d67058a358a2aec55d0aee35941638d608d430b4415f8d6c8ce709cc142464f8b2619ca253c50b0b810c9e19387b485bb129c66f41558b3a16542cd8593001a055435142d78d42193c17182d705ba31aa350c64f0d420b641688c788d4331bc16f8d6681bf037c35046c384960032152c01b05491aee1c38383105d1ace6788b1d18a9193e359864f05a60b5463d464f98ee0b6c6b945e38d76315a2edc5d90bc5121e68980d919ad12162ed864e8907120c24284871a95120e68684831a311aee68682c91a211ace6b48d6505c231b2354cdbd10811a8e1b3833080ab02640e786370be2391402a46a187b61caa349c5fb0b720af42f346918786352a327c64f1a7d1a2606887ee8ceb130c5d4464f98c60b0c6a340cd808a033414142a38b2a1054151459f81de007a2b8c30509a91416350829d011d11f61c385048743024c1d043dd85760f7222dc47d046b116c11a40358c9e004c6f4859f0b3a165c2ca8035006e03ea11bc33b046d084e00a821287bb0b842b8414589f20512108c3dd04221fba1eec3dd1b05171e03d84b888bb088400d801302fe171a13ccdb30d1a0c4a127c24f04f1056e22e815a8cdf0324000466b82ee0eb429684e0852f08a41514235852e08d2137c45717ea09bc293465d89fa2f4a1eec3cf07ba1c52291c523107919660d4803f03590ebe06083ae830708840c1439d84660e721a0c17706810a061eb82808b930e1467044c5898a172207dc0fb022d195e2b584c51bd519460c887b881c70e5c071464b96a61faa312c625104118c64d0840e8c5713fc6d8462789fe31d222ac22708361152312c7111b3e1f4a0f2c14f03c915be2b784c5177d08561458b32813f104c194809f042a103a310c4c516250dfe1bf86de874713e42d9420f8ade0e8c2e4822b0a06083c297c52f09c1187627d8da68c37041c09344ef89f213ba309c06d00d2333a307c22900fe13fc0d845f3845213f40ce45e9995232fc1e18cc4880b101467145e38ada162a282c5050a3d117622e813f08ed15f62be87da8bc317145f6409d8bc2328c04e8ca08bc3025404b8d208b8b171425d8d1c8b8b287c41445af838200322bbc2c10bc115766b48d6f057a35ca2a5c221042d02c663880b08a63013c1bc8e1c8a530e9c1d2801e8a1f355c28d8d2289e3146469044ed8f92072c40d44e984e20a64203832e82c300e40b043b389920eca262c1c51b1900fe01f8160894f171462d449580b20f540128000892701a4335448f85923062213c21f042d031606287e4831f35742138d1682a7063c00040b782a602da23dc07f09fe378a231c58707922d1a201c0bf168d0ece14c83b2848b100c122445f8c3619bc3d180bb123905e604c8178883f046c08c8cea87f30fe429480bd0176246a1fcc75b0e06030439941e78176038c29881e686eb06ec0e1840684db09b41ba402b88c600aa1f0c2e10d9905ee29c817a8273105c09c432b9bde0caa1ecc5930929015e049805687ab008c27443c58bae0f821dbc3071c690ece27a87aa873f164c2c8853f0a8e1454254859518e60714006437384460dca072c225073d030e06180e487430634262417b8a82152c2a3817a86eb004427f878886df150c6af435588c61332192c4c717510c861198e4c83b7105c0ed431f89fe2b42151c5531821))) (q (ReplayFast.packedGroup 6 0x1e68a808b0062001c65a802f18ae009406a80391a1e01b400482ed05e60b9c6888d171a160ec402b85ed0c3e0c7468a84210dd900c631280451a2200c4685802f18ae0b647578d12808b00e468780311a1600bc62b80091a2a0ec402b85ed083a1c92018ce6701a900be06a86a700ee344c0228d110072343c0038cb50012342c018826505a20ce41d5828f0c8e1854108802f07d901de03e80d4808b134c02240498422218a01cc0a500ee327c01c834d018d00e600480a51a22025c1188d0d0c0e0bcc66b80cd1a16315c1d885f11a22315c04d80490072342408f80cf03c606cc3688d04819f345c0af8d108073345c68881c50071025e03b8ddd193d01de66b8d15012e01dc37480a4812f029466b8d150242001c65a804b00ce033468580311a22025c1e1836d1a1a181c15d82f51ba2055a066c0a501aa0b9c30340c788860e4a03ec2f500c9015e1d8813d0e5d001e06481450cca001c68580fd018e041c67b8cd700ae110c0888d1480af315c049804900ce344403e8d1700ae03341b583691a1a343c174860680af344462b8093001217e42f68b2500ae343c15d86070bc5033608c862280fb0464011800905c2033402b8337067617b4687809101ce0fec3cd4007800e024c067400781fa031c219807d1a2605641db80071c6a344468682bb06d605fa0acc0fd0012315c35284431a21033602b80931005031e66b80a5018e033417683e880fb01f466b415798ae002402d4145821e327a063cd1519ae031c088c3b91a25031e68880cd018e342c17380d584623432063c0c7019f199462b40c78192002407e810f018d03361f980a4818f1a9464f40a59a2a022e68983b919ad01f61dc8d14805f10d468a400980fa315c24380091a22110c017812880ef0f0c686402f8012344422183950012344415d80fd088600bc64f807d18ae0f540178c9f00fa315c0118093001234442f78e2f063601da03ec0091a22134c0048d11008b3454689806505e20ed4686402f80123444045810f196a00bc03e804518ae36ac68980d719ad00be017800907263442017c08b021e32d40048d110886344c06d802e811700246888ddd18ae04a42218486805f377462b400980123774004802f007a32d2017c02f18ad011601e8cb5005f035466b400999ae0024685802f1a26121c06b8c57196a38d417583bd1a1900be0048d0b005e335c0258c9f012e0c0462b80d5196a06dc6848045024e186c07e808a808b00246858cd70602315c06a8cb5008a029409280ce814b00bc66b80091a160c0462b80d5196a06dc684804b193e025c09480fd020e022e67b80a51a2a0db435f81b31a0900e628b8d18805f0024685822d18ae121c66b802f01fa327c0048d0b045a315c0118d07012e035465a8045022200e468b82e10d6a17bc717805d074201d467d8d05031239c201cc0391a0e022c0ab403985fe315c64f837d1a1a178c01c8283099e09c423f82371a1d00e66838c9f08e611c467d81b10ca100be0048d0b045a315c6838c9f0a36147468c8d170116343401782ff19ae035465a80c7019a0cdc2398144805f08b42438c568013002415d82d500ca315a004cc9f005e00e40db8d0903c6315c024809700ce002407e81a50bf2188c08f8cd6801306dc68481e318ae012419f809700ce056432d80091a29056612a81f2807300bc62b8d07193e00e419f85fd09b6146c0c68d19037e341201cc15918ad00be64f805f007200dc67d8cb503de345c2328065067e00bc0f182310552343432282f5052a0eac68942a9867e025c2fe865f034a0e2407e8255886604a2118cd150786335a0f7c06506160bdc6898adf1a19078e1b68d14830339b44d3417f867e0f8c0d241459a0e33ec0a28e6d00f1057e28e8d0682b317c41ea41578a3634620a2cc57055233ea09dcb21163e16ca077c5670462129a072c55303dd02ee2ec84c90ce102be28a8d5c811f15b42c3404d8ef2007e3eb80bb0e290076057801d0aa608a400f84fd0bbe06040a2401d80fe106c11484fd0aa602bc072801d0036005c02685050882165c04740e5815e01fc11484fd0aa603942208df104fd039603f84fd16ca02bc11484fd1542078c2d28660815f007c095408f819603ea00fc07f083608a4194808f01ca05640ab847302be07445d8817f01de045c00f801b0195007e114841b00fe0ca4072815902ae023c239815f03a22ec40bf80ef022e007c057847a81df04ec026859e81cb106c03f860f09fa154c7348254811f01fc27e80e5046a116c092815907320ca404783350a5203bc377408f811e057c14c83948653164c20d84fd0aa609540c08bb08437117407a817f0435000e42a83c110aa10945c0883113aa044c72f88610a06217c0018315065235f442543c1879620fa1cfcd5b0d2233a2191c21107f10c6638a871302921c4214ec5d30a6a1312139c4d50bc1082e3a883850ed50006000857683e3057426c8b7282e707640ee87cc8237005c031808902e6005c03185910b26006c00e811b03e214541cf81c5092e00342f3829d0b721a4c15f86e10c0107c608d8173002e018c2ca85470a7e164c00d801d041617ac3048c73053a002c25686930b720b040f8420b802e018c08d81730b22165c2cc87310c0a16542a3853f0b26005c00d801d062a31cc14e800b095a1a4c2dc851903e3) (q (ReplayFast.packedGroup 6 0x176c0e481250cd2031c3ab876f0eca0f2c2128d54818f02fc534883d084a046200fc0f7018e007a07bc0f7023a031c3bc411d818e049441e84250e2a04661eb8d5481ef031c334884681c307040da825e818f038405f80c70cd21c8a070c0c70cd21f92063c0e1018e04943bb80bd002103860638e5f0fb5031e05f80108173397c41e408b887e022a04fc107019101de264860c80bb1eec0e5880c80af0f4c735404d87a6058a017c3d7086d00ae02680bd017e1dda008c0570e2a00441e787208023004438d802f00561b6c5e5871f0e2a1c4c384867b0cf211b42338151018e052c6e6844f0c86030405c85e507b217f438c86a3032a01741a3402f80221c6c0158057079212bc34e87230db60384017815880af01dc008871b0056027c391805701c31c24008871b0ada1c74385844b15ca12c457c83bf0921015e070802f00ae1c62070c0110e3600ac38a86db02a5027e008871b00561c4c38a86db18921c5c000814d0e3101de008871b168a1c8202bc6a31cd500ae0af805700561c8c3878baf0e15015e01584290e1d00ae0ad802b08aa057a015c70900221c6c02b80c7005637ec386405780ae049438c405789fe106c10887210dba104c08c870b0e461c5c1ce870c805f12bc25e84310c49007620c82968023057c008801d0e4600bc1f78070805f0c6400883c5005e01dc38e402f8022007439180010e2e0f1431284fb082e11fc15b8715079a12dc156855303b615ac2c885d7005e1c3c1a187070be6027c3218462805f1c5c1138bdb0bfe1bf4321870d01ee0384656401d803a1c4c27d8011078a18942eb85530e2a0e5c1e6802f095e130c38e82b7055a142c384809f0e0e0ebc3cf86fd0e2e1b2c02b409f80220f1403285e70be603243218ccb0b0a32fa02bc1930e1d00be00883c5005e00441e28056805f18941e684fb0b6a1c740bd82ad096e142c6b8851508b213dc1508716803b004438a81490c4a0e6c38e850b0e162f3c3878125023e1bf2008c09f02be00bc008871f07660fca008c02f02b6007438384fb013e0f2438a815f09ae004438686c704b209ec08e866a82b71bf40ad8714805f1c5401786fd02b71c2c08fc3eb0e1100be38c86a3013e0f240bf87130e32027c1e48b8102be174438c809f0aa610741fe8deb0e2e08ac28182a3023e13d4365802e823f1c1c38f80110e1a05dc2978b34823b140c6f58e06813f057c04f816d003a1c1c08f871d02b61c8c2e8856b0d3a1bac257811d0e1d056e72f8718823f13ec22b87950ada130c240825904de047c0ad416d8e321c541e5815f0d4605b4261869d02ff39ac391409f82be027c0b6856d0986161c2ec812c82db1c6435187150796057c38e8e6b0e4601c415b8625071a0ab46b5409f8dfa1c6438a83cb02be05b438e809f0c4a01c41d98723006214542128d76813f1c540af871908fa1c7c22c809e82db13ec12c827b0daa1c2204fc3cb0aca058c20e87231866027c38b4163870e39aa0afc2110e41056638c834f0e29055e3bf86d5108104662cb8b7681cf0464073414f88c219ca06fc2bb01bd02be30680ae82170d042898b3481e7072c40e40e380620e3a04ec0bf107900062b7800081032b4c61282c3182500060008081020e11ac2a1862081030324000401981262c6424a4001803200042e98411010230cc6c685cf0a86140c20583150a22070c04e84b5042221a407184cd0a41038e3fc899309bd027661981fc8103071400c80810002104458985430a82102c23581bd024e027407184ef1762069c195832e81c700046f58044810306dc2e980aa8033174c0408018815706e42e7408183721a8200cc5d30822006420585430341006600c80010ba6173c589854308d606f420385950102049c08586ff1c260cba040c0010ba600642e78b130a8611ac04e8deb03fe06f4203821110d210442ca80810886049c059823d052e1cac39f81870ee102760848126810300646f584110ba600040ff821108f2165404e82970101027600080191bd607fc04e85d30822111c2e781bd042211e421983f70576020407e81c109d213b41218d1f194214040bf408187f217a200cc0010ba610442ca8019052e049a00cc3a903860714000821103fe13b45ce87fa8003174c20886f7029e049411d8631186636342e78511037206fc2a1846b015603cc00c8013003602041978157088e0fdc00082990c3900061e481630646000410880e282af049420886f70c62174c11d85cf0a2236342a1846b01e6006c1978013015614d40dc81c318661654221838b0696094c061806302d9053e20885d3024a055c112814f074614d4272415788220a74315414f88221bdc0a7815708160cbc00d80f282af0e9c079414f844a174c208846b081e14ec1d28549065e051611283a2811f130c047413d882e0c7a08fc32d08ed04461e68d4681ab120c0c740cf8d522092066c7cd0f66053c3fa40c5818a2192063c6d70e3502962d9853d042d025e1fc866e8117154c32e407d81322c34013866c80ef130c02bc2350a4d00e6228850d0071011603b807d00ae2f0c0224077808a186403b81cb00fa1ef43d8827d0dad01f60fe86c902ba074c67e8077848e186202bc045097620543648246808b074c276815d09b207f467e403982ee1382018c50b0a0e219a017c70716561c3a004c1b90b01) (ReplayFast.packedGroup 6 0x367c41d406d858a189202ac2bf0c49008e15e86248007008c00f8ba50a8214fc5d485d90c1a08940e8825f0456015404384b1096e000c31284fd08ea071417c806c810f21ac726885680db01b43788d2680db145c2784055803e0fbc04581708047019c00f81890482339c02580551ab2008c090824d1a4a04a421d84431aa1008e01182250bb201b4070825f007a066c12e4055804601b402a85d9175218342a88115028a038c057402380da007c0c48241194e07446338093004634940e786370c6a17c471783ff09b60aec19b8383112a3542036c067003e0c046a082250bb2339c025818901c209ac3328ddd00ca134c0038d03198e2cbc65382f51aa204c40508d49134e098c0f6405580aa08942ec8ba901c2093429087f680ab319c11285d9175203840038189048234943fb805501a2339a035c3ad0fc501a62ea80ab04bd019e1088aad0d021a54034812b00d60f640338229010d019e03680670b2a040c06e80bd15e903766fa810280d7019c03580dd0206043424440dd80d2021c11180dd0d562bbc34b40dd80ce01ac0cb869b159a1ae205ec1371b8d01a606e806900ce02f4356867d024a38a434240bd8d1e02f46cf81250ced021e043819c817b01a40338ac9020a02f438440dd81ba03ac07b8ae30cfa2b8c12d86b681ff0fcc00f40f78cfe1abc6cf86d881d70374034806d02861b9a06ec06900ce037434a85510bb203ac3ed883d010e1b2c564868681d703ac2ec855101ee021c365867681ef007c1e4870901ee36dc37240f780d2019c56440eb8bb2154407580870d9603dc07f8beb0d0503fe0348067017a040207bc06900ce1f6c714868681d717642a886ad0d6e021c5ac86cb0d09037606e86b101d6065c36040eb86de03ac573868a81d71ac4034806715921b8a06ec68f01ba1a0403480671cf6065c56486bc81bb15442ea8227010e0c9a067cb1b1616146c59140c78a16033a028c0510c49023e73a81b080e32c3c58885b280bf0d544d3403f827e00fa01bc281039a20f200fc011003e00ac064803700be1f340688caa80bf007c01b80c700221de4344817d0fad00de008801f00560f443f78b530fad007e008801f024a1c1200fc01f006e00443e680d10bb2017c04787df04ae049466e87db00e218940e3828680e300443e680d100e213243f28cf50a32044a01bc037018e04940a6883c818f367c0084037806e00443ea87ed1056034405fc0bf01b9017e00f80370482092c12b8125018e007c0088125048215442ec824b04ae03ac380803701a2017a075c18901fa2ce46758cdd01d633541358c550346170c64e40eb967203f40088663193a3774087810901fe067c62a8cd102f21c0a063c0fd002205740638cd519ba15f43318c9d1bba042459d808518aa33446768021013201a420f8207057610242118cf2818f0344380805f829a1fb201bc227003e00442ec85510482115420d803700be177437a824b04ae04940ba80c701a21f343fa87e716d61eca063c15d01fa004466a8cdd0afa198c64e8ddd021e04241ac835d06a631540638cd10d6633c43098025083e0dfa063c15d195632cc06880cc80bf180401ac03500bd00de11385d901ca02ec01b40b98956366416b403780ca180200fc01f0f9a007c38485db006e02e406380370896007c2ec8da3095e19a43f2850b0fae2de408987db078a1f52063c01f0bb2368c06384c90fb9031e01b85db0173189406882ad07b6071c677404d9b2a399200fc0c70bb2368c00f84c90fea00dc026827b1665007e00f8037009a176c6cc80b90fd604940648c168173176c0268d9901d600dc3f582ad022202e2075c04d04f600dc2ec8da30cd203ac2648b3310c903ae07b804d006e176c3348d9901d6047408f855d0ed5047e33485db01ee01346cc80eb023a00dc15683d31a8d04760088a1701a20f5c67140eb803e049407580c9198503ae33480ea81ef19a43fe404d8cd2031c3fe85d91b4603dc264804c81ef031c3fa80c7006e03dc11280cd0d3d03de01b850b0bb2368c257858b0aaa033e22985c08007000c43240c7803e2d4a026c6690bb600dc0638625003e03e402640c78c4a0adc242404d82d2038c28a8d431992355c16c866518d100de2ed80f710ae01342ec86691b46176c00f80f7019e031c26480370b1615144ae8e4d045608cc4d2821f084e06cc12f4037951228841e983871a9a330c15b8485006e3692063c5d9018e007c2ed8da3023a12bc0f4885e823b03dc2ed866910ae21ac3fb83210bb2162c2ed80f710ae19a443587c5084a1fdc2a08545100e04745a78866823b0f940e283e6819f033c06385d91b4612bc2ed811d09921f1413d8c2310bd047607b85db10ae031c00f864b009b176c334804d10d5033e11280f70bb2162c29f85db0aa20384067811d18521cb431385dd09fe0d6c31e8d950362093442b88410fee0f2c202411d8bb2368c22285db01661c72067c5d91b46176c13d84c9019d04661c3862481ef0494063801f0bb2368c2ed80f7099204641cb8b530f2214b44ae40f7818e007c2ed80f702332d4c4bb40f7818e007c2ec8da3095e162c2ed80f7024a1dfc6ea81e9106604e43e240f7818e007c2ed8b531321031e06385db122d031e2ed801f018e237438480c901a20f4465540c7803e049457d87da803f007c2ed87df003e)))) (q (q (ReplayFast.packedGroup 6 0xbb41828c25188a0f0c59e402d807600242a98551005a31045b782ef009e1332016c063007600b4004808100f201f417d8033014a06f403885ed05760ffc01e40719be6030c2b18071076a2e5a061cb571c4a2d6a052c1c1005902162a9855101e901f615d800517ae2dcc1898c250132009c02c85ed0c9212e4618868d037a029203cc08100c600ec15d802d0012001417782e517ae2dcc019809900b217b42f78df31c5e158c5cd81bd176e01f426b81c300f2312c26e8c3080f300141778bd704f218b419b807915f90206031803b057600b400480050b5216ac2d085a708fe020417782e50ab22f5c019809900b217bc3088479057230c400b8261185204ec1d5828f066e0cf457e8085037a06a204acb73000a154c2d585510b4e024e0d880f48103020401681c1038a03da040c47f01f5018e01d8ad305de018c55f4067835203d201dc0090aa6154403384d515a62dcc62080c301bd00b6016803b15a60c142bc403b805a020423f80050076024c15d82ed05f20c146128c1317ae098c04c849d0bda192415783771889024e033802c80e3158c5c340678aa204ca01dc02d0012154c2a8857116e500b60048071005a2da45b783b516e100b6033802d010201c455f803b009d019e01682bb00e2020423f8005004e019c5e28c2517ee026402c85ed1be6158c5c38499184e03cc6104067804e0204038802d009e001404982fb17ae300404c80671889024e013808100e200b402780050626024c5f98bc10132303c033c12300cd024e131809500b7009c15d847f000a00f42f686491be60abc2b1837916f612645ec403d8576001402c805b0126036c01e8b0a812b098c01382bb08fe14d42d08551013201642f686491be60ed41578379077616fc2b18b970932172c0fa8870809f0aec23f800518822b2c5e88c1f05f6009c04c8c0d00b2098c2f686491be60abc1bc8c430932158c5c9402d80e200242a985510c4a042401684d5188100b63128009000a154c06f8aaf156e2afc02782bf15760a7c1a48357066e2b0c54d8371005a02540c8816502462b3a06fc625000a154c2d585510b4e0b641668c07178a0a7c1ab81b115e2064406f4109954a2da41668b6e80e301c42a9855105de1352038c0711881030e3128e670229020604084430012168429a85cd01f63114600812315a62dcc013800517ae02646208067184a366c08a8109037e1454052c0a5176d019e166837700cd029626b807c81030e4c00480050b56169c04081b10872030c1ca85a10a6a173428a80090aa6154408640818b4200242d485530b5614dc2a885a7010202940df8395021b0aec2668109800a2b4c5eb8b73180231146258099004e03ce091837b00cd02062a985390aa2169c0798285026a0d24084862509960acc04041098a72169c079828508720cdc0048005057603ec5698bd716e62bf423480788127001404c809315d103ce2d085350b9a00242a985510a2a13342d085350b9a154c5b98c01189603cc62240fb8aa61544266403382222aec0198aa481ef18ec32940c38a72169c142408f8aa603ea038cb3d07723112034c65902b9002605b800880c72b2c01dc3b5159d00260048bdf008e00142a985ab0b4e057419589b1054e0d5c0474009828e00142a985390a6a15441958bbd156600a40048bed09aa13341778305057611fc5f08be90076001c25683ff183217b41b88df317c638945d380b107160fc201dc005177a02642d485ab0b42169c0e180f717de01c41bc80db135900262a88553160615441088068800b06e406180090c4a154c2a8810909a20014569806117ba03e40318c13002e0ad4612803b057e134c62041098212030c00485530aa224a408685c515a5043603180170561030e08e8009018615e42a88625097e045409981128187002408e86070b52169c061810d06c9030e08480090aa60a7c061411f89aa30ea08ec0090af200243128551023a309416683f71881047600486250aa20b8c16783f7183d045617182d91825030e00486250aa2030c1fb8113981a0b6c62041118052009c5b3410d8a9e0d7a084c0090af1040610881008207154c2a885c4807718942d485530b4e30ec56982bd18260a7c152821300760d8a07bc043014d0026004812704ae03da004c0090206042415d8551040a18cc0dc8bef021a2fa4179830517c22f9c04d84eb036a001a086c01101b22cc2081c55104ae040a084c551088a2f9417b83091bba042408682570dbe2fa2086c551040a14ac1a8857517d104262a8815e801308440044103824a1b7c1fa40b78aa20802004c1030a7214d40e88009016d041625484b48207154c29c85350aa2040400484b481ef16a42d585a10aa2169c06480f6816f14e429a853d0b5616842a885a7036e06cc19981b9042e172c0ea80b7180504062a9855103e103ee2a884b481ef0c8c03840f584221362079c5bd018903ae73280fa81bb02540c881ce8107020c06e856b01c708446cf872081bb15ac04bc2110fc5020e2b5807384222112034c6670ff500066af8069024a0ea4108800104721c842a2862f01ea004c04183f9012e086c1088b4100e501a61d48239043e175409480690d9902f635d8624815f02cc008406984ae01a2055c18503ed00be20e802e80cf019c20440a181e61f2a045c515187e0a12043c7d90022) (q (ReplayFast.packedGroup 6 0x3aa027c3ef003d01261e68624808f186440a869f102d00ae0158642808b16b42d84005800a1b2a021c0050c9d0106002826c807f00142ee403d800a02b201dc0050b6500ce0f58b53019900b62b481f88053066441f4027896e1892012c3830c49008614486248033001409e40098abe12c40634005816e00242a9801917ce0014312802105a60b1c5ef855717c1008600285530aa21b4a002c01917ce00242a8800517da0bdc185830317c22fa45ef82110e422b7c6ee8aec800b00145de80190a3a2f9a00cc00900320c245f682fd17be0c1c5f4826b00e22d8a00cc5530aa209ca00ac2d10c4900260148009000a154c2a8802d08fe006400a8aaf17462dec2c18e251be617b401082bb143e13545eb4021800a154c24e805916be00840128d9501962c2a00ac551003200b423f8029001200142a985ab0b4e009c0ae8d950312196400a812f0066160c01e8b8f02d639146f986370bda073c120803b0576287c08f403d800a160c2d385ab0aa6057432c80150312365423f85a90b42147401e803f0482010402c802501962c1409d80cf091e125c58a40418bea18e40e7403f807a15442d380050b56154c0ae8659025e00546ca847f007617b46f9816b0406001a01ec5530aa20aec26a83dc8077016401280cb0c9900ce00c85a7000a16ac2a9802702ba196409781ad0aa200b423f802900122b1c554851d0a3605ac5698ad70c52135424b863f057600f200cc0331ce600240a089b1008e010c010855302ba062401680290aa200ec00c8ac715362aec28e851b134e0cfc5698ad70522125c55f40198b4e16a41b385530aa200fc57b8c091636081c15d8019042201aa01fc47f0a3a146c01f8c13170630542478497180d00fe23f808d0bda17bc3248e2f0356269c57e8aff092e2bc201dc005179a2abc5748bc103020232019c02d08fe00a40048005004e2f345578b5f16f604c40198bd7112e0f82019c005004e2d7c0148b7b02622abc00485830aa200b423f855309aa0aec44b849c804f1544014802d08fe002400285530b56169c01d8027158e2aa428e851b0ac62b4c56b862909aa00cc24b863f057606c401ecabf097206ac32a4027805a1544014803b08fe002400285530b56169c2c18027171e147428d8b9b173e13540198497057606c45c3849d0bda192460581ab171601045c14027805a154401d802708fe00242a985631be617b41ff82bb143e012426a8c3b012a02342a78c12807711fc0148009154a2d5c5b6848f0a3a146c5b48b73092e2dd2019c02d08fe154c2a884d5057600cc25780290012001401d8aaf16be2dec2c1816f041a136201dc47f0a3602145528b5716ea123c24b8b68806700a40048005158e2e3c5b6858304ee158a016c009000a154c2a884cd096a2f5c61d851b189606fc2a88553096a13340168147042221a434f8862805b00142a985ab0aa2169c0338b72805300142a985ab0aa2169c01484cd096a06ec016803316e606a426c87c509661f0a019c0050aa616ac2d3813f00d100b62a9818902ba00145eb8b7303162eda014c03b005a002401e802d007e0124014803b0012011401940498012154c2a882bb09aa16da022c04509320402022c6250aa2154c022824102ba11fc29c853509460bfc024851b16ea310c26c83cf0af61f5a024cc1b16da009c1ff85ed0bea192431c84b901ba30ac0208af68067154c01f802902ba00ec016800900921264019804e809316dc3624033806611fc2a985390a6a154425184d50576146c613805f182900fe01d802d0012126c2508c3b0a36312a014c03b005a0024014803d95a62b1c24c851b15ad00a601d802d001200a460d8c250932146c6134029807600b423f8009000a16ac2d38029093230ec2db8625062200f40d88b730082009c1ff803f186100a601d847f0012154c29c85350aa2128c26a82bb0092013c02d8c150052017e0d5863f0bee0ffa02dc51b0075013e2a8820117cd012600285ab0b4e00f40d8804100922db461580270b8e0ffa024c51b16ea30d401383ff007f01ec605403b800a00240168bd709362f145e6803f15d200ec5af8005155e009c0048bcd178a0b24312809b08fe012417f8bc1136606aa024c009000a2f345578bc5059218941878bd100822f24133805a807f00145eb8bcd00762d7c2a985ab0aa2169c0378092807700142a98551007a029c01f815d17820084574818900bd00b605b8005177a12bc23f8009005a146428e8c3d0942306c1678625062200ec01ec047014d00ee00285830aa616ac2a885a716da009c54e8c2b00822bdc0d881910d9e1362016c0090a3a2b1a004c009005a013c01d803d1596018c024403d809e00b401d8009000a00f45e88b5f178201c623280498aa61544320403d805a01c401d800900660aec2a98551013201642f68df3009200f425a847f01620e2c1088863108a20dc1458b670ac62e0a01ec0710576002401d8033013200b402c85f50c2e013c01e847f089214645ba8c1508ca084426040498012013c5b7802d0076303423285530aa2012201dc071005a0b9401d84af0a7214d40e184a3011d01c6081802c809f00b42a98551009e1712031caa508ca2aea027c2ed0076070c176802d095e154c29c85350aa2128c25a403d811e00b201dc02d095e154c29c85350aa20412016c03b005a) (ReplayFast.packedGroup 6 0x443f7802f00b2075c0048801064202ac423400180e600140088029107a016400f83c90bb23954400868902fa1de4020882b070a0004016802f001100b6002802d00b10006039800500b2007c1e480110d1205f43bc8e5510020134000802d804207aa000c073000a00a441e85d900820f7c42189d50002211a014c005014a01645a987ee804300a402c400d802207343f9400980e6007c00185850016176401d85ad044a000c03c802d022e15340cf87548007000c01580730012013c010400980e6000c064800900b2007c1e48065010e31440068cbf014e01f40ab4021800604a2006c8910de632f40478cc0801301cc1928081001a002408c806900ae211a004c0730012003433a83250006016400f83c901920044019802103ce32f461b87750ef6018414f40338022000c06480090d1232a2006c07300b2000c33a877d107e0304192804880130294001852300b1000e03983a900e6049400f83f300e6000c2ec81250082007c1e48009001a00cc0a68970806701cc00680090bb204940018041003e0f24019820b087900ce039800d0012000c2ec8125008201ac02c80bf01a21724519400d8012049402c883d131e02fc3b5400980e604940018325001a00cc01a8009107a01642ec80bf08561d940388079042a01ec3b185430b11002641e800900b100d60068125107a00e439c8035168100e60398125107a0c942b08059017e2ff43b2403380e6049441e85d9008201644b480bf0e9900b603880b6801b01cc00f83c91b6d00266cf8738800701cc00182270bb207145c24005801a0042001c01100e601640028003095e049400f83c90012003441e81e5029a22e401f8a32801b367c02c4009800a049442e8073000a000c113801f0792176400484c900ca0224072814d1071002602c8995039a20fa002c07300060044002800d064a002402c8d9f107d002603985d9044e049400487f710ae0c84403400d80060044002812500b2003405e8119007e00d4019400d80e601ac02c8d530a0e003422a8d9f1085003614f82071a790016039806b024a089c02c801f07921764264867500ca022407280bd1aa600c428584f51082100c002400380e602a40b3812500b2007c1e48003107a00346db897d03ae00b2006c1250139000e03980a90006049402c83970176030c0ec8d9f018e003401c8321171a1dca01cc7290ed600e43b3400d80e62e942a08003175206ec02c8125003e0f242ec804306ea13cc0068479073e142c1b0876c818f01cc092801f07921cf46db8738818701cc0928059003e0f240088805017e36dc4a440bb80e62ea409280590176004405f8942817701646cf87650e760c843b740a980d602ec054807300e22e942a18ba900d6049402d847901aa0334061839f01a2338428b8ce6817701ac09280a9018e016420e8d9f107902a66ac8d4f0a2e356a035c073003e02a418281250c1a0bb419282270bb20e4c22a803f0176145400880e101aa01ac3fb40a980e6049407f400580e61764002409d80e6007c1e4883d1b6e1d72035c15d00b202fc068802919a50166039809d00b201ac384804f0fb6240c040890f084a0e5c1e388d6813b01cc035804f0fb6007c04dc3c9029902061d4807280d701cc03587d70526007a035c34500b301cc00f806b00b204941f9405980e601ac22a87e1007e02ec02c887f089a21e41cb85d9009e010443a88730ad20774299405980e6013c3ed806b08aa02ec2ec80410fc20164472817713aa34ac499820f12610166039804f0bb201ac02084550fc21f3c03985d90682141c3f2856b02e6042a01fc0730bb2016401f4061882e0182035c7d70e122e543bb406180e60324313806501bd00d604e87da801b1ca40a6872680171644035800b0192003430184010856117a006c073001614fc5d2801f00c20c1c6ee8e3f02a9002e01a80730a7e2e9421786030496003418a83c300150186035859300ca09a407180610136179c04085b90d1a02a2071c0c901bf00ac200406180e6151c2cd853f174a018423a82ab02360164032815d00160c5413f824905350186155806100160c54361409b813609a205fc07301a2007c1e480be81bb203c1e5881281b71fcc1e587ee819f33a46ad83b91aad03363b284250edd031e215841d0ed5030e4c48425133102e662d8d35012602146988d991a5d026628a814f0571025e6318d3f0132351a039c09701c601ca034c3cb004201a40a9403b844e01c401d40238046317404a8d3a8047008c0478c5e816f01e403d40b180fe317a056c079044608642a6807a809301246fc4087810e331a053cc51013232fa043c0a7197a366465f808700c23142053c081056e32fa052c1250055026e2f385fb058e189204cc2c30c490256164862481270b34312408f85aa1892029c0530c4902361708624810f0b3c312408585b21892040c2c10c4901fe16f862480fb0ab4312407b881a021a03cc0f1010d01c620a808680df1044043406b8b2a021a02fc22300bd01a625e862480cf0c34165862480c702e4312405f83c203b202bc0570c49010e113841b00850016002808680b7102c043405980b2166c113805b0362377402c805b0c1e02242ca859304960cc4006405b8b36016411386611bba03a202cc26b0112089c125800d0b2a164c198859d0b2a164c2cb807f026e))) (q (ReplayFast.packedGroup 5 0x6005805100320004184826b1bba01142234001812a01a400280db175e000202ac0350a82015c2d1804f00ce11d419582b8803b01c469a8d31077a337a00cc04f0032003c03484cf09fa021a00cc04f00c6016c00482b700aa01bc00784cf04ea0144237808b003a0e4419981b70032018200ec04f00b6002415b8055001e02240288063099e00742ad847304ea01bc0d8822100920202031c069001d016e1be805a80c30254037803100e234e202ac055012d013e0278061007e00cc028800e80b70244031400f81460012003c0bd071a0022002c00500c200fc003800f0a1e016a007c00500c200fc0278033072a002400780f917ba01e2007c0850df201fa003c1b9000a018424b8d470932001c01f84af08fe348c007808500b70e54004400f97ba03e4652800f1a0100166aa806f000a000c2128856800b01bc0498515000a016c04c8d4680b7024c0e18007012a122c1df84250fb60e043f9400580de168c2d684f509f2139c01980050a8610ac02d409580de000a049cd5700de142c001409180fe021444880b11a8d01fe048801500fe3172048cd3f011e318a042c06d012a318a02ac05518be021469d405580aa024c62e408780a201a4019844501f22b6203ec0730f8201f401d408180e202e2000c00101b901ce32b8072808f0004023407d868601ca03bc07700e501ee039800105190176000805c80f300040d740758dba01ca038c001049d01be334807280d7183403940698b1e01ca030c60b00e501661f7807280af368c03940538ba201ca028c5d700e5013e2b68072809b0004407404b80022032024c001047d010e000812680830004096403f898e01ca01ec00103a500ee00088128073000440b4037899201ca01ac58d00e500ce2c58072805f00040fd402d80e6175c20b8446805700043e840298002106411f822300f2394403d402180de111a004c0090021007e104825100e615fc237803c8013002403980010cca01946608ce101ae35341f7812a8013002c00480d2801700040954009800201cc00483ef0cae38d40648ce118c203f4029805100061bec087809f1a9e328c67c800b1a4206dc0dc822e8017012c0e580750bf20244249842d01cd00266a680091982338406c866518c1002606b8ce0800b00040ae80c50142074c67f40038fca00446cf8846800301cc0028003003e161400580090002176411380e5105600a404d883c80130044002802900b21fbc01b877880030014014883d000220ac1c28008800301cc000802b000a00a402c85d9008200fc40080211bf5002600287ef000200ac05a883f00b200246f387bc801301cc0148005107a) (q (ReplayFast.packedGroup 4 0x2003c005000e002641e800d0fb5001e000800700161094001808300a601ec03b830500120e14122804700ea012a003c005000e0014005800f0fe6215c0138013000601d403e401381de00ea007c11900123abc000400b80820016021800100b201940028009001e0004008808900b201cc005807118b60b74046808f1a6e007c697400b801e005418b8c2906e6004c0054015801e004403980030832301421580ac801f01cc0018011009200140048029037a017c005842b1809002e0008059185208241588022800b110c000c00b00d20014257837d0a3e013c002837d0002025428585250f8a072c01c4005809e00040028009001e00f401280151a4600b402e40158012001400b802500b6003c0348bdd002a1114000803d0c3a017468f401780120014007802d040e0a7c69f806d056e34ea002c0950002002c0348037008e15840028bfd17f61fda002c05108560082000c00100de00140248221002206f4021800b0166041c028821d0a8a00ca002c00b000a01bc027851509f2026402880330a8a0f9c00e40058002013c00282b90036005c06580ae800b013c0028183012a00c40674001803200040db81b31bba0114002854b0a8a077c019803500f200dc0b040459bba000400c804f0d320bdc271805700aa01e2002c06f0039) (ReplayFast.packedGroup 1 0x2f000a00240078007000200fc03580031c7a37843f74007809a00445f5802a80030014003800916fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22738 : (runProg 6 (evenMask 217) (s22738,get4 s22738 0) p22738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h87 h90 h91 h106 h107 h111 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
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
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s22738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5667 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2313,Z6594,Z2313,Z2313⟩,Z3382⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5204 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1718,Z5834,Z1718,Z1718⟩,⟨Z2614,Z6887,Z2614,Z2614⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R (R (R Z674 u16 16) u46 46) u142 142),(R Z5362 u90 90),(R (R (R Z674 u16 16) u46 46) u142 142),(R (R (R Z674 u16 16) u46 46) u142 142)⟩,⟨Z1859,Z6100,Z1859,Z1859⟩,⟨(R Z2821 u120 120),(R Z7527 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u87 Z1053 87),(R Z5483 u91 91),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2041,Z6416,Z2041,Z2041⟩,Z3114,(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5128 u20 20) u84 84) u106 106),Z35,Z35⟩,⟨(R u126 Z1535 126),Z5701,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2405,(R Z6642 u111 111),Z2405,Z2405⟩,Z3500⟩,⟨⟨(R u1 Z389 1),Z5251,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u106 106),(R Z5964 u75 75),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩,(R Z4215 u106 106)⟩,⟨⟨(R u7 Z723 7),(R Z5392 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,Z6164,Z1895,Z1895⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R Z7692 u28 28),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z1113,Z5513,Z1113,Z1113⟩,⟨(R u57 Z2100 57),Z6448,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3200 126),(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R u80 Z2495 80),Z6694,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3632⟩,⟨⟨Z459,Z5290,Z459,Z459⟩,⟨Z1821,Z6004,Z1821,Z1821⟩,⟨(R Z2690 u20 20),(R Z7132 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4415⟩,⟨⟨(R u65 Z843 65),(R Z5423 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6240,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7746 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5598 u106 106),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u43 Z2206 43),Z6502,(R u43 Z2206 43),(R u43 Z2206 43)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5179 u20 20) u84 84),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1659,(R Z5773 u106 106),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6843 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨Z609,(R (R Z5325 u90 90) u91 91),Z609,Z609⟩,⟨Z1837,Z6040,Z1837,Z1837⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7252 u28 28) u75 75),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4581 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5452 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1972,Z6360,Z1972,Z1972⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7799,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4881 u76 76)⟩,⟨⟨(R u121 Z1280 121),Z5633,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z6542 u28 28),Z2254,Z2254⟩,Z3318,(R (R (R Z5084 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5111 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1459,Z5680,Z1459,Z1459⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6610,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3388⟩,⟨⟨(R Z298 u69 69),(R (R Z5212 u91 91) u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1726,Z5846,Z1726,Z1726⟩,⟨Z2626,(R Z6891 u28 28),Z2626,Z2626⟩,Z4107⟩,⟨⟨(R u80 Z680 80),(R Z5368 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1863,Z6124,Z1863,Z1863⟩,⟨(R u56 Z2828 56),(R Z7588 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨Z1076,(R Z5489 u91 91),Z1076,Z1076⟩,⟨Z2052,Z6424,Z2052,Z2052⟩,Z3119,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5136 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1546 126),(R Z5709 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,Z6652,Z2411,Z2411⟩,Z3506⟩,⟨⟨(R u1 Z405 1),Z5261,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1764 u106 106),Z5978,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,(R (R Z7043 u28 28) u75 75),Z2663,Z2663⟩,Z4251⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R Z5398 u90 90),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨Z1905,(R Z6180 u75 75),Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z7717,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4777 u76 76)⟩,⟨⟨Z1124,(R Z5543 u106 106),Z1124,Z1124⟩,⟨(R (R Z2131 u106 106) u107 107),Z6460,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u126 Z3205 126),Z5047⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5165 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1637,Z5748,Z1637,Z1637⟩,⟨Z2507,(R Z6708 u111 111),Z2507,Z2507⟩,Z3642⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z5296,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨Z2706,(R Z7136 u28 28),Z2706,Z2706⟩,Z4455⟩,⟨⟨Z869,(R Z5430 u91 91),Z869,Z869⟩,⟨Z1951,Z6260,Z1951,Z1951⟩,⟨(R u121 Z2959 121),(R Z7752 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4848 u76 76)⟩,⟨⟨Z1182,Z5606,Z1182,Z1182⟩,⟨Z2242,Z6510,Z2242,Z2242⟩,(R Z3258 u111 111),(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5185 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1675 1),(R Z5782 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6847 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3795⟩,⟨⟨Z623,(R Z5341 u90 90),Z623,Z623⟩,⟨Z1847,Z6058,Z1847,Z1847⟩,⟨Z2755,(R (R Z7256 u28 28) u75 75),Z2755,Z2755⟩,Z4641⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5457 u91 91),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u7 Z1981 7),Z6374,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7813,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R Z4887 u76 76)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5646,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2259,(R Z6554 u28 28),Z2259,Z2259⟩,Z3323,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5119 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5688,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2377 126),(R Z6620 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3427⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5224,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1735,Z5855,Z1735,Z1735⟩,⟨(R Z2634 u179 179),Z6895,(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u80 Z690 80),(R (R Z5374 u90 90) u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1867,(R Z6132 u28 28),Z1867,Z1867⟩,⟨(R u87 Z2866 87),(R Z7592 u28 28),(R u87 Z2866 87),(R u87 Z2866 87)⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z1088,(R Z5494 u91 91),Z1088,Z1088⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6432,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4961 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5142 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1560,(R Z5715 u106 106),Z1560,Z1560⟩,⟨Z2425,Z6666,Z2425,Z2425⟩,Z3524⟩,⟨⟨(R u65 Z430 65),(R Z5269 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5988,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u56 Z2667 56),Z7084,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5403 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u69 69) u103 103),(R (R Z6194 u28 28) u75 75),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7734 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4795 u76 76) u90 90)⟩,⟨⟨Z1128,Z5577,Z1128,Z1128⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6476,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3209 126),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z156,(R (R Z5170 u20 20) u84 84),Z156,Z156⟩,⟨Z1643,(R Z5763 u106 106),Z1643,Z1643⟩,⟨(R u57 Z2518 57),(R Z6738 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R u43 Z503 43),Z5309,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1829,(R Z6020 u111 111),Z1829,Z1829⟩,⟨(R Z2716 u84 84),(R Z7184 u75 75),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4507⟩,⟨⟨Z884,(R Z5436 u91 91),Z884,Z884⟩,⟨Z1957,Z6276,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7761 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4858 u76 76)⟩,⟨⟨(R u87 Z1210 87),(R Z5612 u106 106),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u43 Z2246 43),Z6518,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3291 126),(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z263,(R (R Z5192 u20 20) u84 84),Z263,Z263⟩,⟨(R u65 Z1692 65),Z5819,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6864,Z2598,Z2598⟩,Z3854⟩,⟨⟨Z635,(R Z5348 u90 90),Z635,Z635⟩,⟨Z1851,Z6074,Z1851,Z1851⟩,⟨Z2770,(R Z7283 u75 75),Z2770,Z2770⟩,Z4665⟩,⟨⟨(R u87 Z956 87),(R Z5463 u91 91),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1990 7),(R Z6390 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7832,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z4899 u76 76)⟩,⟨⟨Z1358,Z5655,Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6568 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3353,(R (R (R Z5094 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5123 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1496,Z5693,Z1496,Z1496⟩,⟨(R u126 Z2390 126),Z6632,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩,⟨⟨(R u7 Z340 7),Z5239,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1750,Z5871,Z1750,Z1750⟩,⟨Z2646,Z6899,Z2646,Z2646⟩,Z4197⟩,⟨⟨(R u7 Z716 7),(R (R Z5378 u90 90) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R u56 Z2885 56),(R Z7596 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5502 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z6440 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3195 126),Z5008⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5147 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1583,Z5728,Z1583,Z1583⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6680 u111 111),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3550⟩,⟨⟨Z450,(R Z5276 u106 106),Z450,Z450⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5996,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2674,Z7114,Z2674,Z2674⟩,Z4371⟩,⟨⟨(R u1 Z827 1),(R Z5413 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,(R Z6220 u75 75),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z7740 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5587,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u43 Z2196 43),Z6488,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3229,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5174 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1650,(R Z5768 u106 106),Z1650,Z1650⟩,⟨(R u121 Z2538 121),Z6825,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3668⟩,⟨⟨Z555,(R (R (R Z5317 u90 90) u91 91) u106 106),Z555,Z555⟩,⟨Z1833,Z6028,Z1833,Z1833⟩,⟨Z2731,(R Z7234 u75 75),Z2731,Z2731⟩,(R Z4559 u106 106)⟩,⟨⟨Z909,(R Z5446 u91 91),Z909,Z909⟩,⟨Z1966,Z6352,Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R (R Z7766 u28 28) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u57 Z1242 57),Z5625,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2250 43),Z6530,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 Z3303 126),(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5198 u90 90) u106 106),Z270,Z270⟩,⟨(R u65 Z1703 65),Z5827,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6876,Z2610,Z2610⟩,(R (R (R Z3977 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z650 u69 69),(R Z5355 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1855,Z6084,Z1855,Z1855⟩,⟨(R u126 Z2807 126),(R Z7357 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4701⟩,⟨⟨(R Z1044 u23 23),(R (R Z5469 u91 91) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1996 7),Z6404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z1365 u28 28) u155 155),Z5661,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6576,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3372,(R (R (R Z5098 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5107 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5668 u106 106),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6598,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3384⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5207 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1723,Z5837,Z1723,Z1723⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,(R Z4059 u90 90)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5363 u90 90) u106 106),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1860,(R Z6104 u75 75),Z1860,Z1860⟩,⟨Z2825,(R Z7529 u28 28),Z2825,Z2825⟩,(R Z4749 u76 76)⟩,⟨⟨Z1058,(R Z5484 u91 91),Z1058,Z1058⟩,⟨(R u56 Z2042 56),Z6418,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3115,Z4926⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5132 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1536 126),Z5703,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2406 43),(R Z6644 u111 111),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3501⟩,⟨⟨(R u1 Z392 1),Z5254,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨Z2660,(R Z6996 u28 28),Z2660,Z2660⟩,Z4227⟩,⟨⟨(R u7 Z725 7),(R Z5393 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R Z7693 u28 28),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩,(R (R (R Z4767 u20 20) u76 76) u84 84)⟩,⟨⟨Z1119,Z5519,Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z6450,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3201 126),(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5737,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2498 80),Z6698,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3633⟩,⟨⟨Z460,Z5291,Z460,Z460⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨Z2694,(R Z7133 u28 28),Z2694,Z2694⟩,Z4427⟩,⟨⟨(R u65 Z845 65),(R Z5426 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6244,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z7747 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4842 u76 76)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5600,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u43 Z2207 43),Z6504,(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5181 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u1 Z1663 1),(R Z5775 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6844 u28 28),Z2560,Z2560⟩,Z3729⟩,⟨⟨Z615,(R (R Z5326 u90 90) u91 91),Z615,Z615⟩,⟨Z1838,Z6048,Z1838,Z1838⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7253 u28 28) u75 75),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4583 u106 106)⟩,⟨⟨(R Z915 u90 90),(R Z5453 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1974,(R Z6362 u28 28),Z1974,Z1974⟩,⟨(R u57 Z3031 57),Z7801,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4883 u76 76)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z5634,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2255,(R Z6546 u28 28),Z2255,Z2255⟩,Z3319,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5114 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1461,Z5683,Z1461,Z1461⟩,⟨(R Z2342 u111 111),Z6612,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3417⟩,⟨⟨(R u7 Z304 7),(R Z5214 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1729,Z5848,Z1729,Z1729⟩,⟨Z2629,Z6892,Z2629,Z2629⟩,Z4115⟩,⟨⟨(R u80 Z681 80),(R Z5369 u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1864,Z6126,Z1864,Z1864⟩,⟨(R u56 Z2830 56),(R Z7589 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩,⟨⟨Z1077,(R Z5490 u91 91),Z1077,Z1077⟩,⟨Z2067,Z6426,Z2067,Z2067⟩,Z3120,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1553,(R Z5710 u106 106),Z1553,Z1553⟩,⟨(R u43 Z2413 43),Z6654,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),Z5264,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨Z2664,(R Z7049 u75 75),Z2664,Z2664⟩,(R Z4263 u90 90)⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R Z5399 u90 90),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨Z1914,(R Z6184 u75 75),Z1914,Z1914⟩,⟨(R u57 Z2941 57),Z7726,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4782 u76 76)⟩,⟨⟨Z1125,Z5561,Z1125,Z1125⟩,⟨Z2151,Z6464,Z2151,Z2151⟩,(R u126 Z3206 126),Z5050⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5166 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u80 Z1638 80),Z5749,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2509 57),Z6710,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5297,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1826,Z6014,Z1826,Z1826⟩,⟨(R Z2713 u120 120),Z7154,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4485⟩,⟨⟨Z873,(R Z5432 u91 91),Z873,Z873⟩,⟨Z1953,Z6264,Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R Z7753 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4849 u76 76) u106 106)⟩,⟨⟨(R u56 Z1197 56),Z5607,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u43 Z2243 43),Z6512,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3259,(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5186 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1677 1),(R Z5784 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6858,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3799⟩,⟨⟨Z625,(R (R Z5342 u90 90) u106 106),Z625,Z625⟩,⟨Z1848,Z6060,Z1848,Z1848⟩,⟨Z2761,(R Z7261 u75 75),Z2761,Z2761⟩,Z4643⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5459 u91 91),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1984 7),Z6380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z7823,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4888 u76 76)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5649,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2260,(R (R Z6560 u28 28) u111 111),Z2260,Z2260⟩,Z3326,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5120 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1484,Z5689,Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z6622,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3428⟩,⟨⟨(R u7 Z335 7),Z5227,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1736,Z5864,Z1736,Z1736⟩,⟨Z2643,Z6896,Z2643,Z2643⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u80 Z692 80),(R (R Z5375 u90 90) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1868,Z6136,Z1868,Z1868⟩,⟨(R u87 Z2869 87),(R Z7593 u28 28),(R u87 Z2869 87),(R u87 Z2869 87)⟩,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5495 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6434,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4962 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5143 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1566,(R Z5716 u106 106),Z1566,Z1566⟩,⟨Z2454,Z6668,Z2454,Z2454⟩,Z3545⟩,⟨⟨(R u65 Z431 65),(R Z5270 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5990 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2668,Z7091,Z2668,Z2668⟩,(R Z4321 u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z5407 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u69 69),(R Z6200 u75 75),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7736 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5580,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6480,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3210 126),(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z159,(R (R Z5171 u20 20) u84 84),Z159,Z159⟩,⟨(R u80 Z1644 80),(R Z5764 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2524 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3661⟩,⟨⟨Z514,Z5312,Z514,Z514⟩,⟨Z1830,Z6022,Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7205 u28 28) u75 75),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4531⟩,⟨⟨(R Z885 u20 20),(R Z5441 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1960,(R Z6284 u111 111),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7762 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4861 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5613 u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u43 Z2247 43),Z6520,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3293 126),(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5193 u90 90) u91 91),Z267,Z267⟩,⟨(R u65 Z1698 65),Z5821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6865,Z2602,Z2602⟩,Z3866⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5351 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1852,Z6076,Z1852,Z1852⟩,⟨Z2771,(R (R Z7287 u75 75) u111 111),Z2771,Z2771⟩,Z4667⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5465 u91 91) u106 106),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z6394,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7844,Z3071,Z3071⟩,(R Z4900 u76 76)⟩,⟨⟨Z1359,Z5656,Z1359,Z1359⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6570,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3355,(R (R (R Z5095 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5125 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1497,Z5696,Z1497,Z1497⟩,⟨(R u126 Z2394 126),Z6634,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3446⟩,⟨⟨(R u7 Z341 7),Z5243,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1754,Z5954,Z1754,Z1754⟩,⟨Z2649,Z6900,Z2649,Z2649⟩,Z4199⟩,⟨⟨(R u7 Z719 7),(R (R Z5380 u90 90) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,Z6150,Z1888,Z1888⟩,⟨(R u56 Z2888 56),(R Z7650 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z1105,(R Z5504 u91 91),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z6442,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3197 126),(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1588 87),Z5730,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6682,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3609⟩,⟨⟨Z452,Z5285,Z452,Z452⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R u56 Z2677 56),(R Z7128 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z4379⟩,⟨⟨(R u1 Z828 1),(R Z5414 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,(R (R Z6224 u75 75) u111 111),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z7741 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4808 u76 76) u91 91)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5590,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u43 Z2197 43),Z6492,(R u43 Z2197 43),(R u43 Z2197 43)⟩,Z3230,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5176 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u80 Z1651 80),(R Z5769 u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2541 121),(R Z6839 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨Z561,(R (R Z5319 u90 90) u91 91),Z561,Z561⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨Z2732,(R (R Z7238 u28 28) u75 75),Z2732,Z2732⟩,(R Z4561 u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5447 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,Z6354,Z1968,Z1968⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z7767 u28 28) u111 111),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u57 Z1245 57),Z5627,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2251 43),Z6532,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 Z3306 126),(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z271,(R Z5200 u90 90),Z271,Z271⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨Z2611,Z6879,Z2611,Z2611⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5356 u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1856,(R Z6092 u111 111),Z1856,Z1856⟩,⟨(R u126 Z2815 126),(R Z7491 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4707⟩,⟨⟨(R Z1046 u23 23),(R (R Z5471 u91 91) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5662,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,Z3373,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5108 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5670 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6600,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3385⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5210 u91 91),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1724,Z5839,Z1724,Z1724⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,(R Z4083 u106 106)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5365 u90 90),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1861,Z6118,Z1861,Z1861⟩,⟨(R u56 Z2826 56),(R Z7568 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4750 u76 76)⟩,⟨⟨(R u87 Z1060 87),(R Z5486 u91 91),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u56 Z2044 56),Z6420,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3117,Z4933⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5133 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1541 126),Z5704,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2407 43),Z6646,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3503⟩,⟨⟨(R u1 Z398 1),Z5256,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u106 106),Z5974,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z6997 u28 28),Z2661,Z2661⟩,Z4231⟩,⟨⟨(R u80 Z800 80),(R Z5395 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1902,Z6168,Z1902,Z1902⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R Z7695 u28 28),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩,(R Z4772 u76 76)⟩,⟨⟨Z1121,Z5527,Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6452,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3203 126),Z5038⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2500 80),(R Z6702 u111 111),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3635⟩,⟨⟨Z462,Z5293,Z462,Z462⟩,⟨Z1823,Z6008,Z1823,Z1823⟩,⟨Z2695,(R (R Z7134 u28 28) u111 111),Z2695,Z2695⟩,Z4437⟩,⟨⟨(R u65 Z856 65),(R Z5427 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6248,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7749 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4845 u76 76)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5601,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6506,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5182 u20 20) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u1 Z1666 1),(R Z5778 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R (R Z6845 u28 28) u111 111),Z2576,Z2576⟩,Z3754⟩,⟨⟨Z620,(R Z5334 u90 90),Z620,Z620⟩,⟨Z1845,Z6052,Z1845,Z1845⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z7254 u28 28) u75 75) u111 111),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4587 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5454 u91 91) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7808,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R Z4884 u76 76)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5637,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z6548 u28 28),Z2256,Z2256⟩,Z3321,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5116 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1464,Z5685,Z1464,Z1464⟩,⟨(R Z2344 u111 111),Z6614,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3422⟩,⟨⟨(R u7 Z306 7),(R Z5215 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1730,Z5849,Z1730,Z1730⟩,⟨Z2631,Z6893,Z2631,Z2631⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z683,(R Z5371 u90 90),Z683,Z683⟩,⟨Z1865,Z6128,Z1865,Z1865⟩,⟨Z2836,(R Z7590 u28 28),Z2836,Z2836⟩,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨Z1079,(R Z5492 u91 91),Z1079,Z1079⟩,⟨(R (R Z2077 u103 103) u120 120),Z6428,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3121,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5140 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1554,(R Z5712 u106 106),Z1554,Z1554⟩,⟨Z2415,Z6656,Z2415,Z2415⟩,Z3519⟩,⟨⟨(R u65 Z421 65),Z5266,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u43 Z1773 43),Z5984,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2665,Z7061,Z2665,Z2665⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5401 u90 90),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6188 u75 75),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z7729,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z1126,Z5562,Z1126,Z1126⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6468,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3207 126),Z5052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5167 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u80 Z1640 80),Z5752,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2512 57),Z6712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5306,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1827,Z6016,Z1827,Z1827⟩,⟨(R (R Z2714 u84 84) u120 120),Z7158,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4487⟩,⟨⟨Z881,(R (R Z5433 u91 91) u106 106),Z881,Z881⟩,⟨Z1954,Z6268,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z7759 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4852 u76 76)⟩,⟨⟨(R u56 Z1198 56),(R Z5609 u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u43 Z2244 43),Z6514,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3260 u111 111),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5188 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1678 1),(R Z5785 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6859,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3823⟩,⟨⟨Z631,(R Z5344 u90 90),Z631,Z631⟩,⟨Z1849,(R Z6062 u28 28),Z1849,Z1849⟩,⟨Z2766,(R Z7268 u75 75),Z2766,Z2766⟩,Z4651⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5460 u91 91),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1986 7),Z6382,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7825,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4893 u76 76)⟩,⟨⟨Z1352,Z5652,Z1352,Z1352⟩,⟨Z2268,(R Z6562 u28 28),Z2268,Z2268⟩,Z3351,(R (R (R Z5091 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5121 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1487,Z5691,Z1487,Z1487⟩,⟨(R u126 Z2384 126),Z6626,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩,⟨⟨(R u7 Z337 7),Z5231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1738,Z5865,Z1738,Z1738⟩,⟨Z2644,Z6897,Z2644,Z2644⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u80 Z693 80),(R (R Z5376 u90 90) u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R (R Z2872 u103 103) u120 120),(R (R Z7594 u28 28) u111 111),(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5498 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6436,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u126 (R u121 Z3156 121) 126),Z4987⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5144 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1577 u23 23),Z5725,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2459,Z6670,Z2459,Z2459⟩,Z3546⟩,⟨⟨Z440,(R Z5273 u106 106),Z440,Z440⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5992 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 Z2671 56),(R Z7097 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4323 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5408 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6208 u75 75),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),(R Z7737 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5583,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u43 Z2194 43),(R Z6484 u111 111),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3211,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5172 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u80 Z1646 80),(R Z5766 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2525 57),(R Z6760 u75 75),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3663⟩,⟨⟨Z548,(R (R Z5315 u90 90) u91 91),Z548,Z548⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7211 u75 75),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4539⟩,⟨⟨(R Z887 u20 20),(R Z5443 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1962,Z6292,Z1962,Z1962⟩,⟨Z3018,(R (R Z7763 u28 28) u111 111),Z3018,Z3018⟩,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨Z1235,(R Z5615 u106 106),Z1235,Z1235⟩,⟨(R u43 Z2248 43),(R Z6524 u111 111),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3294 126),(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5194 u90 90),Z268,Z268⟩,⟨(R u65 Z1700 65),Z5822,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6867,Z2607,Z2607⟩,Z3868⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5352 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1853,Z6080,Z1853,Z1853⟩,⟨(R u126 Z2803 126),(R Z7288 u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4679⟩,⟨⟨Z1023,(R (R Z5466 u91 91) u106 106),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7847 u111 111),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1360,Z5658,Z1360,Z1360⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6572,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3357,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5126 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1498,Z5698,Z1498,Z1498⟩,⟨(R u43 Z2402 43),Z6636,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3489⟩,⟨⟨(R u7 Z344 7),Z5247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1757,Z5956,Z1757,Z1757⟩,⟨Z2651,(R Z6913 u75 75),Z2651,Z2651⟩,Z4203⟩,⟨⟨(R u7 Z720 7),(R (R Z5381 u90 90) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z6160 u111 111),Z1893,Z1893⟩,⟨(R u56 Z2897 56),(R Z7688 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z1108,(R Z5505 u91 91),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6444,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3198 126),(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1594 87),Z5731,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6686,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3610⟩,⟨⟨Z453,Z5287,Z453,Z453⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨(R u56 Z2678 56),(R Z7129 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R Z4383 u106 106)⟩,⟨⟨(R u1 Z830 1),(R Z5417 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,(R Z6226 u75 75),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z7743 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4812 u76 76) u91 91)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5594,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u43 Z2198 43),(R Z6494 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3231,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5177 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u80 Z1652 80),(R Z5770 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2542 121),(R Z6840 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R Z5322 u90 90) u91 91),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1835,Z6032,Z1835,Z1835⟩,⟨Z2735,(R Z7244 u75 75),Z2735,Z2735⟩,(R Z4563 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5449 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,Z6356,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7768 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4867 u76 76) u106 106)⟩,⟨⟨(R u57 Z1248 57),Z5628,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2252 43),(R Z6536 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3315 u120 120),(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z291,(R Z5201 u90 90),Z291,Z291⟩,⟨Z1713,Z5831,Z1713,Z1713⟩,⟨Z2612,(R Z6884 u75 75),Z2612,Z2612⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z652,(R Z5359 u90 90),Z652,Z652⟩,⟨Z1857,Z6094,Z1857,Z1857⟩,⟨(R u126 Z2816 126),(R Z7512 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5472 u91 91) u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2030,Z6408,Z2030,Z2030⟩,Z3102,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5664 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2308,Z6584,Z2308,Z2308⟩,Z3375,(R (R (R Z5101 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5110 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1447,(R Z5671 u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6602,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3386⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5211 u91 91),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1725,Z5843,Z1725,Z1725⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,Z4095⟩,⟨⟨(R u80 Z679 80),(R Z5366 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1862,Z6120,Z1862,Z1862⟩,⟨(R u56 Z2827 56),(R Z7578 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1074 u69 69),(R Z5487 u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u56 Z2047 56),Z6422,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3118,Z4935⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5134 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1542 126),Z5707,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2409,Z6650,Z2409,Z2409⟩,Z3505⟩,⟨⟨(R u1 Z404 1),Z5257,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1763 u106 106),Z5976,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z6999 u28 28),Z2662,Z2662⟩,Z4239⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R Z5396 u90 90),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨Z1903,(R Z6172 u75 75),Z1903,Z1903⟩,⟨(R u57 Z2939 57),(R Z7696 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4773 u76 76)⟩,⟨⟨Z1123,Z5534,Z1123,Z1123⟩,⟨(R u121 Z2128 121),(R Z6454 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126),Z5043⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5746,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2501 u111 111),(R Z6704 u111 111),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3637⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5294,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1824,Z6010,Z1824,Z1824⟩,⟨Z2700,(R Z7135 u28 28),Z2700,Z2700⟩,Z4447⟩,⟨⟨Z864,(R Z5429 u91 91),Z864,Z864⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6252,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z7750 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4847 u76 76)⟩,⟨⟨(R u87 Z1177 87),Z5603,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R u43 Z2212 43) u171 171),Z6508,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3244,(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5183 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1672 1),(R Z5779 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6846 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3756⟩,⟨⟨Z621,(R Z5340 u90 90),Z621,Z621⟩,⟨Z1846,Z6056,Z1846,Z1846⟩,⟨Z2748,(R (R Z7255 u28 28) u75 75),Z2748,Z2748⟩,Z4623⟩,⟨⟨Z917,(R Z5456 u91 91),Z917,Z917⟩,⟨Z1976,Z6370,Z1976,Z1976⟩,⟨(R u57 Z3033 57),Z7810,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4885 u76 76)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5643,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2258,(R Z6550 u28 28),Z2258,Z2258⟩,Z3322,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5686,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2345 u111 111),(R Z6618 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3425⟩,⟨⟨(R u7 Z315 7),(R Z5218 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1734,Z5852,Z1734,Z1734⟩,⟨Z2632,Z6894,Z2632,Z2632⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u80 Z689 80),(R Z5372 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1866,(R Z6130 u28 28),Z1866,Z1866⟩,⟨(R Z2851 u23 23),(R Z7591 u28 28),(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z1082,(R Z5493 u91 91),Z1082,Z1082⟩,⟨(R (R Z2078 u72 72) u103 103),Z6430,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3123,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5141 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1557,(R Z5713 u106 106),Z1557,Z1557⟩,⟨Z2417,(R Z6664 u111 111),Z2417,Z2417⟩,Z3521⟩,⟨⟨(R u65 Z422 65),Z5267,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2666,Z7083,Z2666,Z2666⟩,(R Z4283 u90 90)⟩,⟨⟨Z811,(R Z5402 u90 90),Z811,Z811⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6192 u75 75),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2946 57),(R Z7733 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z1127,Z5565,Z1127,Z1127⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6472,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3208 126),Z5053⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5168 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u80 Z1642 80),(R Z5761 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2515 57),Z6713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5308,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1828,(R Z6018 u111 111),Z1828,Z1828⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7182 u75 75),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4505⟩,⟨⟨Z882,(R Z5435 u91 91),Z882,Z882⟩,⟨Z1955,Z6272,Z1955,Z1955⟩,⟨(R u121 Z2964 121),(R (R Z7760 u28 28) u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4855 u76 76)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R Z5610 u106 106),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u43 Z2245 43),Z6516,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3261 u111 111),(R (R (R Z5074 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5189 u20 20) u84 84),Z247,Z247⟩,⟨(R u65 Z1689 65),(R Z5788 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z6861,Z2589,Z2589⟩,Z3824⟩,⟨⟨Z632,(R Z5345 u90 90),Z632,Z632⟩,⟨Z1850,Z6068,Z1850,Z1850⟩,⟨Z2767,(R Z7274 u75 75),Z2767,Z2767⟩,Z4659⟩,⟨⟨(R Z943 u23 23),(R Z5462 u91 91),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1987 7),Z6386,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),Z7828,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4897 u76 76)⟩,⟨⟨Z1353,(R Z5653 u106 106),Z1353,Z1353⟩,⟨Z2285,(R Z6566 u28 28),Z2285,Z2285⟩,Z3352,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5122 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1495,Z5692,Z1495,Z1495⟩,⟨(R u126 Z2388 126),Z6628,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3443⟩,⟨⟨(R u7 Z338 7),Z5234,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1744,Z5868,Z1744,Z1744⟩,⟨Z2645,(R Z6898 u111 111),Z2645,Z2645⟩,(R Z4191 u90 90)⟩,⟨⟨Z703,(R (R Z5377 u90 90) u106 106),Z703,Z703⟩,⟨Z1879,Z6144,Z1879,Z1879⟩,⟨(R u56 Z2884 56),(R Z7595 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5499 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6438 u111 111),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u126 (R u121 Z3157 121) 126),Z4998⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5146 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1579 u23 23),Z5727,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6672,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3547⟩,⟨⟨Z446,(R Z5275 u106 106),Z446,Z446⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5994,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u56 Z2672 56),Z7107,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4331 u91 91) u106 106)⟩,⟨⟨(R u1 Z825 1),(R Z5411 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z6212 u75 75),Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z7739 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4803 u76 76) u91 91) u106 106)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5586,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u43 Z2195 43),Z6486,(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3228,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5173 u20 20) u84 84),Z163,Z163⟩,⟨(R u80 Z1649 80),(R Z5767 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨Z550,(R (R Z5316 u90 90) u91 91),Z550,Z550⟩,⟨Z1832,Z6026,Z1832,Z1832⟩,⟨Z2719,(R (R Z7217 u28 28) u75 75),Z2719,Z2719⟩,Z4551⟩,⟨⟨Z897,(R (R Z5444 u91 91) u106 106),Z897,Z897⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨(R u57 Z3019 57),(R Z7765 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R u57 Z1239 57),(R Z5616 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2249 43),Z6526,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 Z3302 126),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106)⟩⟩,⟨⟨⟨Z269,(R Z5196 u90 90),Z269,Z269⟩,⟨(R u65 Z1701 65),Z5824,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2608,Z6874,Z2608,Z2608⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5353 u90 90) u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1854,Z6082,Z1854,Z1854⟩,⟨(R u126 Z2806 126),(R Z7322 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4691⟩,⟨⟨Z1032,(R (R Z5468 u91 91) u106 106),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7850 u111 111),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1364 u28 28) u155 155),Z5659,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6574,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3359,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5127 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u126 Z1530 126),Z5700,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,Z6638,Z2404,Z2404⟩,Z3498⟩,⟨⟨Z387,(R Z5248 u106 106),Z387,Z387⟩,⟨(R Z1759 u106 106),Z5960,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2656,(R Z6961 u28 28),Z2656,Z2656⟩,Z4211⟩,⟨⟨(R u7 Z722 7),(R Z5390 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z6162,Z1894,Z1894⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R Z7689 u28 28),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨Z1112,(R Z5508 u91 91),Z1112,Z1112⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6446,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 Z3199 126),(R Z5017 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1602 u79 79) u91 91),Z5734,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u80 Z2493 80),Z6688,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3613⟩,⟨⟨Z456,Z5288,Z456,Z456⟩,⟨Z1820,Z6002,Z1820,Z1820⟩,⟨(R u56 Z2683 56),(R Z7130 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4399⟩,⟨⟨(R u65 Z840 65),(R Z5419 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z6232 u75 75),Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z7744 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4824 u76 76)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5597,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u43 Z2200 43),Z6500,(R u43 Z2200 43),(R u43 Z2200 43)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5178 u20 20) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1654,(R Z5772 u106 106),Z1654,Z1654⟩,⟨(R u121 Z2544 121),(R Z6841 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨Z599,(R (R Z5323 u90 90) u91 91),Z599,Z599⟩,⟨Z1836,(R Z6036 u75 75),Z1836,Z1836⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7248 u28 28) u75 75),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4575 u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z5450 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨(R u57 Z3029 57),Z7798,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4876 u76 76)⟩,⟨⟨(R u121 Z1279 121),Z5631,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6538 u28 28),Z2253,Z2253⟩,Z3317,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5202 u90 90),Z293,Z293⟩,⟨Z1717,Z5833,Z1717,Z1717⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,(R Z4019 u76 76)⟩,⟨⟨Z657,(R Z5361 u90 90),Z657,Z657⟩,⟨Z1858,Z6098,Z1858,Z1858⟩,⟨(R u126 Z2818 126),Z7518,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u87 Z1051 87),(R Z5481 u91 91),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u56 Z2038 56),(R Z6412 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3105,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5665 u106 106),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2310,(R Z6592 u111 111),Z2310,Z2310⟩,Z3380,(R (R Z5102 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22738 ok22738)
