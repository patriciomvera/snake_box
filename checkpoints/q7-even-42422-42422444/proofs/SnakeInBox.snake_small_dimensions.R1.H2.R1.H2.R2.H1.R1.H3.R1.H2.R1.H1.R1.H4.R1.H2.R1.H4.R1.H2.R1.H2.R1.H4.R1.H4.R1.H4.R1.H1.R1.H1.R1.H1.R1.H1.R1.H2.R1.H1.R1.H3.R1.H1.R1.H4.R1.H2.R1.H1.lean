import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35482 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139649520558206) (lf 999906875724660804) (lf 90117)) (node (lf 11476983971) (lf 12483657786) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 1130507969470382092) (lf 5436465223) (lf 5436465223)) (node (lf 2089211) (lf 6051252713483388846100) (lf 2089211) (lf 2089211))) (node (node (lf 95118293082253) (lf 119852807913483) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 15301525556) (lf 7449468967) (lf 7449468967)) (node (lf 14832853197) (lf 1103472079396962336) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 6493992586751244533782) (lf 3195157) (lf 3195157))) (node (node (lf 10470203538) (lf 5771788312) (lf 10470203538) (lf 10470203538)) (node (lf 12953559197) (lf 12885606464) (lf 12953559197) (lf 12953559197)) (node (lf 1099004218327990436) (lf 1130525563669954602) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 792721500716531744) (lf 3342663) (lf 3342663))) (node (node (lf 103914386137229) (lf 900805692213329948) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840344261) (lf 15301525588) (lf 125907840344261) (lf 125907840344261)) (node (lf 909361) (lf 1103512766159634536) (lf 909361) (lf 909361)) (node (lf 85771235328024) (lf 1044926379995037734) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1204359) (lf 1105972) (lf 130856380121168) (lf 1204359)) (node (lf 1368103) (lf 1409108) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 1130494775867523092) (lf 6510223439) (lf 6510223439)) (node (lf 1720444884563640382) (lf 7305649324896429572116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187979) (lf 136348502523990) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 918839889582620730) (lf 1466515) (lf 1466515)) (node (lf 69825364418639) (lf 1130531060557086752) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375389) (lf 882787995705966614) (lf 3375389) (lf 3375389))) (node (node (lf 2214797333) (lf 109956800512024) (lf 2214797333) (lf 2214797333)) (node (lf 12953575583) (lf 112163608494152) (lf 12953575583) (lf 12953575583)) (node (lf 135805324288167) (lf 1130531061630828592) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424599) (lf 999917875270238240) (lf 3424599) (lf 3424599))) (node (node (lf 4228112407) (lf 864776896133988380) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504854511682) (lf 1008926169741606998) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2056437) (lf 8191020978444014092300) (lf 2056437) (lf 2056437)) (node (lf 9060401176) (lf 882802289357127728) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 2483134469) (lf 981886979388424203) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 136354744074360) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 1130494776001740822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 8781442893991406600212) (lf 17249018049) (lf 17249018049))) (node (node (lf 663569) (lf 139653278654590) (lf 663569) (lf 663569)) (node (lf 12819259543) (lf 1144016568389894202) (lf 12819259543) (lf 12819259543)) (node (lf 53332689952801) (lf 1103512761596231716) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 8560009910810986151962) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 688152) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 119860189937736) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032807) (lf 1130514569895690302) (lf 8121032807) (lf 8121032807)) (node (lf 3424615) (lf 855785095276511268) (lf 3424615) (lf 3424615))) (node (node (lf 53330676293663) (lf 1035913683047972892) (lf 53330676293663) (lf 53330676293663)) (node (lf 7047094345) (lf 15302606938) (lf 7047094345) (lf 7047094345)) (node (lf 2007269) (lf 828750301761896460) (lf 2007269) (lf 2007269)) (node (lf 85765396856843) (lf 118760410644548) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 598041) (lf 981890277923356683) (lf 598041) (lf 598041)) (node (lf 97318390243469) (lf 112163608395828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224275482) (lf 1103509462121775126) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 118757188567060) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 125354794778648) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 126456320278586) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214430691488) (lf 134701315129382) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309887) (lf 118757591220250) (lf 3309887) (lf 3309887))) (node (node (lf 1279039888305635340) (lf 1867800) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033730115) (lf 15302492246) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 1130525565549002822) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 8560081975002093977638) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454621) (lf 9371954881531346681884) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410282221763) (lf 1144040764491153510) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307161192) (lf 8560181039900245147660) (lf 206716307161192) (lf 206716307161192)) (node (lf 1116978478555529244) (lf 130854232637520) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 286731) (lf 105562176487476) (lf 1071975471724216388) (lf 286731)) (node (lf 15235113123) (lf 981890283426496576) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 134704671064076) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 828750302298767380) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835717) (lf 1138772) (lf 112711552835717) (lf 112711552835717)) (node (lf 401455) (lf 1035947767908483124) (lf 401455) (lf 401455)) (node (lf 14832738461) (lf 1130496975696117792) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 136347495333912) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 9150566950839874437184) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 1103486374122078256) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 891813892027105312) (lf 3342667) (lf 3342667))) (node (node (lf 8117414157133615939732) (lf 1035913683047710748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026932878649893058) (lf 1035947767908483156) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 860241) (lf 5903624713299868942348) (lf 860241) (lf 860241)) (node (lf 9328558104) (lf 1044936280029069354) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1335435) (lf 136347495333899) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 15302230102) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 137998642053140) (lf 1728595) (lf 1728595)) (node (lf 141304358756543) (lf 6494001592850987663380) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1302667) (lf 125358956437594) (lf 1302667) (lf 1302667)) (node (lf 169328347856916) (lf 8043681238323460374586) (lf 169328347856916) (lf 169328347856916)) (node (lf 140202833862875) (lf 1130496975964553252) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 8560181045397803286550) (lf 3522845) (lf 3522845))) (node (node (lf 50029725442067) (lf 13690896408) (lf 50029725442067) (lf 50029725442067)) (node (lf 17114325179) (lf 1144026468960944200) (lf 17114325179) (lf 17114325179)) (node (lf 127008828350631) (lf 134703463465030) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 747687703466000420) (lf 3440987) (lf 3440987))) (node (node (lf 10805829783) (lf 9371810766343270563868) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 125359358738518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056439) (lf 7305586270103599759372) (lf 2056439) (lf 2056439)) (node (lf 123154362794008) (lf 8191246178216592326704) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 11074117765) (lf 12482723851) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 17047060606) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672326) (lf 134702523662358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 101165002522644) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 855785096216887446) (lf 12482953274) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 193520556703776) (lf 1103478676869480486) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391797) (lf 6494019610548032061466) (lf 3391797) (lf 3391797))) (node (node (lf 8043492070650799079562) (lf 15301525528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171361) (lf 9371954905720602493000) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032777) (lf 1130531062570352702) (lf 8121032777) (lf 8121032777)) (node (lf 3375473) (lf 999900283352629284) (lf 3375473) (lf 3375473))) (node (node (lf 53328528744465) (lf 981870486714236956) (lf 53328528744465) (lf 53328528744465)) (node (lf 128107668906181) (lf 9371981937213971415130) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121147479) (lf 6493992581253686394892) (lf 8121147479) (lf 8121147479)) (node (lf 837755301926486044) (lf 909835988728627270) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 221195) (lf 1144019866924613643) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 13422362676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610379350227) (lf 1130493676758532122) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 999917874464931860) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 1144000075715018776) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 8043681241621995257920) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 1130525563401519142) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 6493992592248802672672) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397517) (lf 16643981336) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1035947774753685594) (lf 14161584323) (lf 14161584323)) (node (lf 8523735119) (lf 1130534361642156102) (lf 8523735119) (lf 8523735119)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079196) (lf 126454307012636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 981896882577490058) (lf 139653412798566) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905775456473) (lf 828744804740546580) (lf 136905775456473) (lf 136905775456473)) (node (lf 102266124582923) (lf 1044957171689521246) (lf 102266124582923) (lf 102266124582923))))) (node (node (node (node (lf 548899) (lf 13691314228) (lf 1044943972181082182) (lf 548899)) (node (lf 125905692565667) (lf 109962706190408) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 720657309608706068) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 139646433132555) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 126459138850868) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034767) (lf 1130507970812559392) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408153) (lf 792716003158392854) (lf 3408153) (lf 3408153))) (node (node (lf 10256777031044749778962) (lf 105558888153112) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 69823216705567) (lf 9371954901322555981888) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 1130512369932877872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 1071957877122252832) (lf 3260753) (lf 3260753))) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 126459138850900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657385142991847472) (lf 6493920523659648335884) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 105562176487448) (lf 882806693846089776) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1597603) (lf 864793387331960843) (lf 1597603) (lf 1597603)) (node (lf 401447) (lf 125358956707930) (lf 401447) (lf 401447)) (node (lf 6107619411) (lf 1130531059751780372) (lf 6107619411) (lf 6107619411)) (node (lf 9445881521099734106334) (lf 972868788909555732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1695903) (lf 1144034160575987723) (lf 1695903) (lf 1695903)) (node (lf 12416606375) (lf 981896881435787322) (lf 12416606375) (lf 12416606375)) (node (lf 140202699612319) (lf 1130507971080994852) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277089) (lf 1044953870872936470) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 15302492184) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1117002666804412488) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 16845832272) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 8265042150715703230492) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 15435874390) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 828747003226963980) (lf 2056419) (lf 2056419)) (node (lf 1105944) (lf 1044953872617766960) (lf 1105944) (lf 1105944)))) (node (node (node (lf 13221798021) (lf 1144016568389681163) (lf 13221798021) (lf 13221798021)) (node (lf 102266125508746) (lf 125356808290356) (lf 102266125508746) (lf 102266125508746)) (node (lf 15034163400) (lf 1103490770423824406) (lf 15034163400) (lf 15034163400)) (node (lf 3252619) (lf 1071957876316946452) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 94568469200920) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 8486484160886587736122) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 141302345490593) (lf 1103486373450989606) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 8560054946807259938842) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 125358956036120) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 136352864600136) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 138001863278660) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391859) (lf 118758262308900) (lf 3391859) (lf 3391859))) (node (node (lf 87046200935750735069642768) (lf 1144000075715493916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127557845983428) (lf 15302656096) (lf 127557845983428) (lf 127557845983428)) (node (lf 17114800375) (lf 828755799320117260) (lf 17114800375) (lf 17114800375)) (node (lf 85770967351324) (lf 1044943977549987910) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 1269899) (lf 13422878792) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1671220) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 138001058578458) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 6125012669280108625942) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 11543412760) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 112163071623232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1035953273856082082) (lf 1103478677137915946) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178821) (lf 8560027928508030550048) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186389) (lf 864785696924631068) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 125359359623264) (lf 15235342531) (lf 15235342531)) (node (lf 139654017630414) (lf 138003608223824) (lf 139654017630414) (lf 139654017630414)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 11543412788) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 1130485979237498892) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956185273) (lf 8559964871516177481748) (lf 141303956185273) (lf 141303956185273)) (node (lf 109962706608200) (lf 972886383914434622) (lf 109962706608200) (lf 109962706608200))))) (node (node (node (node (lf 1204357) (lf 9060401204) (lf 1071975471858434118) (lf 1204357)) (node (lf 1026915284114751620) (lf 1671340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 1103469879568367636) (lf 14966972615) (lf 14966972615)) (node (lf 1153058959936684220) (lf 8781370836397368541204) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 385055) (lf 123154631229526) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 15435874356) (lf 1466419) (lf 1466419)) (node (lf 52232909938767) (lf 134704671227936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 118759605059606) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 1035933474257109016) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719070832476190) (lf 126456722931776) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 135805726957799) (lf 138000521101360) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 8191246169420499304480) (lf 3424597) (lf 3424597))) (node (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 15435874388) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059)) (node (lf 13690404875) (lf 999900284157935664) (lf 13690404875) (lf 13690404875)))) (node (node (node (lf 172037) (lf 102263641767994) (lf 172037) (lf 172037)) (node (lf 7046832165) (lf 125359359361120) (lf 7046832165) (lf 7046832165)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 7010555462912068419604) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214731789) (lf 1117015860944044043) (lf 2214731789) (lf 2214731789)) (node (lf 12416508055) (lf 981886979388637242) (lf 12416508055) (lf 12416508055)) (node (lf 9371954918371161129118) (lf 134701180911652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 6493974574551758274586) (lf 3260711) (lf 3260711))) (node (node (lf 87421711769747) (lf 5772050456) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 13422477384) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 138004280049768) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490145) (lf 7453277329477995986980) (lf 3490145) (lf 3490145))) (node (node (lf 14966841503) (lf 1035940074951065628) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 8486511200076538052698) (lf 7047028807) (lf 7047028807)) (node (lf 1859763) (lf 6051252709085342334988) (lf 1859763) (lf 1859763)) (node (lf 139647037456408) (lf 1044939579503476798) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 1630343) (lf 105558753935371) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 981890277923356724) (lf 103915728511147) (lf 103915728511147)) (node (lf 136354476007624) (lf 137998776270870) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 882786896194338836) (lf 3482023) (lf 3482023))) (node (node (lf 5570224147) (lf 85767544340504) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 1103490771497566246) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522875) (lf 1044936278955327514) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 1035951066443415576) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 126457528238164) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136355080093924) (lf 1130514570432561222) (lf 136355080093924) (lf 136355080093924)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954589) (lf 9150566931048665137180) (lf 123705863954589) (lf 123705863954589)) (node (lf 1486237360290619402) (lf 136354475212896) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2089207) (lf 891813890684928012) (lf 2089207) (lf 2089207)) (node (lf 85771235803164) (lf 1044946176573243466) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 9887580933094851559428) (lf 1671179) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 688180) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 138003206062106) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 720658409120333846) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122309) (lf 126455380754456) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559227) (lf 13691781184) (lf 12953559227) (lf 12953559227)) (node (lf 128108474179749) (lf 1130511270018580522) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 747685504442744864) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638229) (lf 125355869569052) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459205866317692932) (lf 1867980) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 139654017630414) (lf 134705745428584) (lf 139654017630414) (lf 139654017630414)) (node (lf 3539327) (lf 891803991053746214) (lf 3539327) (lf 3539327))) (node (node (lf 11208532131) (lf 1409076) (lf 11208532131) (lf 11208532131)) (node (lf 990904631520952460) (lf 1130494775330652172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854497302812360888) (lf 828747003763834900) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 123156845821963) (lf 8560181070686570725444) (lf 123156845821963) (lf 123156845821963)))))) (node (node (node (node (node (lf 155653) (lf 139649520484363) (lf 1044942872669454404) (lf 155653)) (node (lf 12013854883) (lf 1116994973712973882) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 1130512367516958732) (lf 6376005711) (lf 6376005711)) (node (lf 2056411) (lf 6125039689778361270292) (lf 2056411) (lf 2056411))) (node (node (lf 112710479126669) (lf 123154362794068) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 704564) (lf 7449600047) (lf 7449600047)) (node (lf 14832853149) (lf 1130493677161185312) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 828752501456273430) (lf 3227925) (lf 3227925))) (node (node (lf 10000416900) (lf 15301247000) (lf 10000416900) (lf 10000416900)) (node (lf 12684992669) (lf 8265123235300205346880) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867796758692) (lf 1130534359763107882) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162443) (lf 972874287273082912) (lf 3162443) (lf 3162443))) (node (node (lf 121506572181645) (lf 112160655441948) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342661) (lf 704596) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944145) (lf 1130534363923857512) (lf 7449944145) (lf 7449944145)) (node (lf 11543830552) (lf 999917875672891430) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 1335431) (lf 425995) (lf 1044957166320730192) (lf 1335431)) (node (lf 6912532515) (lf 136350985551956) (lf 6912532515) (lf 6912532515)) (node (lf 6510223433) (lf 1130496974890811412) (lf 6510223433) (lf 6510223433)) (node (lf 1720444884563509310) (lf 738671708118220820) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187975) (lf 139647037456470) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 864793388674187322) (lf 12550824099) (lf 12550824099)) (node (lf 105785658228184424664121374) (lf 1130534359092019232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 891795194960723990) (lf 3391773) (lf 3391773))) (node (node (lf 1261025489527685140) (lf 981894675969933336) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341567) (lf 1035940077903855688) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 1103512762401538096) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 6494001601647080685604) (lf 3490135) (lf 3490135))) (node (node (lf 6375596055) (lf 8043645193033766928412) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 125358956036182) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007267) (lf 8559955859918876213260) (lf 2007267) (lf 2007267)) (node (lf 9328836632) (lf 972885283463266352) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 4630618117) (lf 981886982677020730) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 139653278957694) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 186922681532436) (lf 1130496975025029142) (lf 186922681532436) (lf 186922681532436)) (node (lf 17248821441) (lf 855785094202769428) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 12013854871) (lf 981886979388653626) (lf 12013854871) (lf 12013854871)) (node (lf 193520556818512) (lf 1130534359360454692) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 6493992588950267789338) (lf 3260715) (lf 3260715))) (node (node (lf 120409073885339) (lf 136347495596056) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 9371927884122838220872) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274569) (lf 134702925742142) (lf 7047274569) (lf 7047274569)) (node (lf 3457383) (lf 891813892295540772) (lf 3457383) (lf 3457383))) (node (node (lf 35736342732825) (lf 10469670940) (lf 35736342732825) (lf 35736342732825)) (node (lf 119310502125765) (lf 1117018066544164954) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 7305631306099873546252) (lf 2023543) (lf 2023543)) (node (lf 85771235524636) (lf 999906881764573252) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1188989885655154692) (lf 12886007872) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 103915728511117) (lf 109956800512052) (lf 103915728511117) (lf 103915728511117)) (node (lf 1558297154224209946) (lf 1130531059885998102) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 999880487445594132) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 1035913683047514136) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 136351925076026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 137999850012710) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 1044919782925271066) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 139653278580760) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 1671254) (lf 5033746499) (lf 5033746499)) (node (lf 8523735143) (lf 1103509465343000646) (lf 8523735143) (lf 8523735143)) (node (lf 3473785) (lf 855785095410728998) (lf 3473785) (lf 3473785))) (node (node (lf 123708011454609) (lf 15302098972) (lf 123708011454609) (lf 123708011454609)) (node (lf 8043708269824413548682) (lf 16644866168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924214) (lf 6051207677487115059220) (lf 25233924214) (lf 25233924214)) (node (lf 1144000076319801372) (lf 122060287705182) (lf 1144000076319801372) (lf 1144000076319801372))))) (node (node (node (node (lf 548875) (lf 105557411659787) (lf 8560289157077627813956) (lf 548875)) (node (lf 8338730055520019054755) (lf 125357211877440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 1130525561656688652) (lf 7449731147) (lf 7449731147)) (node (lf 2056381) (lf 7231844334202947633172) (lf 2056381) (lf 2056381))) (node (node (lf 112711552966797) (lf 136348502523988) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 14630469684) (lf 4362477615) (lf 4362477615)) (node (lf 1008927827197264028) (lf 1130500274231050272) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3277079) (lf 747680006884605974) (lf 3277079) (lf 3277079))) (node (node (lf 47830433718291) (lf 139646432870424) (lf 47830433718291) (lf 47830433718291)) (node (lf 69823350956079) (lf 9371927879724791709760) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273252903) (lf 1130507971886301232) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 101165807829024) (lf 3178833) (lf 3178833))) (node (node (lf 8117414157133615939724) (lf 10469408796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 918844288368394372) (lf 14630469716) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 860209) (lf 6051198665889813790732) (lf 860209) (lf 860209)) (node (lf 102263641554968) (lf 1044953872215113770) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 1597579) (lf 139647037456436) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 1409110) (lf 3288653861) (lf 3288653861)) (node (lf 5839167571) (lf 134704671129620) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388959) (lf 828753600833699860) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695883) (lf 14630469643) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 8486403096093294919738) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202833862863) (lf 1103478676735262756) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178785) (lf 118757322784790) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 13690912792) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866527) (lf 981894675970031688) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805726941383) (lf 138001998348358) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 972868789983297572) (lf 3539291) (lf 3539291))) (node (node (lf 12819112095) (lf 918844285615931420) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 15033172054) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651)) (node (lf 123154631229464) (lf 8560181059691454447664) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 900822184887795764) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104422856248672278) (lf 138001058545686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 118759605043220) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 17046757502) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270054) (lf 1144016568389910586) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025212121) (lf 1130500274633703462) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424565) (lf 828755800259641370) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539944263818) (lf 704536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557105825) (lf 15302459464) (lf 106115557105825) (lf 106115557105825)) (node (lf 991337) (lf 1130534361105285182) (lf 991337) (lf 991337)) (node (lf 3457393) (lf 1044936279626416164) (lf 3457393) (lf 3457393))) (node (node (lf 53330676293657) (lf 1008892084881113116) (lf 53330676293657) (lf 53330676293657)) (node (lf 118760746303684) (lf 136354072559706) (lf 118760746303684) (lf 118760746303684)) (node (lf 8523800679) (lf 7305649320498383061004) (lf 8523800679) (lf 8523800679)) (node (lf 864776894657298443) (lf 108863999836230) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 352267) (lf 109960223162440) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 1144024264971190324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610379350171) (lf 1130494776270176282) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 1044953870738718740) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 11543150616) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 8265042170506912530496) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1103509463195516966) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 7305649331493499338784) (lf 3506497) (lf 3506497))) (node (node (lf 103914654638235) (lf 17046683672) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 14631403610) (lf 15235326147) (lf 15235326147)) (node (lf 8523735087) (lf 138002265931850) (lf 8523735087) (lf 8523735087)) (node (lf 3219847) (lf 101166210482214) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453079184) (lf 136349911810076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 139654620758136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905775456441) (lf 675621313334919188) (lf 136905775456441) (lf 136905775456441)) (node (lf 102266125246522) (lf 1071978769453793374) (lf 102266125246522) (lf 102266125246522))))) (node (node (node (node (lf 9518817198302440800260) (lf 9060384820) (lf 1071965570347958342) (lf 9518817198302440800260)) (node (lf 125905692565637) (lf 1035937877001551944) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 2007261) (lf 972865490374623252) (lf 2007261) (lf 2007261))) (node (node (lf 7527046286980775231620) (lf 119855827861590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886352044) (lf 1867828) (lf 12886352044) (lf 12886352044)) (node (lf 69825498701915) (lf 1130512368859136032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 972874286601994262) (lf 3522841) (lf 3522841))) (node (node (lf 1252047977422454807) (lf 981890277923356696) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11732417495893935505438) (lf 1035953271506518080) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777123) (lf 1103492971191943216) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342673) (lf 7305793446681575456800) (lf 3342673) (lf 3342673))) (node (node (lf 2214846491) (lf 8043618171436002656284) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878649892996) (lf 1867860) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 974931) (lf 828743704692031500) (lf 974931) (lf 974931)) (node (lf 105562444922904) (lf 891813893100847152) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 7158066364012550996100) (lf 864793392365174842) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 14631141466) (lf 7046832167) (lf 7046832167)) (node (lf 6107586627) (lf 1130534358286712852) (lf 6107586627) (lf 6107586627)) (node (lf 9445881521099734106302) (lf 8560036929110215540756) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 927828394321723526) (lf 1144034161448697946) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12416606359) (lf 125358017298490) (lf 12416606359) (lf 12416606359)) (node (lf 1144037465621479630) (lf 1130511269615927332) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293473) (lf 6051252716781923729434) (lf 3293473) (lf 3293473))) (node (node (lf 85232590831888008332066826) (lf 126457528238104) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1144024264971288648) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 16443441336) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375457) (lf 828759099465662500) (lf 3375457) (lf 3375457))) (node (node (lf 14966579355) (lf 8486403079600620503068) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 16643981398) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 7305604284502109274124) (lf 2056403) (lf 2056403)) (node (lf 196619) (lf 1071975470382039088) (lf 196619) (lf 196619)))) (node (node (node (lf 882795696851353733) (lf 1144016569262653498) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 837764100167843978) (lf 12482723892) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16644833497) (lf 1130512368188047382) (lf 16644833497) (lf 16644833497)) (node (lf 3318163) (lf 855765298430066708) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 864776894657298456) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 119859250413626) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709890961569) (lf 1130507971215212582) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 882806692369694746) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 14630469656) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 139651399532616) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 134704671522884) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424627) (lf 1044925280483409956) (lf 3424627) (lf 3424627))) (node (node (lf 87046201075363972919820304) (lf 8265123215508996046876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 1144039664711090272) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 7453250294686092181516) (lf 16712130791) (lf 16712130791)) (node (lf 85767544340491) (lf 1071965575314260038) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 1400971) (lf 1117002667811340360) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 136353133035572) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 1130507970409906202) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 6125039690877872898070) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 11543429144) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 1008918479602712640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474425541) (lf 1130500274902138922) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195205) (lf 6494001599448057430048) (lf 3195205) (lf 3195205))) (node (node (lf 103914386186381) (lf 900814493943660572) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 1117015866581385312) (lf 14161633475) (lf 14161633475)) (node (lf 17047609574) (lf 134705744511056) (lf 17047609574) (lf 17047609574)) (node (lf 3408255) (lf 1071957877524906022) (lf 3408255) (lf 3408255))) (node (node (lf 2886000675) (lf 11543429172) (lf 2886000675) (lf 2886000675)) (node (lf 120960038027460) (lf 1130488178260787212) (lf 120960038027460) (lf 120960038027460)) (node (lf 141303956054201) (lf 6051225691885624573972) (lf 141303956054201) (lf 141303956054201)) (node (lf 11543412747) (lf 1044953873557291070) (lf 11543412747) (lf 11543412747))))) (node (node (node (node (lf 1335429) (lf 119852807651339) (lf 8560289158177139441734) (lf 1335429)) (node (lf 125355399856260) (lf 11543429204) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 1130491477332590612) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 6125057704176870785044) (lf 2089087) (lf 2089087))) (node (node (lf 647199) (lf 15301926998) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 1144040757645852724) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451415) (lf 138003206111264) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 999900282413105174) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768341) (lf 12885426200) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575611) (lf 9371981922920320254016) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 134704671359024) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 8560181050895361425440) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 9371783744745506291740) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512367419458) (lf 1144040757645852756) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987)) (node (lf 9060384792) (lf 1044936280431722544) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 303109) (lf 102260219002891) (lf 303109) (lf 303109)) (node (lf 860197) (lf 15033794656) (lf 860197) (lf 860197)) (node (lf 119860928987282) (lf 1103472078725873686) (lf 119860928987282) (lf 119860928987282)) (node (lf 17249067233) (lf 792714903646765076) (lf 17249067233) (lf 17249067233))) (node (node (lf 5435957261) (lf 1144037459715145824) (lf 5435957261) (lf 5435957261)) (node (lf 16577405095) (lf 125356808503354) (lf 16577405095) (lf 16577405095)) (node (lf 1144037465621381278) (lf 137999715794980) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 828750302701420570) (lf 3309863) (lf 3309863))) (node (node (lf 102815008792731) (lf 123151745450008) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926222913568) (lf 1144024264971305032) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266164902) (lf 138004682702958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 792723699739787300) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 85767679016988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 123159932829786) (lf 57729796874309) (lf 57729796874309)) (node (lf 1728691) (lf 6125039685380314759180) (lf 1728691) (lf 1728691)) (node (lf 94568470077468) (lf 891820490707484740) (lf 94568470077468) (lf 94568470077468)))) (node (node (node (lf 204805) (lf 105562445086784) (lf 204805) (lf 204805)) (node (lf 97318390292621) (lf 125357210992692) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 134704671146006) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8560172037099036901396) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 85767678558232) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 9371954898024021098554) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005191840) (lf 1130512369261789222) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211583) (lf 882790194729222170) (lf 3211583) (lf 3211583))) (node (node (lf 10477894764999764770828) (lf 15033171992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9445602263833815416992) (lf 1671252) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108541542600) (lf 134703462613062) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375481) (lf 7305703377987562766374) (lf 3375481) (lf 3375481))) (node (node (lf 123708011454623) (lf 9371927859933582409756) (lf 123708011454623) (lf 123708011454623)) (node (lf 12175256455500754599946) (lf 139653010145376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023655) (lf 101164465651724) (lf 2023655) (lf 2023655)) (node (lf 981870486713761803) (lf 14497022032) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 9887580933094851559428) (lf 136353133158520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 136347495596084) (lf 4228243499) (lf 4228243499)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 972865490508840982) (lf 3260687) (lf 3260687))) (node (node (lf 83417800140907063963435012) (lf 1409048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107373) (lf 12885590080) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004484) (lf 1130512369530224682) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227975) (lf 972868789714862112) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682645) (lf 1035922482765021212) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342723) (lf 136354744336504) (lf 112713432342723) (lf 112713432342723)) (node (lf 139654017630414) (lf 134706148081774) (lf 139654017630414) (lf 139654017630414)) (node (lf 9059893259) (lf 8191246172719034187814) (lf 9059893259) (lf 9059893259))) (node (node (lf 11476967587) (lf 136350985551924) (lf 11476967587) (lf 11476967587)) (node (lf 120960037978252) (lf 1130496974353940492) (lf 120960037978252) (lf 120960037978252)) (node (lf 9445854497302812229816) (lf 7305604288900155785236) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 1409159) (lf 909834882237677636) (lf 1409159) (lf 1409159)))))) (node (node (node (node (node (lf 548869) (lf 139649520590974) (lf 999917877686157380) (lf 548869)) (node (lf 15235080355) (lf 105564659679296) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 1130514566540247052) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 6272613642368306118676) (lf 2056379) (lf 2056379))) (node (node (lf 112711552868493) (lf 123154631229524) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 139646433148980) (lf 1450033) (lf 1450033)) (node (lf 15101305037) (lf 1103473178908606496) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 738672807629848598) (lf 3162391) (lf 3162391))) (node (node (lf 85771907383428) (lf 126450682724376) (lf 85771907383428) (lf 85771907383428)) (node (lf 864795044787617948) (lf 1026940574693539904) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 134702523875376) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 8560081971703559094304) (lf 3195211) (lf 3195211))) (node (node (lf 6936696433977169445004) (lf 981870486713958428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907571875973) (lf 139646433149012) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944113) (lf 5534689831825006821388) (lf 7449944113) (lf 7449944113)) (node (lf 11542921227) (lf 8781695105466144456742) (lf 11542921227) (lf 11542921227)))) (node (node (node (lf 1597575) (lf 1138740) (lf 1071984269159415912) (lf 1597575)) (node (lf 1324114368627269666) (lf 119858310889558) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5436416017) (lf 134702523645972) (lf 5436416017) (lf 5436416017)) (node (lf 1720444884026638398) (lf 972867689397911572) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302673) (lf 139646433148939) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 8043645209526441345082) (lf 12550824083) (lf 12550824083)) (node (lf 105785658223678075989245982) (lf 1103473179177041956) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440925) (lf 972886381230080022) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 13422362648) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 13691846728) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526599) (lf 1130534360165761072) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 828753601907441700) (lf 3359067) (lf 3359067))) (node (node (lf 6375858207) (lf 1026926278626246684) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 14630469718) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007251) (lf 8781316788803793485836) (lf 2007251) (lf 2007251)) (node (lf 119855827861528) (lf 891809488611885104) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 4630683653) (lf 1008908580172857402) (lf 4630683653) (lf 4630683653)) (node (lf 1342097980609806346) (lf 15436447846) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 47834326425623) (lf 1103478675795738646) (lf 47834326425623) (lf 47834326425623)) (node (lf 1157564758855778496) (lf 882806691967041556) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 12819161239) (lf 1008908577555529786) (lf 12819161239) (lf 12819161239)) (node (lf 193520556818464) (lf 1103475378334548006) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 139646433132568) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197744801) (lf 8486511190180933402696) (lf 141300197744801) (lf 141300197744801)) (node (lf 860263) (lf 138001460625470) (lf 860263) (lf 860263)) (node (lf 3285391) (lf 101166076264484) (lf 3285391) (lf 3285391))) (node (node (lf 53328528777241) (lf 1116978477548601372) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147973) (lf 1144039664308437082) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523817079) (lf 720652911562194956) (lf 8523817079) (lf 8523817079)) (node (lf 837755301658050588) (lf 1044942878038360132) (lf 837755301658050588) (lf 837755301658050588)))) (node (node (node (lf 1138699) (lf 12885426187) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 981894675969933364) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558295504352788506) (lf 1130534358420930582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 1044916484390387732) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 10469212184) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 139650460008506) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024035) (lf 134704671277094) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 1044953871141371930) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305586188) (lf 15435874328) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 1008926176989413466) (lf 13356277955) (lf 13356277955)) (node (lf 7449927759) (lf 1130531063107223622) (lf 7449927759) (lf 7449927759)) (node (lf 3506553) (lf 882806693175001126) (lf 3506553) (lf 3506553))) (node (node (lf 864779649745649808) (lf 1117018062383415324) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 927853687049044106) (lf 17047519358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924200) (lf 6124994653782087483412) (lf 25233924200) (lf 25233924200)) (node (lf 1144000075715018763) (lf 127557845844072) (lf 1144000075715018763) (lf 1144000075715018763))))) (node (node (node (node (lf 286739) (lf 105562444922932) (lf 118760544010310) (lf 286739)) (node (lf 1351717) (lf 1035933478955040832) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1103512759985618956) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 7305631310497920057364) (lf 2105589) (lf 2105589))) (node (node (lf 6346382602072256233604) (lf 136347495596043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532529) (lf 1117012562409111604) (lf 532529) (lf 532529)) (node (lf 1826911) (lf 134702523744288) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 972868789043773462) (lf 3293463) (lf 3293463))) (node (node (lf 47830836387863) (lf 12482723864) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956063) (lf 1026943873228472384) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808136231) (lf 1103489672657010736) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 999900283084193824) (lf 3211601) (lf 3211601))) (node (node (lf 8117414155484147122316) (lf 1116978477548339228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412634141899923931268) (lf 1117012562409111636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 663601) (lf 6124985642184786214924) (lf 663601) (lf 663601)) (node (lf 102258473893899) (lf 8781695107665167712298) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1335443) (lf 139646432870411) (lf 1335443) (lf 1335443)) (node (lf 319525) (lf 139649520484438) (lf 319525) (lf 319525)) (node (lf 6107603027) (lf 1130525562193559572) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388927) (lf 7305658332095684329492) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302663) (lf 1117012562409111563) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 109963645616186) (lf 169328347742228) (lf 169328347742228)) (node (lf 140202833862815) (lf 1130500274499485732) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211553) (lf 1044917583902015510) (lf 3211553) (lf 3211553))) (node (node (lf 50031738740763) (lf 119860458373144) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 1035937872303784008) (lf 17114325151) (lf 17114325151)) (node (lf 135805726941351) (lf 138002266783818) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 8560036937906308562980) (lf 3162463) (lf 3162463))) (node (node (lf 14966595743) (lf 900805693018800156) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 1867862) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635)) (node (lf 15301926936) (lf 118759067615280) (lf 15301926936) (lf 15301926936)))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 102260353220660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 136904298930377) (lf 1130507970141470742) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 999900282278887444) (lf 3219847) (lf 3219847))) (node (node (lf 11879587985) (lf 17046683659) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270038) (lf 8265123232001670463546) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 141302345490649) (lf 134702523793446) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506485) (lf 7010528444612839030810) (lf 3506485) (lf 3506485))) (node (node (lf 8043618171440365453450) (lf 139646433148952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288670369) (lf 126457259802696) (lf 106115288670369) (lf 106115288670369)) (node (lf 860233) (lf 1130512371275055172) (lf 860233) (lf 860233)) (node (lf 3482023) (lf 1071957877390688292) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293649) (lf 125354795253788) (lf 53330676293649) (lf 53330676293649)) (node (lf 127556839325892) (lf 139652607492186) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523800663) (lf 828753600296828940) (lf 8523800663) (lf 8523800663)) (node (lf 864776899690758172) (lf 118760544862278) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 614411) (lf 109960223178824) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 15302492212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245066955) (lf 1130496975293464602) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 1071975468502990868) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 105564659515416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 8486403099391829803072) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 1103512761730449446) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 738678305187987488) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682651) (lf 94568469397532) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624729795) (lf 1117012568046501978) (lf 13624729795) (lf 13624729795)) (node (lf 13503584176538181550126) (lf 1130525565817438282) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3416479) (lf 118759605190694) (lf 3416479) (lf 3416479))) (node (node (lf 1008911880453062800) (lf 139648446742556) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112713566560397) (lf 1103463281961631756) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775325369) (lf 972859992816402452) (lf 136905775325369) (lf 136905775325369)) (node (lf 105564659515403) (lf 1071984267011932264) (lf 105564659515403) (lf 105564659515403))))) (node (node (node (node (lf 1106053) (lf 5637570571) (lf 999917877820375110) (lf 1106053)) (node (lf 94569074278532) (lf 13423181896) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 1103466581033435156) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 8191075026037589147668) (lf 2007229) (lf 2007229))) (node (node (lf 385041) (lf 119852807929867) (lf 385041) (lf 385041)) (node (lf 11879678096) (lf 136354743648308) (lf 11879678096) (lf 11879678096)) (node (lf 69825498701911) (lf 1130514567882424352) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 855785094336987158) (lf 3162395) (lf 3162395))) (node (node (lf 1252047977422446610) (lf 1008911876090232856) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 96114251527134608856825886) (lf 15302393920) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108608643271) (lf 1130514568956166192) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 891800692518862880) (lf 3375445) (lf 3375445))) (node (node (lf 2214846487) (lf 1026922980091314204) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 136354743648340) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899)) (node (lf 109960223064088) (lf 101166881570864) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1089541) (lf 112162668757003) (lf 1089541) (lf 1089541)) (node (lf 860199) (lf 1117012565899018330) (lf 860199) (lf 860199)) (node (lf 6107586579) (lf 1130488178931875862) (lf 6107586579) (lf 6107586579)) (node (lf 9445881521099733975230) (lf 765693305882492948) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 13691732026) (lf 12819308711) (lf 12819308711)) (node (lf 1008928926708908190) (lf 1130512369127571492) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 6125039693076896153626) (lf 3326241) (lf 3326241))) (node (node (lf 85232590957989897477251082) (lf 1671192) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 981894675970048072) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 138003608961118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 7010555471708161441828) (lf 3408225) (lf 3408225))) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 17046683734) (lf 4899528773) (lf 4899528773)) (node (lf 2056371) (lf 693631313797922828) (lf 2056371) (lf 2056371)) (node (lf 136348502523928) (lf 8781695110963702595632) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1237127) (lf 900825487650652224) (lf 1237127) (lf 1237127)) (node (lf 102266058326154) (lf 900825483422728244) (lf 102266058326154) (lf 102266058326154)) (node (lf 16644776136) (lf 1130514567211335702) (lf 16644776136) (lf 16644776136)) (node (lf 3350935) (lf 8560145015501272629268) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 900805692213133336) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 9150566947541339553850) (lf 16711688377) (lf 16711688377)) (node (lf 141302345441441) (lf 1103489671985922086) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440955) (lf 891813891624452122) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 1144034160575987736) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 9372062992111659581512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835915977) (lf 1103512763743715396) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506547) (lf 8781695104366632828964) (lf 3506547) (lf 3506547))) (node (node (lf 87046201075363972919787536) (lf 1026940572277620764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500754599946) (lf 126458870415456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040055) (lf 828759097855049740) (lf 2040055) (lf 2040055)) (node (lf 85771235786780) (lf 111063023091786) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 1663115) (lf 13690912779) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 15301509172) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675210) (lf 1130512368456482842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 6493974572352735019030) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 119858310889496) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224218816401005428890) (lf 125358017347648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474425509) (lf 138001058709546) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227973) (lf 828753601639006240) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230797) (lf 94568469659676) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 1144037464345657440) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 134706147213392) (lf 16040902862) (lf 16040902862)) (node (lf 3441023) (lf 7305793449980110340134) (lf 3441023) (lf 3441023))) (node (node (lf 3422871587) (lf 119858310889524) (lf 3422871587) (lf 3422871587)) (node (lf 112713499443340) (lf 1130493675819008012) (lf 112713499443340) (lf 112713499443340)) (node (lf 136904835801273) (lf 6125012668180596998164) (lf 136904835801273) (lf 136904835801273)) (node (lf 11543429131) (lf 891820483728162884) (lf 11543429131) (lf 11543429131))))) (node (node (node (node (lf 1597573) (lf 123154362794036) (lf 1044946171204337738) (lf 1597573)) (node (lf 1026915284114751620) (lf 119858310889556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 1130493676355878932) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 6493992585651732906004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647215) (lf 126452897726550) (lf 647215) (lf 647215)) (node (lf 1532083) (lf 16643981364) (lf 1532083) (lf 1532083)) (node (lf 69825364451407) (lf 1130525562998865952) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 1044936278686892054) (lf 3293467) (lf 3293467))) (node (node (lf 1677910037) (lf 1144019866924613656) (lf 1677910037) (lf 1677910037)) (node (lf 106115691405471) (lf 136352327729216) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777063) (lf 1130525564072607792) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 118757993873440) (lf 3539285) (lf 3539285))) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347394) (lf 16643981396) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1666396739890462770) (lf 666609716033650700) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 5637341195) (lf 1071957878195994672) (lf 5637341195) (lf 5637341195)))) (node (node (node (lf 565253) (lf 102263641784378) (lf 565253) (lf 565253)) (node (lf 860209) (lf 1144037462198173792) (lf 860209) (lf 860209)) (node (lf 186922681647172) (lf 1130493676490096662) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067201) (lf 972874286467776532) (lf 17249067201) (lf 17249067201))) (node (node (lf 270353) (lf 1144037459110920203) (lf 270353) (lf 270353)) (node (lf 16577405079) (lf 1035930175722389562) (lf 16577405079) (lf 16577405079)) (node (lf 1144036915530023070) (lf 1130525563267301412) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457321) (lf 7305631313796454940698) (lf 3457321) (lf 3457321))) (node (node (lf 120407194837147) (lf 15301509144) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421857) (lf 8265123239698251857992) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 1130511271360757822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 972874287541518372) (lf 3539297) (lf 3539297))) (node (node (lf 1318945) (lf 981870486714220572) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 9150593986731289870426) (lf 5436416069) (lf 5436416069)) (node (lf 9224480056518695862450) (lf 6272613637970259607564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94568469200907) (lf 909834889216999492) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 204817) (lf 105562176667712) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 1035933474257109044) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 138003206029334) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 891794095449096212) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 981870486713761816) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 15302344762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564941984) (lf 1103492970520854566) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244351) (lf 8560172040397571784730) (lf 3244351) (lf 3244351))) (node (node (lf 10477894764999764770828) (lf 1144037459110920216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1597507) (lf 136353133035604) (lf 1597507) (lf 1597507)) (node (lf 136355080093896) (lf 138001997496390) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408249) (lf 792724799251415078) (lf 3408249) (lf 3408249))) (node (node (lf 106113677893777) (lf 1026943870812553244) (lf 106113677893777) (lf 106113677893777)) (node (lf 113813212455107) (lf 15436906598) (lf 113813212455107) (lf 113813212455107)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929)) (node (lf 1008892087498440732) (lf 122058139484240) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1206973497100812292) (lf 9060401236) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 139646433132596) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956382669815962) (lf 1130531060154433562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 8191075027137100775446) (lf 3293455) (lf 3293455))) (node (node (lf 85771907383428) (lf 139649520484376) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 981890277923536960) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004452) (lf 1130514568553513002) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260743) (lf 8191102054232423186464) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638221) (lf 11544002588) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571876035) (lf 139653279219838) (lf 125907571876035) (lf 125907571876035)) (node (lf 909417) (lf 138004682965102) (lf 909417) (lf 909417)) (node (lf 85770966892568) (lf 8560181054193896308774) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 12013838499) (lf 102266124795962) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 1103478675124649996) (lf 1695823) (lf 1695823)) (node (lf 9187586568371679461560) (lf 693635711844433940) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 1409035) (lf 8560199085085080240196) (lf 1409035) (lf 1409035)))))) (node (node (node (node (node (lf 155659) (lf 102263909990452) (lf 1044953873959944260) (lf 155659)) (node (lf 12013887651) (lf 105564659695680) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 137998105182220) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 6493974571253223391252) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 688139) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 125358956036148) (lf 4362477615) (lf 4362477615)) (node (lf 15101304989) (lf 1130494776672829472) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 972867689532129302) (lf 3211543) (lf 3211543))) (node (node (lf 10470203524) (lf 426008) (lf 10470203524) (lf 10470203524)) (node (lf 1564735) (lf 119859653066816) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 138001058758704) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 882806692772347936) (lf 3244363) (lf 3244363))) (node (node (lf 8117288054694580748428) (lf 125354794975260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840311429) (lf 125358956036180) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449747505) (lf 5682263784414951669772) (lf 7449747505) (lf 7449747505)) (node (lf 9060122648) (lf 101166478917674) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1204363) (lf 136348502523956) (lf 8781695136252470034526) (lf 1204363)) (node (lf 15503515811) (lf 123156845822038) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502259728) (lf 138001058529300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141304358953151) (lf 8560027921910960783380) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1695889) (lf 1008926169741606923) (lf 1695889) (lf 1695889)) (node (lf 169328347856932) (lf 900822185693216826) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195727) (lf 1130494776941264932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 8191246163922941165590) (lf 3490077) (lf 3490077))) (node (node (lf 32437539397651) (lf 1144024264971190296) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325087) (lf 1117004871196672072) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526567) (lf 138001461477438) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 7305658340891777351716) (lf 3391835) (lf 3391835))) (node (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 1117012562409111638) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007219) (lf 6272568601973985820684) (lf 2007219) (lf 2007219)) (node (lf 119852807421963) (lf 972886382974910512) (lf 119852807421963) (lf 119852807421963)))) (node (node (node (lf 10000375941) (lf 1008908580441292858) (lf 10000375941) (lf 10000375941)) (node (lf 1342104577880973322) (lf 16644407416) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 52232641372183) (lf 1130500273559961622) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 891813891221798932) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 16643981323) (lf 5436219409) (lf 5436219409)) (node (lf 16577257623) (lf 125356808519738) (lf 16577257623) (lf 16577257623)) (node (lf 1585320401457250336) (lf 1130496976098770982) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375413) (lf 828753601236353050) (lf 3375413) (lf 3375413))) (node (node (lf 6862900449933387776138) (lf 123151745466392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 123158724870216) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032807) (lf 1130525565012131902) (lf 8121032807) (lf 8121032807)) (node (lf 3309935) (lf 118759605174308) (lf 3309935) (lf 3309935))) (node (node (lf 53330676293661) (lf 1144000075715477532) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906183) (lf 126458467762266) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121147495) (lf 8560009903114404757516) (lf 8121147495) (lf 8121147495)) (node (lf 837755296490422283) (lf 1071964475802632260) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 106507) (lf 1144019867529101376) (lf 106507) (lf 106507)) (node (lf 846773498580123812) (lf 1035937872303685684) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12765570287405265141786) (lf 1130491477735243802) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 1071938082557263892) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 1116978477548142616) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 900825484228100160) (lf 105015911276715) (lf 105015911276715)) (node (lf 1594330349826490402) (lf 1103503965637296166) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3408193) (lf 6125057710773940551712) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397525) (lf 1144040757645852696) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 125358956970074) (lf 13624713411) (lf 13624713411)) (node (lf 7449927727) (lf 1103512763877933126) (lf 7449927727) (lf 7449927727)) (node (lf 3539321) (lf 891813892429758502) (lf 3539321) (lf 3539321))) (node (node (lf 1008894837821505680) (lf 1144039660147687452) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982156300426) (lf 136354877866086) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 141303956300009) (lf 6493929535256949604372) (lf 141303956300009) (lf 141303956300009)) (node (lf 11543150603) (lf 130856380727406) (lf 11543150603) (lf 11543150603))))) (node (node (node (node (lf 548883) (lf 109960223064116) (lf 999907975236288582) (lf 548883)) (node (lf 3557072931) (lf 12886310976) (lf 3557072931) (lf 3557072931)) (node (lf 7449731143) (lf 1130534357749841932) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 7453205263087864905748) (lf 2105565) (lf 2105565))) (node (node (lf 7526974222789667537028) (lf 139647037456468) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 15033172020) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034775) (lf 138001058627616) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 828759098526138390) (lf 3326231) (lf 3326231))) (node (node (lf 1252017190694215698) (lf 105558753935384) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 69823216705583) (lf 123158187999296) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 1103490772168654896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 1044936279357980704) (lf 3244369) (lf 3244369))) (node (node (lf 8117414157133615890572) (lf 1144000075715215388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026930679425286276) (lf 15033172052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047094321) (lf 6272559594774731063308) (lf 7047094321) (lf 7047094321)) (node (lf 102263909990424) (lf 855785096081817648) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 1597587) (lf 864793392096739386) (lf 1597587) (lf 1597587)) (node (lf 7046750245) (lf 1008926174841929818) (lf 7046750245) (lf 7046750245)) (node (lf 5704933443) (lf 1103509461987557396) (lf 5704933443) (lf 5704933443)) (node (lf 140203773386943) (lf 747678907372978196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695879) (lf 1144034161180262490) (lf 1695879) (lf 1695879)) (node (lf 12819308723) (lf 112162668970042) (lf 12819308723) (lf 12819308723)) (node (lf 140202699612367) (lf 138001058660388) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244321) (lf 999917874599149590) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 123158993305624) (lf 50031738707987) (lf 50031738707987)) (node (lf 1144019871287689374) (lf 13422461000) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 131407143297191) (lf 16443179088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 8781397866791225835556) (lf 3277151) (lf 3277151))) (node (node (lf 10671579287) (lf 8043681221830785957916) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 139653278580822) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603)) (node (lf 126452897726488) (lf 1044931877553176624) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 13221666949) (lf 1144016568994218042) (lf 13221666949) (lf 13221666949)) (node (lf 94569476931722) (lf 981886979388424244) (lf 94569476931722) (lf 94569476931722)) (node (lf 136354476007624) (lf 1130511268676403222) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227907) (lf 1044936278552674324) (lf 3227907) (lf 3227907))) (node (node (lf 96767761850508) (lf 1144050653854679160) (lf 96767761850508) (lf 96767761850508)) (node (lf 1107986675349635222) (lf 1026940574290886714) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025179297) (lf 138001058676774) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 7453250302382673575962) (lf 3522869) (lf 3522869))) (node (node (lf 8043618172539877081226) (lf 1008926169741606936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197695665) (lf 9371981927318366765128) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032777) (lf 134703328395332) (lf 8121032777) (lf 8121032777)) (node (lf 3359091) (lf 891802891542118436) (lf 3359091) (lf 3359091))) (node (node (lf 87045020344130017658339344) (lf 10469687324) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127557845983430) (lf 1035953273654001760) (lf 127557845983430) (lf 127557845983430)) (node (lf 7986798679) (lf 7305658327697637818380) (lf 7986798679) (lf 7986798679)) (node (lf 112160655245323) (lf 999907981276201030) (lf 112160655245323) (lf 112160655245323)))) (node (node (node (lf 1155211) (lf 1008916276754251848) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 126457528238132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610245066907) (lf 1130500273828397082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 8560289130689348747284) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 13691617304) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 109964048269376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 972867690203217952) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 837764099160358940) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1144034165810774106) (lf 14161600707) (lf 14161600707)) (node (lf 140203773452495) (lf 1130534361910591562) (lf 140203773452495) (lf 140203773452495)) (node (lf 3359103) (lf 999900283486847014) (lf 3359103) (lf 3359103))) (node (node (lf 1335331) (lf 109962706092084) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 1130484879725854732) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303956185305) (lf 8191029990041315360788) (lf 141303956185305) (lf 141303956185305)) (node (lf 105564660129856) (lf 972885284402790462) (lf 105564660129856) (lf 105564660129856))))) (node (node (node (node (lf 1138821) (lf 9328820276) (lf 1044953874094161990) (lf 1138821)) (node (lf 125355869642914) (lf 13691617364) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714443) (lf 1130488178797658132) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 8560009907512451268628) (lf 1810621) (lf 1810621))) (node (node (lf 647185) (lf 123151745466379) (lf 647185) (lf 647185)) (node (lf 12886352016) (lf 139653278580788) (lf 12886352016) (lf 12886352016)) (node (lf 53332690001951) (lf 137999447359520) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 101165136740374) (lf 3195163) (lf 3195163))) (node (node (lf 10671546515) (lf 125357210992664) (lf 10671546515) (lf 10671546515)) (node (lf 11732696719620923834398) (lf 1144039662563606592) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 128108608643239) (lf 134701986218032) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 972886381901168672) (lf 3391829) (lf 3391829))) (node (node (lf 4228128799) (lf 8486340029205837201436) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 139653278580820) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091)) (node (lf 13691314200) (lf 118759605272624) (lf 13691314200) (lf 13691314200)))) (node (node (node (lf 106501) (lf 112162669420602) (lf 106501) (lf 106501)) (node (lf 401445) (lf 1144034163663290458) (lf 401445) (lf 401445)) (node (lf 14698569923) (lf 1103469879702585366) (lf 14698569923) (lf 14698569923)) (node (lf 9408965512754617893054) (lf 828759098391920660) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 139277) (lf 15033171979) (lf 139277) (lf 139277)) (node (lf 12819308695) (lf 102260353433658) (lf 12819308695) (lf 12819308695)) (node (lf 1144037465621479582) (lf 1130514568150859812) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 6272613645666841002010) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 139651667968024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1008916274136924232) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 134705745166440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440993) (lf 7305703376888051138596) (lf 3440993) (lf 3440993))) (node (node (lf 14966579351) (lf 9371846795140289593372) (lf 14966579351) (lf 14966579351)) (node (lf 5436416071) (lf 1026943874973302874) (lf 5436416071) (lf 5436416071)) (node (lf 1859795) (lf 8559982881516640485388) (lf 1859795) (lf 1859795)) (node (lf 136347495104523) (lf 104465953325118) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 1368199) (lf 105562176651328) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 112163071459380) (lf 97318390292645) (lf 97318390292645)) (node (lf 136354476007624) (lf 134700241387542) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 112160655245336) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 9371927876426256826426) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564942040) (lf 1130511269750145062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506491) (lf 101165405175834) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 125359358738456) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 15302492244) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 1130534361507938372) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539315) (lf 828755801064947750) (lf 3539315) (lf 3539315))) (node (node (lf 106113677910173) (lf 119857237147676) (lf 106113677910173) (lf 106113677910173)) (node (lf 1486230763019452426) (lf 9371981940512506298464) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783975) (lf 7305703363693911605260) (lf 17114783975) (lf 17114783975)) (node (lf 85770967367708) (lf 999910180299456586) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1155085) (lf 119860458774618) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 126450682986548) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029675162) (lf 1130514567479771162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 828750302432985110) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 15302230040) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 1035940077366984768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 125909316706469) (lf 1130507971483648042) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 7305658338692754096160) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 94568469676060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 126459139686502) (lf 1613893) (lf 1613893)) (node (lf 17047609550) (lf 138004682096720) (lf 17047609550) (lf 17047609550)) (node (lf 3506559) (lf 882796791798988838) (lf 3506559) (lf 3506559))) (node (node (lf 6644097059) (lf 126455380754484) (lf 6644097059) (lf 6644097059)) (node (lf 120960038027404) (lf 1103473177566429196) (lf 120960038027404) (lf 120960038027404)) (node (lf 9445854497302812360920) (lf 6272586620770541846548) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 123156846141536) (lf 972886384317087812) (lf 123156846141536) (lf 123156846141536))))) (node (node (node (node (lf 1138823) (lf 126452897726516) (lf 127557845188688) (lf 1138823)) (node (lf 125355869642884) (lf 15302230100) (lf 125355869642884) (lf 125355869642884)) (node (lf 1071978770998051014) (lf 1103473178103300116) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1720444884563640414) (lf 828752501322055700) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 9961593105864873607178) (lf 704523) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1466531) (lf 17046683700) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 1103509462792863776) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235))) (node (node (lf 2214797335) (lf 112163608395800) (lf 2214797335) (lf 2214797335)) (node (lf 140200686117051) (lf 139650862661696) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805324288199) (lf 1103509463866605616) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359063) (lf 1044923081460154400) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 864776895999770652) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854519879) (lf 17046683732) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2023669) (lf 972858892767887372) (lf 2023669) (lf 2023669)) (node (lf 9328820248) (lf 7305793455477668479024) (lf 9328820248) (lf 9328820248)))) (node (node (node (lf 1409392645) (lf 102260353220619) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667527847972) (lf 1867948) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 186922681647124) (lf 1103473178237517846) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018081) (lf 8560081965106489327636) (lf 17249018081) (lf 17249018081))) (node (node (lf 401425) (lf 1867787) (lf 401425) (lf 401425)) (node (lf 12819259559) (lf 12482936890) (lf 12819259559) (lf 12819259559)) (node (lf 1843297) (lf 1103509463061299236) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 720660608143589402) (lf 3195179) (lf 3195179))) (node (node (lf 102814874558611) (lf 126450682986520) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 8486484168583169130568) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1130512370872401982) (lf 1908841) (lf 1908841)) (node (lf 3228003) (lf 8560081973902582349860) (lf 3228003) (lf 3228003))) (node (node (lf 53328528793625) (lf 125354795237404) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047028805) (lf 1035953273251348570) (lf 7047028805) (lf 7047028805)) (node (lf 2040053) (lf 6493974566855176880140) (lf 2040053) (lf 2040053)) (node (lf 85770967089180) (lf 107764488208452) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 598033) (lf 105562445103168) (lf 598033) (lf 598033)) (node (lf 103915728511141) (lf 12885426228) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558297154224275530) (lf 1130525562327777302) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 8560181044298291658772) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 1008892084880637976) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 1117018064396681274) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564909216) (lf 1130514568285077542) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277119) (lf 891797393983979546) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305635348) (lf 126459138850840) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4765294659) (lf 119860458373206) (lf 4765294659) (lf 4765294659)) (node (lf 136355080077512) (lf 134704671539270) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424633) (lf 972874287675736102) (lf 3424633) (lf 3424633))) (node (node (lf 123705863938193) (lf 123155772080156) (lf 123705863938193) (lf 123705863938193)) (node (lf 120410416455883) (lf 1117019166726881382) (lf 120410416455883) (lf 120410416455883)) (node (lf 206716307161192) (lf 891789697402585100) (lf 206716307161192) (lf 206716307161192)) (node (lf 10469212171) (lf 127555697705040) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1206980094371930122) (lf 5772050443) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4228243495) (lf 119852807929908) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 1130534358689366042) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8560009908611962896406) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 109955995041816) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 125357211172928) (lf 12953559213) (lf 12953559213)) (node (lf 9003056068993060733092) (lf 138000118448170) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 8560036935707285307424) (lf 3293511) (lf 3293511))) (node (node (lf 121506840682637) (lf 864776894657495068) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 16644669560) (lf 125907840311491) (lf 125907840311491)) (node (lf 909393) (lf 1130534363252768862) (lf 909393) (lf 909393)) (node (lf 85763786211339) (lf 118758396526630) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 15235063971) (lf 125356809224250) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 138001058463756) (lf 5436465227) (lf 5436465227)) (node (lf 9445854496202495295672) (lf 8559982885914686996500) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 1409163) (lf 118760409792580) (lf 1409163) (lf 1409163)))))))
set_option maxRecDepth 524288 in
private def p35482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95467b51ad8b6a16a416951ab867e31c232ec3350cba1b428d4c5cd092a188a8d3c29b054d46966a0840b1a95468e038860504a146860d390f2843f06bc10f519f80e2180c30280dd02de0532875c0c921d5467608f811d183643cc5f7519b8ee21dbc86746818d021dac33051998a9640d28cbc0d7226d46561388273198d44fe6808cfb227e44a60d19128a2ef10342049176a32708dc65351918c0215da8c7c0dd21f946360fc8214a31718042b95175853645d28b6d16d186a064c61c5189821e035c0698c16a227091404f91130d7d461e0358244a30b180c67e908519f5460e0f9850d044946063ac86b6a2ff1abc8bec7590cc545ee899917b0e95452e302806500d201ac6358cc70362452a8bdc58719c545e6301840b081e45de66f908519b544de04f9137022945c606880d722e145d6153820505bd45ce3b886d0a2e343f4635516f8c0642146ae516d832a066c633516b8b6a16a488182cea2d3337c2868d588cd71dac33551679aba45746b851658ac62f328b1c049011945863b586bea2bf07841ad515d883245328adc60515c14566205840f1ab11956380809f0caa19fa328c65122af19e404f5155813e0e7433c91538eb21bea8a8c2b71a69453e1b184470741453630186010979452e86f802d04a94526301840b081e34548428d10a28f0d8c22e83da843f01c410f5145a10a35828a1c689021d45062028cfea27f034406b90fd18d944ce15a9132a27b44dc04f5135a26a027a89dc7590d1144e62238c4aa26f1a243ac8678a26b19ec839810ea2671d2c68385871a6144c62238ba4a25f066c0cf8c5ea25b01a40358c6ca1d701bc0bb90eaa2571da43425129888e0452893c2b519e91a6e3a2869aa24b08dc68351098ac62912659ccb3076a32d286cc605040209523a5d0d90c931924661822d19dd1926324874b04c2349486c90fea1ef066c08750f382d24422326c2311a491926607874b2242443465180b900ce182c30490f7037206d40d88d7f18ca31fc0c58155023e035c8798601021e1a1434386490c9a1aac34b81d10266124c4f650f78e964484302860121ee0cba891c76b0d2d4486305911f8c0a09ac137911b80e6446a88ec26f223707ec12a51198c06180484283ed1ad2355c6bb835f076644546bf9117882a12f237bc7690ded4456200819f013e19d433c86490ca21c2c37d8427091e0e6a889c76b0ced444634b864d221f19dc04f510d835618143008343065d442e35581d0a1db43b435551098c0a180c883c071029544162da85a900aa015c16751038c0a18040d58341065d440606b809f0cea19dc33c86490c9a194435586970d120744099848f022143fe1188ceea1fb06c486f50fb8d161d1435c50f98d0a1da432f50f7867e34ea833c07304a11aee03a90668ca7194c35d50f581960a52877c6bb013e194c33e421f8c0a180c8774217842e006c10f50f3832218143018193032a31fc63290f180e243be071814ea1db1da433a50eb808e02326c1c603081a10246becd69210a35ba3a5c74b0c0e16a42d08d7d1b0617e415a823519dd35f63a58d7d0bea34ea873c05703f208a23a5d0e721d6291a32cc6590e9543ae29f8307206a180452450e9a066177a873ca470a96360a872c05906ca0eaa871c01d21c300c410a50df8c0a180c86ec071029d436e20c84bca06b171481a50d9856a34ea86bc0b1065d42ce21185492131081685986d08407080c10285bca13b0c04244909ca1ab10fc38d85e30cb7196c3b250d3838a1312868c08307f5433e2e28622a19b0aa4865c75d21931db436446578ebe195c3748334a18f10ac21f50c58b9e0e5c22450c38baa16fc32082d50bf543068358032a17f072c262465d8cba1b9285ec4c508561cdc85dc719087d42e60e58336a16f130c85ac7170eda1cd2365c6cb066e195c37450b38ee21b1a809c563072e404a858c6a50e331d8438c47258e4a1dc435050af8c02174431950ad8e2a42ae3b887248ea7167439487610ea51c7e3b8871ea153181417882f30546093a853c6a5214b1d8436550a3805a00bc27850a18912020c0ef818aa13f0824127509d83ba020c0c5509b860218623a4c76f0ee21d2284cc5df212f130c84ac75f0ec21cda849c6390bf14246215843ca11f0064017838aa11b07f40fd9082a117420c844c07303f6093a843c31f05e112de1b684b6a10b01d4209836d07d50bd630282fb05e9420e30282f4a103029405384b4a0ff06dc25a507d8c0218f483dc2ff0c3141e605380b103cd41de02c83a6a0eb1bf4839c7450d1541c61d4906f8a2a147c2de506d815602bc019506b83fa07fc2de506980b2104c1d35067882a0faa832c0590bee174c1d75063883a02ca830c0e10875417e24283f6a0bb06b425a505b8ba617f282cc02f0209415e24984c68e5b1da4396505581b603fa0f6c48507f507a60f680a503d117fe22685fea0a716fc2ff50518b7e17442fd504f8c021814572504d819a412e1a68296896f01d420983e2896712dc05884b2a09316cc2d29047891241161818618a08716cc2d283012083122430c503f890a186281ec5bb0b5a06bc0d882cca0771274233840b0c3d40e607080eb031140de2e285390a7a14fc2b090358bc21884819c75b20631dc43b7502f8b92178a816c0eb029140ae24790298862117a5b9c42316e5) (ReplayFast.packedGroup 6 0x83e184833481b32fcc038820d034e43cc86f802d09ce180c302823b01b217843ad87710ede1d743b687270da6171401d89f914661ff4500820f05360b7c1718311061e0914219805d11f5036611b820d17e6087c03886010c0a02540de81a721be43cc01684350922139c5248a01148e036416a8a0e89cf182c302825504d912463008605153e2a7452991c105aa297c19d83090dce1bb43b686ef0da61de416f85950c4510d62da85a9059a443489240d986120362219c6c10d7e1d643b5864f0cee027c81d8433086a004a06cc29b22ea0b7c11b865c812b2fcc10f80710c0616d42d486010c0a318c1988095032206c40d982d321b2036402e84e7179a23342a38121023e304c8db8c5f1886037413d814d062e054437087310cfa1acc04f849103a5151e6488c9d191209ec18b86e10e6219f404f8403081210348b78c9489cf06c40d980b10c02139c6488c9d0c3a15dc65144e78362047c8e891b681b32fcc04a81b30322318c2d082d50662087c301860112d6254c48389690da203642a78c5e81b302f4300896b0b8a1814486829b17e601c430187b301a2003c00680d901a605348d881510d9e073c37786af0ece1d5c3ac85e10b3a1cfc2a384e68f6702f430189530c0a18044b58bf300e2043c34287690d5631f40ea81510926053406e91d918591b4630189530c0225ac64e854f8926474c4ad409598c6168416a833117e6087c03886030b6a16a430086050296437c0a880d101ba1b444b5890d0f66241c4b4829b18f231f460d8ca1021e1a2c2a78745012a02fc3618c8b067e47241698c83041e43641228c889943068c0d090cf05be1dcc364c76d0da5153e01c829b0d0a1a2c3b487450cbe1b0c031854f0bc21d743b686c90da60a9c16f82e3041e0c3c1224c7d817a06540e7810f22761aba63ccc630b422fcc36889070f661814486860112d6087c3058607187202f463c8c4706b208dc183917498f32fcc10f8c3900e2180c302814b02a20cc42da85a9067e472416991b7187a065c187820f21b2073c62191e30d611b4630580710c0618140a5860921be03740c78077043e1b422d0cc6317e6087c038860b0c12180c2da85a90c0e18141ad82cd231e06c40a591c9031e01dc2d086d1a33a304c0908c388b4316d42d48bf3043e0b3488282cf21fa00b411486050b420c1c300860712d62434483829b05be1b443b8875b18f225a42fc855112c131e62f0823b195d318e5f9821f0b6a16a4300860518c60b34633c1b1065d318e5f98c6323be246c6338335046e479c4834c678c0a2434300896b0dce1bb43b686ef0da61de416f8595237a188a631c21f00e2182c30185b50b52181460b8c630242047c60991b5188e467c06e82d3029e029486c829123de09b2631c21f00e2180c3028c8b1872047460d80dd029e31760528296982f317411e8c1723f2328260bc11f23f2318a5f9c60b0c0e2fcc6378c1718ce08c46388c6b056a0ae46398359186a047c8ef4c1797e631bc6389189047a31f4300860518f217d460b8ac917662ed454190cd8bc231a614d90cc982f2fcc637823d18fa31c463c85f5046231ac15c8c350c06180460b84b308ae31ec1e3844718e9305e5f98c6f18e2462460b823718d208f463e85f505ae01340f0810697e72fcc8d58bf3231216d42d486010c0a47cc61a82cd05aa0d34633811f12d624344b4890705360aa436786ef0ece47828f9cbf32312305c06d860b0c1216d42d491f7059631ac1a6822d18d2013407e818b1937032c64d4bf398f22fcc8f991f70b6a16a41658c6b046a31f48fcc5f505ad47de15c8c70a3e72fcc8f98c35023e47a463351f58dc619ca5f9d1f50c061804302910d18ce0cbc5f980bd032206d40dc8c3518f6047c031865f0ed21a143818113021e111c003800f18ea421463b840907b6126c4b551f58c02181403091f3065e06e48de8c7aa3e731cc8efc6010c0a477a8f8c365074d47be02681028ce31b14398867097e700dc01d8bf323db31a48f5c0cb04c20a428f4c0cd052d478e3a286c30489458e03780cb04c2458a8c4d18918e146fe3af86e8a313478c8c486010c0a294c54f8a5f120e0c2408e91bf18e5478e63891e323120b5c8f3811d186a31e415c85f518d608d463e51e78c0218144b5890d123647961849174a3c74624300860518e208b463582b5057231cc61a811d23bf25ac48683091235462663882d501de180430291df12d624343d9890712d246243b6875d23c3152c2f0518985361b2436982a705be0b8c107822d061e0c441228c6b0d820ae43ac8c350d1246228efc11d024230d463382b9069a4776635823118dd476e8ec890714f203cc4c551d9a3b203c407a89c2a3b3250407b88e4a3af12fc25951d1843e18048e851d598be18746324c9b84c20a5235ec74d0d79317662e811f1935474e304860709b9474605881b318be18748e7c57718c9473621690d48cb7196c38d51cba12a13124ccc99901ee2afa2f0c5c50bc1472603886030c0a053c0a5860b0c1200b400c80dd042a09840c751c7a2f6332a8e2c77323871db439351c18c062a2c24d8a82a37f0adc61a51bd8c0618044b589530936252a8ddc28d06691d7e3b0875ea37319f404f51b798e6087c6265121a21a44828dacc35231e304a8d9c7230e761dda38bc76d0e2d46c614d82a8a35f)) (q (ReplayFast.packedGroup 6 0x32f2585cc350d0a06a40da81910c16180c3008607082245dc1ac8d4d231201a404f86790eb21bec8b5918f190e334c66f8ccb0c3a2c2a8c7c231195b08b46564b0b866611745855189a3b247726a6d17723b235348ee5177812a1a140d48d4d22ee321c1168c82a2ef104461a819100d2027c33c87590df635348b5867b0e8a1cbc33a87690cd21a140d481b523b245dc8c7861d2312117467e876f23c630128c7c06919ee1dbc8f18c00a3131a140d481910946130467f91d90c16182430186010ede094c0c589db02aa45ee1168bf4a2ef182c30486030c02334c66f8cc70c3a11743b7818b17f205544ed517186c60f6a8b5c0b10152180c30283d307d600c41ae836704aa33e4663916b230935362088c35032201a404f867b0e8a1b7c33b876b0d7e1a140da8d4ca2d714348de5125876e109a6a6c0690322444c6698d4d0489444e30e8c3985b60c6261ac6850352304e05e80c1192d1a1634280a90c0a31046098c4304aa07ec1168c3c98271a140588601239e1a1462082792296317c8c4912523b230d403481910c0618046098c5508ba2f3430e8c4d22d630e405e9112982744948ec8c3500d2064405880a90c0642141f58c53005e00741ae83670a1a313c01e83b5073a1be437d876b0eb2192c33c8013013e035405e80b7182630e45f8817701fd452e2da85a9037206dc1695125815218140f781f304aa310a659c6030816103c8c746b999ea094c6574685a35a042434286b922d602941188c8f0f66322a3a8c1ad03723242393c76d0ea2167235cc685021216d42d48c8722d60b4a342ccb30d0a46b435c81b919d245dc8b8914b23b231ac08f80bd032202c4300831118fa1a2c0aa874517f219ec3b7809f198e09f43934cb3a35a1a1435c80b10c02332c2bb917a98e30d941c54bff809a03f235cd1d904621ae46378c71067e449235cc1910462047c05e806901ae0c4463e868b02a205543a291250cf61ae41168cb3067e2ffc8b18caea35b04248d651ed816246428d7c0d700d21cfc0984d4d815218140f781f3235d306e6a283b1016202b41db83bd1a7e47c469e473f8c06180434b876b0d5a1a668eb81d08d0b0cc408f80bd23b2064434c912518d601a418886850d161da43a286690cf61cfc04f91ed194e00ec11b8ccb199e306c6a68bf8a3db47646358069017a0a1c665916317f2478e01b8d4ca24b47640528231224a0a5c6375125832208c408f80bd00d20c4434587450cf61ae462e822d19653546282857a9a9b055403c4cd79a06094c6614cb3832202c43008cad03e609e404f8225229214142bd8d248d330cc40de91d90c1618240c58cd71a9a01a43058609037a47640c5811f03223534188822d04621a243ac869901ae05446598133026211746a88cad1a3a09040dc86b29aa31dbc8f58cbd195206e48928cb09a9b4764118822d1aa132ce0a8811f017a47640c886030c0232cc3a2868b0d620c4408981d118ee12fc84284b318ea111c63d4cb3837a047c05e86651a9a32ca6a8d1ed18dd353633d860b0c1206f48ec818b017a064405880a90c06181401e91e3210a0f9c1f6808b1a9a3544128840119f209e404f51e3807632dc11891e29967182c30491d9031606240318231045a32cc65b91e3a3d63452659c047016202a4301908507ce0fac1f68cb30116438266bc60b0c1206f48ec818b02a2047c05e8109032202c4054860318d601a406b83110d0a1a243b487590cbe1a6409991e319be42141f383ed19b6338c66b83b723cf00f403151e38b6a16a422e8ce903720b4a8efc27b04e2342a8ecc1250129474e0588601080e102c6b08d7f23a314bc2bd51c9807a0efc03151778c0645da8e0c2831a053596297919f196a08ec6b251bd876a0e728dbc505045146d618b91ab86620a5a8cfc0b10c0214742bd519d8822360a8c7cc95210a324a8c6c7450dbd320e6448253190543b604f90ed03a946263018409081a31548428c52a24b035c0cd806b05b604c41889121a2761a62362c7310d89446e2da85a90242047c6138c4b01b6441602a8119036a0b2a656c605195a446c67950fd81b640ea650cca118fd094e0fd8252a1e7027c33a876921971c2c213503b80aa06dc08c4ca185b6340a63cc34105ad1a760ce80690d3930b602a80db18591bd63ac86f498c70154616c1a90231307637187009837032c3b78cc704f6334c3d9c33f052d1dbe037860504b6094239fc6010e7d1d5e06d81028e7f0ff48bc87278aee33ba34ec31302621b84398869c8da7178486591a68da3012412e81fb04291af61a682d68d0300e405e815300c61a0407d46b399e60b6c685465d80e643622d0d1bf0675153e0a8815522c62ffa129c60500e6095c1294547867e0b4a273c04d2319124616d8130886b02dc03c8063086745f4336431181ae043a187c2db048508fe218848f08c1053e2478bd281b315dc692409597e603640a78094843f08fc35e8762829f087c038860b0b6a16a40d390f322420c3c166414da1be052e06e818e81b32fcc10f80d9029a30f404a80710c0618140d3814b02ce307408e88fa829b2fcc0a68215043e16d42d4802d03f243f4169414d80e2182c30486030c0a00640268049029a053c0d3818e861f0b4c86c904d04d503665f980710c02083406c8095034e437c879802d09ce292206cc0d90129) (ReplayFast.packedGroup 6 0x34aa639c685024e31cc67cc0b10c0646448ce8d6123a64772639c6850cba049c62781b518de09ec16d91d918e532a63018d7c98df180c69f8d47210a11746a04c4fa30a11746804127812a180c3028c6f024e2b4c6378127228e32a40c88d21189e06e43a891af1899313e637914723c647b48ec86850cba44b40c881bb0e96313c04f827d19f2035c6214c4f98de313a690cc6f228e478c8f68129235a06e467c91d498df451c6548603037a06ac6909217189a111c6a0845d1749049e09391471952478c8f691d90d0a19748968191231231bc04f92190c0606ec908874a98df451c65491d90d0a197489681910cee1dac34b813301ae31bc6265189824e451c65491e323da4764342865d225a06440979189013e33e490cc1b923e333dc13e8d4a99f31a1432e91d9032202c4054860303761d2c13e8c8918863404223845d240a33f434583eb0e8a0d741b386fd07360ed467c51899952064430186010cea1da43558c4f091a06e43a88699a312047c34c4c4f8cf21d6434491470d0a47640c881bb056a323c8c7914723c61a1405880ad0152180c62f845d18aa0fac8f88367189d451e65491e323da4764342865d225a064408481b5231233dc6a5827d013e19dc3b58705242e451c6a05217a3b21a1432e912d23c6064465491ed1a9633dc13e809f016202b4054860324270fac8f883671a79049e65486030256049c90981bd035206ac6909215a2623132909d1ad037247b48d6874b036a1a1432e860323aa484613e8c43226234028ead1ad036a1a1415a91e323b219748968191013e19e43ac8689191e312c90284471a6946b60a88ca923c647b406c91d90d0a1974896819119ee352c648827d02aa027c600867722c61dac65886bf2359129689686030c0218142528ad7026e035c8ea44a599420b6c6218d010c3a111c25251aba3b21a1432e912d048d32a606c8307012a32a40d485b50b5241341664ca9a35632a48ec86850cba44b48f1819123da470404f86770ed61afc34b82db2417482c09851aba3b21a1432e912d23c606448f691c1013e19e43ac86890cea1da43858cff19120edc8fd8d010982109a611cc8902a6308a654d1ab23b21a1432e912d23c606448f691c1013e19dc3b586bf0d2e32a4907c2db241b04dc905c00d048532a60a891d90d0a197489691e3032247b48e0809f0cea1da4385865f01b233fc64483b702aa2fec8b18ca90076109c0e28062a3571a1432e91d9225a47b48e091e30322027c09580d90cf61d1436f91aaa413310c61e920783e2090a902c11f022146ae342865d2382064405291ab0625480e0528294a403027c33c87590df619dc3b586bf076a0d7c1ce91ff8a0a08a40f782429597180c300860515ae2b2c22e91fd888e31528fdd1d90d0a19746368191036e47de8c78c42a3e7180c300861d08ba276a8e0c27b238147c633c87590df60d7401883b5236e0e728f1d1ed081e10046bb51af823e46ba8cfc3eb19f934863a88d4703563272645c2b51a6931be15a8c4a961745f438740d98d0a47640c880b10c022c2c63780d91a1606ac0da81b92266322c6238d1d0af6467c8e7811f01ae14146908d1107721034223811123a341d41cf40d9961602c430091d1229203628e8c6850cba2c2c679827b23b231bc16d8c73a25a064463951cf8c024742889c27b05b6092600882489b0709ec8894cb3888e18745654b0b816218042bb8b0a982f102c6594bf3813e19ec3a286df06252c2e342865d2266452c60b91d9225a064405880a90c062c2c5f98c7f194632840d481ad18ca35fc06b8d83013e19dc33c876b0eb21a5c37d813708ba35bc84283eb1ad20d741b3844707360ed46ab4bf3a3b21a1460b91330cba452c5f98b0a9967180c659841123c5450604f867b0e8a1b7c18c4bf3a25a0644301860117e6473c6449141035206b46218d0101ae44dc30e8447179a11748c251cf8322180c16d904f0c3a473c12386bf0ed619dc04f8cb323c7103c0d69144a3bb42146b651cf881631ce04f86770ed61afc1234b0b8cba44b40c88751192231cc67b8d4703522c2c626809f01ae19dc3b586bf0e0a473c22e83db002209128e7c1911616180c6a090851a7e46f62239136a35b1a1432e8cf723b244b40f88244982f0a3434280b10c0215dc89986070c1606f41ac865d229646b460b86850cba47646508c7f032234ec15c831318ca1b7408f80d722871d648a14c17a3b21a1432e912d032246f404f867b0e8a1b7c33a87690d5606f4301831317e62c1c16d812b19ea073c15c8c16a35b4764342865d225a06446398d4b237a46b404f51bd8c0215a458f4c7d823e31f28d6c67922d61d646268689231f047c1885159a2b235a42038d6ea313351c0db8c4ca2ef19d404f516b8572349a8a5d1df04ea33da342c0b10c0215dc3424d4d9a42146c6884acd85b62b32585c603081210346a090851a7d1a1634281b5161630d661a82810506334a61accef04fe352a585cc350d0a06d48a580a90c0a2c2c6778d4b1afe3534681825503f608b46614d4da3b231fc03481911b06027c33b876b0d7e31ee16d81f304852c2e61a8685036a452c8ec8603161633a46a38c7b1a9a340416d916b0816103c8a2d1451ad945ae6a68d0103e6476463d80690322027c33b876b0d7e09226a6c0a90c0a095465ec1fb045a))) (q (q (ReplayFast.packedGroup 6 0x440a893c33f1a691a2e6b683ff018201a437d86fd0eb21d1433c868b013e09c413c8d1d19d244341628c9d231e06ea88ac01f083635841db836301560ffc06080690c0206746598d0104f6027c33c87590df6440e1ce8cbd8a0a15ca659c6051979317e6798231198d305e1f5835d182d304e1188d189597336c562c2311a2104be68a823119bd007e3008577003e04bc609845d033e01a430486070c0a0ff420d84171ab235046598d6b03762b2c06080d7088e124c89b8ac504e213748868d149827117430085770c0a02ac20b812719f904be3009127025e09ec22e819f003e01a43008d6b0182100c04f86770cf21dac3ac86bf0df615dc6b58403015e304a097c45d0c061d440978075082e00941f54c1388363564121c3b7048607bc00881f3073a46dc66f412f88ba1d4467c8c132309007e095812f222a007c62f809d0c0218148968d47065e0cc463e8c9d220634d2639c0250165007e690801f08ba4454097812b013a180430281bb1a820cbc1988c7d192a440c696401f88ba180c30282db18e6008c00f8025015e09548cf5115a22a44b48a88d46a25b181416d8d0100e632f686c8255197a33a2893c4170aed445602a8c7308ba32cc690c417232132ce6a082b71a5931ce22e860505b631cc627807321b209540fd8cb319f3181403982550062180c20b83ea9967036466f4c7385b6304a629c0750165306e06480b29827117404e86090c0618143a88075082e0f9c1f5803106ba0d9c1fd8c13182e095467f4c1780d203041db91149827181413a80b304aa032c67947518c0a33f4342c073024f436412a8cdf03f603661168cb6813b025409386030c0a2b4c06c81ab013a030434282db1a891a16342809d0182198e32e8cfe824f049c04e80c122de35ac06c845d013a03040d68d70824f47b406c81ad035206ac04e80c10d0a197467f8c591a8a0b6c6bb8d710c02181465940d99826027604a812723b21a1432e912d032202c404e80d9035206ac0d686c119f2027c33b876b0d2e1afc3828663239e180c3319085182e449c06b813705b61d42248cc650922352a60bc6030c0233dc6808d030cff18745e6466398a633ec69f849181ae0b6c09b40d9813a049c8ec86850cba44b40c880b10c06181433f81b9036e1b048f680d9092242143318c170d2e1dac33b8d21013d305e099813501ae0b6c626466381621a1409381b90d82476432e912d032231cc331809e81b347b433f81b9013a049c3018605182e036460d90851a431a648d24c1b9ad24564202916e81b3305c0588685024e19fc0dc86c1036e027406c91d90cba44b40c88603013e19d433b87690ed6197c34b86bf0e0a3484842912701ae04dc16d8c911a82306c08f83db000a018a893cc4d18aa359688983da9a4334fc16d8d64982f47b40588685024e19fc0dc86c1036e19746398d208cff1a1432e867f23da02c409386c10e9609f4893467fa3da1a140938cf9013a476432e912d0322027c33f82b5036a305c6478603210a4764342865d225a064404f86770ed61c1433a87690cbe0274625811f228e0f6c6965147816202b41ae8005074e44061d88062982f049c6954c058cba33d233fc67b0e8a1cbc33b876b0e0a1a5c89681910c0619fc09a8133001e301416d8d3f210a0f6c6a04c058cee1dac382873f87aa461233fc1910c0619fc39f89559a7e42143a8c3d91a811cfe30186050d330b6c569467f8c06180467b8c891a02340c30e84a3038a2552327c67f013d027609391d90d0a19748968191016202740d581ad18de1b046278cf9013e19dc3b586bf048f0b6c12341bb98be117462a409d824e1a140c880b10c0606ec0dc81b7013a1b0434c8751092242148e791a505b61cfc8d7864e8e7f31942058c54892306dc0dc812723b21a1432e912d0322324c6298491023e1cfa3a8c65d19f6473c63946c18d8209ec13e8d3f239e352a360c65d19ee33ec8e791c08d3302740dd91d90d0a19748968191013e19dc3b586970d7e198c90581bb013a198c33a87690d5606e424681910c06180416d86991921198e33c87590d121a1432e91fb191112466298cfb1a7e035c248409d837606dc3a891ed013a193e60b8ca2813b1a1432e812718e60274094812b02a203648ec912d016202b40aa9101080a102c8b78c55180a356408f9163196e00ec0f882430d821d6432786630026018c1ae83b1074d440665483ff1aed31ce8c2840b1a051d460dd81b90d0a1974639875117e347048f84751837606dc095812701b24764342865d225a0644301809f0cee19e43b587590d7e1c143448d211aca42145f88751192a35f688983d697e304ac0a881b701b24764342865d225a06440aa918f17e2458c9044d6582a2324c0aa8c0322c6481c65a4d21a3b21a1432e912d0322027c33c87590d1247dc6444c7382a2049c06c8685016218042bd91cf1926055460191631ac906ee09391d90d0a19748968191189e33e463981bb1a421d2c13e809f0cf21d643448d7d18be463c64e4d7d9afa1a1432e8127189e476463981bb1a421d2c13e8cf9225a0644301845d228e421464a910118a9451e09391d90d0a197489681911926314c880c11f220135f609591d90d0a1974896812719f206446278c73037634843a5827d013e19dc3b586bf2355348634291d903760ad409380b1239e) (ReplayFast.packedGroup 6 0xff425e407980f209ec0ce801f00d202743018601013e19dc3b586bf0e0a090c56281ee95b708c411a8d4c8e8f06740349196848701e413d8069033a027c33b876b0d7e1c14562874700ae19e43ac86fb05b6090c6b54acb814e0a523a3c7470ac20e5403c827b00d2067404f86770ed61c1435f82db0b6216a429e8ac5159345a48ad4ac580d235f23a3c07904f601a40ce809f0cea1da4385801f024e02743018601097a193620e8d76824f180c30083b723ae109a03cc01f00f2180c300809d222d01e600f809d024e1d1c3268283033a007c034809d0c06180404f86790cf61d643a286fb0dbe01e432e8cfd159204a632e812f02522b6c67f412f813a4532094c65d0506029c67f91030ac646d203cc64d0506067400f885300f204a409741efa1b63562097c01f025e0274301860121b6336a097c09d0c06180486d8ac482530a0c0ce812f00d2027c1b1812900e619dc3b5864b00d2181412a801b005a07bc0fd8ca70076004c06a8103184104a604f86790eb21bec2869103182501e60398069013e007c04e860504a61dbc12a81ef00f2457433a87690cd201a45f48c0280f301a404f86770ed6192c33a87690cd204a401d822d19be2fe41b18078825319dc3b5864b0cea1da43348069196e2fd41b1803700f304a403c4853850601a40ce809f0cf21d6437d809d0c06180467e8cc710a62b2686d8cfa90a714348818cfe8c9b007c093864c8e8f45748ac464d9a0601cc86c8cef0c9a19f6681807321b233bc1168cd6848f09d413f8cca824f180c300809d083a12f200fc01f024e091c42982491a8e107e20f867c84931d1c034819d05b6180c8428d7f1ac2103c13e809f0cf21d6437d86b71592015c33b876b0d7e35c412491ff0d15092613e8248959335fc13e8d61230633a2429c127048e340403a8cb2848f049c1238747817a02fc64e8d1d209a34d22b6c53d0a1a2b82123c1271ada091c6a3856d0cfb322c674456d824e107e20f83e9813a18043029127065d091e00f81271afe102c034819d0506027c33b876b0d7e0fa432e82471a010fa600f81271afe102c034819d0506027c33b876b0d7e33a41f48c7b1a010fa60938ce9003e35fc2058069033a0a0c04f83e9083f08c468e43e98cea1da4334812700d21dbc5f48c0a825304a40094127803e0fa4093841f159234842bf8d45056a34c220fcc0f083e02f405f80c11a8a34648868c96883f0fa400f8c0f1a4209f43018127210a46740cf8069013e19d433c87690eb21c2c4298acb083e4674034819f1a4209f404f867d0e621d1c627850d0ad9313e8e38cd2883f1adc20f8c7290a7007c8ce8069033e0fa46078d2104fa027c33c87590d6e19d43b4870b0c06049c84286010c0a324c8968ae500d2067c13e809f0256313c429512d8c06421404e86010c0a107c69f832f067e34aa649cc731ab9313e33a87690d5602748968d3f189e44342608c9290a70274300860519a6214c197512d8cf244663ac86b71a9709f48c14c7384fa460c6714c4f8c02181469f832f221a0cc40e98c92981f007c09383e91593067c03486010c0a0b6c564861d15c92b2656480c11aed2b2613d919d013e19d433d87690e8a1c2c36f8603210a35a48ce8319083e35da342cc7307d5107e1db8493084d0fa600f809d0c02181420f83e90cba313c67b832f22660b14198910d1886322406b844718fa04ac564465199a608c468543e98ca2007c20f8d21024e027430086050d0a0fa461a827705020cbc6658853867e333a1f4c60300ea181412a803107d207ec12885a9210a16c429e919d033e01a404f86750ed219a45f4885307da022c607856322b604ac4f44d218e96352a328c41f0c06049c842801f233a067c0348d03198e33dc14086850ca21a2489f8c43056e33d2661c09f0cea1da4334807c981f1824300860507f6022c607860113d9305e3268cee883f049c00f8685083e1974627865d238201d43018cff18de029c60b4c6f8cba33fc8ce8069033e470404f867b0e8a1b7c681861d236a2b6e2c38cf28d0b02fc05b80c119fe34643b78c06883f007c1838c350c06049c03a919d033e01a43008605013e19d43b48669083e1874342825104aa00c40fd83e915b6303e0958ae497d300dc03e4adb813e19d43b486690c0201fc429808b13d9214e8bd8bf88d0b187400f85a90c06049c84285b10a7a18046278cc70a1a2fa220fc07500d2027430186051a06095401881fb07d2330c88c803b00fa303a0ddc0a7052d049e22e8d6b0182007c6b7919d033e01a404e8127062a33f413e809f0cf219ec3ac87450d121b7c20f80570d0a350489982c5221a06ec8c78c948d0b35ac6b786010c0a0b6c30e885301661a1406685871a291a166b586090c02181c30284dd192a130456d441f813a18043028cdf1a4235046c1832e862b1814342412788ba35ac060801f1ade46740cf8069013a180430280a7083e0e540938cfd04fa027c33d87450dbe0c54637832f1b06337c15a8d2c9b0708c4696833f1a290c5622e8d6f04fa35ac0cf82db0c3a0c541988587052e3452690c19f1b05049e055845d0c0a049a00fcd21003d445668e823119d1007e300801f0aed440e1ff83630d170edc1ce401f803e35b46b880ab0836358488a8d47196634043459151225d1a2e30083b7003e35b41b183ff0d16)) (q (ReplayFast.packedGroup 6 0x180406c84bc874f01cc059412780ea0f9a06cc19d048a01a420c841d186a027c33a87690e1603640938cda81b301a40ce809f0cee1dac38286bf0b5210742d884190a7a1054057801f01b2356434283d481b301a40ce809f0cee1dac34b801f013a180c30280d905b604dc56880d101ae143408c8c6481b301a40ce809f0cf21d6437d867d10a61434129910301b1091600f80690c060fac1228491074e351c6698d3f033e42146a09191186a027c33b876b0d2e1c143a883d48923180c20183ff22890e9e0ce824507d6007c034809d0c0618048c88c35013e19ec3a2872f0ede01641d38ce919de187445984a30982321c06680b2874f180c8428069033a027c33b876b0e0a007c30086050d720e9c39f82db15ae30040ce8069003e19dc3b5869705b604dc0688059013a0464248473f8cee1dac382801f00d22dbc33e43a7876201641ae83a68d73180c84286770ed61c1434b819d003e01a430086050d721cfc16d8ad7026a05445dc8c0187b6320a5dcc09d159a2ee469d473f8c06421433b876b0e0a007c034873f07aa0c5235cc6770ed61a5c33a87690cbe067400f8069013a00140078063026e04cc11682db02a21ae46018bb9819a308a3b7c6030c02358433f8d68894b03340f3424587d6007c034860307fa12946a38d3f033e421420d8d41186a027c33a86770ed21dac33486bf0e0a0f5400280110ede091467b476f8ede01f460047518c0642146a0801f00d218241ae800f06c204cc69e8235045a05446a48cb1078a13e4028916307ee0e32252c3fd07d6007c03486030c0218140ce8bb9186a027c33b876b0e0a12948428ca70ea22dbc16d83db15ae320e30e8d6c96df18243018601194618741ea8b6f230a1dbc1fb475187d6007c5dc83fd00d2067461a809f094a027433d87450e5e1d4464183b10cf21d6435b80af06ba00441d585050449329e33b876b0d7e01a433e9113194d1d460ce83fd19d233bc30e84a3097e13043a88c869907180c84286770ed61c1400f86011906329c33f83fd003e01a46514ca78cee1dac38283fd003e01a41ea8ca899470f6c6b64c838cee1dac34b86750ed2197c0ce80a7003e01a404e8005001e018c09b8133045a0b6c0a886b91806308e1a681e498071824301860709ba320c0e28bba894b007c30186010c0a358466d8d690c3a2b5c16d84a4977306741fe8069082e106c6ac8cdb04fe027c33a86770ed21dac33486bf0e0a0f54002911319f61dbc03e8c028d0b01a488984a599f608b41298cb487d7007c30185b10b520e5425291910a7a0fac6698bc71a410fae2529191186a0edc2008069013a180c0ce809f0cf21d6437d8c2307d603345dc80750d092ee633c87590df619dc3b587050b520e542d8853d0802007c0348bb90d16328c200801f0b520e542d8853d177219dc3b5870500d20f546b74bb98c0618041b183991ada35bc30e8bc887d710041db8395232219e43ac86fb184619dc3b587050d2e19d43b4865f033a16a42d8853d003e180c3008acd177201d41f5835d22ca1a2a5dcc6070c1213741db8401072a007c0348bb90d16328e1ed9168959b181c30484dd003e180c3028d7f194619f42608acc9773007c0348603000a003c1b1839900c604cc64a81c51771308e1ca839b073e0d741b18c4f22d235ba252c395003e180c2d885a9094a334c6118d21188314f45e3c50d178d308e200801f00d2180420b8d4106c61c045fcccbd22051c0637c876b0e0a0f52252c3b7080201a404e819d0e0230d404f86750cee1da43b5870b0d2e2fe42528c230ea230f625f8426984702bc00f809d18451296034819d013e19ec3a2872f0cee1dac34b80ab003e04942528cb304a6111c61e822d18812fe633c87590df619dc3b586970cea1da4385865f033a029c1db8401003e01a404e839b073e00140078063026e04cc16d8151084e19f425f81c50a1a079c6434701833a02bc055840100d202743028701194e027c13d827f19d2331c2238255188200b408c4751814e16d42d481eb069a0b2a380c417033a0edc2008069196e027c13d827f0ea2331c1b1876f07362fe438091f517d132de33b86790ed61d6434b86fb00f20e6a653c4170802180433b86790ed61d6434b86fb00f232f43454c9d815e308e08c819d015601a4302802d01a2036c12a813702660b6c6114079833a007c034800f06c604dc16d8750803f007c3018601013a01e425e4c93813e19d433c87690eb2197c37d8c8b80c600141cd4c7b824a064c8b682c5192131ce8868d44989f180c609c07507d5302e2c38d1080f301e400f841d181635146098d19226630861188ce298270274300860500f2302c6a28c0f865e0cfc6984c078cf21d6437d8c072205302e03c801f083a15fc6904c078a1a161c665409784ee0a046654079803e027403c80c1012e2fd624691668adb10646ae409780f202dc0608c0700de02fc68c8ac505b602d404e80970ada2b8602b80b2812f007c20a80968adb46442b68d76958b301c3b78cfe812f01e406080b7017e025c00f86010c0a19346b58d19180e0d8c3b78cff05b62b94562876b0df2017c2b1839c958b1afc3828ac48adb0e542d885a90c0a15b467140798c06007c300809d222e01e2121c3bd084d07be03a860307d60d9c01283e70166032c0f64079803e0274301860100f2) (q (ReplayFast.packedGroup 6 0x4452097c0d9048e0904097919504f2332a097c09d0c021814097832f082e107c6c18cde883f01a404f86790eb21bec3008bf8848f181405580d900d2317c12a81fb048e107c1399192883f03640f74247882e027c33c87590df607bc8c585050462440c66f41ef995a332a097c41701b2194406c80690c02091c03c4129a3be01e603c809e81b3027406c865d02520ff4097841f232246742488d21081607ba248d19d003e02745fa8608883f04bc1fe8407081a07be30186011ae235ac0f784b8825f0ff43018601080210141ff8491195212e48e781ef1ab104a606c8129025e06746398c7a825f04a406c865d00d204bc2b6910d058a107c8c8874b0cea33fa20fc06919fe107c33ac27d013e19e43ac8689192e463c62c456d825e04a406c865d003e15b48c88d450cea33fc33e8d768adb15b467f841f1a8a182433ec6030c02181416d861d15ad107e6bb831588363572097c01f013a180c300812f062a1a1433e84bd083d0c5609780d9058a04a432e801f00d20c543a586850cfa107c20a8cff1ad609f433f4685825e0364162812918b119fe04f917107ce19da33ec60322610c56301831122623162188c41d1ae104be09480d90cba007c30186051a8a1a6467f412981b202743018601025204bc0ce8c7b221a092625e8244825f04bc06c8601058a0ad48868307025219741888314825f04a406c809d049204bc33a8d4722ba34fa33ac65d003e02743018601097a182630186050d323402097c0690252036412486c1013e19dc3b58705003e180c097860912a9092609480d90cba007c034809d0c06180433a919117e2027c33b876b0e0a09246a39171097207bc6a042498cee1dac38280d90cba02743018601097a007c0348d01049245c46b646758252036432e8057003e01a4301812f17e2027c33b876b0e0a18248b88d4100ea484a304c12901b2197402b801f024a027430186010c0a182406680b3108622cc30e8ca08c1319ec3a2872f091a036432e801f0c0618043028acd0c3a2b5c25182db09823222097d1910253036432e8129060e443415a8c7b058a04bc1f5874b062301a467a827d013e19e43ac868918960c4408f8c8e87d7106c695412f8252036404e86010c0a0b141978331060e443463d82b5003e01a4301812f0e960fac20f84150c1209f404f86750cee1da43b586ab0e0a12cc25f9171192a315408f81d48c9b0e6c0078363022a3152304c0d9056a30121f5c01f2272180c5d2412f8252036415a841d1a6a04a4300841d221a181c30484dd003e180c5e68bbb092a2e92094c129025e067412284191a7d04be09480d90cba04bc5f8801f00d2180c04f86770ed61c144aa80d90cba04bc5f88069013e04a400f86030c0a329c1f586991a02106467d43eb8c06180433f412981b204a40ce819b22d63132094c0d90cba04bc5f8801f00d2027c1f586770ed61c140948d47082a45c46a0412981b219740978bf100d2027c33b876b0d7e1a5c1f5801f241e197468084150cf61d1436f86790eb21bec32e867d025233f21f5c12f01b2007c1f5916b0c0648521f5c069013e19dc3b58697014e036402b801f0c06180430283eb05b62b5c9008135026e18746ab815101a20354619854f809e03fa1f5cc6f01b104be06c865d003e180c302841d0836091409783e99a7e1a6467d4245833a067c6a3412f80d204bc04f824507d209ec69343e981b219741228cf4825f105c0974245882e107405380d90cba01a4122812f013e412c648827b1911091606c865d003e01a43048607037a1374097809f048a13046a3827b1a0109163018bba825f180403cccbd0cf21d6437d86770ed61a5c881868b00f2350206cc09d01b204bc1fe824523221d2c8ce840f22cd09161fe8401229a1242097c0d9025e181404e8601181d04be09780d9013a453412243158aee3482122c315221a182430384dd048a0fa218ac09d0c021814197833f221a323a122c01f0c0613045dd412f81b202743008605065e0cfc886812f0326323a097c12f01b21d2c302809d0c020cbc19f8ccf013a180406c8605065e0cfc198910d00d20a0404f8675045a1da46478caf0d56446c2a781ce825f027430080d90c0a0cbc19f8d3101b2106c302809d0c020cbc19f8d2b01b2105c302809d0c020cbc19f82451a5a0d8c881801f00d21c0206cc0d91a8a007c04e86030c0204bc1fe84bd0c06094c8ce8d7f081e102c8ee876e84a70ff48c8412f84a60364097801f0c0616c42d48419083a19342b68c4119c5094e06c8ce301b2094c8c88c35003e180c30283eb072a1a1434c8603210a0e546b886b9062a461235cc059003e027430186010c3a22cc05981250c16182406580cd158a325c0c5815523e51a160ce8069013e19dc3b587050d7e007c33e8d6519510fae00f86030b6216a429e876f178e1a12129c0d9003e180c300860507d635c46718d770c3a2b5c16d8cff04a608b465d4685803e180c30286990cf90fae0ce80d9003e01a404e85b50b52105c20d8d6b1ae2338c6ae827f013e19dc33c876b0eb21a5c37d8245229e316464e904d059509163008cbc81b3091406c83fd025d036606c8cd3048a02743018601097a007c0348419083a105469f8d211a8214341b1870122050f9e3b5870481b303641eac3fd080210141ff919119510366122809d0c06) (ReplayFast.packedGroup 6 0x2f1e20c83ac977306d43914b6fa2fe074256dc36515af106483b4ad18c5e15e2566c02d02050b7614d82dc959300c410d4ac5878a41da4aac51b075d1d3e27c874e916743ec112485384ca1862421c36520ed1dc62fa84548edf1b04885476da11a08523b5c365075d1da601182148ec318bc25e475986ca0ea23aac35f07391d4620d80b28e9f0d941e2838e8e9b012406482650e9705f4046474789f20e3a3a2c33118f919ee895867a8e87450c336474189f2085a39fc365071d1cee35c833686d70dac1b485bc8e73067c36047318c724142397c6b109851c8e06d81188e430f1c1d6471b823e19ea389c5f50ab90b46023875685930b242d782d08e13007482c470580ce330a381c05920e10176203805c861f01ac18742438182090a380c06d22e11bee13f87468de710248a7468181aa1a0221ac06708691bbe2df90648623065418846ed832a4812345c4010d151b8e0338be88dc3013410a46df8c0a421a2ffc5bf0bfd04c6034813080fb019c03e413380d204ca09bc069026d0f5e03683d6826b01a409a407b80ce01ea03fc06700fd0f6e03683da8db31d843a046cf8ec21c82351c76d0d451a0e3ac86828d831da48bb46478ed2191a35fc7690e051ae637786ec8d6f1bbc36c46b38dde1b3a354c6ef0d511a4e37786928d631cec39c46a78e761c8a34cc73b0e351a5e39d86a68d2b1d343a1464b8ee2192a344c6e30e251a163a286b080271dac009467f8ed61bca2cec7550b39192e3a7859c8027192c00946478c8e004a33ec2db033a09ec189467b81ae43da0c3c193030d19e6039909e8cef16fc84946758b7e416a1f1c07507c5024e0378092812301bc04844fd8b8213f21f2c07507c908a602b822884ab01cc12a424d80e60932127c073049d18de30086368c67180431942f18c0a0bc2318c6010c6118d630086348bef16fc2fb44778c0611da23cc60308f111ee301847a88eb180c23a43a980b20ea2047c06f011d0236037808c8233015408c44fb8b8213ea281c5c10a0513fe2e084fe8a03170428045f98b7e17e22fec5bf0bf917ee2df85fa85ef181417b42f38c0a0bca177c60505dd198e038902c829301c40a4414780e2051a23ec60308f90eae02c83aa875b01641d6424780e6091a328c36d20d1193631d8618830f01a406a8153026106160c386170309126624d8499228119260bb8047020d18260d684cf03cd15c626781e8875f01641d7456d899e12460d684ba883f41e425d43eb8e621b821f4c49514490f66371870887ab19a418ac7690d290c46069811b021d094e136825181960a5a124c02f0721091e3028254848b06a405941ef83f2086a097c0a5014e12f204fc09f0cf61d1436f8316825301cc3058605223a094206cc0b10aed027633d809e812b02cc0138118803f007c04a40798dee197a02ec06d0caa440a00fc01f00f2180c02e8952812f448c37c407981b2025c03c809d0e9644cc097823122f101e600f86030c0a04a434c8097013a01e430191a51a4242142078d5c825f4524692409d84a6025e06c809d025e07bc899809683df04bc03c809d025209c40f7806919c60b148c88c59062a0c4406b819b237904a603c8663025104be03c812f00d2027406c81290cba452c04f86770ed61afc34b8663049235120f7c231013904be0ce8d448253027403c8c20813b01e406c8d1880f30f5406c8129025e44cc324858700f1025e11891c680f301e406c8129025e44cc3248c0b012e01a404e81ef013e067c8ae8d1c83df19dc3b587050c06421468a801f00d20f62097c12f0b0e04a4122865d17e201a4097841f033a027c33b876b0d7e1a5c09281ee848b04bc094856c83df340c6508244825f036400f81ef01b201cc86c8ccb048232b2094c079025e04a48c882b507d504a606c8129048e4642097c079003e180c302812f0cba464420d83e884930b6c122412f8c0201e40978577048f106c1188cda825f0364094c6011a22106c8e78ccb15b615c203cc0d9003e180c2d885a9072a04bc03c91330c9214f4123407980f202743018601049204bc248865d003e0364094449181b204bc03c801f013a180c30084bd092215b62c390fe89230e542d485b10a7a180c3008d0b1996349468e861d0a1a2f22097d19100f3036400f812f0cba01e489981ef0922067420f4491803e0364097865d00f244cc094c1ef17e201a404f86770ed61a5c35f8129048a0b6c20fc5871a41091600f8069241907be30186050d662b4a094ccf30b0e340a03cc12f083a01e412282c5225d01e620b841d025e19741db80d9003e180c03c82b5058a04a420f827103de2e9220fc3b700d2027c33c87590df61a243268d35083e47f20f7cd1d088e311a094c3951a0233f46218363227e111c3478c1d073501e620b80d900d218040948417025e197406c80690c0233dc679827500f104be1ca80d9003e180c2d885a9025e14f40f7819d1a42091e2c38bc7199507be06c812f012e01a404f81ef0cf21d6435b82470c92460c8e3424781b204bc04b81ef048201a404f83950b5216c429e801f048e12441188ce919a633bc20a82db180e2b22248c3950b5216c429e86030c0a332c3598d250a1a2b42123c0d9003e091c1188cd30cfa33ba123cd0b0cfa349204bcc35012e19220f7c0d9025e07bc2c38c16825f036420e812f033e))))) (q (q (q (ReplayFast.packedGroup 6 0x486c7c0901104620ed47d790030522097c30c921d89120e2a90dc05900ae0ee411a8f78a433072c030886ea42f21540308790a40b02b405181eb240942de8fb85f5216d48560518296a42708d411e8ef2a3230be41ac47d18fa24642908c4830c31483e02b8e17046a380a906ce3f046a38a2905c0f523ba482689891b0a40f015c02a8329053a0b4a85bc0ad014601640108015079a0ddc16a81eb0206481485b879b1106072c42b50b780aa42dc40e92070f5142de90487a1085642dc21e520980aa072c404920781ea047c6f5520580ae3be411a8f1ea403015c900823b046a3ca2900c0571f0208b47a951f7a3be47da8ffc7af0f2a0e5c3d051fd80ae3d6411b8f24a3f708c41168f32a3ef015c7b580a3052e08c47ca51f580b2015c8f9c4e90a7147c602c822d1e8547b602c82311f25478e00a80230435477e02b805506460b228eec0f5218d446e30a911a9917199437e83b7191532260cb8c88a3b3095412791d7853a475617d82f0a37b06bc08c43d58176067c0ab845d00f60f548de51d38906063a8e7c6f50e0d471e20d83a8a38b148c8734f059e0a08c477f51c18162029c0f551bd81aa055c09951b78bb218ca8dac2fd208146be22e8136a35b0dd42de51ab814602841b3804f0065469623884b6a33f09e4112519d809e0e428cdc1a10229465e38c86e8a32b0c0c0c58c8301ba43728c9c41706ea0f926a3ccc722f529d617c8d46930f261c53a88e101ea26fa53ac0f101ee24f24c3c903130e03cc53a51918efa1e6c07b87868fa3463c3df80f50fa1463e07980f11025025602a8094a317015c1148029016546263928160a30b181417c8618a307175c31851398b8e177a83dc64320f5164e2c98595227145ee24384dca24f17641919126a2f306ac1d3516589d24592692c4fd09f6014469251778606022c135517186fa0e14019424980320922049c04b01253f1e7e383b51fa545be2e9916d8c8217e28b5c7150e3e112a8b4c07500de417a8b3c0f3218d45962a984faa2bb01d4038848308f1456e03a806f07ed16762ce8699087945660378027002e01c48a8c1030319453e24483f69bf338246fc81551b25381623f8e04a29b43248d8514b8552452635987670bc5451e037807304d54506180806f00e245028a2ce0102aa362a8a1d0c9234d381603a8071095211e26fbc0731bee450c0aa81571c09450e6fb806f00e6363c0a98dbca283121c0f0818aa27f03d41549131227b10b421f4817a27a205c3c480f70f3d205e07980f1102d44f63c087c301ea1f5289cc43f22670aa4898c6b30e3944be0378027002e01c40818184a25b005c0148214a24f18f431a511d8a2616f288dcc8704d937de037807300e236bc75b81591bed44560508296a227124c2304433806e018c21986e28cb7196c21f4db582b2054c6da510d81420a52885c201045143fe8e490f7a1f2043a86dc207041216f2611c3651845436611e8f70a13f09fc0d291568123011c065825b0121424e2e58620a11b03340d580b2a10f0334838c1ad016541a672483bd1c89419620d83aca0b7095c0fd824ca0a3466c3ad502d80a22fa26c1c6590ec501e603c839a9aff47142304d7d823a3a4a6bbc0c91b3935c622e83da9adf034c06b8d869adb03a486e4d6b89f2086a6b4c0510065359631d86309ac3176c2de4d5d84e207c48c3439388260e4a6acc195227a044a6abc0cb0121353685286e89a930d5c0bd86189a8f0c6c14e82ee9a8b1224045818e952b152c54a4d418e2a34fe818861e9a7b125469dd1a9098a34d635887769a5b1c643ba41078c821862080c10700320402695c41d0af10e4e1b683a887130e2400e83929a4f012c1f68d2586ce0e2a690c4930989119e24d84669a3b10ac38b843c9a330c241704d158b6e13f427d805106d20e2a688c6d5214a46c2685c30705e133fe2418cfe9a071c5c24a8d018e6a130a67fc14308ed33ee276803299ef160c30f44638926118a67ac7650bc533ce034806d195e33be21690bb0e5133a62e0861899c7072c2644cdf89da13ac0194cdb887a0ddc1fd4cd785f61862669c5c90bc6332e8df8336998f077c0ec80b2998703dc0b14cbda2e61a82171c29b05c532ee20e8574996f01a403381c702c132d63af85e29967190c30c4cb1882e15d2657c42d08c9306e0378c1a995b006410a4ca98912427418080b300de062a653c48108f5328e1b283c320ed3286025808e993b049c609836703d9325e026821a992b19ac37c4c91888e1bcc83a8114991f00fc05c8c8f062244ac3344c8f82b201ea644c27506660c4a643c5c104352fce13a833317e5320e243818e98f700f41da839d00f301e40314c73835e038c0a344df88de198a26cc4df0c1e1362637c1a1021d319605d804300f9317e0a3910701d611d262cc047020531560d4834303d5313626a86189897116c25a4c478a4a14ac2de4c43889a0b5a159c2b3057a0dc61b8836f0b7931061b5838a986b0d4c1a5861898670c0c136445f885a117a611c3c50751308620186c0982f13e42af4347868e1862607c037077a302e031843300f5300619782fd1801091602a8244980f0d0c8f44c0586860a5a601c2db033a04c2600c29d21052fe61af839a97eb01441c54bf1823200bc83b46ad83a201ec33586ac97d30dac1c74ad1883a2b425e4c419075d) (ReplayFast.packedGroup 6 0x1d0c02c80570fba3df41188faa8fbb0f0490d47a980b21da402c92450e891da63b483bd077e40423b4cff507823fe23a2cff7077a40323a1c34d24291ab60be861884c7098c02c80571dee0ec411682351dd63c6c3a38f13077a3c52131c26300b2015c35692531ef11ab61d8805900ae0ef41e08eef0d5a08c47ba87471ef91ab602c8f9f0e8e3eaa1a7c05900ae47b47b3426384c607dc02c801f01de015c356834f1a523d9c3d48487190647c465991ea869f0ec40fb92590e8a0ef4356874300b2007c02a8025002a314474f921d069d1d1692c81f700b20154751874381a61d1490a46ada4b207dc090877c84c707dc02c801f0762028c00a86110c2a185c13184dd0d5a1da40a881530fba0ef43a18db3011a099476a834f1ddd1f7602c8ddf22923b7a3b4c1f702421df41808303014636a23a1c059004a0054921914908e2495c6ee46ad8c2e184413184dd03ee048407783b1015a0094010801500ee05643be82fd030a4374238905f246a0ef41c58159024202f402c80551d3e034c0ca87428d4f172422486a719e9098e0fb81210072098c03b81590fee1ab4211805700b23de46e782310ed2097c7d242638f52372c0fb80ef00b2098c0c28db31bbe108c3ee42638c2e1854308801f24aa3bbc1a382629b9f016402b8f79045a3d3a6e5c05900ae452492d8dcf1b9608c46eb4dcb80ae01646e786170c2a007c0518347052208b412f8dca8f5307dc09080590f523f2a92dc1f702b245243fb8121007202b401086ad084648d40a382fb0f7548d602b80591ef2028c181830104620a447d246ad832a02f43564da985221da477747f783ee016402a8ea31b52108c3fb5149815a028c010801502e6452404647f782b21fdc3ee42638146098a777d23500b23bbc1168f368ed300543b4525983ee05443e840b982b202e403d5257a0be0e2a1eac04507a9495600a802310a60852929c2311f49494627484fa9b07360c2c8524f888e1e82926c2311b21492e11882371c354926714822d1c39491e00f834fa42a0d1e1a78346a48b17d41d88454a48702b401090dd05fa0522920c6b3055948fe72383b71c9148f67b682311f2d48ee7e683b71fb548e61db83b9203d48de12f86e0a46b0a141188eeea40f41442f0514985f6051a80bc5d10bed38b601280150b820e3a711c5d9240d07de85b81f69c4345248d847f786061fda465d00d0782405a0fbc1f700b239741e08e5f1196015c71683b10e8e08b471041f7876e0ee473283b1076a0edc02b8e2f1c4639620fac1f703ea192a919c6fd22a641cc8ab8007022148c627484fca45f157c2ae922d89d21402915c22d1ea148a627c8c968a77432415645378a7616ac29b4e238e8e08b47115227832a3ad28fecfcb23c70ed47df4747804a00543a34ebda3f647f26e1c4f923c51d0e01b874300f536ce6d98ebd02ae370a6d9c15902a636ca862c5c50c3d098e13182909e07022c1fd4de5868207aa634c309219d21be3ae90c9054d1ec663485e48f2f02b405181eb11051896312886f0f621e5c2fa8de50146016402b83b71ece0a5c8f64de59bca1e5c78187951bcb21bc3cb85f50f6202b40518021002a07ac08188828f2f37943cb811d023e02b43d880a303d6008400a8103241d379605687b101461e5c0f5805700aa379473f82351ce5379602b80550042005409081031be208d46f247978c4a1ea43cb46778ba219da3cbc79500b20f343cb83810f59395e01e806306f219fc330481d885643123d8c81d0f61232e02c83b7077a395a40ec05510de3a1c2fa80570592477c05780ad08a212ec2ab881d1136008400a8103110606f418384c50e6640c48d488ca9107015487d481d804200540818883103a03d47265225876e0ef47dd516d992a01ea743c5d505aa45b2437d0c3015a028c0f5922700b2175474383cf0bee21bc31c92251e413a1e74387951e07155c3d64e87815a028c0f5801500463bec11682311d0e086c2ab886f052e3c0a913c625218602b405181eb0f52016402a83b71d4a047c78b47a988461ea2910d0c91eb71b9c793c28d067531ee1af8c7a9ddf016402b8f27046e3d6a312d2210c4a3bba912c0af015a12ea777c0a31dde08c414b8fac9ddf015c7bf4e8780aa3a1c08f8eee9df7015c02a8e8d023e3bea910c2d50c4a3f8c05780ad244218e425d5221815e02b42fd85d1097543ee87d811f024237a287dce09023a39da08ac22521f6045285bc021002a040a73ec2d503d5385608f8f0c9bdf02b405181eb0602079a312c0ad216e02bc25d9225244242dc05680af0976189405180550042005470a82d503d639f409081031bdd385685b80ad015e12ec31280ad0146008400a811d023e0b540f581031c2948962fa8fdc8c4b18942fa90b7015e02b425d8fdc9a7f34fc399522380b23f3a312d0b70c4a4886056805700aa0b242ea82cf22da0a74197521f8e5e188a90cc5630c3d189685b87b90bda1892397c72f0eed485e19a92058d721de2312c62505aa1e42312c05700aa1894183830905a60a743c5462580b2015c14683350dca40c431186250b96158429d87ae9a8b0c0c6a25201a1920aa2437c86f0f2a072c42a51f7823e04846f550b7a3ee17d485b82d5240147d68fa838ea40318e430085bf240a485c90c87a9038e1df43ca80a300b2015c01280152402)) (q (ReplayFast.packedGroup 6 0x7ac0c5465d8cba4bc297ac31f06ad4bce0c4818d019207aa854c14305fa4b7431490a88cf30bbc33c85bca5e318f418f8634a5df0d9c1f252ed8b82181415184ed0b7945268a48460a5d715442fe52e9892a1cbc86252e783ba0d62972d2170c414b1e18d829d258d4b8e29c853525c3106c83b52df837242a296ec5c123694b6e8358214a5ab175414e82fd25a94b6614e832905e14b5e14e832905dd4b5617882ef027604fc3a392c69c5b175c71652ad94ea0c6c95652d3892a434a953c639254d14ee29d85e4a5a346a45d252cf838a057a944c49325114b362ed84ef0b794b2e1279082a39708c47b550cfa396178a685d0cf024a342a964c5bf0c0a0a742ea85bca4a7494c12752c782320b4a32bc6570bbd4b1684b85e0a5870a7417b52a9850a4aa2868c48921a14b0607a843ea57f03d4948525389da494a8dac60523694af624d8ba8a57703d493652b9848209b295bc0c90119242e079890aa56b167c2d18532a5670a7453a831b0baa0b543a382caa537125430f5131885644c267dc50309fa0e1c67d515185fa120494d83df0286448423b85b70b76422c178850107da0e1c127818b22a2008c8bc52b1853a176c16752af88a217da46ac0f511a945460419150a55b1d1c7d052ab80ee0592899d13323b94aa60de833aa54f174431852a5a1222a0a890c48305fa44828d6c37323594a8e17c829d06360bc2950c429087d4a7e07b926ca53b0124047526d8b2649b294dc439028a11da32ec5af0cb94a6619485d90c694a5e8a48440a17b125485e473b8e761de294ac0f719e5335e3028cd6a527071c0e18956a52314ec2f1528f8c3e15fc26151fda3fa2692946c1c711c94a2e0178c12a51312545d14cb58b8a32d2943c2ff020d4a1631c91bc90e700944394871804a21c2917d22f0a054a0e0168254a4ef02c493b4c05980a0cea680d1c31a014a06017801d020549fe1c08c6aa4fb16fc31f86188b4316842f151cd81ea473293dc0ef024a063266dc4890eba1c5c66d51838c76460a102c20505b949e61ba836709f5082610481fb09f949de12a8031182549d62a485dea4e70e048b25271859a49be0d780e3029149b62f191958eba432438b9194a26344c421f50ada15a431a437c86f0bc949ae1838620a4d315442749268a4a347d421f52198aa24942288c5cb243108ae1158510a4d3174c2994b198ac62c62933c563173149962c685811ccd498e07b80f511d114ee29d875ca4c303dc07a88d2a4bf353419d50d58856435292ed0ab0e65496e00e821aa4b3008c12a41078b7e041a84ad0950bc9495e1718205234d4956264858d0675414682885e2a4a707ec2804d3b892a0c240e38d3aa49f03dc86352458a7a14d42aa9076a487113426b50d581ee435291cc3810a0143562e490d4a46b0e0c1fd522b870e084c28050938ac6424a90ec38707f5486e2858ddea42715042b18ddea3ff009440751fd838a245a8fad131055921ae012886aa3e3071c0af51ed840209528f5c53d0ab1471e0528255005a051a8dec5d10c6946be06e8104a33f07ec10d5195887e45262cd82a8a1d312546ef4f77890e4652645c0c119153c169098f049923068c6484c3984f630e202ec0c100b93c0e2dc8f7698ab033462a4e8b833e46ba6d4c0bb00f5119e2188466981f02ec607430f84f60c3a380c4070e011a06090868099f300dc21a4c7f8906452263bc0511d1531d61ff8da898db06cc6e740b9807e02e2635c4891e051b8e07191bc8dbf02dc371465d85f21b7a2ffc63f0bfd16a6034860300da31dc8428c7500d631b432e8c6b19f231fc2d885a921d13df631e8f7ca02f18e480b44df8366137a857c639215d45260a18478a243050c23b85bb210543e6034806b05c543a6286853d118540ce20c8ca282c7058c07b88869fef32bc4434fa58aa217e415a85349f430a741654f9f8b92177a7bec323236d3de601680190435324e6498001001601e27bbc2f105ee0bec33c474b81921d2a7bac5b90a713d3e2dd82ce9e2743e40314eef83e6467a775c63b0c693b7e1db87689d472d4c2b18b4c9d43176c27485329d3f420c12b908a919748e44654e8b84ae13e40fd82189c5b16f41b584ef0065377e2e290e90c3d36a61b083da99eb146c8e347478402093a3a1c07500aa0b1c16182030b7a0dd401945eda24204da1a3c04b0119098e1af840100863194382866d021a454c1cd41f783ce41ec0f240258762098c01281f700aa015c1db83b91d5a3a2c3a3822d1d0907de02a83b5076e3a82012c1f719ea1d0c13183b5076e0ee401290030bea0ec46d480571eee007c1188ddf1f424004265834683ef33d413181f7023a0ec42f64ddf83ee047492782628bdb17b422b402599ea1d0c92280249bbb10b421e402583ee047401245eda49e1892012ccf50e86098c1d88025002a37742f691f523fd37761d8845519e9375e30f90330bc50d1e1a382d69b9f11c40a44dcb842a14026e1c5c120f536a67168d4e9a5310ec2de4cf584c60edc1da8fff00ae3dfc91c83b10e8e48aa659c6b10991314619d84c9180b1ac437547dd8b5a16ec169474384c60ee41db805900ae47f47b58fdf045a370c7a2434f8346111c08842638e860d3c3a182630fba028c60247dd80aa015c16447a9860e0b223a1c7a904c61d0c3ee8dc31ddd1fde269907a8fbb) (q (ReplayFast.packedGroup 6 0x192e14d864a8cb7196c2ef53df9a3a1d729eec05900ae01542ed93af0b720b4a9b2c4e900b2015c9b253db86ee0f329ecd0db23b14d6e2978228a48712149214c8b8802322a61cc19d18714bd631e92f4a6a3022c9ad50a1890a42828f3c48326a135261808d4897e7065c5f94fa58ba63e92376c3bd23cd01e608f8c8b076e41cc376800f000601e292fd25f23614f5e14780b2a78b18ec23f93c4a7ab013c84780fea7a7423c9b753d181ee46c29e7c04f07154f3625684dca14f429c8d853cb83c60c929e4c3df08e94f1e8438354864b0c9405953c58952137297ac2f925e94cbe997938e9d33071c2624e4b9c96047474c53c384aa09b29e0c04b009e061297bc07100de4bda9dfc06f00ea0fe29dec07100ea11ea9acc07100de02840549358a77716b42d780eca773140c27e84eb07154ede2dc85ab05994ed68918660a76714b42de53b18602078464153af8bb614e29d6c4ed042213f29d5c0e1031908261048254a753069c86e53a7831e062c06e91eea74b00cc09f9302857b0af42de5009853640229d1c1ab270207aa9d0c07100e6420a9cfc611031d40168028feea5ef028405492f6a72b01d49ca539d83720bc2804c30905bd4016802861d20114d460a09350829b18640a6818aa73712ec23c539980a213ea6d4c0431b514c762dc81fd26394e5e0d890dc995b00b4656539586ce00ca6f6ce7b1c26047c6f65393800e1b0273dc11d024239ea882d105059d1b2e36582a6a72310641d4538f86120cda9c6c3e107e54e2e09e8476a71316b497153878bb64d4c2de53718072018a8fdd37123f63c929c2c2cf2707039c2de5381814a0cba9a9c29f270128de02b9352945b28f451b848f14594dc611b9370a7030a84019537f9f163fcc16d8ee49baf17146eb535da6ba4bca9becf6d045a3d1a45dc1b5065d22be45d88af091e228a9bdcf9b04623dc29bcc48d1bbd4dde045914ea6eb16ec1655373891e25329b8d1fb1eb14dbe0278102a6db17549b1536b890e49f29b4c0df01c216f29b3c0f521794d962a885d30a714d8e15082caa6c306ac197535f847a08d47ac535d835a06229adc48907f14d660f58184908b211424a883ca6af17d47df53558612424a9a9c055015a0cbc1644f77998e02cc0408f7690ab00941468854a6a310e423b534f85ae4c3a9a6c43707c90f7682f8c9d07ba1aea3f8c0250fe14d2e7cb8fdb0b0e3f9a9a4c2d7059d4d1e26b84e10956331a9a2c5db0a6946ce2e691b30c3d4d0e9028620a683174c9a04c7f85fa050c178832718fd4d0631f844d24a715542fb4d7f8b9a126c2188d7f0c3d428631f844d09c131fe17e92530bde050c96590a1004602cc1ef84a718fd0cae17e832b02760bc296ad2d5205d4cfe0a182f0944f126c5134d0b8936342a8d9d1b308954cf62168d0b8eba1d6c8e190311a16118296ac75d0eb61d9438b871f0d624b52828c5c520a132d68d48cb50ee94cee0a192a2a6731afc3344e2d9c5a1b1a99bd2e701654cd62e68431093635fc31151bd8c7246f499684b4a667114480b5331824a06222f7c5ef147d34fe69f84c487d3124c1f44cb3839632ca997cd4d05514cb631c90af083a46f2566c01b15994cae20a84b4a653105c8d68c128ea301643a8532782864c1a992c0ef08854c8e24784c4a6430dc41d7531f831231640c5531d89f6014410a46798c0a19e28b5c42b22d54c6e2ab90169f4b13a47d25319883a12d296ad0c708964ace08d84c49c5b42ac2304d039a064242313c4950a2117be31392b30c4e4b542f74871809606322f7c5ef02860bf431384831c5a0a7443892c8a1c345c427d508ba1c20e2a2f7c5ef1476422c31353178e8e42a615a82eea117286417e829d2116049483092531442292451984932226189439490a90e3213ec1bb8ddc8bdf2864313829325ba17bc2f88a0f051a3e5a98ac02d006210ea899c0f5226521c621c92cb003621c296ac32925a94c4e05384baa61710541f252fb81ea44f2313c62714314be63788378a5db13a427f52df891a18d290ec1cb0675425e84b85e2a2a3006c018838aa11738b484584fc9ac317042748d60a22710b488950a989da13ac97d50618912021c90e4e2d8b7213b4965487182064c1a313d2dd05fa189c0a188711c5a18a41798073215138b617e8627028621c47168489097602ac05783df083210746e58ca706fe0e041c385ad0b6e16ec21c803321061d1c104853d0ab938b605492de9b970f7c1f94871a2a231fa313d2dd091217043028dcb06fe0e041c3930b25da41848ad887105464bec313802d041238b42ae52ed9b960e0443882fd09124be49858dcb070e0dfc97d85d925d9189e17e82a325f60bbc31392eca62300943ca52ed805a10ec976530d85460bba985d30b1b960e049518a75027604fc3a392c70bb6093c2ae8208a617191496e525380e200a49654dcba61a372c71192dd05fa4c2c2d7862724a60bba985c48907f64c2c037808725da4bea987c11905914c3696e864524a629d2985c2fd0b6e16ec21d8501027e422a6e5c031003a13ac6e54d01847e123c6805309882a105c953530785fa4bcc1789305835606222a4c54914d14c0e17882f300e60a8a980c07100e60bca97fc41d20b94bf605080a903d644ba97dc2fd054600cc09f92ca85470a8c1528032a5f301c4037818ca5ef) (ReplayFast.packedGroup 6 0x44417188b50c4a18e424686350ebe42dc43e80f50f2219dc393920f091a072c893885c8f2317d48ef87968ebf044416f802510da4c6c44d4727815a028c6f246d5a26246c21a8c30725bd0b7e08880ad01460d44246862505be07ac22987271c461b52393c055004200543d242df86a2123405680af096a044416f863d0c4a0b8c45a801f00ae0154711832305a6169c36a8727104e40bc3b286b121a61efc18092108e4f388c36a8727109a40bc3ae871723ba20e2393ce230daa0b8c02b805506460b4c2d3863d2416222c00f80ad014601543c88e7b1bde48440f346d58f0e1ed4393878a85bf0d4424682de86a30444893811106a21b543eb88b5015a028c0f5875f0fc6072c711882f2416215a3f1c351014602b40f586d500b2008400a880106a2028c05681eb0fc6044436a87d700aa39dc11a82d70bea39fa3afc0551012072c3f188131cee1d7c118833a9027072c02c8021002a2006223811d020638323f1c05900ae015473984471ded1d7e8ff80590dce1ba438b875f205e209c2fa881327b642423ebd127015a028c02a8021002a07ac3d2c1031bd91e462e48e208dab009408887870f2a388c3c586d50e4e1ed498d87ac8e4f0a6c2e4902f0eba432438b91a70f36083421590910e4e0ddc27185010f591b5645a811106a2123c3d287d708a6388c3c58787224e1e4431c9285060e0cdc37390c923621f4424186d48faf449c3c888b5091e1e940e3877d0906114c31c86d58b7e007c822878286a3044431283510f6a1e1c8178e230eba1e2c86491a708a6015c1168f8286a3044417180ad0146015416f8fe31d5e047c79081eb06a20d0431a42df8c4a114a0fac0bd062200e47894111822207d42ee845283eb42dc0fa87a103ea206475381f51142189444988191146044405780ad09760b8c31288b5015a028c16f85f505aa21740f581cb241d0b7e05680a300ae015401088830f2e0b2416781e70fae4b1c18385bb0906211423b81251a220b7a0fac8b503ea209c41584950c4907d685b81f502220b8c9f680af015a12ec45a80a30c4a224c24a86d503d6219c3cb81cb0bea483c07a888e8dab22d43128495015a028c16a888303ce120c3f186d50e323c623f1c05700aa0b2416783070b760a7423b884f024a2302222c401226907d622288b4822302bc05684bb116a42dc08881f4888b1ed49f5862483eb015472593eb1fc5044685b80af015a12ec45a805900ae01543f188010b8a47843ad9031022212548d490151f063abc734827f088a486c06981a1023a043c0fa88b2822320043f191e10eba1c5c2e290b7015e02b425d80a300aa2064088889310fa1e846f680f503ce388421f81510852491a088c02500b2015c02a90151f063abc7348dd720a2486c207839f01a6068408e86fd20e60442400c7e3216e02bc05684bb00aa200445087a11bda02b40518e7c900322d402a84950c4a3abc734811d0f691f8e85b882b114602b405180550f7237b40f582d51ef6233a3ebc0ad00ae008414d92c71089170e902938e85c717642e1862505c64fb441345c38baa0b8c45a85d927cd0b8e40f82e31dfa22d442e84950bb2219a171cefd05c6176444942e390023bf440f88b50fc6120c2e185e30eba1b2486482e3253e21f424a85d9111d0b8e24682e30fad1f8e45a88011dfa123440f85ad08ee04948bf81c7116a12342e185e30eba1b24864934f05c712542d685d90fc633fc1718a36a69f16b49a788c1248d4d3e2d693ef0612491e3eb8cff107945fe2e18e9b8bc61d9c35c8f2690033bf445a85d922fe2062171c59f0b5a33fc241884f08ee469c092820d10020b8c1818241248e099a70ace151d353bf677e80ad103e177402b802120a20c1c9a753ef8bb2228a77ec81f014602b40f588b50b8602bc02b85d910ce12ec3dc81cb1dfa08c42d0532789064c9a96ac2fd05e1231636488c0903f02bc05685d90976207c45a88c525aa176c2ee805900ae015401080150206114c7c18eaf202a39a408e921b0f5d4b562e188a3111e10ac96a87b8a44704ac11f481f8bb2207a460c29b05bd207e40f88b5118a170c46088a32446211414d93eb22973a9c8a552239182224c246881f118a170c2d68cff0fae22d405680a300ae008400a93eb01fa079c07881c525223ea61168e02918322d424a88c5103e16ac817875d21921c5c7d4884f234e0834447909106ee14044604fa9918a22d4817875d0e2e1254449848d103e16b467f87e31f52431c4474fa981ee223a7bdd02f0eba1c5c78cd1dd111d3a9e07a887c903f176445a8819015e02b402c805700aa12ec4158495103e3a9c7bd87872446047c78c834d04623ea240fc8b5103220ac24a88c50bba207c45a88191056125402b80af015a12ec2298f82903f486c2ed881ea437143490d48c5916a231441388190c4a17448bfc495105523162ec88c4839f02f40e7917f00c54fb645a93e7015e02b425d888b004200543da810308a603d473448c5916a175446793e7015e02b425d888b1142016402b93ed1f06405446287730e2e47743da48c58b86187c28685db11894fb62ea8452915f0ed48014893916a22bc24a849311254fae3dc84950f414fa62b18feaa7cf233c24a88a0a30b007c0568021230a18641808146a7cb016402b8f67088e3dba9f1c05700aa4f862dc85ab059d)))) (q (q (ReplayFast.packedGroup 6 0x442c6c74ec39a22230228cc519223933d61e28cf49bf30c0c040818e9b630ed41db8ffe92db36c46fc48f191922512475c3fb00a6122408048d191a223ac4ba80f512d923ae07880f313e1234647888d101ee23aa75cc48327153a0624483f29cb3106c72c41ef8b8207ba72cd35b0a5e00c41d74d3388a634ca721c051072110ce05b84329c53011c0824df7809617041b3917e965318745944dc98b7e0b5c6124dbf88360eba692d10b21ce09b239fc04b0e7d3016007839a931f263c7a5822d1ee1263e11a823b1e49262647189c101ea2622485d35f26f52326931890b131d226698e8216910b08ec11a8ee6897312e43e180b28f2748343c982311c65217e074814690b73c8c78c48478396301426248338602040240bcd25071108761c780310439203600d8031071d1d5e0278756900f10b4079843e8fab121c32646558a9619523e6c2d705991f2624691268cab195446447c3815602a403a807127351eae307861125ed1e8e1e083bf1cb11e4e11a823d1c51195629f8e870f46195405480a103d61e4c3d588250536212a3c9c80d10be1e4c42d920b10651eae0378071002e009c0818185102e209415486cd21921a5c37387c90f861eac4238885241622623e4c7810fb21f5490587c88f87071c6fb91f1066e0b6c42547a39bf61ffa32ac655015600ac464907726820eba3cfc5af0b7214ca3c7c11d1c851e2614d932e8ed314fc1dc87688cab028446493430f12195414b91468cab4d0c0508291047608f403a806f00ca005c039802900e208549a78f331e723b0c79b8dc91e6208a415c82b5080e0d8c1dc80b70a0a3a0479a839d033609ec32a4789847608f42ea93430142005c039802900e214fc30885f90f1e1e241488215269e3b0c79882b505b63cd23c4c5d50a7e18442fc823d046a02a4050806f004e005c038830301fa07943d1825f0f9a1e7c3c487c30386381c6df81571d711e7e11d823d234e1b3434c8807002e009c07e879f1d67070c0788e068f9b02a405081e5002e009c07e806f00e220343e6879301e2380c70382b905c51e8e05480a103ca005c01380fd047601bc03887a3101a1f343c980f11be745146f947a3802e009c07e823b00de01c43d187890f86070c6dccdb91d66055c70047a38476469c36686990f46201e3c087d923ba1f523d1c017004e03f4403879f8f46205c863879e900f070c0788e008f1f08ec11e80a90142009c00b93571bf60c0c41988070f1e03f40f287c9038603c4703825f1c014d5e0398071269e0ad4961884aa69f028400b80290522085479153438a7e3a1a791c235047a08ec7915337886211826fdc07300e20a7417a4dbb82ae36ea6d9cdb31bf53dd62d78f74a61701cc03886f285e701cc03882fb05e51bce17c82f2812f1bcc04b8e8aa6070a5c134525984da49641d3489d805e10dc653889d08e9473e18191ce8c9b180432652f585f64bd4125930ca5eb00cc0a29302894f0f7c2538474a5bf0bb42de52c786124d0c9c752799ae60edc6b15247818231ea82ec47120b9486e06080bf1a2d2b260288ac9071d485e2e08a1ea41f17042df855ea39f4f5c99b517f87da0e424e2c0c10dd91cfe2e0873e931b271407a898c9203240446d80f71271452e2ed82d2a263449c79f8f7ca1db49e41f2465d835a069c32e5099863e4cb494282f90c7a426233cc2ed09be19e284cd3c725e941461968118a08b0dcc2368c129f4b0b2c16781b5270a04627c1d3571ffd3dee12582f49ec318e47d290ae9e7f10748434f2d83664e72356c5c10d593c6678c8231045a3cfa78ccf2d046e3d820e9c4c103a53bf605f827101393bde01880290046006c17e930c992f07e464b4ed18b92123c84c4ec188fe121c0a44ebb8c2e09aa737c36107ae473c1bc4db19d7639bc6d84ebb82b236c26d6c15902a636b2753c5ad26e939f603580691da139ee0cb80c50c9d38362b98575083a18d2192c63d064a18d26fdcdfb1b31380e6fa8d8c9bf738340aa8dfa9beb37d40aa8e029b6337040a98db09cdf055c75d4dff9c2e368c0aa8dfe97bf152c5ef4e2382b2055c7604bdf8a8a2f7a710c03b00c537be1188e8c9bcf08a415d82029bcb41ac64b4daf81ae04ca67bc30103152c4686d824c935339941db8e5e9343065408f81ce922339bc2238e5e919f116c0a448c58bba157a45ac27521d922ce1b184070739228e01b8062913b06cc0a3489b80d601a46d7489389ee0872447c63f09c1220e27488678aa213f242ed2f30352062242bc41306da0eba427d093051a485a426c84d0396071c46d484d922207144d04845908a2c4448e81c51351211642289e103862572422c1cb038e23a241ec1bb0af120e623f84a908ed0876028821c905f1234262482b844e085240fc5d50bf10dd62db847708f60dd4985481389420272404c0512729200639a877319ee130a3f1c63f089a17da3ebd3df23c11e9617e82f10b4e46d2356c17f0d591e4601c80d502a602f409993b500c51d7e15882bb26411c9e2038363073518961a2833d0c310b8e090811f1bcd0b7e46286e68223044416f88190c4a228417187a10a7e17943ae90c91d4e46c4711883c85c70b8c16f87a10c4a015485b84531c950b8e16f87a10c4a228440c811105c6015c02a872706460b4c9ee8299113a171c8a5472785ae189616f88190f42) (ReplayFast.packedGroup 6 0x1d8629393b2812f00bc013802100320a8c16c82e501a200b400580e7087203ac6c28c131b0e366c86d85050a5e36648c380970ec236828c3d1d50e8e0bda86dc57b0652476496142e5805e006401080271b1a09fc13982791b2a36446c790db05460bac1728e9f045a362a892cd991946367a86dcd8d04f24a0c6c7504b834a0adc6ca504588724e1a78cc0311b7e0eac78c8da49e97068c0d2939c9e334e6c789c3c71b3d352e2ac8bdf1b4534960598297083a449a65dc27b1b1d31be0d080c1023e32ec692865f22fa1bdc895810f000e003c6378da51cb23664200868b26ae141478c4d2581822fbc5f686ed1b2e0dac03183b1076e0f046cc8da30a460eaa65dc1a10182000400280030076043c6c5868f2276439c60e85050d1636642978da518df1014141915695a336540d08d85033a498a562c00b02311d0e03a8415158a36946378d891b32365c1d8800b17de2fb41e68cbb0a0a14346c690e715c2362c029910b0452363c0168ad1208a1d0c6c24cbb86be10040608c7b073a047c60e8d931b0a4f7c3718d8d056e361c1408d9500d239ea637c00b019a0f2c267914503d52b166cc8d97079a2b148bf8d88958b10040608bef17da32c42828c7b023e361402a903b003200bc0738513270d0af615080e705791c8628d88568e271c4c0d281991b2a362438dd1f123d11c4e1db80c1081e09f4035809d0c9e41cc60e87130e3614346c693dd1b0a111c60291288e3701ac13e840f0e2603048dc86530c9e30741db92331b0a4f746a58d8c8e2703043278c1d076e002c5f785052466361408c82a101ce4d3c6b08f791b151bee13e91868dbb141436e8d8d052e0a5417f8d248dbb14142868cbb1b490c5e13f80551b0a06846c9904d242a3624198811f062e1b748c6913b276a0272208c6531ddd002e0058d9d0df6366405883bd0822367a005cd9d01821bec6cc800b1b1a1c4c202840307fe36946d08d9b036e06cc0d6836d1b0a361c6c4811f0e3608d48398da30cca33d43768d968e273d2c6c48d9d01821c4c0348001000e361c0d781b11b0a365408f8f1318dd1c4e0058d8d1ade1bec6cc87211b4a146c6c98d9f078e1c4a390cd9d01821bec6cc800b1b1a064405887210502455c8be86ed1b2e0d945624f4b801636341188d93209a36426b7c2351b451bee6ce800b1b1a064420086fb1b0a06d40d781b7035236546c38da11b1209fc03484c1018a1b0438591249ab30ecc5fc46fb9b3a10040058d8d03221bec6c480c51ab2111c6d081b9036636546c38d6f04fe01a408f91349ab3367437d8d890ebf031420080788df73674200800b1b1a069c0d681ab1b0e36846ca80c1088e1bea290c2311b1910466518d968743436c12a4113846a363202fc5230451002e997800b0e42047c0308da51b1235640d381ad03f2439c6b78da126b614146cc9129088e10348e8400b8322002c873910b1b1635646c7934f1b4a01ac13e8d851b260ad43af8d9d1b124e2c06081a71ade44d2005c4111b46141428e85230a4236946cc840f001636140d48d89017a31ec6cb80ad01522fbc5f68227269e0b0c08b8d691b15002e2088da30a3a36942918d99081e002c6d081b9035a1d7c6c4400b9b32111c6d285050322044c3478c1d24660e8402f800b001e44d479bc28327d91046052823d1b26364415c82b51b0a10448258d889ab3362c11d91c91b451c866cf8d59023e36146c9934301624fc479b8da3023e36146c985f52726366405e8191036a365414181af1b0e01a48ab91530e4211541d883c91e960e729c9c3c708a91c86282850d0e42366279bcd93046a363479b811f1ab336246ac8d92a467111c1cf4d59a09a36442c38d9c8ebf10446d180bd1b2a02c45f78bed1b2647246d28d591b32148c3af51c9816214742ba4d5983220a0c2078d59088e36840d98d871ade01a489a4d59a46635640358c938016363c1d085052215104605e8d950822369411d8d8b21ce4fd42828d990772324c6d081b31b0e1c6c3479073183a199403180050d16367282dc2371b15104605e93ef1b0e06cc6d0841120b636540c880ad01522fbc5f6823b1b16364c0fc8c9321ce0aec1588d990a5216f40758d691b2e472487f93930cbd4fd629790e6992702f40c880a50772111c2068c9304ea09ec6c88d8f27e7095c14a53efa0b64fbc9f8c4051b394fbe06b8069032244d282dc27d050609dc6c78d951b22416c11d8d8aa0b70c9c82d53ed9e6236529f5c4151b414f9e33f8378a7bf0edc06084010dc6361c03493dd0a0a14741ce8da522a60b146ca8283033a455a9eed0e7269e362a9edc0cd04894f1e1ff836107ad4ed6003810e822b06840049157226e460400682248013001c0048114a73b4e746c2538381ca4e0a9cec2c51b294e6e2c18da295a336749c5822d1b1a2b446cc939b04512b460668d89023e06540358d9d016a0edc03c84471c42368432f917d0d824d5c13e8d9515a236929cdc031014e0eba9c5c3ff0802366c42b8d98a6f70adc6c9537584ae0a4a9afc19704ea1b029abc06b04f6455a9a7c22d1b264d0e15c8d8c9ad30dac6b4532f9e6e364a931c6e31b0d48362c38d90a3e30cfc6c9517fa3d245161a68d92a23b161c6d24f4b86be365a79cc58f1b213cde15c8d849e6b0ae46c94f33882a4112798c2b51b253c8e23890849e33)) (q (ReplayFast.packedGroup 6 0x36346ce800b072604c420c809f0836369204fcda11b360ffc03680c106620a048f88d950c3a069404f413180b202cc01583a881573674282910b1b1e002c0558da50262366438986dd1b4102ae8c580ab00ae34942b9411382261414296413180be3672089c13100ae044a098c6550012002c5f78bed058608d411d852d1b1a362c6c98ae103f20aec15a83fd05621b0c6b48d97077e15ec6cc8c7b026241346c4457b9b2a369420c8413074a368431b83f51651080e10182288587195400580b3058614b611a823b1b1a439c6c542c38caa367420b8d9b083636648818c1d0cce10746d083c1018208d46c6852d05863cd40318d851b2641342bd42c380122fbc5f68003007a00ec6cb8d8b03f235a41618c908ae30d0c6c444459b224fcc6c5440ba7d6366a09bc137028d0e7620083b30ea904566d284171b3610746d0806d01820ff40fc82011b16363c1388f4b23721b146ae405f822a106c6d2939b1e32017a08ac1150016462a18cc419075e088e0188228826f0b646444131823e4cba08ac0cd021b36246ce809d9b260ae415a82bb056236146378d948023111c00840978a3a462a03cc36519e9004e0048ac4802304646c24009805e102c6cc809d1b0e00241fe840d080e1a3c6d040099b3a004c6d2810d1b1a00246d08021004e00446c48f3f2499004636180110816366409b80791b09004e36180110816366409b8d851b3a004c03c8d88802711146c88011026e36140868d8d0d86025c2058d990a1a0452008c6c3026e36146cf810d1b1a00246d08021004e00440ca81a11b12365426782311b22421c1a191c08023102c6cc81371b0a025c06880111b4a0c64887913502620e640868d8d01a2088c02d8012826304dc6c2809701a244d48ab918122a604346c6840b02623662008c10d1b1a102c6cc80970a1a15c48ab915323020894008839d076e36722b8c0091b4202746c3802f00da366c20a85708d1f366c2b8c471182511160868520858f43bc777410d821a36742058d99026e361406883b7058e14141cf86fd20e6466c9f6410d9b3a00246d0809d1b0e102c6cc81371b0a025c0168d9f088a043408f8d89099e193c6cd857100b9111609b8d851b3a1b0c04b80d1088a44d40d093ec8cfb1074317856c8c9f105482e4445881636641db80091b4202746c3800b00da00046cd8063082a11c433384b50d1230f2004c0091b1a111409b8d850346102c6cc8447013a361c04b80d10d8644dc0358d8f05d647b22b8c505045111166ca840b1b32034409b8d8522521a3c60e913b001236340d18447012e1b0c89b9357192500262058d99088a369428681371b0a068c223809701a21b0c0049136822b045438d8d94888b04dc6c281a308163664223809701a21b0c89b8319813a361c017802d00d601b46c78d9b082e09540a28c12813b02746c6924d026e36140cd80690816366404b80d10042009c00586c3063202cc0668d891b3a047c22243198632369409b8d85033601a42058d99012e0ff420b841d0c9e366c6d08d9d183a0d8c22383b7073512f68818d9a8633102c6cc840f013a363428681371b0a066c034809701a21b0c8dc864f226a194c60e8131844a0044030839c813b0b1c79886c30a0a02746d1851d081636646d2840f026e04949dd8d85033601a404b80d10c9e44dc60e84471b42367c0988d911b3a0a8416685f5220611546cd83c90e8504c66ca809d1b4614746d2840b1b32103c18c8d8f0e06102c6cc81371b0a01a40cd80d1012e44dc6cf84471b4246e41f5910f22462fcc18981311b120cc40a885708633102c6cc81371b0a01a40cd80d1012e44dc6cf84471b4246e41f5910f2246300c16d867d02a22fcc19885711b1102766ca840b1b320274076c4011b39027609b840b024a14fc07686c30a4e36140cd80691b32025c068802f00320084013800b17de2fb48dc809d07d641cc8948da1083a0c6430d904509790c6661c83191b1e1c0e16c91ec81db4eec3cf85330b6e03b22bdc11f1b11102e017840b083636746d28d9f0af60eac1e3939a8af7102c6ce8d9f083636941d28d930b061dc46d1440b805e41dc3938d8d0af636446cf83c7081515ee016857b0e051c9e11a8f131b451c0e09b8d85012e03440178021004e002c5f78bed016602d40668d9d1b12047c0ca810f226a41cc03480010cca361c03180e901d60ec41e087031b4515ee9f8935b1b49102e11e8da2826f04dc9bd8d94826f038c6c380e501a200b418381370e4e1a6c2bd841d082e102c6d0457b826e3cd46c680e701ca2fbc5f6857b0a3235ba2bdc13701c6361c0728727231a0c1c01685310af6363c30d8c388817366c74582db08151c9e09b86c301c6361c0ce806901ce039404b8bef17da02746ce840107fe36646cd8c4710ad04de09b86c381823672205c5311b1d04de6d280e31b0e06741838f351b1a039401685311b1e07cc16d830f00d2025c06886c322c21a6c8878137081e102c22d8d99210a366a298c25523aa093a172c5290a6216f2163c02d0451025e17280971e6e369204bc0d1012e106c20e84171b3a36646d08d9b076e0b1c6c28447225241d439342c785ca2fbc5f680e301ce0b1c1628d9527b232ea648cc911b09025e172802d012e09546c7827b27d9025e013802105ca00bc00c802d17de2fb415180970452) (q (ReplayFast.packedGroup 6 0x30f6181808b274e09ba19ccc2114be1ab454f8a830b9a29e42df890713f229c42428cd714a60c2400f90471316070c07990c70e2a1c7481886b90671308600f8a77952617044fc8a7720f5300e2a58a9c97e70ddc8b24bef8b8240fa5f6c48519ad2ca62a88a9295a3152408a927315252b162c08334867318842c083388887431c541415d81e610fc89e844308522a2c1bb847707f6049403b815c8d5b29dc5628a9d250a137456886ad14e12b4626e8ad1158a2a7453c8907250a208441293cb211a351c52f898b020203cc1468e3a95a32b1454e8a7915064a1418389071042209426e8a71037a1ab49e58d4714be262c07990c70e3a1ae42c683388d5b16fc30080a726122a4c0d5862507ee1ab40f24ac59506241c2a58a790c023e7c3ae87171526431c4fc8a710b8203cc823898a94ef1214538499f88562a0a4c4c1c3205e46fc9c749058aa23a1a425c5451365202607b815e8f670e241c7804b20bd1e462b18be68ee312041f0837f07f11d562ec82cb20a20b3a3a1c4ef04a91c9e137826905f6095238dc179069207a2389c04f071d1c0e06681ea8df71b9c10744ffa6de13fa376c203059d1b7677a811f1d110d561aa86348d8b0c7c1aa92f08d871ae49c7469f9506297c529868f861246a2346c42b0b92196a337c19503a1194e09087908c9f03c407a899e8c6f175c255856f0c6115ee1c0850286ab18f41ab83551e7e18ca163c415058d15c60279281071d150605d803722da440a296c37120ed14864c4852101e603dc4824521927e03c453b44bd87f6120460983f4888b175c31a4409881235c2205c04d009206321ecc37107550ea62498d3e874f0e9c11b822d1de50e9e77482311dcd0e6e1cd8f85045a3d521cdc23504763cba1c9c1c301e2497a18cc30303110c5e1fd83f7058f0d9c60942c38b922e9215dc075082a41c213ece97023a3922112c57f0b1a16247da420183664caa0f9c1b321b904de2d685bb059904c62ea812d8dc60b3208ac5411531017e02b805e822703dc9048442821b10c468540ed837212ea055c5b90b560b2a04fc10121f502761808358800b100c05d845d02661a7c34d83d90cde0f6c002807a812f183c9cf4013818a3082008c3f5210a12041fd400d80964e52004c0cb04b60a52003c4471cc5000e00180071b1a09cc13f8279045a36446ca8d8f1b16364c19f9374800f043400880cd1b22000c13a8d9504e63cc46c64003800603b46cc8011014e001c6c68d9d080a0ffc6d28d9b06da08d44aa8da2800f36740768d99080610146d08da50a5e0c62001c0031b1a3cc400340038026361400880b5046208d41168d911b46362c0668d9d1b12047c0ca800d0d82197c0048003226900360098d85002203346c48195023e027a004c011016a029c37680631b2e0edc89240079b2a00346c680ab000e365c6ce800900d6363c100806d1b36004405188091b16027411b8d908017133c32740078156001c00080131b0a068400880b5001636440668d9d1b120ef408f90f700c5002e05580691b0e01ac6c78007002636140d080110012002c04b8d771b12047c199810f18fa1a340a883eb026d025e11e8da3012e442a055c0131b0a068400880b522ae454c6ce809d015636446cb823d046e368c6c591c521ce3664282839c8157004405180a100122fbc5f6809d1b22364c15882bb20b6017e0fc8d68801b004c6c28d950342004405a80a700be08b411a82311b16368c6c88d9d013e1b048ab91350cbe4604001800d0dda018c1128d97076e14146118d98813f00446ce80131b0a02d403580071b1e043c63b90731b2e1994376405f80263614008811f1b1203349264011802214846ce8011050a017c79c8da280bf004402f80978a3a447202fc011050a002c9068229022a462a008cd910226368c04b8d9d00223634291805e802336746c8809700b2002c055801107fe314c6cd4011825a027c6c7827900d636740608d9100220b1a096cd931b221ecc56840ab813e363c0f982791b2636740608d91012e0ff420c841b1b423694055904b03463612055c06b23721b1437d409f845a111204bc0ab1b3200440058d9d0262366c04b8d8f00e60e9c5708d8d058601546c2809f00ba09fc1c9409f832a068404f40979b3200446ce81311b36440c37f8653012e3bbc6c64097852e09046cc80111b3a04c46cd91030df20f9c05581131b46002c04b8ae114ea3694038827d0e02361c02e812d109504c66ce8131052d0b0e0059215074d04c6055800b00ea2b846c68d990802030400881311b4a02cc01182c31b1e15dc12a861b063e0c5c6ca42c3880203046c9833f1b2a2b449ab91811ddd04c620080c1045a362c6c9834d067e36246ca819727e6363c88c93568157366414b829507fa00440558d8d228a362405e8d9d0586369420e8417026236846cd915300da427c1c9d1f11b290b0e140822d1b16364c12b833f1b1e2b44389805d081504c620b84bd1b3902ae6ce809da2fe02746c4409f8ae23652008c297052a044c6d1809f00223c4c6cc4011813e02ac6c685050a1a1b746d28da1002204c46a540119b3a10041d880c10226368c004800b045a362c27c82571b2e363c1af806b23e2365484f915300220e6a04fc113015636342828da30aba027c6cc850d0dba3694098d1f1250a15ca04fc5050156) (ReplayFast.packedGroup 6 0x3d5a07dc0fb161e277c0e1895a933b26740e589b094bf08348f24a5382a64e3a2dac5af0b4e16d42dd83a0933f16e42d78535057e18ca4c5c42316c9194e0c98652913b173494d43e187c222724c4c30125cd241e0358efc8cb716dc32d48a3846243620e0c5a30381224e2008d58894f11fc25341ff83fe224a44dc0b71145209631f92428c6f18ec31b482380ce226a3b5c1af21e1098e1d982628e8b0bf49d246c385424e1234ac2ff27851a0e2e992448cb710dc9c445c789024e322cbc29f2599159659a8b43092a2cf2238c65107ed080623882008a1f013486044438b5a3d3a217cdb10e8907369128fca838316ac2dc85b107b10576242811587020fca07dc0fb038a072c4d340fba51a246a06cd09521a5003e549800f037a0362007c0fb001d03665498a7913f2267c06c8a9d02ba2a3c53c86c3022a17943ae871714be03ec00781c7131610fc0778d4514e103ee36180d9212a2a72007c00f1532057454784c9084629c49398a68801f045452f815d151e1dac07d81c1085e0734007442f82ba2a3c08a8a5f01b22a74361876b14e2071c4c591390ec6196414585670b222a4c21189f924fe29a207dc15d151e045452f80d9153a29e4361876b14e2071c4c591390eca1ac43b186950b8e10842b284c313f21034045850f0b2e336a007c82322ae1bd434180d9153a1b0c0ae8a8f022a297c53c91390eca1ac4412800f14d2108c2648a7113f2071c4c5808b150610ac66d400f81b22a74361815d151e045452f8a790b8e0ec43b581cb038e110c1bc800f085e03ec32d444381b22a7453c86c322721d7438b80450885209606c8a9d0d8629e489c875d0e2e4a923b5c15d151e045452f80d9153a1b0c89c87650d6213242e3858d0b411d260e38c508d87300c06cc6c30c722a7c54980d914d2155c3b58a990ae6158c2a289071fd9036631c8a9f022a297c0ae8a8f104a2a642b985430ac6172c541849501b21d2481349078be617c4812482582ba2a3c2118639153e48641bb8c528d871b0c53847d7892a487a361ca930fae16fc3618557070213ec2d8904713f11b0e3eb890714d20574547842325ba294c2df811514be072c4fc90470c02180c54f8a8b20ae1b0c39e47d7904a1f5c0ae811503d2241c52f8a8f1316071c53c810101e6384a412c90702ba2a3c08a8a5f15062624403c28d108d04560ae8a8f1506045454f8495100e2a745388ad11bbe20862bf92c4900f0b544038b2922dd201e541815d151e045454f85cd092a036454c857327d11f5e0ae8450822b29c408a8a9d0b7e20844128c77091212044c58a8b14f21f5c6108a528faf2a0c0ae8a8f24461ca438c8807120d1526357913b062104567be8a8302ba2a3c08a8a690a92108c5388a931da217044fc8a8b090241f208aca830b9231bc1fe856f1532045489c875d0e2e470c53c842b0cb642440228a7107622a0c0ae8a8f152639bc3eb902b151531de83e89f898df1dac2ba43558c7a0d52629ca791a062a0a53bc22921ce13b427e498982ba2a3c2478a8b091a125454f92a715261f5e24092730702372c2ba476b952649cc53847378b0e0cea399c3d10ed60f3a34fc55522dd036634f8a691506057454780d921662a7206cc15d08a20362085cf1f0bea3c2a06cca6902ba2a3c21189070966116c54f88230e6612ec0c881ad036e06cc06c8f1d1d563b8481081c9038a042c09985690ad64442399ca6902ba2a3c211841d0832404c53b8a988d3f057454184b3153e1f5c54e869f14f1107e0d6841e8d3f10ac0ae8a8f120e262426187350e6e1ccc38b86cf2062431c2248627253603bc0798395153215844c585551d0e1e7c993869e93130574547860314e212042c689f9108e4a1c52f47d782ba2a3c81787650d62130c0ae8a8f205e1d6c38f8dd70ad6158c2b48cb5104629e421587d7219e112473d8c1d07391d260ae8a8f0a7e155c2a88a6915320a3421185110ac61d242c8420b844e082a0aec15d153a31bc5348c5313121f8a637c061120d314e0ae85d51539308616a909894ef49a454949898aae2a4a356c3230139178e2e68309041e48143114461890a1932112c5d925b20a74194927082bb27e40ae8225153e12a45458a830862172431d8601091a152c2ef875d238611845498a710b82121466b904714a604ac4c542258a9605742469207044a294c1848c2114bd08960ae848d1bbe158c54c9207060e1784302829d044a2a4c4fc8d6109be4752112c29d05fa0bc40a1822515151366216913d08c20ce60779330844b0434541415d94e205742c4858d0afe27e454983390c762a7c31f8a9d0b8a190c52f86110c1e181c25f8823104220942f190351bbe1d9c18383090616100c35c8a5306760a740628e7b23aa0bbc344824b084e0ec411284e91ac248ac075803306d20dcc1f942258afe15cc885855d044a095c1cd415d95260ce431d8a9f0c7e2a742e2864314be05749398a99022a158c1468d830bc505764fc83390c762a7c31f8a9d0b8a29a453c815d24ea262c3ae871709b213546358d4506ee4c9226cc3390c762a7c31f8a9d0b8a190c52f828d0b4206f426c415d94d20ce431f8a9d0c762a7c2e292750eba1c5c351864314be183c48381c302b90ce65418339153a241c3568a9f003e27e454985c114e2121466b8a5314ee411c52f89891315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x336a088c4a91ac902be2549126815b092c244808b015a0da41b983f8815b005417e874500660bac9d540a3802a448467f824b086d010602081f100f619c4187409b888e325202cc02d04964ea202bc227268900969c18118802b005404d82d5004a0054861809a804b009400a8d87015e1e5202acfcd1eda14347f340238c860c048af4021a0e6322a00ac1110f0e016402a87830f0e016402a8023002a0854051829500421eec0818057013607841d383010c8606243cb918480b3026c05680211d82121c95187e10f7e1f143e8854b0f61015604d877d0c86007c02c805700aa1e2c83d85a70b3e168c2e090b705a60c1c1a0833f06460e9c42d85590f2e1ed481b87b88f2f015c02a82e3023e08c461f478b81360bfc00f80150046321c30c477d8136190c00f878b0f2e0bfc30c87970f0e121c3be87af0f411e5e0518057002a008c14a821523f51e2e02b80550b4e167c16747878f0e1fec3c587970f5a1fec3c3809b0f160054010815101fa01548c787a90f36378c1a6811f1c011ea600a809b0042054407e801f00ae1ea483d822d183d1ea604d82ff02a202b40518057004200547608485011e09bc1a687a88f2f0054010815101fa026c17f801f015a028c02b85c120f61f447608485011e09bc001834d0f2d1ea61168e028f17005404d81510ff6007c011820d190e41ec3e88485102221ec2a5853a8f0f026c02b80550f5208348ef82c906361fc43da878b0f72152c36987868fe31ea43fd81510f5f008c00a8c870136007c02a802101fa43ec3fb8e4a8f5305443d0cebd00ae263c29f809b00aa008400a91df05920d0c18d80fd21f61ed43c587870f721f44866479b80ae386c1188e1c8f2f37d41168d588523113486140af90d60094436809b0146016402a8021002a040c8ff8111146e392c07a81e10c12222a04dc09b052247e43cb80ae8a9335f471e40af815e08c490a8548815f02bc02b8efb1e5647a411b8f5e8f2f008c3cb801504360a4404d855705ad1e5e08892150fe202bc04d801f00421e5c08e88550a9238f45ff80bf05ad1e5e02b80551bde3a4a2a4c0571e7a08b47af4291804600542a4805701460a4410a885a8ef72214778822d1dfd152602b80a3052e02bc04d886300aa0a3416b85491e0a42dc1714549803e02b405181eb017e0792057c7ad0222026c988877b015e1ee498d82d6815f218c3bd828d01460a5c2a49365015e1eba3bdc09b18864c422d0c45b07c5152616b809a889717543f140f98606022c13740bf86064daa057c0af0c36158c2bc8fb281371e5c3cd809b0f2e1e1a04dc79710e6203c4318819022203e407b83b100ae015425f87b50f421724817842b0ece1ae4225848d017e026c9f28e888137018c33286850ef6152404d81d10f520cda05fc0bd017e16822a4c0630cca45f4342909f066e06640e8444ba05e1d9c35c875b0e3e172425f844b0f520cdc19a8195018615240e847a980ae01543d44819a4da203c3da8797901e218c02c80550042005443e81031c9643ec3cb84cf1032209c45080f5111737a472384471c99206695d8055002a008408190fb037a015c40c487d90c6015c02a8021002a222c08190fb037a332c43e48199032332e164902f060e332a445c80f111521ce6698a3701de203c43991ff24da21aa669c05500ae0b2418381bd10c6203c439802519a621b251bc05521f64c42407c05700aa110c9f192c9146e1cc46c39311004a362440788630baa015402b82cf05320b2418380a3052e3af4146820d1d1e047c3654d8980aa015c22193e3259228dc39890b7089a1e5a6c3c44d022121c60278870962316f41768b108d8b0be418f93010d8922be76f88af202136168858fa09b070e0427d4d7789da07e427e4d599ab237ca6b8cd7102ae05547084d718006054c6e249e193a6272c24d89e09adf323c7854d5d8c2206226accdb902b2054c6d54d4ba4620e3a649cc93073930e6015806f08763aec23c42ef85f60bba343d3e70d0d103e1af840f22a91b6e0ce8c3905b61b6c89181349a7f180c2de8437887210da18cc487063110de21b80329a17163c2c18fb28b0b16147ca4d039f36161c7f64cf581c22ffa66dc63b09ad153e5ff854f0a0132ee024821a996b32d40c9819b1ce532d69138e70992b224c649cc9518c9324603990628e7301a439c485f83620ba442f4c89a57a2f4a59dc493091e2cea63ed03b05a531de81085851f5931be3198f3f0c691dae3b5818498a706140c78483272d31461498f948ed7474c3b54c4f80d609c48ab47918f222faa39dc73b212530860d9841521be00bc627434787ee0d1c1f94c038bb212a4775453d8a5a14f216fc12505bd2d0e04283178c2e0c5a2cac59524012cd67118dc702a636da594c553246129f639a86e7039642e41a884c494f702ec53d42df85be0cda4e3c06f04d123c619b91bf0bc1232646488f1138e03c453e4ad1a29a1b9a54fd2651c7615fc72049b181ee26c254ed3ad21c12a660958e2d23611d3e028874e94f70ffc382415f82be1a9435090a5215645224c6c0c903c92426904913c91cf239c4c680f301e229ea473c94311ce03dc4844a8f838e4e3a545ce17047a381a541ce17023a39fa53cc5b90dd929c62dc82a121c129a676482311d89277e184884e9363429c40449999332003a13fc27f04f6) (ReplayFast.packedGroup 6 0x311c3b483cd16953ece23993769f6301cc03780a126053e862ec832d198d3cf62ec8f3d05a53e7e22983ce9f1b0dfc9174d578092355a7c2c60107413dde216842b13913d7e85891669eab34a42804f4f803602327a5c4170c613cfe2ec82cd1e7b40ec31a4f39835618d279bc6170c22137273ad107036206cc31a491f89623ae2171c2e31c0e047473a450b8a16247a694c36b1a5132c66e384a91dfa11fc65887829a5b34b489e4e959d2a3fba79ad1c10ad93cc69338b9e96e7180c9084127803a00c403a8a71024d2c9e5b98b269e5f18fc2fd4dc58c06371274ac3b51fe12f160a78bc48f1f3c3c08f8e9c85031e3c74a4279850209e47c64f1f9d4615cc1cd4f1b845a3dfa6f8cf1f076e3c6a541ca830242047c6f84f19805e0e3a6fac4e91be936b678c83bd077e407a6accd59045a36b2285c423125d142679785090a163f4a797cf670a0e3dca795cf67076e3daa78cd00707823ffa789cf13045a08c479e4f139ebe08dc7954e8d8a5e41922a4ce8d04621522746ce31023a3a32786c389085d3c1e1c481cc96933d0c1db8f44843b13e410e4b3b9f260ed47c8451f8a3e14b259bc2572111159659b856516762d22782c039006e000a457c0bd03a91da63b488ae9da33b4478241cd839a48948f14c7798ee40947d88587203d3c167ef83b71fa13c0e5e39065254d3bfe2a8916e8f2b013c82c8712828f180c2418ce88223371c2ec847f180612a40888783082e0f943ca802f028d300e1948c029dfb17640884a53a012294c8d84efb92fa03dc5104ef380e601bc1364ef18952460a2e3c37f0b8d3bbe1e383c91f26491c7c84ee989f231aa773cd451dc347a407c4edf930e382275dce9d023a393a327d2610c9e243a46acc6b10324dda3d6c7ad11aa2602586c081016527764ee929323fa2c32450ce05114133ee1938cfa8147457405141d3818a074a3fdc87b0ff5217e2d7885e80af13bc02b43e189020f826e3c63b1b8d21ee2758eba8c170b9c2da417b82f60402123c60b048e09b2098c2d50261098e05d82628187030c9af40138332004a002c19f0009074e0cc81d285e70bcc43d4863a602218a4eec9a511c2072c4ee453d8b5a14f242fc5bb10be20e275ac36b23392dae23f848516d5342e18f8cc698ef342c63b4cf783c2121c9d880dd19ed39de17e818e9b83184413348a1895218dc31d88a09aaf09846ab409b9e1a3c2c6e08f071e12026c73b4daba51236aa701c13f006536ee0db81b50c6936b67018dad1b763ad276ec85707991fc6181813f0e8a063417a8189010213541a291c10fe137ce6f9826690bf12a442f8eea9da30f041dc8fca9d8b170423046bb8d7618c275ec30319d136fe6df8bc90c613aee1bf84fa9d5717041c0846104ca07b2749ccad21c6085421d906a9d1721540f182ff06b139fe07382cc9cf713a48f9836525c539ce2ec8cc69ce3121c321909a9c8310dc23a44ffa3de13fa716c0e126dd37d62d585b90b6216dc2e086ed01b604640da8df49c470a4c0674e1d986a137266fc0db01ba337a70dc6550a7e1fdc43684fa9beb13b411480aa9be74a741354def8b724c7427e4bd7891e2f5a6f4d29f1665378e2ec92d70e8e36426e5d0a326d1371e2ec832d095a18d26e2c47f0c3136e688590e704cd36de09b82029b5732245db4da583ae0d5a6d1c0a5262536868a993569a3b34743b94d9fa33a0f326cec4bb036611ea6cdc11f1d2d366614e8fa1025a461a6cbc267197609aa6cac6e31e05364e893841d1ef9364631d829d06524a6416984ad0dc6046417b802d23b107c623f81f09a9b469c6a6820e9b1f1b8c1694d8d844e4eba6c5c41d10f936262b780b29003125486387171001361e04483fa9afb036c167457d8b1215f49744d69841a4ae26b2c48509c12cde2b2849309362cda6a3c3031a7f022c244818a9a4b190c0f0809c99ff09ac8358cba99f70a740db81b319bf461c1694cd3a4de0b4a33cc31f05f21764893867914e9332e8c48464998f383431946c58bae1b121c9c28d072532a605380b103c9325674782371d0532469cb90dd095a3baa645c63525fe18ca637d0dd19ed310e17e829d06520cac99f91bc983703bc60d47cd853a0ca496c86e30f99306e6a292a901f119c6181867084a7094c133485d8dc6217229ec5b70b7614f25ffc1b1260923563d688d4953b0c7c31e92f1263218ca3cbc4870f2d005600a8c9094e3005469f4437802a10da362c0150d89143e00a850e946f00546374911802a2a7247fc01514e10d5600a83548577005415d48a1802a351a006c0150019222e00a8d68910b0054692487d802a473a43dc01525e921ce00a938690db005466f44b9802a12e2435c01522610c9600a832490c700549864855802a4f5a413c0151e7d1d1600a8744903300549ca4811802a4d4a407c0151eed0a8e00a82a28ff7005467d47f7802a45c23f8c01522f11f8600a90868fa3005484647c5802a306a3dfc015198d1eee00a8ca8816700540594033802a00ca3dcc2fb25b11ed60e38f268f5f47d48ee47ad81ee03cc47f47a9851a1e860e1833a8f370bf49b54797802a18ec9a34795895220e49a684788f1703dc36a4787922237c23c1cc5f08f11df698483e4866b0cd4120828522ed1d2e025874a8ce3022c136450da0163ff422e8edc861f154499941f18952)) (q (ReplayFast.packedGroup 6 0x456c05183df06064654836909b0ce201640c640a383be076418185c1193a2dcc26891e70146465492c44378412022c24483030b82456c8e09377092218048208625182641843a293ad227610dc0a091e7123e0634314870301be14c48bb462586fe31aa248d3770e8a21ec244915b0c4a08248e0849118251d161048ee91dc1189610491951dc1124610491c10922479a104c2091dd2122407c91290b821892104ca5f0116122418193ad10f644ec10480190d2a140c8098745068a42c252fc07526ed082643d8303227608246a280dd1a7d082624485c1041245dc312c01f18690826045887b04264eb424482570b8204a410486250e890cd610686b918350b7e16f80ef23621b1c86491730dce0cd416e42df8912022c1818d45031a06f416f48c18612022c52f86e721921b248d8927b1181297e9c7820f037a0a1469f80f9024a297a876c08711a93c5693990ec9e1b13e41c44ea99e1a2d2a4d7cb2b14ca03dc4d744a78952121431d85a50c2a167c23b86350362129c04291c7278a0334135472f892a1cbc44e440986c2102499c807a9d4b3aa42fa8ea49be337c41dc83c11e2947fe00b802b071547f622d84b2867b190c30b833d09b947e620e84dc82bf0714249815e9f1b17747c68a78997b32f466151f186021704300863d208147b62e992eaa3cb092c83088d4a3c7493c59c4205840a46c28a2c5d32289477e0e59366a3b306ec2ba51d381ea29f48e8d0c90e2e47421aac2d506a9170e2e1868ea3a30aa42cd92c0a39f0a747f88d8ea393176c2e08605053a3102415c5db09d221ec27d838725c620ac6a551bf851a282a8d9c6371b8e02ca8cdc6b90d661adc529519584260844019518f8baa0b5a8c6cf0500c5462e24a85e2a31343ec68ec96d11be236c4748d1d11b136ae6f382b10ec12f161d98bc49a9b13d47bc4bc58cda1bd4367c35f06f11a1e5e28dab175d11261468d4c862310ac2e58495113a34748d987730eea1ddc38b86cf0d62431c22484c5008a0c441cc8686a30f1254215889d23661dcc3bb87170d624acc86351858c862fba832c51b20c930161ff824285d30ba46b6440da2561bdc223840d180a0d3a77cc03d00c6271405e8ef8a3074c548354bc59b562f128c0c28d11d945fe0d581ad250928161468a049e330dc46df4e79909a251a4b8c28d12e1281e1468a069b67006478c4aeb9c22047473c499d933a07140e18aea9ae335c41db8db29e5f175479751799dae0edc76a4dd99bb20edc6ed517190863f32493c92712ce0e5c4a64d7d8e1203f44088d7ca2c32f1c8328630a2bf17641918cf7224d45767ce8fed22ab163c7f050cf8b5a433a8a6cf67081a3dba8a4c8c90ac614828a2c5510bf1082e125820a9d7f47a4137414d8606022c0a64db58aea4a9a6b8cd711d7e35c46da8dfca10f124c843513ba75a00cc10987faa273155c74350e989da08442804821904243a289bc60309024a1a898cd21216a44f21a3c5bf068d39fe73f85bca25342c463543478c0218e4823412f825e0d1a892c5d50c7e17e2740c85721ca3a0276ed27302ba0e0476e51238c7a434a890c227086d447602492b686ab0c041aa5119892634d288bc4951a6b130c69a85109207296c0e58902a223070c4e5412d853a04b4178414d89120532810c64120420d5a887d10f04512e5e4f38b97152d443e98a8202a20f0dfc1c3881097cb158c5f24b9781ee2e5a882c81907ed43c64f580f7173908fe11f925d264543be04280cea1c3439c88250df8a2e4f826dbc5d50b7e36dc1645021a042369279fc02d053e3cfa42ec72310b9436e09588c0a1a70c8c66350a3804a428c08c4131853a0c6c09892a29b4b4db4987432186020c846d250cf8b6e16ec7d24d1d9a3a2272860c329198d167621585cf0b390d1e88b8346a1731d0c8f693ae9def092c77b408981120e0c0f650b7865e04da253c485277a129c05949c780e6271a859c61125e50ce686486c9067142c604583030912351484f818a810f12240439234a15304fc84150a7895e4f227a5d28b21b9362e15d8f4a865718f418f832b25e2362c319509f81ba4dba84dd36f07f533e61e48c6a981333e4604509981b64c7a84ac03124b50ce68d88339118142364be85df1441421e24a89c8a0eb03dc5c047af81ea1eba838c63b2799082e277820a8fe300b43f84c3980e230e270ec6431c393a2e0508e8a9623468c5884cdf854a337a33cc679254502b603980ac8faf17343eb48ff853e23fa831c7611b1d19766c991270bb20bfc6fd8cfb10aa1974137505da5762e4a82dd3d116ad2016038807508f11fbe1808b72828f0c0c0a347eb900a1fac18487eea0b30bf496b4e419032390282bd0810029363e14e8d8f05e141462a585dd209711542ae904585ae3f926c2c5d905f60ca46c292d68c9710ac3254a7996b6003c95d89348b6316dc2d88a789f4318f48938d931f4212d281bc56313d940d638b843d16b5409e5ad800f0bbe4aec46b454fa6d2153a810c1a90591082e14f820aa027170427e85b10c3133de9b1903b059131be0f0848719ee31ba1aac3230bb20d52805c3c909c1177e07b8593232a177a7a3cf47046e3e5a32ec63d063e0d6483c865d0f89402630b826ea00f06cc0594ffda216094a669ccd323a93fc688590a89b8b190c6e24fef88fe11da7dac6010a32) (ReplayFast.packedGroup 6 0x2040418f59162246947ab8f6907fe313a06ec197032a3d8c061c2c11d1100360068f6c8173056406e40998ca63b1a006c2631dea15b474481950866004c7b580b520663d9c20080990196012c7ac80c322fa313c7ab8207017201b40348f691d8e03a400640b98026098c77a90331ece02640658f590ada3a240ca8f6b080202d4219804b018645f46278f570172182c7b140c3802647ec28f81fd1ad502e61318ef520663d9c04c80cb1eb23dac20084330e06030c32f91fb0172147a2b6c01301ca40ea219c65b04c7029c1318f651eda15b4267845308a20f2433b4263814e02943e28dcd0e0610cc3128ec7014a029c3e28dcd1ed602843f08f59002616e42d78ccd199e00947448f6d0336161c7b9867d1ec609d47b585871ee6333c00985af014a16e466680251d1200dc1318a7b1ece3da442b851b1145189605280a70f8a37347b586df0cd23db435f84cf210208042d6c45b18ea3da228fc70311363734065890a873f0ffc7b440dd81ba38aa009cf6d0a3e37341cf8f6700261c0c05380a101323bd43f08f5921b247ec2d680b91ec916b601b870306be1b7c295c66d0dea0de205cc3c909f22d2a04ccdcd006e3dac2008703016a026433687070e1e109c25f908108b602d405280b900f61c043a2451f873e004c06580c91eb2125c26a8f65009647ec11e8f7107923c34042821c89ab032c7ac8f6b1ece100405a80a718f614142c385751ee5125e3148ef4873f004c7b580a7199a333c1cf8f71092e3734065858f1eb1125e6678ccd014e004c1cf8f711ed6125c7ac80cd09aa160c7b9851f264218ac2bc451f9ed6004c38180b5199a333c623852b1e663da41ff8427097e368c31782ca89ab3bd4387870d22fa19ac3b884d4892f004c7b58ccf199a029c24b839f878e147c5e340139ed6029c6668ccf1ede004c2608ef51eda03347ac839f1ece43641e39065075a14f483744978b1e3dc21cfcf6f014a029c7b584c11dea1f146e68037019a3d647b684030e0602d436f866d22a6228c8fd82890e0a125c449839f1eca141427c83c90ab5004e7b780131b9a3dac138c4030e0602d4213870d0cd61b7a0d1cc2d1d1102660de8703014a0262093d36f1ec902668be8624802702647b38f6f1ed6032c7ac8013024e161c7b941279ede3da40648ef50332032c7ac8f6b014e068c7ab8271024e01720d1c0cb0da247ea093c5050ae9004e7b584030e0602d421380c91dea3dac2018703016a1c3c38591530026032c7ac8f6b014e333413a82771ec63dcc0d183e523260d74093868b0c5a35420d1c0cb1eb209c43ea8f5681333dbc0d185ad1ed202646e680cb0e423d623eac085211247ea04ccf6f034616b47b480990e0602d43908f59019a3bd43ea8e2b024205645b7889a8fab3dac2018703016a1dc43338689084d1dc638180a50ff6226a2d6cf6b08061c0c05287710e1e1c348be83e70cd61f547ac80cb019a373477a80b90b5a226a3fdc7230db91f5613b828512163dcc7b58079278e3d923b8c7031ed602d421341a39ed63dbc0d18dcd019603247ac87710b0e163c3908f731ee23da403c8c051ec91dc677a8f6b08061c0c05a870b0027000439c87ad0db90006387870b22fa004c00080628e433dac2c3858f1ee61c847b841a39ed63dbc2018703016a019c3b88e89034643ca3b8cf6b1ede100c05a87710f631ce43d6c6e31d8d1dc63818f6b016a432a381c7031ed91d1671580dd1ed11c0e79580a70d2a328c7b24695877a3daa338c4f9159103760a881551d8e03746e7465b9dea029429c46298dba048487e8e2a8c4b226c29cc6dd024214e22f3cdcd006e02d403e45ad8dba14e63918e2a8a6b3b1c298c6e31d11135605c8e2a89a324ec0e388d8892330c46178618886f438c656843a87e3176463e9284831b15440c6439b8b8241021bfc5731fd90cd614d85e50f6221bc19a876686731dcc0de833885db17d47d3421390e21402104c5350a72106c2bb418d8baa16fc301921924e613a41c391070b7a29c46bb865a8253174c2fb41138f5a24844d680f114c503e61cd91d910b502b602c91db00b2040427e85ab0a0648c49d6801f0b8202b417f861904520fc434a8d0b1e3e1534713822d1c6502b602c81010a0648c49d6801f0b82044c17d822917de02b48f480fb01f1044e918850300b204041bb81132462389c1168a771c65044e2a6854510962cb4555811314cd03e67d48e00815b18641f8826e80b3170402c80a3803e411a02cc0591a8a0c0c69f80dd015a19c410980a2815b02b430380591a8a0c0c69f80dd00e2022c2e080f9232a0dfc3b89351235a0bb493b8d6c81f301646a283031a7e0374038820901f20634830886d0a020dfc019824b0251063618180591a7e02b430385c102863ecc1d040ad8c0e01646a283031a7e037403885c10b5a16ac91580ad0ff614042f3838106fe21cc2ae412998ba4372056c0ad00b235141818d3f01ba01c4045919506fe1dc49a8812924ee4372094c0591a8a0c0c69f80dd23ca02b62d5922b00b235141818d3f01ba19c4051c21111a9016602c8031005e007446a40598116453c21b90610912456c0518413082e49fc63585c106061f541048059031a13e427b81bb22ee04a49419041017e02b426a82d710e6232c751915c831b082477040598116453c21b90610912))) (q (q (ReplayFast.packedGroup 6 0x59c76381a301ca02dc334807e81cb001433d40dd82a200146078f6a804300847b64037818a001401b400183320314002870f0e2200048be8685113638844578dcd050e3c948b18f5880433dac0108101000a03947b28ef501720ec40a88c0f1b9a05bc763806903260372072cef501fe03943ab8e8881cb02e41e18f6707920ec4002875f088e114c7b7867701ca12cc22d819502a21a6c6d7909f1d8d03fe05c83c31ece0f240278ef50762003407f91af01a2038406d8ec7196a3a243af844708a63dbc33b84b308b604d434d813302aa373465083ed194d04d600280e58cca226c6e6890b1936263a010cf6b01720ec4002800d01ca3d9402783c31ece04d430480ff20aa3dbc0688e89088e00841a741359ed60304002815102ee373401bc03718150396080800502a205dc6078dcc81bb0314002800d007a27140e7865f0cca0cc434281d108421b0414582971eb102e62288f6c808300347928237052a3d62009c6bf07ad00167b580050172004c77a800d0082079c2698f6c800b003405c80131dea010400281e48083004c0208ef4800b037405c800500263bd40ed80e521d64adc7158019023a046474440e5999e333400680131dea02e406e81db03ed03760098ef5001a02e40f3804183523a24002811d008102e600280131dea00346668ccf02ee05f4715811d1d123db40d480b903d60374810845281bb05fc0be83450c3102e600280131dea3db40be817f199a333c626404d882e159c7b940418c9238aa002c005009a004c77a8c07059100160208f6500263bd46668ccf01ca3db400284550352046401780190bd21b0c279838e800b00147b380131dea30b47158dcd0dc63b1c0ab81a90232009c0068f7101ba3da405c81278b063dca072c0051ece004c77a8c2d1c5637343718ec702ae01340d48119004e01047b2800d1eda0f247b8854b01ba3da405c85090a6e2f9c2ff8c551b4903762a28540800b004c77a8c2d1c5637343718ec702ae06a408c80d100823d9400280c387863db2002cadb0ca23dbc0028f688173105c122404d9eda47ec02680411eca3d6405c8f6906ce228c02883c909f2085c1c6919f22ed02e602681511b9a01047b28f59017601fc33685871216454c7b983c909f201e42ad8f670a0a440a026c0411eca3d642c3858f1ee63dc403c8f2b1eda0f240268e89023a38ac3ca84f923f501361e48757022638aa020c3bd1b9a0ddc0098ef5009a010460380b923d101060098ef5008233346678c07018631943398689048612fc8f483530696037425281a91d120474715817b0c3103760098ef506960d4c63286691ec601046668ccf03ae215406e82831ee618646a48827082e05b47158f6f1ed20f5476340dd9ec602ec03386c10342067429a40c3801a0a5205ccf6300e201cc03a930b1d8e3d5c1fa82db106d01366e680b90dea01346e640b98cda1b7a026cf590086228c3678f671eda0f1c2c390651ee5011e6318e88808310142018f73104e3dba009c013037a3db424b81211c561b740208047020206d40a880b11d8e3dbc06d80bd26de3d9401e8ea705963ae42ea928118b2114c6e681ed08120f8c7b44047837a14e2020c1bd0dc61b72009c1bd092e3dbc0908e2b0dba036c05e85bb0b5e011c6e6803705820a7414f8f6326de3d9405c80411ece45343d68f6f033202f40aa8f631ede013412a8f5704fe004a020c0db199a333c08c86e301523b1c0aa84091ed20db42878f2504aa01047ab40b981b64dbc34a8f64809b049c01b916d17f1011e0de81211c560b4436e401385b601a424c82db00d204d436d869b1025003605080130b5e013477a80c31b9a02e40a8800d024238ac0238d7c801b030c6e680cb1eb200347b7804d1dea3dac05a80e51eae037412e91fa81cb06642608403120e1a1414681d481bb030c6e680cb1eb200347b7804d1dea06647b584c10806004c2dc85af0b7602d46668207049a2c441738ec71ec601a419988b48173030c05c8dcc818700347b7804d1dea3dac2608270809b013433680a5014e1f142f3404d809a38ac05280a70f8a3734009870322fa226c08e80c31d11013605280a70f8a373401b80cd002616bc2dd87031ed602846668ccf01be013406e81fd0a1e0d74485821b09f23d942958c6481bb03348fd404d819a01348fd40c381ca318a05ccf6b001a3dbc2018013016a032c0648f591dea02e41608f63066609d40e987b10d5502e67b5800d1ede032477a84c101963d6438180b5014e3a2436e866f0d5e1aac8be840d1df2147c7b385871eca308c28d8f72801b004c3818f6b016a098c77a80dd001a3d942198ef9007a197c3308665062a19ac34284d51d8e02e46d481cf03a2373425f80cb21023d6422d833302663d8c06b80c2817302e46e682631dea135476381531c56004c06f81971c5113560068f650e06098c2198ef90cbe1afc0cb80131ed60294074814918da16b205cc00d1eca1c0c13184331df2197c35f81971dea004c7b580a502aa02e47638f6901d2052422d8c74832f065c7638151001a3d9400982631dea03743818f6b016a10cc77c803d181e197c33281cf1b9a0c5434280cb03a23d6425f833321023d8c22d82c10266035c744419782a200347b2801304c63bd406e85b90b5e16ec3818f6b016a33342198ef9181e45f46e680cb09aa) (ReplayFast.packedGroup 6 0x7560e78e050c6e4f143df84a90c76044494c85bf015e180c182903e83a703349e241cfa78a3bf42548e0508fe073c3df841708f205ac23f84a908ea169431d8b7283a347d422041cf895218ec94c8cb0835b193c4bf41a38bb20bec3e6419f8cee18e415a8e72833b1744194829d033236541694199a5920ca414e87dd01ce0fc2094c5510251065e8af8f3f045100de2e887e30cee16fc30084e91ec200dc415819725da39ec84782b11a51065e65690e3087636ac971419589d248c40b78e92806f3d8427485d10fc619dc31d85f70b7e180443392191cf60ad46d592851a2a3ccc01b905e832718ec1948e728323006c39341878052005c8a382148303044c2908397120105fe07b88da82ef422c0b7d39909f905b614e8cd282b3097c00f8ce882af172c97241359bb245e40ab923e82673e7411b8f4c824f0c748c840ffa2d64772072c4810636038e07185c705e5038e1c38d8681bb016414e8c7e81ab003c061d05d12c102e62a585e4809b152c0264099890a49f2047ce95200a0ed480a861d203101fe1188f9c80c70ca46c7404da33217843b386b91589011e1e290e4808b46fc0228293008e156416b8f9a808f46fc52080450bca1d9c35c8a0b06760a4c28282d71f363e5c2af83c9078e3e447c98f95192610046ea8eef0242047c71b82d11d1d01162a58a40808310143b74021891218f482193bf214e247c010803983ba02ca010c63d18d60c0401090d1052900861918358800b06749ab40019eda00841d8800d00023da400283c31ed63d9406083611cad008605c8041001b3cac0108e2b007200047b48f6706c6101c0028f6b01820034031403f8d7e4f1a009d33907b50036009865e801736742594001804238ac0238ef5000237340ac803e8003011c77a800b1ede06647b5800b001a05447b580471dea002c7b784c1080603140268001084d002e0058f67008e3bd40108e2b0ca23c8c1d88ec70ca6116c842400d808e3bd406280051ede01fc26081d08017011c77a8f6b004238ac0058f6501aa3b1c0348193008a023c061809900ea003405981b91ec609fc13a8f5904b63d3c127408f804238ac0238ef501aa3b1c0c98069018602640478f6b07de002c7b28075001a31ac0c482fd008a02cc0dc8f6320ce09fa022c3b308020d7c06280450d824be206ac099001a01d480380c39ed6002c7b283b30802011c77a80c5004238ac0028f6f00fe066426081d1084e054c3878ec722a6030c4494099811e3dac0058f65076610040238ef5018a00847158005082a0f7c7b7807f033213040e8842702a2054c3858ec7081a49bc744408f808e3bd40058f65004238ac002800d1ed6031404c80b107fa104c20a84171ece3dbc03f8f73033213040e8815102a6023c7638019138a31ec0a4865f08b61cb42b184a28133038c7b580471dea0084715804d01aa3d9c25b91a508b6026206acf6b0802002c7b2835f009a038c24680471dea03140108e2b008a0f4c00289c518f6197c37b83151126173c06e84bf04023b1c03480d50326054c3408133030e191c8148431053613943a940dd800a3dac0058f65138a199434280e3008e3bd40628075001a037405940e3808e3bd47b580c5000a00347b78199098201fc0e8815101c901fe0058f65000a01fa026c00b1eca0ec41d986511ecd011e0058f651eda01d4002800d1ed60304023804d1ece104c32883c71ee2091474480b3032243fa03cc45b18250136002800b1eca271432f86f722fa0304006839d01fe3a2407181a91d8e01a4026819f00f101362008075001a455c02680b281ff011c002800b1eca271432f912b001a0d3c03cc2bb1edd011e0108e2b01a2034c023400b9eda0084715800500f2373407f8f671ed600fc05d815902ae3bd47638f2b231a197c0718e89081a002c7b740e381c6318a03cc0791eda349c1e48f6b1ee2105c093407987da4bba01fcf6d026a3dac0108e2b007e001421a83b11e560f041b290331ee23dbc03c80410e9e0eac83b844f23f64a9c2a88acb03761a1c89b8388826b3dac7b28005181d03fe1e1865081cb023c00e83e48187111c298404180820d947b580c320ee02c407f80e51ee103fe0208f6b06ca030c9708f7321ca41dc20c800d199a333c2c38f5901fe04d41c48a790aa22dfa09ac48508e103fe1b2804b0716121470e829681cb195400685830ea23dca06ec0211c5600140db81ad03663a2477a8ec702a619ba020c4bf1ed6008471580051eca3db40208191138a0304332868501ba100c7b784cf03663bd4763815303a103760028f6b138a199c34484bf048501067b284bf1ed6001400680411ed201d420980b2808327145858c04806f132c26688528043040401084bf000a054401b8dcd02ee05bc77a8ec7032601047b28f6b018a074403fc6af22fa2712020c0371b9a05dc77a816f1d8e064c0348151004212fc0028f6b018a074435786b522fa1a240208f6708021dbc7958e2100fe0a247928d571eb1010601b8dcd02ee3bd40b78ec70326008425f800502a23dac06281d10d6a1a24357917d0302121c66780411c423c9493e807f1aae242c1e28c1680ff0fb41cf842680830d9401b8dcd02ee05bc7b5818107620f047b893cf0e9e34fc02040378042121c0a8807701ba3d9403f8ef51ed600dc1d88f2b06ca11c49e7407f82a2)) (q (ReplayFast.packedGroup 6 0x129440a84970e561adc87c84a7826220ea252c00f00da01a4657872b0d6e1ca438c8cf30c8216fc97d80f721f21e343bf91b50f31126624c88948947344487c44998f4e206c440920b0262210224bc06900da32bc815887e88cb11cc45c88a7112e10c4034806d08ca003c39586b721f204c456c4473918e04c423987e9226e20d2239c6410b7e221c3f7800f00d2019c87c86d70d2e330c3e791370f79110e863883e8883072c690417d9c6e047474740bb801e46c4486407d82fa003a009c0bb002601f221ad1f715d510ce67f8266884f2f444b080d913c50a8e01982a31ef510861628c0721f510667c283290c65104e10d8ef281fb00cc97e80fc881b152c9038a488813288495d88fa880f3bdc2f7440397c62dfc02c8a4687fb3094613861887df2f1463243ed83f232ea1f4c54512bd031e4f08495018d0f7e1ef8ad687c716fc30085d11e310f7e20c8bc90aaa1bba1c1c10123de028c6564205801e0814486437b85b62432188c8cb21ca36b2174cf7923dd0b1e1168f4884f3158c1a8831084eb2ebc563830915fd09ce3e88a3683c7176417d92d906524b5c94c81b320ae18ca0bed1b115b1054e51683e9144e28ba063c48f13b501062ec8485076218ec02284bf0c0205f42d380410c6a209426e82e9180e0abc5ef85591db23e6c7ef8fe9221e031c2018001084e09cc39c870a80831214020804502a60fcc0be837b070612148ad881082a7215c16383ca808312ac267817d089a12142d383e10c0216e40128bdf0ab2054c02081e282a7054c72741e38b4e0b5c158907d042e0a5442d415387be44a44c340418b4e18ec02284bf0c0202d48878cc70aea0ba43058e7d055e3a747278fdf00023b647878fed0336046c0a98279008105f60f183e32142209413a804502fa0f7213ac3e304ea078c8508349090a20941f0804503ca03241ee43e3890a078c30a83e10c02428c31d80450c0239cc191910f2691078e0f1846087bf3a747878e4f023623da0f1c3df090a18ec0f184ab17be156431a84dd18f234da0f1c48522b60f7c1f080b30c762f7c2ac84911a6e0b5c19181e3050e327c09088f687c318ec2568f3920e10f7e300809887af0a3448b43d5a49649221e2c51b15ae4a9a1d9c28d141d0e7e11b8f42871f059c080438d8aae19da1bfc4d1121d0db6541878086970d2c1b68bc1025634042bf8d7e86970db41a5838b17c634ec58a9137147d0db61a5836d07620dfc1c685630c4e1ddc35892d3062225021c6d273071a22743bb86b125a625921c6d2731a7644e458c437f86960db493983b107162f9c2b1831124e60e2c5f386270eee1ac4969894286db0e2c24a836d08460d44261873521920dfc00793d1234e08344418b9886ff432400793d117390db61b68309071612542e6861b06fe1dcc30f8aef16a22414751437f86960db4184838b2192470c911800f27a22b9c5958b31226e28421b6d1a90eee1ac496987d7084624921a5c36d1a760d2a1b6c38d06da0dfc1c78b770aaa3a1a1c7c38f0d1e2bd21c7c7790d722a3c57a436d9696125421184c30e6a432482d8a6c86970e340a8836d15f20d2c2e98551097e1904957436d871a0dfc1b691391a762bda1b6c38d073e0e3c8d487770d620db21c7c30922722bc21c6c38b071a0e3c1bf8be716ba0e7e24a85cd073e1cd43b9928e873f1c5c5f99090871f0e2c24a84bf164e130c39a90c914e64f445ae438d96f60e2e24a857d10410dfe1d885630c4e1ddc358831106db4b4c494434b86960db459186270ee6432453093d116410db61a5849508460d442618735219229bc9e88b58869726e41a889aa82d30d2c0b48ca886cf174c929435d889a18fc2ab85f7231e414a1acc4871d790d4e226931a86a3108c88b400b883a002a04bcebf012d0d3e0e585c285831694160434b834e1f120fac11d03e90a7e2d5829e850f190c1434345808a324218fc4ef1b190ba60d882e8862b009c3f842f38b823d52173c5cd10010b460138c38859717646c842c18b6614f214fc5a30b610a2e4028e4085130ac47f8421d80a20872143c0a51d1509fe07b842d02562a641a88ec284eb1134398427181e24b3a131c55125d900de2a88036849f0bf49d08e03259509365aa8de9136d09167bc81488487317419742078bbe2e3a0f8c6390ba243020f5c67706fd079e1be916483b7170483e41d585f20c7c2eb86c5053a074e98b8d8e839f137c96f41919cca0ef472d411188564942057ce490bea3982044c7af171d01160f391db039e02bc088819103e2074c41c845524e601140c880af05ae02220e9c1db095218ec0e7854b0bca1d7486481e71c0a04449e28dc70c6e3bc43e291b303a64a6423f878310be0754301847318e6471c6b08a3f094e09a428c8c47041a1e1c1568a8083b7079c0c881db107204949e281bd03d6300c4f58a0313f626c451141eb9806044425481db0c76073c7788e05088a20e40d8863703ce064447380b303a6217c0ea8603094e14643b08792800f39740038dea83b706440f881eb040e1154044c1110872073c7028089278a318c0ed42078322291a0f5c191015e0b5a088c11103cf22840e741dba242110a0eac1cf114204020c8c603039e175c31b84a90c7616fc0f8844d1c0a371c05981d3278a1f143df885f0222063494c83e103aa12f45f4902d0321) (q (ReplayFast.packedGroup 6 0x71c92a42f7959e2e1c94f89d516ce0b2e2a583348187003c06182cb001e0c7417b899300b22ac218ec00f16820c7410691a70d661d9c05c431d8c7a2ca407285ab21a50bde94f8ab8848b091495142cb80d218f40f14225979a06245e5413f827e43b20cec5c100d217bc33c4189801e06241658b8b12a618e42e891d305ee14140ce8ba3241607c4567419d8c7217448e983530aae067c0ce822515b10bde173835317750b9e5df9341176d0b2e0c482e10312244c165844d21860d4c58242cb85960b8457e42cb97160b2c170c3231d0e0b542aa81968597482c31c8aa503c62822112c6390ba2474c9058ba0831318e453285d103122cac49191d3167a2d2c01b818914ca2cac49186390ba2474c59e8b392416064c55441978c72174431a8f3f045233da0c4cb4b0c722ba4482832305aa065a0bac28d141105ce211921d19661baa0b1c0f523a1058698f810082b703d41734145828a45547ce41458b06161209dc55924721572093c4810c31039691c8a788193072c5c74091a5e22a7417c8f2c80d70c0418e813b024e06240c587a501221bca034cdc71efa0c8c8938d9305f229d400a82871bc5019e19c92c680cb01ac03288bf119a47843ae806710f10196064875d0d92039445f85c101921d7435180650ffa0bec034864d116e32dc3ef805910f1037614e92d720b20bdc30884df088901b68718c1280cb01ac03280b880d3470c03488ab090221e2034c06900da3fda033c88700da01a48e18caf11561b243518067001e039466180dd0fbd0196032886481cb05140074065801e1d7445f85c123861b2487c806502b60be43fe80e5116e371417040e5a38601a4036846310f20394455415b8d92051687c884880cb413c42485c100ca0a7453a92a30636233431e8f7d0bb2449c70684e90ffa0cac0e740c9817201ae0ba806b0fce0ccc035806900ce1e140e180f102b61a5c3758f2680d7003c0648161118e01ac0a2846502c605cc07b9295094621020b9c881171e216424b8725196d03260358161118e0514064806900da1f6c3e98caf0e561adc87c87c702c718e40f1416180d201b40b086a1215645cc7fb88c700d618e42e881450b7e032400f881b21f2210417d822525b24b5c94c82cb09be36ac20c4161828a0324034806702c605843ed881b198622020b1c0c908ca01a403387cb02e6202a0b0c0c900d2019c0b181610932070c3ce41638f821f4c252877e80d70514064806900da019c03588b10fca2244657872b0d52129a035c16300d60ccc0a28b8f114e01a40368067195e1cac354847280d7051403582e180d201b44558467113d01ae45f872b0d6e231c31f801f08ca01a403588651a32212417d8bef10f1058e06487df08ca0514034806d00ce058c4588869038e332c21888a482c70514034806d02c632dc35090ab08c622aa0b1c14508ca01a4036806710162184231872b0d5205ca0a2c00f02c60514232886909520b8445e8cb70d4a224438c80f7218e2292170c2e102c6214417d88c7003e0aea0a2c2e1118e16fc064801f008a174431c844315b20bec96c92d706520a7494c814508de073c20c83f10a4e331a221c4a905c211942358831107632dc07b86a50e32110a235c8c70c7216fc23544a985c2058c46385bf01921f943e3863908d70bec66b8375a5b211ac94c42e185c20cce06487de85c30b840348067066601140078375171d0cce0b1806900ce224419986d70d2e129e661882c8667058c25442e182c60ccc463806900d632dc350917321f20b84183882d196e1aa439e9285091a3a62199c0c908ca01a403383330f950dd665e90f88667202c87c86d70d2e05ce661885882c711940b980c900d2019c03587df1092219468c86d70d2e058c007417382e621e215dc47f24f905d6232886482e7119443288c70902032400f82fb24fa05cc0ba87df116e071c65b86a10d521a5c818873d0dd6187c39b84c682eb172c46188c700ca063445f41738902231c00f82fb24fa22dc24a889e8193231c23284a7019105c630285bd05e246b4075843a823703d45c740c9819212dc2f740c98236032425b806900d605c44018d190d921b9c9c787f903961e120b8c4b70fd1046e25b87ec819312dc0ba9309023603249429067065a0194059806900d6208c76580cb056a29a2064c11b02ea12dc034806b20ce208c0b881731d6e032415d417380d601a4766806900d60a4c76483330fd905c608d84b702ea419c41181b9261217443008065096a120c0b88375010602ca0b8cf330b7e01a403585bd055e3b2a08dc4b720ce05d40b984b704024c2431c85bf00ce01ac94281b11ba20adc6d38f4b16e605c40b580031b7a046c3c24175896e01a4036806b02ea419c7674175896e12f40b9c6390c0216fc0b981750c3112f6036806700d6419c6e944b790f2016445f44a9a1f220b2253c4a7003e02fa253c63f00da019c03584a70b52468c5fd8cfd234230848bd44a7a6d60bf43f987e70f0a03d425187e888cb119446384a70602007c9b544a788ca231c253800f003e12a425e84b6895301a403387bd0f0a12a43fa44bd890a4a1a25bc06900ce1f3c3cc887509533d7c66144a7918e20543ce87d301e2128c253449980d2019c239ccc3001d1196239846509321edc2328473093222b4414888d094b03d467944998932) (ReplayFast.packedGroup 6 0xe67be80391b2615d201cca3f007218dc17f83231b8e0a1c059807d8052005c20940398bae231401085dd0c7a0cc419191271efa123401c81411cea036472c914b0b6a01f206cc63d004223140a08039224e0c8c19880d88283449c2eb81d519f6091432e40d9891a175c2ee8e75217201f622b854b1fe63ac4772937f1f16035c56c890d04f6036434e4039a24e364c83f8021804201142ee803914f2120483e84530202476c615403980fa28fa010c301049e449c25884af0042215401c863d0d59008631e802102820c8c4c441418602093c89384b1095e02ca010c301049e21ac1808a790042120c14a80cb213a063c0a0936e849f120c8ac424d8bba082e019855c80fb170431e87ef008a177422981010416083402285c10c7a1804127824d0c2e476c2a580b90bb20dd48938e6b0eba123423484f5219216f403e80bb053203641558982849b076c468854b03b6082c106824c849f082c10685c1090241f42a588d1049b14ec4f8868d13e5082e02285dd0a9629e48f8810104160e0422c824d23b639aa126c20b09e629e4108c5dd006604ea105c501040f16ac274912283c739741e08e5e83a7173c32541718b8210bc91d84f3211e0abc694410d8aae1f8a06ec2fd24f903460688312818f180496d403394f2023c1b1882b0bb60df406385dd05ae177401980dc818f074c956408f8bb613a4127837d1bf6170414e80c714e20bec30285bd08520d8c00780b90ece1ae43ae87170a9629e402c808f230a11842428207041605c4183832703c6198c086908306ee1b440f641719bf60bec302829d0b7a05c48ea82ef02da03ac368805f07f1082e4f685df173d081e02c829d0c0a17042de842901721d9c35c875d0e2e152c28082f306ee03ac8eb8307021a078c21e8b9e83c7481c24d8b8b0bbe46ec4d1410d887a09344dd40c78422082a047c5dd089e181402c8153053a0bec05c854b03c6043404780c7040e09344dd89c9210e4cf2126c5df1705081e10389ca818f274494f8b84811f12cc302805902a6152c0478bcd018e232473440c7891e031a047c4b300b2152c0478495018f081c063408f8b9218142e0829d0b7a10a405c875b20621a9c31190c5072a0c1c2b091d501d634a4047410d896617742278b390aca0934734810d135d078e17d86050b820a742de832925b2078c0b880eb0c1e34a41f943858602007c8c2437d801e29e41be8059070a02e43ae90c9234e13a4106850106ee1c5c510909114550e161be8a7900b228021beca79001e0df444483db07ca2afc1c28a2107cf121400f8dc2870b0e1405c8afb0eba43243b386b90d92294c5cf43e587b60d8c05c837d0ece1ae45c783e5154e2adc21187b50b920e2c84b8aa30f922b021f2c00f01721d741be90c907b646c4078894087b7270c1bec4e906360834280838706ee0d8c7c6800f01721d7438b854b0bbe0df21c2c0450c6e3b148d98b4306090df627485c1087a42442148f770fb2180c439431b801e02e43ae90c9234e266415641d3853a0c6c17c81d286c7154c27484fb06ee003c07280b90eba432410682a70b3649cc81a424fa45629e2062c0c500c903461f580d082a717042a7406580ca1dba09ac065081d04be032913481a301948dc400589d2154c27d8b29000a19542a9927309d217042ed837706fa0e14408801f1ac2034418f8ea11c36158407380eb1cfe4da40978e870fc619dc2fc860f0c2232b409a82f5260e09740f49188826b4e04197936117fe43ec94e8d1c825f0df40028655070a20442ed85c109d2154c068831f0a96007c9d78d611c36039c73f936912d209f4210858f02f9034600286550aa6176c2e084e90a960f0c33a8b29003e0df41c288111ac203448ca8a4681a3039c9b48e4b12d10016097813509d2154c9d78fd109f6154c7ef80051fb2105c78a4005818210042a983b10a0a22cc1b186f90dfa454c1f3907301a20a7447f85b5057e01c47c48fb9000a3b62068c5531a7213a42e085db1ac20344694845b07b5034669c80d101ce03ac9b48e9d1db2393c0cd811d021d04d62a984e91fca0f0c27d412f8aa649cc1d88fed1d420e941d18fdf080a3f941e18fc507ca00f47378fd881bb176c274829d0c0a17047d240338bb64ab414e920f0a460a4c50a8033088610c2019c7ff0abe291c53c922f070e145c7c68605053a176c90785bd142a148c113803314e203ac73f9369064e0c1c53c838701ba089c14e824f2596184430b8153026a04bc3a584dc82a7054c2064135826a25f2221c51d0a46483c2ed829d0c0a32b4896805f0b023f1a218d12d08610376302829d1ac20ca43a380dc8863341c656805f167510660f48f20880f176c2bb853287e306c40d99284874317d40e6433987424c5412a42ed85da3eaa19ac2d50646065a199c00f174a2e2c4a9920b15a50cae5468ba715aa2e349058968808304040204225970e4a7c4ea40c394660894061831d801e29e402c82cb93ae4a7c5c5413f8c76170430080e514f216e42d584eb02ba4ca435d40c3979a28cc11280c3001e0b2c09f42f7814e203a165c2f716ce2b3c5828b8717461e2c16589d485ef22a431d82fb16ce11842cf8b87174643544ea912926ee1efc0ef8d8a827f2d2c061800f160a2d9c5d182f7205e1d943b386b10d720c7419487b9080e04fa18ecbb713aa))))) (q (q (q (ReplayFast.packedGroup 6 0x7448a5823b032507462df85c1172a25a454a80f50c26167c30a85a5057206bc0db81171b1e4c7c23b8adf0202074460a812b0655078e2df89690c2618543068c9f023e31840d78117263e04044738490824f16fc0eb85c101660a5c0f18d93024e087e309860d0b7e0e9495a91f91f3d078e2df89690c2617042cf85a70c2a18341a683431a6e2a545ca80f507fa30b416641d78b7e170406680cb03ae0a3c52086130b8229e41fd88f70a96184c30a860d193e048408f84910eae31820ebc0cd014a16fc16b8d3703ae152c4b441d78b7e0b5c646812102261c8c6e441d18b8216fc4f2412797be049a0c9c5c1032630dc640811d192e30620c9c5c10242047c60882e91875044e0898c48831b25a410f80b882ef17044ff415582aa01ea093c5bf0ae61e446c04113823e323204cc2b9186d002e0eb800b0b7e049c0c9817703a2249459c8099022646c43668699031a2cb48b389b2831b049c0c681d683a3075c093813103c6044c4928b3902ee02645558991154e459c38e81d12481064e00f8e70824f249459c819304f6049c0bb828703a21eba143c00b03ae26b406e8aa68327049c143819302ee0744224428782ee049c49281d1234e1b3434c8b3923ba2b9a13dcaef02ee049c49280f10386074491082ac83a3075c10688831695037624380dc8327002c49281770132074413d8b2d169e03d40228193167e2424555427b8016075c31f9145169507460eb82d5001624940bb863f013207445768b4f0c022d2c0c98aab072626cc2438ebd1425074659c8b4b03ae002c4928177110648641068377049e2ccc07a842b03a105de0eb800b0132299c0bb8a6b1696093e022803682ef05dc52a81d70132299c0c6c905169505de0058177090a2c920bbc28d1672298c49281771302459c8cb87a082ef075c0058b3901ba292c2f1849b14ca180c15d830313dd051e24a880680172d2c005809903ae051c5a28a67165a2cfc49292fb01ea1c5c4848735155607c40988b4f08822bb20a3c1d7028e11448f64147924a075c18785512432241400585d50b7e114409486071cf61594259819505723abc143811f0831002e0eb800b169618e40a384510251051e0058b4b03ae18e40bb814701322d145338b2d066a07c44d98aed155603dc0e3828d24bd05de005845103ae2d2c31c80990252284a005c27b0016093c0eb84830f862d2c90c88830aa213a40c681768017093c0eb800b0c0616fc13d830316e617c45a5828783ae16fc90c84e900b205bc6388d1524d236ac9d7427b849e075c005892505aa04040f48113133a2d2c2a88e170b123842127c1d70016249416a8099168a299c5968aed048b072c0f9c1631eb5002e0eb8b4b024e4864441855109d24514028860f0f8606348a88c71211e345440b926900160a2a093cb4d01332c940eb8b4b0132003c0f189b5142a0bfc32081f30b7e007c1f38127168e2d04597849301ee34b4288409983c607cc50a81d7001e26d457781dd155a181417d8b2501322d1c42787b5060e1b9c8eb86a3024a09c449241e3942a078c59241f383e62d4a108c7a102c61b9a103c6050f3617ba0f9c1f315de075c2828b25040e1b9c50a81f1068e249414687a11302264414d8b39226626b2103ca15164a075c28281f1001e075c1a390c9136a2ab49e88b2e83e7075c282833481bb181406e41e380b22d2a033c5630b96019a0eed35523361de2033c30900ce4d520ebcb51142a003c5a58b2501721d7438b8059136a478c59741d58c86074e00f835882830c0c460406d93520ee40f14069828201b4034813fa53e003a036c0b90ece1ae4036801515f601a43da8b8e80d304ec00789c30276152c846813b0bb202e43ad875d027e01a417d8d850512018a034d0c924da0754106806909c626644f481d3139d07568d38998828304ec4f1800f253e005405c87670d7201b45c787b515f504fe01980d4827704fc06a805914f101b62ec8601008a18ec0368487027e0c0c75e81411b8e04ec17b80b3095618c420b937716f1068e75e8b788283121c8ac413f8812003a036c0d500da18ec00a81410c0229e45f783052532123401980b90eb61c7c2a581a303aa27bc4fb881d13e501b631d85d9002a05043008a7917de0c141948021008a04fc036815c83ab177c4bd8977103a25ca0d1c141144106764b6809f11ad050600a854b0bba035404790270282412a0a5c455208905060228eab027d04ee00a85dd0345036614e9062813b0e2403ec3a10ed100e619a912700723a1c28e8f7c80730b5419182c926da40ea00ac015007218f42ec8323011e331a034c5dd14f204ec27e4041946637745104039802a286401c8041042213f2020c207002900e61068039002a28648f8831a8073067400a40218c6a10743194015807200846c98323224e00548a081e11a4a01a46e3885501b229e200ac0390602010403e80410072449c04e81d71efa077400a882722ee29e204ec0410072449c1918d930c7a44bc43e81b31a8e29e2020c0b90eca1ac4893848d00720c8c6c980210c7a29e42f78a390082027406cc4890602480c14a87bb0106052c0f94041837a131201cc03901b200847d0403981b200e40208a7881b30c8c31e80d9088a12b4246854b084d03662eb863d0c6628fc17f807d1b12175c31e86330ade111401082870969) (ReplayFast.packedGroup 6 0x45e00a803b00c2002c1ae863f018612fc1738b0503ba2b3c04a8b6681832f0c51a803b00c2030c00a8b0913b2070c5b6800b24e62f9c39d8307070207b454680f10f122b5414e90e905de0b5c11486d104b647ea02ed2bb170d00ee01d801500ba29644d18aa515f603dc36a8afc80bb045c01d805d130a293c53f834b0181017601d811700ba264c09389c9051a462a093c03b022e017408b80c3051a05cc46e405d80ba03060618423051a1d2202ec1c7024e01740608ad480bb0c243c4813511e2017209ac54b1795049e0e38ad30b860a6c18481dd0f121b2c07b820d1746220c5c44117802a2c0c01d8ad913a6003c1c9894e8077275c0828bbb0076045c5e68bc11466049c1838bcb002e0a74177824b23aa49bc6fd82fb0c0a17540b682cd0512220c6b0921901d6222a093c1c7066e1b9481892d0822f005c2ec832900760a743028127177a42bc9428117145d049e01d810513ae071c5e580170c36030c21185d906520a743028015215e4a1424684c70e7a1ae419d8175022f1ee4177816d03e2149c0e74105802a2c1a01dc01500762eec583861b018602e43b286b1084613240e389d680772eec5e6838b1749005601d801513e9025600b8bec802b041404a8bcb002a044e1f38a78820b04145434015802a2eea082c095044a2f2a00ac03b002903061c58ac2807702541658bca802b02545e5801500762f3204cc1630e69025604a8101001e3a1c16a90c308a200e42ab84b312a201ac3438e4c812b0a44005806112a224b41f388f480d703c407a89bc80bb03dc5c6403b871629fa00dc41b12a9005e04a803b00ba01ac04c80170c2a170410b8d97003609ac84a8f790a0a16fc90d823d046233846758001198a157c06082e905ae307c090811d19ca321461f83c9078e0d0481d8cd519b233446738401073a06946d040c1876233ac28280c119aa271432f86f7073a336428d858719d903062e0874f1bee390c66c8cdd0116440c0828c1d0182307a04cc095002e170402e803b0b7e345c6788cc9046a347c2af809902c23432060c66726e1026628280170132343c1ce84110dfd026600b80c0812b017400b809503f61b44643803500a2026468b8cc917fa343411a8c65077a347c5e2800b1a1e03061e38d1a813302540fd8c8700a200d42e086d1007601742df823d046233845fb8cd519d631942af8bc519b2161c28d83c71af5025602e806b80d608dc1188ca480d7005c655822d199100ee02e80170b8216fc2ac8bdf0075017600b85c10b7e01742ac8bdf2216347c04a80170b8218540fc806a80bb026402e81170a4614bc6b985871b01026602e81170132356c6b1851d0b0e359a04cc05d022e030428e927900160f3404c80948183017428285c10b46167c2df85330abe0ec40608113024e35541ce86f90cd6319411b8c0d07da3302093c58700b9044e00b921b1aea353c13b81351a5e0ad415c8d430342315a060c099018208dc65c40c18b0e08dc660405d822e141400b8d1f1a2e148c28e80c11a1e348c1db812717fa341415a82b91a12311414181a1026a01740898d0c824f005c68f8d17024e0edc00586130b8218542df807704de290453c83fb02c30f2468d4127802e170404c81ef07da343401a83ef17f9045e00b823d0b12345a089cdf71a25026602881ee812b08dc65f406b9b2e085a01dcd1f046233aa014d09520ed005e00b80950ca2184c014803b08e100a601480170b820e240354095802e483c00b85bf012a11546bc4095802e002c2df83b908aa357a035c017001616fc22a8d53077e35e201dc73f07e500a690780178076005c039802900de446c886403b8c261854306803b00d604048f4834d23b60ff2035c03b23d216fc1a68116807701ac01d80950b8216fc5f140958b7e025416b8a790132003c05c875d0e2e01a429f85c10226485c52180f5227a4334518933b02ed044e67c8d451932058408f8c5a813305441d885c10b7e25a447b8a7919f2022c60440958b8216fc04a80d512d10256089812680770404035853f0762170404a8099130e003c2df896904420a1430985c10c2a183460c83fd1b920ae4198818d182200ec4d085df1279026608086130c2a183404c8c1907fa047c15c8c10813304740908099191902562df809512d2170406a4095820216fc0c9809508a632640908c2a8327167c2d385bf21f6151c16b409580d6184c30684e1078e137480585c10b7e06dc09382d70326107404a8855019607b453c8a40832717042d1859f0b7e47aa0b0c6130c2a1b8c84c4113991a184c30a860d022604840d783fd01b60582093cc8d0c261854306811302421c8c1fe406b8b7e01ac35e81d1024d045e0f08d3280d7049c0e8806b024e075c2df83b10b3e169c30a82d7067e152c05c8c9f0eba43240c98c6105a6045c08f8ae10176087c8e741938b820ae408c8ceb1ef208b465f406b824e0ec430985c10c2a183462e81930a9601ac08089870921045e0fa8c6080d702e43ae90c90a96327c62e86130c2a18340358117263e06bc630811f03ea02ea08bc54b193e170453c8139022e351c630811f11ed07462a58d36832702c42cf85a703a1049e2cf85a7024e02c462e819303a30d341a193db0599064e09381e318ba16fc4b486150c1a064c1ab81b50225064e2e085bf12d22f7c62e85a7067e)) (q (ReplayFast.packedGroup 6 0x3bac06082b5005217d40ce844d0c7e006c0ff80f90712121426e904d10b503e601480c10ba23bac19182b50bea006c0ce81ff254e16e42db85610c02358407c40c1833a4a9c02285d10c0219dc06081dd09e605d20eec19d0b7200a422687551b6605d20cec029089a174477592a70646006c022860102ea067433b821d052603048fd419d8bea0abc08b828b086e13f46d941758052113400585d11dd64a9c03e81498ba2180483292e10cee0abc0b840c18a3a0aea04ec2931e2500a600d90c30526371c014863f0e62405c78982b5056205d47394063808a17441f88ec1068a39dc0a44029a02e006c10b84f90182020200dc09d0052018c80b80c1212a067400d92a6833b18fc1ef40c18c7e04a41a98f02813b00a4040806300a200a480b84f9043601142e8860105cd020621783cb001500de18193a68053113401b8f030c6e210c90c8063089a00dc7818637005100de0318601008a1744173844d001618fc01b84d3099e05947758081067a0c0c654807d0322093c6da4081806e1804031863f09a6059402285d105ce11340058ce9033900de03186010c7e00dc243830302ca4e9a01bc0630c021134005863f006e0594024826504c2097424284cb1be6029c04e85d11dd6113400580630c0201f40608f0d034a0ad47ba8db4806f018c30080450ba20b9c226800b010201f401b81908103018c30080450ba20b9c226800b0102067603e8191871201446d98485220902060808063089a002c03e84f909ee19dc6f8806d0a42150c0408a8303023a946478de0810317443008dc70049018e02280810496029c0658063090a0c5c0ee406380c61134040824b0196033405380a503223c0c421907717e2220c0179281033a121c6fc419d889a002c0228149010a17d40ce4085930e02120c8c063089a002c300863f00fa0e248a8908f26de220c1ac8229001a476c036400d801617d45a4822d0019018e040824b0196033405380a5014218fc3cb888f0c2e09b40c883670c2e018a0c8c2671e06210c0c842678016223c31f8d65085e423c9ea8ec1023235c46f688d68497020412590c3052d092e040824b0c2e132c77992a704ce02c444242678c2e3bcc2e8832518ba02ca125c24b052d05d62e88601215e144c28e802522950206040900904d201142e886010c7e05dc18740818102185c242826702ea0b04031c0450ba2442c3008063061d0b0631f934102520e240c8d341001618dc80b85d10c0210bc28d85150a4642bc160860b022d05d6040848502ea113400580450ba2180431f9161057601f4025838906664ee20bac081089a121431f863711060e2419040858f460642040c31b138e1744300863f01020c7404283e102ea137425580b2863b271c18d8081089a174431f83e1063a1374255832100960e248a88883277208a4199c5f523f50c86005807d1e0618042e8821f0642267c195c5f50a4647ea190c5750a36396442d431d80722632040c44d0c0218fc1ac8081068e0e2422685d10c7e46cc005855b22c21da218dccdb095a12ac3e2888e862713a42a8921902de4722063d3411761005e00b80c681b3005c06c430f802e0ce2182c0171b950bde00b838285e7005c21941cf802e073a0cac01703290bbe00b8daa85cf005c8c1414d802e0532172c0171cfd0b2e00b90ce8587005c81642bd802e428a101c01704050aee00b910e8567005c3f742ab802e371214cc0171f090a3e00b8fb48517005c6944289802e3ad2143c017235909ee00b83d884ef005c837426f802e0af2135c0171c39096e00b8678804b005c012424b802e41f2112c0170dd9088600b82b2843f005c29641fb802e0b9202fc01700bd07de00b876083eb005c28c41ef802e21ca0f1c0171bcd077600b864c83af005c6f241d1802e411a0e6c01717d106de00b86c2834b005c6204193802e4da20c6c0170b2d062600b91b482ef005c66b4175802e07da0b9c01720f505c600b837082cb005c4294161802e0daa09ac01720d5049e00b8618822f005c2de410d8e6a4b4c4f5410585623dd2060c1cd09f23b4205cc5952521028e240801480cb1094032405d802e39c201dc0170c86028a011c1cd0015005600a803b0182017400f83010c8202e41cd813105aa0c840118105001621dc5b28355179a0d445af4105802a00ec02e801f1d0e190418080b9073615445b44023804631bc05f90f4818300ec05c913900bb017458340b980ba00ec5828ba312a22e1c543920b02622b3a02ec05d001d01de2268f2e80d7150c005405d8076175402e8bc1021a002c035806111e901ae02e803b002a02fc302833280bb00545e0805d00d601645b28bcd002a0164496801500b22e2c8ef8b5e80d72f3451788f5143a477c512405d978200ec198818900ba28bc0ba817311e9017601d81890762005418785d50c72458402c898b0c021144188900d1b6205c4847936f250a46f4645892d036e37b201dcbc114660c745b680151786016451a401592a6005453c89d7018201ac082803b002a018400581c300ba0e0405c81ed0eba01dc35181648183041400a82c3130a070c74d401580c20054060800b0076112c2ab8a308187155c225401580c2002c01d80c1002a0d744ea8015007601840059341089a030c08b8a591512070c2e585630e764b1c1838a4f05f61754797828902d9) (q (ReplayFast.packedGroup 6 0x30407c8033060e038a019c0d50056039402280910256429438c800f02264a5c1568377041a48b44278032818b003c02280910056039408680d50226466c38e90c701a1018e03e80630182035403680f9001e10b40628115217604ae01580e50dd246ea08ac0c505f60a7418382f1024a03440228091093642b499b406380c60434022809100560394184806d05be003a031c0d5008a024401580e5061204ac031800e806700cc5f34113806643c2086c03313d503960198b1c81ab00cc5ce40d180662eca060c03315c502460198bea805700cc03e802b01222f62015c033019600aa048c03300da0f9c5f1402b93d600ac571804501822faa036c03316fd00ae019800f0c0a024400a807d008a2fac951812512d201b44f580d117b200ac5bf40d181e2057a036c03312d24a8c09282d900fa00ec5ec803301220054198804517d62ecc036823f1afe07240df85690ad60342048c03317c600cc5bf803300fa003c02c809113d50316019805921e10246019807d05fe0aac5ec8091254604944b4803302a201145f582710d4604345d94091806601f417f804515c6032c4f582ab0189011601980cb01ca2c7406a8ae304b600cc07c80e5163a076c06a8ae30bb20be4022863d053a0dd404840d58066035207cc03317c50396019800f01ca0ca414e807d23aa049406589eb008a2f640e38b9d10121a5c37587b480fb00cc5234045806603940658a47065201f46e3863b008a0a742ec860123aa05b433181f7198d03960198ae301ab003c0658b9d21e21b545d940cb8066100a062c03317d62f64060c34b176502e61758c66811f3fbc00a408da3ce005203fcbe517b901a6302829d022d01968a18aae809b41d44e64041851a2832019c04100d200cc5c78b9f07162e0a020c13b001e476c936403380d200cc5248a79006603540348059173e04fc4f64033809a28640198015009a0354047829300ca152c2f087670d7201a4242804100fe49cc1c081ed022a012488e808d07a6029405380cb1826126c0178709140e02e446d811905c501fe06a808f0181010602680d50066152c2f0875d0e2e1774062922f06ee0102019ca7901aa1774019807f018b013406a8b2901ca023c0a440b9941e1ea447d407f811e013406280d5017209342a9807e818b035405c84f9009a01240f68a188173023c02680d50a9617740a58edd1431023e02680650a96023c500800f1df64332047c04d01aa181417c91851431013606a811300ca152c2f087670d72013457d89c3051a1e844a0404d81aa0194047854b001e01342ef89a6809b003c95d80650a9617843b386b90ec6196425f8069051a0134793830d06164a7c4f489cf206e484c2c884a10189019653c80f90016054406a80590172121c25f8385002a05442a585e10ece1ae43ad90310eba470c38b806507662884507833b18d206f450082fd09b1019600a815d0c3a127424f854b0bc21d9c35c87630cb217141d9800f1442283c2c8833b239a0c2c032415d8a9617141d98657141d03e60a880d500b202e400a806902ba49cc1e980cb093628aa065c54b0bc21d748e18dd708be3cc205cc0d501f20e040f68175009249cc301806902e601fe149820d00d215cc2a585e10eba17142ee821505ae07e4000807f1e62003c05c86d3257e4524065890c82e70e040f692730a96461402e82f90e9a05cc9bc8f3682eb03e406a838100d249cc2b9847f0c06152c2808149230a017417c864302e6377c24684dd04d60d2409941738a96003c8a490cd12dd052606a84ed0bba0a4c16b822923f503e606a85dd0067082c06a86030a9617740a5918500ba20cc06a80690a96177401984550aba15cc81291491cd5032e241814305fa102c3b640c180664142049c2b3002902162d982ca810711d400a407d8c7646da01dc1d5007501b65f59335176500ee01d8b7880c703dc761406185f6094a015c48502e500a60068937089a0076030800a80373f0c7de845d1da50036014844d0016003403e802b00520304226801b15ae00c400e80630cee085442d8e8d056a42ba031c0290182113456b801d00622f1c015801b0bea1544291821923f500ae00680c100521134005807d00c600ac56b4063818212b425580b30196003401484cf089a002c00d807d178e2b5c018802f003a4a04031818500da021410a826280db00a4060844d001a002c03e8ad725022f1c2fa8551130e41a2006c02900da11341c4915123fe030426784ab095a006c2e886010166003414980cf00960694127821504520ccc6f7400d805201b4226800d23fe0d52006c0290182113403683892066133c00d80450c7e020c07c809321c60032049c0931c4503e6049838917ea033c149800d8ba2180448282bb001a05d433b40838052113403691ff018212ac25680b280db45a406084ab095a0114059806d01060f72036d169018212b425580b301f201b401485f5018212ac226800b0036085c0a48bc7194619441fa80cb065505260808987247d01b607c802902020304226800b010a40cc4c3806c810b040404240f981f2052433b8387003601142e886010c7e065415d817505ce08520bac85b198e0cfc149414980520304819844d008a1744300855109f20aec00640f980520304226800b24322f1c03e40c1a54e17447758029089a002c0a4807d0ba2) (ReplayFast.packedGroup 6 0x74148843f24161c5438e90310d26027c091813115b207144cd8627132d027e015803b02020784723817f003a0a4402d80390212111c726841f013d078601590c302fe00741e38e8682ff00ac02d8107085610fc38e86b3026202ea083c02b00b600ec080804d02fe24fc0f08291020e06747238047808e097672281db1c910786015803902fe251401d88d900b62e3c098834b121905fe0158e87005600742ab8b9280b700ac0268039001e016c0bf8bb112722e1412e82ff02622adc8d886c72062007414881e084bb016c50d417f80b600ec007893901e226ea02dc03b001e016c07a817e80b700ac026825d176200ec080805b0a8a393c2ab894880b700ac12e803b0202430c74383c7079239247238e4500b6224c1af86f90cfe07b212ec02b2186114400e894911e60f9c49541e1805600ec080804d007219042b190931ca20c1c1ab90790af1072601d8986809b00ac34f825d1dfe003c0268b93039206945e881e105e22acc5b0920b1261078600788f71452482c4ff41c9805645bc01d8101015d0136015800f04ba3bfc01c803b04162e5c02681c901ee2e3c1a58aba839300ac01d8eff13c50136026800e820f00ec10581010391026e59a8dfe807300e4015403b805600e401581310075024e08d8563051501762e585cd176100ee01d81bd012601740f0809b020e0be451041078056041c5ab41e180ba024c015803b03c209944b0830f22723bfc249850b1a6a24ca132c2f911f5024e4b58ae50056024c083d1390039024e015800f053619045c9913f0125017601d81e115b200ec0f0805d00760784497803b03c20be451d405d8056190402e8092813700ac007864101ea44c4049405d801e046c4848b8e807700ac04d90c300ba00ec228405d8056026c083805d07120c04320835b159643d4861802308a241dc9408c82830709b409d405d80561904180835b21ea060c01583010c820d6c901809b052a3bfc56587590056026c083908f22a2007c320830106ae04c41918c53235601741878da302da099a0c1c02b1dfe00ac180864106b62b2c132809b80560c04320801f024e00ac170802b022a0c043208e870aae430c2f4801f0d3e0a441ab809b030643ec0da82bc830715cc8fe82b300fe3faa04dc02b052204548fe90c30602190474383c9078e155c34f8357159a2ee40c182290136000418682e9058d0c36015829123fa430c2ab830d1c2a130464442c7a3fa0acc16342e585ca3852083c02b0602122400f8106861f00ac3208092861b14fc085430b80560f247c142fd833a391a17cc02b0c820bce00f81d085e31214015801f250d0bae0ee8e4685cf013c6a5410b8056042c6cd85f5023e3ab208dc11b001d005e028801685cb290c2498a38849f194483b824d005e093a15dc1d505750b8e0059010849b093417181d5037e3fec22e8eda85c707540df9000849b14340ed824c8577076c0ee8ff884cb0eb4011401b84ca006a0f7c1ef05763f4216fc13b25a90b5e5c781630dce3c9c587415b805614fc2a282d70cee0b7c5d8815b1536051c52e415b8a8a0b8c57d815b16350b8e14681cb1e4e211c373849502c62e6a16fc02b0a7e065433b85d3000a17e430882df152e296c4818a811a7a0d3c183812d14a10b7e16f8b01048a2e0216fc2dd15f6056c58b42dd83963c9c373816317250b5e2a2819517aa00145e842d183264dba159c2b326e62572159c49b05650b2e146891c85833d0411b8f8e857707547e540c995f603241bf416782ce07a2132c00b04c90ace2498946813b00ac10b809c855700ac04ed0c301390a8e1d78080853347f47ee407d80fa13e4040428b8b9a35048634271a16a42fa136c0eb02e5077e0ef8df884d716dc09589111a290086625802123f90476741811d1c3d099e0ff81dd04cb3f3c76a845d1f91098e5d8849b17ad07be0e781ee8087076c0ee8fba8027382c7078e1100860d8400940d18056175414e82fb0c7207c43dc92d7065211148db80d109d2149c7bc8f3c84bb04c4015425b81460fea127c1a7119d0936771902308ba4072125ce65039e397210ecfbf00163f2a10cc6b92439085620b85a0842701bc58641ff83fe3f5203ac11502760bf410a808d002a01d42db8373054646541094215827604540af41c99c9e072472290e5039e391a0e4c1c91c9106068a483ad0af23f4c00e81808417476c18084870c86007c09341ff9fba117476b41ef83ba3f7a0f6c3b106f1002e1da800a83bb0edc00541db877a002a0eac3c10015073e1dc800a83930eec00541bf877e002a0d2c423001506761cb800a832b1534005417588b6122a0b9c45b087505b622d90dc802b11dc00a415f88f200520aec47b0029052e23e8014827b04f400a414988da00520a1c4b1002905062348014827f11bc00a413b82860052095c439002904562418014822712240a0401387fe004a086c555078901ce03a807281f318e41f140e5801a310a031c2fd00c5006600c831481c707bc10140d5a39e04b2039c07305a1034630281ce81970a8417240c581ee42f2060cf0308a20202048cf090bea3c5a03ec311001501b614c82f280c70a9485440458d9243248d38d6905b900ce783800a805701f40318015005603940228091018a01b407c80cb0c8a1204019817706120302062c0cb00da018c00a847f018a)))) (q (q (ReplayFast.packedGroup 6 0x1e01580af000d00d601c91be800f00e40038e650526059a003ce6502ce00e40158035018e18e400393410ba60724732865501c609cc12882971c22000c05a8f05029e054418180e500f61dac336843522fa44020a7c03913b9031e01c802b006a001c9a081c902de031c7328c29002a08f471d80e318ba12ec731814f1cc217cc0e28155822a04ee1818126800f00e4732813b047a38ec62e802b000e072401a844b097504ee015813b0392399432a85d10c72066c71d80e304e6074a09dce65002a0ae409d4007839205bc7328c29002a001c0f0823d1cce38ec071815503ca39742838be083cb08841d741559cca08f471d80e302aa074e21a83e8800f00ac0638015250a074c15780f9000d07860e4857883a700ac15b9284839300e473281bb02cd071601c81e9108a38420b7c02b006a112c063816f1cc612540cd8e3b01c62f420cdc23d1cc905be01c861b1cca368c14b81678b1638ea063c0391cca00d411e8e3b01c6031c0aa8e111602072c4a44155807208f48f48e3a818f2ea42a280c70055053e24d814e806b00d401540e38072038c0aa84e90376092c42184fa81c700e4015815509d2174c732865518520054939829309fa24440f3816f04be2cdc8f48e35046a38bc15a80e31ca6218c137826b04da10d41bd8dfc82ab399453b813b846a38ba098c03923d104ae02c8b5a824300ac31f81d2821f00ec4df40ed80762362073c0391e69036e14e92d5024a444c09d40d780722c0205ec71b024d02de27c82892092085a03bc03902cd0126116823b1f0100d60ca80af1cc9005601580390242078400a8125006a15542ab83d700ee3e54006873112ae0f2412889491a02096c49840359fbe00d411d8f44806b00ac01c801503c200d42aa80051fbe07243718f791d2e47bc724823d1f2a09848f48d6f1bb500d6015801503c201241c686e30069012600a86e30056078405e8fdf0aae00d674b802b0baa42547bc820d002a049403881e11a62048400790e10b760a7440881d7121a00d40248e4922ea376c05b80d3034243dc88040bd8056005403881e11a62048429f85ff0baa072437183e9038a0a7c6c1826b11fe045a04fc0391ff900662ea802a802b00ac76b81e1017a00540e480190aae01de01c812112c60f5c4af8f950ac620f47f040198032005403b8fdf013e0bec17a910b000208cc1178f951d3e3d1203bcfdf0caa04840f085b9026224441f44015813e0a7401585d303c215542fc860f26823b5c05e81c5024204c404f82d923aa00542db8209058a3a5c06b819b0bda043a00cc02b013e3b5c05e81e102420a9400c85d3268215542fc8131038a183c8ea812b002b00540ae841501d90066015809f054a00bc0168ed7017a078469881210baa01dc0e281310256089408b84f10ae6036c2ab8fe11c92207c2fe91490c1e006204fced7017a0484486809f01ce3e540aa802b00720a8401685d504520b3c45d936c82ab00ac0f08555000a3f7c7bc82391e89039e01c802b0baa0a846988c5d065e3edc16680cb26da0b6c0738f870e86080a05ec02b007204840f086770e620c2c01e81ff1e1602f488086610cd607947ca825102aa376a0f2c02b03c219dc2aa81e483ff00ac01c81e10cee15548f48f9503cb472c11b90e71e89027e0f08077038a00e40f08077024204c4486809f1e16079473c884503fe0a341848f9504863eda0ffc03911a60d2c48a409f8072078403b93a3013e3eda03bc077005507961818115263d027e01c8121121a47a47ca82cb06122c0401c8121013e24542c0872e83c33f6c2288121013d07260908130838b0484159829882ff4dbc0e48570824334c40bf81c504fa3f6c0908651043a4dbc2b881ef039300ac2f484f3032504860908f0b038a09f47ed817b0392133c1c781ff02bd07260bf84511fb507160908f0b03521b8c08c80e71fb600ac2ea8d310542045c0908f0b02fe114489284cf09a600540ff8651043a13cc6d9412182fe04846cd8e490eae008c39180b1250241da0bfc03902fe3c2c0908d9b1c92036c8f787231e8a317411b8f9482ff00ac01c81c50352175469886e3185a0464012802f1fb611340f491c123d23e540bf8fcb078e0ebc29281451fbd05fe01580391fb6113401781c9103e05fc85941c9805600b40e441c5807200ac13e91e9159a3e540e281c98aaa08a48e541c5807247a47ca823d1fbd05fe0158fdf0cee183c08a84890bf247f42e98fdd03fe098c10a85071fc1041e797802a813f00ac0068131020e392404f8f2e826300e48c08c50820f00ac080863f1a620d640e88930813f00ac01c844d0c7e34c404f8f95052606ec62e8131020e03340e881e4813f00e469882cb2302472c11e82371fbe3d1404f802b0072003c31f809503a22434224864e826300e401580ef08a218fc14981bb020e12146a28987030205644414107805618fc00f810706b224c2083c02b030245144c340f1805635144c385510301027e8e28f0d0439016e51e805916e90136421865120ee0dbc1278082807700e4015800f15f6040401d8b8f03d203244a080f11c12384c2fa8e17051a16243a4403b92820074015800f01e2003408080c3268211347978b57214220948268d2b153d00e601582d50056430c01c820b08a244e40e440398056016c01d804d0072003c083842b02fe) (ReplayFast.packedGroup 6 0x64e8ee87af0e3a08dc10c40c5838e0312094c45100a90486338825c820f076c00a40cd8ac62f52063c1cb03d101560838054813f0e7c7c94055813e4d2c02a822101fa06ec00a81dd22e204a204fc055044203f428d8fcd03ba005202ac29300aa3f8c6d18d2b03ae4d2a02ac055013e06ec0638bb1019a038439940cd85262f3c24a8be0818f06ec0908014813f48f48738f4680ab0a4c2b98fe703263f3402a8563019a3f94149819d0526027c00c80c6833b03840ce8bb4813f184452190e7013d064e0668fe5037e0ebc1118192837f06ec9a54193875a0ebc070909526f9033629f80cc8293123424d8b6b0406136a094c1db1f8104860ed81dd1f821d647e640e981d603a408b410b83fe047c8f94031806200b40b9814102920fda066c0190199029e071830f00173e8c00582ec8057077401540a5814e02941098c3280d7007447d404f80762702024c04900d611440274103837e0ce2027c007002a012400f831b021601ac0278215025215c4040851503260074081410b8092001c085812105ae0202090c007002a012418d806b009e042c10a801f05a1042e035804908a101ae00a8049000e007c101828b01be04049408121075606fc19c93d30eae15c45f7805902f2038c035810b061e3eba035c06b148906fe0df82e28673400c0e78ff482430054024828b01be001c101812105cf4a049e982f705cd04860038acd02020ce491681210dc10ce60248007020200744988c6b11ed0a2e02480070516005400f831b0672020410181012502121c9c884d68673080c10a82d18ae213cc168428b840604a42b8820302520ba40ff82150a7e0204291828a82070ba40818c5911d624c216bd28107550a2e78d82d6809f005410580630c22183c0038049003e0404940828b203e073c0df900d1ffe013c7168713279e20446b08e8085af00547a980df1ea106b607e935b03ee38b41e6403980720b5a0adc03902b5032601c80c8812300e40d6402b812200aa129c03904a50306060802a801b003401540c3818600aa189c3130055018601c8060808300e40204335807225c2014c02900550cce40f802a81bb03740154207840e00aa198c3f10055065e0cb802a865f00e486b40b9807202e2195c03922290bb6176802a864b0f7c015410d821a00aa094c129005503e607c802a864700e41eb432186ce00aa13ac03904e90c763be802a83d707ac01540978072025a0b4c03902d107c60f8802a833f067c0154199833200aa18dc039231d094601c8250837700e40dd4317868e00aa18ac039140d0c4601c8a04861f00e48c0430d9b6a00aa185d17f00550c0601c8c5c85ff00e485b42f9807239e217ac0391dcd0bc6892802a85c3451401542db8072240a16cc03910b90b566db802a85a700e43f542cf80723ec2165c03926b10b1e01c864e81f700e407d42c5807232a2072c0e500550ae601c9360817f02fc01542a580721eaa151c03910790a66441802a852f00e4422429580722132149c73100550a463f1802a851700e497b428980724702142d36d005509f6850802a84e700e49ae426fa6d600aa136d32d0055099e984802a84cb4c6c015426380724c1a130c03925f9095e01c92f2849f4a9c015424b8d0600aa121d285005508f601c8b18846b19dc0154233a02e00aa117c03918010896857802a844319d4015421d889a00aa10ac5f70055082e2f8802a841318e401542038c7e00aa0ffc5d3005507f601c8b1483f300e455041e980722bea0f3c03915e5079601c8a5683c700e44d241e180720cba0ebc039052d074e01c81e8839300e448b41c58072234a0cdc0391229061e01c891a82f700e448e416f80722c3a0b3c0391231054e01c8b12823f154401540fd8aaa00aa071c039052503862ab802a81bf17d401540cd8bfa00aa063c5fb005502f601c8a0a816f00e447640af80722c5a03dc039163d018e2f9802a8093001c00f80b7015e01ec05e804902020c0c1308257002a0ba4015803926d606ec62e872323d24e9c8f7918f022a038406f8063189635841698db5065d01260248f29046a3d4a05ec039052601ee03d80af1eba02dc11a8fae815f00ac05b807b003e001c00a80af018e175415c87e31d223eb408f85f31e0205ec05e40c7805600e405b801f000e00542ea82b1018e033471681611ac207ec1e78d9f0be604040e88292819b00ac00a8007003e02dc05780c70baa0ae41e883cd0a52064c01c800723de0a5c066810b04763a1408f8eec815f001c05780c7959a08a2057c007016e01ec0578227018e48dc5948101060623da063c0b7000e01ec0578015003e00e401585d5056a0ac414980c707a20f342f9852903f604040c984ff209224c2063c02b0072094414982270baa1f8c0278e2d02c203f46b08f7919be4f0a057cfaf003e08ec79d8c9703f202bc8b28228816f00ac03d8007002a17d42aa80b7018e3eb401c801f0376078c1148e2d00620a8a063c02b002a17d47bf40b7800e08b40158557002a17d405b407b846201ea05bc2e91ea101ee015807b002a08f411b8f530bea3d4203dc00700560054142801f047a01ec0578f810bd617c4914855703ae07f405b8cf4815f00ac0fc8c9709ce13dc87385d302a6064c18181870fed01ee03d8f81192e139c080830322ca36e203dc02b002a17d42ab8c971efd)) (q (ReplayFast.packedGroup 6 0x40068128800b05b40c24001805e000400282f100aa087400d855b007200cc86f80230376011c00480148067015410e86e318c600cc00e88f6806703bc0204023803600040028023006600fa020c319130d00ce01c801b000a015410e8043000a006c01c800101de0174019403f81de23dc87d81d9130d008e01c8005003600040778203004600fc019809511ee00d40be403380aa0874019403f80aa087410180e3012a00ca011c03900aa001410e82f10036156c00f800101de006417f8117007e147415f80470082038c098802301e20e22023c055043a010e5648022808304cc1608c950082271c1694041803600040778005016602d402084870f7e077c87d88f68083000406981a1050623244cc8569061204bc0f480f3012100fe0f082c880730154002821d05e2006c2ad801f0032148c28a851b010a01a401c824b212a47ec18081e1010500e600c808500d202c419780828037007c017800500aa0874101801905c2006c01c83ad04f602c414e802500b500e6002820305c2007c00082f100aa087401c84f9007e0d648a4804103760602020c573026500fe00282f1007213e410182e10002038c2b981331e6200fc07a800e807f038c0028055043a0c3c7c99109124d00e60028055043a008a00dc20305c20bc402a821d0b6e070414f84eb09e61b8c81d801b011d00be00282f100aa0874101802f003e00e417083ab007a010c00a403d805a006411481b68073015410e801f05420bc42ad8db30072021413b80228073015410e8db305e2156c29180228003001401c800105d2001402a803900024a0410e82f10ab600f42919077037647ea01ec055000a00e4000821d0ae2008a000c055043a0bc42ad81211c3e0bc402a821d045a0004291803c807300e400282f100aa087410182e1003e0d640808047007b0bac00a4039800a0bc402a821d040600e4170801f007a05fc5668df50dc2140201ec0e305e2015410e8e37008e010417e831480730bc402a821d01c600d46838e3702fe041c7c8400983ba027a002c039025200140338129007a002401c8019000a03f419982a5007e1b8c166879f074620440438931007200f407e80190012015401f86e3059a1e7c00283330c2204b415283a31022015c1e1805302b61e3a029c12506661844098816900ee014c10688991b2e0904030800f24ae2432030c1451d7500fe01c80fd066618443078009007e01840d482d880c3002401c80fd066600f400c82a5000a0b343cf83a31022021c5bc403f8c22183c00c931f007e0a84166403d8072005401e861106060ccc17080fd034a28e201ec00900c20a14164803d00720154631845101fa00fc1994061807a00e400f800900321474113852f0a4e0ccc0f783cd0196183c002887126de4c7c631821b103209cc09881370296023408e823702f900f601c801f001200f403c81a7036606bc09e903d02720c04164818d0a3a14bc19981ef079a00149b7806121f6086c046c2b31f3208dc7a440798072007c004801900f2144c28e8083804a0b2203cc009003e00e4041822700f1020e00c82c90156009203cc3330c1e00e400f8009007a0064297852703de0f34065800502324dbc0b6813700c220640418da3083a12e2030c00900a2012c04b88f7050227fc5218309017900f600c812c8013007c01c812901fa0ccc3078611011a0b640f0829d2562089c00481f70a5e06b41e6826306d2060a004c039025203f40048131002a05146814009807204a407e83330c22183c04682d903c24ac41138005001202e42f78d9700c209449d34009807204a407e83330c22183c04682d903c24ac4002801f007a08bc98f818b2502002481c80790126367a046c039025203f419986110c1e00140d581b5037206c45ff8327263e062c5668f79011a094412a8dc105ca23da049c489187a17ba03cc2bf03f501d606b82f9052a4442033c10103a6076a02ec2f5130d016e19782d4807f183c3089099007b183c6ae401b8dc6046400d80b100f100e601c803f007a016c007805d092a477c79888470b1a1cba02ec1e9047a461a02dc94104f2259201ec96b007200fc0078b9f032601ea01cc03d001e01744ae803900b60a5a02ec03d00aa114407080cd042607aa01fc03d1756035c01f894d150a072c0f98b84807f01745d880d70032015422880e10666183c308803f001e01d414a8067121a04b4183884e80eb158c00c873b258e0c1c6cc890c807f0154228805d1762035c00c81cb00ea00fc2b1873b258e0c1c6cc8ab680eb01745d880d700aa158c1d492c7149a15cc78881d301ce01d4103403f81ae072c07080f502c61a443738123066e2d8c0848307276e360a01ecbad007a01540a9848d01ce34ac01f896317a602bc5c98099152d00fe01f86270ac61dcc788871705b6024c13c893c81274774063403d807a024c24a8bd08127258c5e980af1726064c54b403d807a258c5e980af17262a5c13891dc807f2e3c0498956807b054c09482191f9e015411083c9002a3f0c01e8fd70ac63fac20b8578807b00f41cc81ed007e1bc2110c153025208647e78fe90a0e15cc7f5421980aa0f1c7f482138b1200520a9cbb115222f3c0a98be112be477c5c8415f849a057a021c55b09e6010a0edc14f1dbd06fe90e858d19c5067696a82df024a08fa04cc099217d) (q (ReplayFast.packedGroup 6 0x46c07a81e91e2629f41068064804f00440988017000a000c011ce3d046238c2009c017000a000c119801301ea0f548718741002a0202009c001001a005c0028003171e07a4188854906760adc37582430d6220ba008c009002e00140018ded0dc6006c7898001056e090c10480191b76000c11986012076353401240098002008c15b8003001a074c00b8ded0002008c15780f9001e0084486829b060e000c1198027041a0a9c36390c922e61b9c00490db0022028c49880e100f900460118307001e0084486829b004e083415386c722e64324373800921b61b3434c8047024a03b400880f725420572008c0ed001e0084486829b004e083415386c721560034104801907a6004413f845f11b6123c46f40118002008c15780190c020a1c01380f90006020400182330412180402884f90e82004410d80130721009e0008023055e03e40078021121a0a6c183800d03a6005c00280030c0200641558f13037609440408377004e00c401b80ed061a3ccc10081171ab2138c46d859d11c500de12883f70006003401b80490a160994498403781da003c07b88d68063185c129402780422434007824104b2081402286e70079008e1048e728043001400182330c020a74194819904da08942db81f50ae9005e001801704ca0ba4104832125022b340028601003213c4182819926de316412a802104d206ec186832501010086001801704ca038c00282e91e25005e94080030466180400c82d1005e00560018233041200640868dbe801346ec0e2400580020ad400c80030466089428e8209198d000e00080df000a00540018017001a06ec18082990061000e00080df0006001400a8021004600249408e2d233a00e489480e310b50086000801902620c2c42d82b50041002600080df0006001400a802301ca0824300801900120084180833110b64f04158803902c20e448248a3e8013000415a800910b6185c24482510492314a011c00d03a6040401340158002000c0068451000a037c00a8023026200dc01c877b029e00040118251001a04c407180df000600142288015041218040e88303022a09249b7818e806f04c407182090c0238b40aa8027930e015470b823b1c01008e00080df000600140068451002a180400c885b056a0ac401c826d04860584716813f0282050c51f82cf0166008c0e980cf21de012c1c840238606095a00ac57b002a005e42d8299033d005600680e302620cac0eb8299275a09ac01c81f104aa1dec05280fa8013000400682090c020ad442d80e3026204ec01b400580020014001805101be0034104860108a20f0c00885b706d2002400a8f79043605cc18f80a300270594011400980020014001800d08a20f0c008801306d20024106837701be390c1358017001e24348d386cd0d323774494401b826209440c24017800a00240078b5b16c6482c55a40138002000c71680df001a01c4013806f014202a432a832b00e60b2c08c860901360db2008c00100a208243008019026a00e410d810b09ee045c1578cc6801303940684005800600343008019002e085c656912d0b7638b402f8451070223bc00080df01c61e4c4fc80f516b5000e00080df0036000c002912d042e010400440058002037c00d800301c60f34021885a800708243008019000607c4194929919f60bec8eb8225004204fc06c4003801a0014029820d0006032403a800f23b60442001c0010036037c00184fb0b7213a407c800880070004029801b000a040400681d301be08243009095007e094412f83cd024e004418e8175130e004c001403f8002040400681d3007d014e000801b000a037c281805280ab00340a74053801a074c1e68043006f053c3bd40058002006c06f82090c020c0c1e680050a06010c42d812702620c0c08a8253006e2b3412a404380020ad472c8224806f0004006801903760c041288021189606141578c53049e03ac14780f8800b000400d80df079a0034130804302620c041288037008204541748f790009010e000801b01be0f34104860103a2010c0d14047801e45d44864043801a0c0c13086010032045402090951ef205cc036404191fe459407c403f81be261c545403da3760b1a010c00d0412008201cc0010c020ad41778224806700ec019803903860cec3738717218e08445404039807a038a019c033007200f6498800d040612140bb890d0176432437d8962807300cc080803b0072070c19d86e721920ab454940398386083419d86e70d464aac8048e07001a080c0bb833b05721b9c71c8717218e09d2019c03b11ee070c19d86e70e2e431c514402f8002020406f82bb020500560708d828013000404080df0799000600086010412003411a800901c2005447b803903a2019a00ac033005e000411a800901fa180401f801521f600f462c403f800208d400480fd032e0cb4070860100320af2019c02f000208d400480fd032e0cb400682890f8900be0178039006600040068009046a03845b882dd14d900e60008235001203844984033800208d400480e1039200240f480d7000208d407e8197065207e490581e4805f000411a800901fa01540cb832d001a0f241fa8267005e00c6625830c805f000411a800900aa0f2412d402381460fdc0188267061900860108242803700342284015800208d486f829e8013) (ReplayFast.packedGroup 6 0x40148005000e0024001895e801300145c84003800e2ec400080050012003c07a800d000609f45bc4003800a002424381fd003e000c0bc800a8007000400280030012087430d8011054601fc73640118002002410e802e801b000400780f500120874080800d026238f4011823721ce3892006c0010202003c00185cd001208740a48ded021203fa004c007000600245d8800d002200145e74011800a1254007809903f900360f4804f171e072c1a78d3d157a0c1c0104009800e0022001c007000a000c5f0400992be00160138001800a00340008013023e003c003801d02ce259c14680091266004402c890d0a420062004c00711f100160008013023e001c002801d12b100160008013023e001c002801d02cd00160d280010026047c003828d0e9201ac00e88e300b224ca000c00300560014004800f03fa28fc181801716fa0054000808b0602447a00bcb79002e044c56e401995a2083a000c0010299005e0008188802b00040e8400b8002049a004c009003a2382004c00f03fa043c015801d01ee0a340028009038e00cc4ab4009801e043c07b8013001204047094007801607f40008007002e0164013800b0006007c05f8ebd002a045400e817b2232066a00bc0130012006400580030a0a02bc2b1810103d2003c0f180f7002d00660018019001e002c0f480f70026002401385050202005c2b1801d02f50066013800b003a0712005c0250032006c003802d0006279c282884f060e0c240058994805b2de400082f2804b001c013801b003a000c01288e900b224da012c001109e0c24486817711ca122449a401b801e14140a8803b01ee004c004810100060a3400d80271c7a0a8c736801d0ac625aa00dc28d00060544080803b001e03dc282803303a6053c70382a31c32158c00d8962800f00b40188025000e0cd4009800901c604044688e3c800f009400380130012038c00780f7020200be1468e3c805b0094003800f12f203dc05e803501c6040447b803303a63aca012c003004a290c01788fc804b00042b18037004a009c14681570612007448692dd11dd009601b802d001e00e4183830911ee03d44ff802501ba28e201cc5630b96055c31087730eea23dc86486d901ea0aa41568599047208aa01bc0bd006302dc017c027003900b60168a1713fa000496e8a1e805b277c0f440018002004a015c55b002500a607e8012804f038400940178ae639b2009c0170006009c015802d0406004c47e8019018608540ca8029051a016424280ad05ee23240ac8e3e8027005c47d8017129600b4009801f017e476a009c027005a00ac00b800301860a340ca801f017e040471f8301002624340f083091ca900b6001801712d600b400b88fa805b005c007802b004e25044a5895b018a239402c89348057005c0c3402792c2005e00b800f01ea2e4c0138017001e03d409591da804f005c00780f51441008614e819c802f005c00740138406006410a82910c0a025414e81770626132c5b5827b0936004a00bc021002d009614e82df19de036a00bc02503d2009c00b81630b261cd43b9928f092a035a013c16f004b00840138025002e28ec5d585cd0112482c0b1820d15b21dcc17d802b05322f42015c01901aa03349354027804a00845c74025802e09140a38b82802f005c0018b9e802f005c001801b00430064148801c8037058c39a86e7037e2f6a00bc00300f500560d281e68027004c0e781d5201d004e81181dd20350046101809480170bec06a400184160002004c0df0001001e01d8974800b001c08f800512c1001e003800b147d001e0008009000e074c03182f300162de2003c1ff0522001c328800b00220d943d94011801207fc14880070ca2134c267801f02be069c0088c5f02d609ba008c291053a087c06e82c4800f00040ff8291001600240178063000e004451f4007800207fc148800900c600bc173800b003e04141618007039a012c18f84d311a205dc12a813104d1001e00381d503ba397a008c80d071207440458191048d002e004800b051213a4001801100260f0c2034013a2ca004600484510017002c004800100c607fc243829100d6007c75e400b89d200240ff81d3058a003414884cf09a60134203400983fe08541018289026208cc2bb8c76800b03f400e4003841200340018233002e002408f83210026002c00280111bda074c18b8ea8802300040048003046608243008019056e36ec11285130049001600182330012047c002809c801700340048013000608241908233023e002c0988011029e00ac78e40138002000c00482330c020064086851b02e20abc1124011801200440018233023e004a005c01100060024119811f0016004e18b893080170004009800d0012000c10483210466047c002853f03a6053c1d39095021a0c8c00540138006001478980030466002408f820906422b22008c003001208cc08f88f6801300440108009002e000c11982090c020064071830104a2006c09d8303022a05b401680e91a9a4f0a008c0010022000c119853f0026009c3a0821721c6038400a80a6804f004c0068009000608cc18b802701c213e40604027802224c2009c00500063c4a008c00f001200440de800d0262004c18b8021000a000c1048019004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35482 : (runProg 6 (evenMask 217) (s35482,get4 s35482 0) p35482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h87 h90 h91 h104 h106 h107 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s35482 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4250 u22 22),(R Z7809 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z6068,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7068,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z287,(R Z4559 u106 106),Z287,Z287⟩,⟨(R u7 Z1148 7),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2382 126),Z6294,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z7204,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2611 u118 118),Z6484,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R Z7439 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z695,(R Z4940 u90 90),Z695,Z695⟩,⟨Z1750,(R (R (R Z5755 u50 50) u106 106) u107 107),Z1750,Z1750⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6710,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,⟨(R Z3976 u76 76),(R Z7625 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4298 u53 53) u90 90) u117 117),(R (R Z7845 u44 44) u104 104),(R u65 Z25 65)⟩,⟨Z917,(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),Z917,Z917⟩,⟨(R u56 Z2038 56),Z6120,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7088,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5510 u38 38),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2418,Z6344,Z2418,Z2418⟩,⟨Z3451,(R Z7267 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4839 u76 76) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1585 91),(R (R Z5653 u38 38) u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,Z6528,Z2648,Z2648⟩,⟨Z3719,(R Z7483 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z722 7),(R Z4982 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u3 3),(R Z5789 u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2950 121),Z6898,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7707 u104 104),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4391,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5301 u22 22) u50 50),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z7127,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4690 u50 50),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1379 91),(R Z5550 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2463,Z6398,Z2463,Z2463⟩,⟨Z3521,Z7305,Z3521,Z3521⟩⟩,⟨⟨Z632,(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),Z632,Z632⟩,⟨Z1638,(R (R Z5683 u53 53) u117 117),Z1638,Z1638⟩,⟨(R u56 Z2671 56),Z6580,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3787,(R Z7522 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z768,(R Z5016 u106 106),Z768,Z768⟩,⟨(R u4 Z1837 4),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4059 u90 90),(R (R Z7744 u28 28) u44 44),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4439,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1114,(R (R Z5352 u38 38) u90 90),Z1114,Z1114⟩,⟨(R (R Z2318 u46 46) u61 61),Z6226,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,(R (R Z7163 u44 44) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4745 u50 50) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5577 u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2506 u104 104),(R Z6430 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3611,(R (R Z7388 u44 44) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z6644,Z2825,Z2825⟩,⟨Z3861,Z7586,Z3861,Z3861⟩⟩,⟨⟨Z800,Z5041,Z800,Z800⟩,⟨Z1902,(R Z5856 u50 50),Z1902,Z1902⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7020,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4114,(R (R Z7762 u28 28) u104 104),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4262 u90 90),(R Z7814 u44 44),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5239 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z6086 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),(R Z7072 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z292,(R (R (R Z4576 u53 53) u106 106) u117 117),Z292,Z292⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5392 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u126 Z2394 126),Z6304,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4797 u76 76) u90 90),Z493,Z493⟩,⟨Z1557,Z5630,Z1557,Z1557⟩,⟨Z2620,Z6498,Z2620,Z2620⟩,⟨Z3670,(R Z7446 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z701,(R Z4947 u90 90),Z701,Z701⟩,⟨(R Z1759 u106 106),(R Z5763 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6886,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7650 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4307 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5279 u22 22) u50 50) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2083,(R Z6152 u104 104),Z2083,Z2083⟩,⟨Z3247,Z7096,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z324 71),(R Z4628 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5524,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2430,Z6356,Z2430,Z2430⟩,⟨Z3458,Z7276,Z3458,Z3458⟩⟩,⟨⟨Z606,(R (R (R Z4849 u38 38) u76 76) u106 106),Z606,Z606⟩,⟨(R u91 Z1592 91),(R Z5662 u38 38),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2655,(R Z6542 u28 28),Z2655,Z2655⟩,⟨Z3737,(R Z7496 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z736 71),Z4990,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,(R (R Z5796 u50 50) u107 107),Z1814,Z1814⟩,⟨(R u121 Z2954 121),Z6910,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4022 u76 76),Z7715,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4407 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5309 u22 22) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2210 u44 44),(R Z6194 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R (R Z7132 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4716 u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1388 91),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6406,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3564,Z7332,Z3564,Z3564⟩⟩,⟨⟨Z647,(R (R (R Z4870 u50 50) u76 76) u107 107),Z647,Z647⟩,⟨Z1644,Z5692,Z1644,Z1644⟩,⟨(R u56 Z2683 56),Z6596,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3826,(R Z7528 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z776,(R Z5021 u107 107),Z776,Z776⟩,⟨Z1858,Z5831,Z1858,Z1858⟩,⟨(R u57 Z3021 57),Z6948,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4068,(R Z7748 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4467,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5359 u53 53) u90 90) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2322,Z6240,Z2322,Z2322⟩,⟨Z3372,(R Z7167 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z4750 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5590,Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6440,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7400,Z3616,Z3616⟩⟩,⟨⟨Z680,(R (R (R Z4899 u53 53) u76 76) u117 117),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5727 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2833 56),Z6652,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3866,(R Z7591 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5047 u53 53) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1922 u117 117),(R (R Z5865 u53 53) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3105,(R Z7043 u28 28),Z3105,Z3105⟩,⟨(R Z4199 u22 22),(R Z7766 u28 28),(R Z4199 u22 22),(R Z4199 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4270 u38 38) u90 90),(R Z7825 u104 104),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5248 u22 22) u106 106),Z897,Z897⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),(R Z7077 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,(R Z4587 u106 106),Z296,Z296⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5403 u50 50) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2403,Z6316,Z2403,Z2403⟩,⟨Z3433,(R Z7243 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4829 u76 76) u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1569,Z5637,Z1569,Z1569⟩,⟨Z2635,Z6508,Z2635,Z2635⟩,⟨Z3692,(R Z7452 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z705,Z4967,Z705,Z705⟩,⟨(R Z1763 u106 106),(R (R Z5774 u50 50) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6890,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨(R Z3998 u76 76),(R Z7689 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4371,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z5286 u22 22) u50 50),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u57 Z2095 57),Z6164,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3258,(R Z7103 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z331 71),Z4647,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1369 91),(R Z5534 u38 38),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2443,Z6368,Z2443,Z2443⟩,⟨Z3472,(R Z7288 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z620,(R (R (R Z4853 u38 38) u50 50) u76 76),Z620,Z620⟩,⟨Z1606,(R Z5670 u106 106),Z1606,Z1606⟩,⟨Z2659,(R (R Z6552 u28 28) u104 104),Z2659,Z2659⟩,⟨Z3756,Z7501,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),Z4995,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1818,Z1818⟩,⟨(R u121 Z2958 121),(R Z6922 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4034 u53 53) u76 76) u117 117),(R Z7728 u44 44),(R (R (R Z4034 u53 53) u76 76) u117 117),(R (R (R Z4034 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4419,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5334 u50 50) u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6206,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3322,(R Z7136 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z4734 u22 22) u76 76),Z387,Z387⟩,⟨(R u91 Z1392 91),Z5561,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2490,Z6414,Z2490,Z2490⟩,⟨Z3589,Z7341,Z3589,Z3589⟩⟩,⟨⟨Z652,(R (R Z4877 u50 50) u76 76),Z652,Z652⟩,⟨Z1651,(R (R Z5703 u53 53) u117 117),Z1651,Z1651⟩,⟨Z2694,(R Z6612 u104 104),Z2694,Z2694⟩,⟨Z3835,(R (R Z7557 u44 44) u104 104),Z3835,Z3835⟩⟩,⟨⟨Z780,(R Z5028 u107 107),Z780,Z780⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R (R Z5839 u50 50) u53 53) u117 117),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u121 Z3045 121),(R Z6972 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4082 u106 106),(R Z7752 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4498 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z6256 u28 28),Z2336,Z2336⟩,⟨Z3378,Z7175,Z3378,Z3378⟩⟩,⟨⟨Z452,(R (R (R Z4774 u22 22) u76 76) u106 106),Z452,Z452⟩,⟨Z1496,(R (R Z5598 u38 38) u106 106),Z1496,Z1496⟩,⟨(R Z2556 u117 117),Z6450,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3632,Z7409,Z3632,Z3632⟩⟩,⟨⟨Z684,(R Z4924 u22 22),Z684,Z684⟩,⟨(R u65 Z1701 65),(R (R Z5732 u38 38) u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6680 u104 104),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3881,(R Z7595 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,Z6036,Z1968,Z1968⟩,⟨Z3115,Z7051,Z3115,Z3115⟩,⟨(R Z4206 u22 22),(R Z7778 u44 44),(R Z4206 u22 22),(R Z4206 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4278 u90 90) u107 107),(R Z7829 u44 44),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2021 71),Z6110,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7081,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4596 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R (R (R Z5408 u53 53) u90 90) u117 117),Z1235,Z1235⟩,⟨Z2412,(R Z6334 u44 44),Z2412,Z2412⟩,⟨Z3445,(R (R Z7253 u28 28) u44 44),Z3445,Z3445⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4833 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1579 u27 27),(R (R Z5643 u53 53) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2644,(R Z6516 u104 104),Z2644,Z2644⟩,⟨Z3710,Z7471,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4975 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R (R Z5779 u53 53) u106 106) u117 117),Z1779,Z1779⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4007 u38 38) u76 76),(R Z7694 u28 28),(R (R Z4007 u38 38) u76 76),(R (R Z4007 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z983 20),(R (R Z5292 u22 22) u50 50),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),Z7119,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4667,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1375 91),(R Z5543 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2451,(R Z6382 u104 104),Z2451,Z2451⟩,⟨Z3503,Z7296,Z3503,Z3503⟩⟩,⟨⟨Z626,(R (R (R Z4859 u76 76) u106 106) u107 107),Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5676 u53 53) u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,(R Z6564 u28 28),Z2663,Z2663⟩,⟨Z3762,Z7516,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z751 71),(R Z5007 u38 38),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u4 Z1828 4),Z5818,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2962 121),Z6932,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4046 u76 76),(R Z7739 u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4431 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R Z5344 u90 90),Z1104,Z1104⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6216 u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3335,(R Z7147 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4741 u76 76) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1447,(R (R Z5568 u53 53) u117 117),Z1447,Z1447⟩,⟨(R Z2502 u104 104),Z6422,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3596,(R Z7360 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z663,(R Z4884 u76 76),Z663,Z663⟩,⟨Z1656,(R (R Z5712 u38 38) u106 106),Z1656,Z1656⟩,⟨(R (R Z2714 u84 84) u120 120),Z6632,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3854,(R Z7578 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z788,Z5034,Z788,Z788⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z5848 u53 53) u117 117),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6994 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,⟨(R Z4088 u107 107),(R Z7757 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2345,(R Z6280 u44 44),Z2345,Z2345⟩,⟨Z3385,(R Z7197 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z460,(R (R Z4779 u22 22) u76 76),Z460,Z460⟩,⟨(R u126 Z1530 126),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2602,Z6464,Z2602,Z2602⟩,⟨Z3644,(R Z7418 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z690,(R (R Z4931 u22 22) u50 50),Z690,Z690⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6694 u44 44),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨Z3886,(R Z7613 u104 104),Z3886,Z3886⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u118 118),Z6052,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3119,(R Z7058 u28 28),Z3119,Z3119⟩,⟨(R Z4227 u22 22),Z7801,(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4251 u22 22),(R Z7810 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5233 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z6076,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7069,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z288,(R Z4562 u106 106),Z288,Z288⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2384 126),Z6296,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,(R Z7205 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4793 u50 50) u76 76) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1546 126),Z5625,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2612 u118 118),Z6492,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3661,(R Z7440 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z696,(R (R Z4941 u38 38) u90 90),Z696,Z696⟩,⟨Z1751,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1751,Z1751⟩,⟨(R u56 Z2884 56),Z6712,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7627 u44 44),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4299 u53 53) u90 90) u117 117),(R Z7846 u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z921 20),(R (R Z5275 u22 22) u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u56 Z2047 56),Z6124,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7090 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4618 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z5511 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2425,Z6348,Z2425,Z2425⟩,⟨Z3452,(R Z7273 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4841 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 Z1586 91),(R Z5658 u38 38),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z6530,Z2649,Z2649⟩,⟨Z3722,Z7490,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z723 7),Z4983,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,(R (R Z5790 u50 50) u107 107),Z1794,Z1794⟩,⟨(R u121 Z2951 121),Z6899,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7708 u44 44),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u22 22),(R (R Z5302 u22 22) u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6188,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3306 126),(R Z7128 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4695 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1381 91),(R Z5551 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6400,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3522,Z7309,Z3522,Z3522⟩⟩,⟨⟨Z635,(R (R Z4866 u76 76) u106 106),Z635,Z635⟩,⟨Z1640,Z5686,Z1640,Z1640⟩,⟨(R u56 Z2672 56),(R Z6582 u104 104),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3789,(R Z7524 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z770,(R (R (R Z5017 u53 53) u106 106) u117 117),Z770,Z770⟩,⟨Z1846,(R Z5826 u50 50),Z1846,Z1846⟩,⟨Z3018,Z6939,Z3018,Z3018⟩,⟨(R Z4060 u90 90),(R Z7745 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4454 u53 53) u117 117),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1116,(R (R Z5353 u90 90) u106 106),Z1116,Z1116⟩,⟨(R (R Z2319 u46 46) u61 61),Z6228,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,(R Z7164 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R Z4746 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5582 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6432 u104 104),Z2507,Z2507⟩,⟨Z3613,(R Z7390 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4893 u50 50) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2830 56),Z6646,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3862,(R Z7588 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z804,(R (R (R Z5043 u50 50) u53 53) u117 117),Z804,Z804⟩,⟨Z1919,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1919,Z1919⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7039,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z4118,(R (R Z7763 u28 28) u44 44),Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4263 u90 90),Z7815,(R u1 Z14 1)⟩,⟨Z859,(R (R Z5241 u22 22) u50 50),Z859,Z859⟩,⟨(R u7 Z1993 7),Z6092,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3199 126),Z7074,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z293,(R Z4582 u106 106),Z293,Z293⟩,⟨(R u56 Z1191 56),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2396 u106 106),Z6308,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3427,(R Z7222 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z497,(R (R Z4798 u76 76) u90 90),Z497,Z497⟩,⟨Z1562,Z5631,Z1562,Z1562⟩,⟨Z2623,Z6500,Z2623,Z2623⟩,⟨Z3689,(R (R Z7448 u28 28) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z702,(R (R (R Z4948 u53 53) u90 90) u117 117),Z702,Z702⟩,⟨(R Z1760 u106 106),(R (R (R Z5764 u53 53) u106 106) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6887,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,⟨(R Z3994 u76 76),(R Z7683 u44 44),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4310 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2086 57),(R Z6154 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3254,(R Z7097 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4635 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5527,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3469,(R (R Z7283 u44 44) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z609,(R (R (R Z4850 u38 38) u76 76) u107 107),Z609,Z609⟩,⟨Z1595,(R Z5664 u106 106),Z1595,Z1595⟩,⟨Z2656,(R Z6544 u28 28),Z2656,Z2656⟩,⟨Z3741,(R Z7497 u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z739 71),(R Z4991 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),(R (R (R Z5798 u53 53) u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4024 u76 76),Z7716,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R Z5328 u90 90),Z1054,Z1054⟩,⟨(R Z2212 u44 44),(R Z6196 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R (R Z7133 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4718 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1389 91),(R Z5558 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2481,Z6408,Z2481,Z2481⟩,⟨Z3566,(R Z7333 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z649,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),Z649,Z649⟩,⟨Z1646,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1646,Z1646⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6600,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3829,(R Z7529 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z777,(R Z5022 u107 107),Z777,Z777⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5833 u53 53) u117 117),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u57 Z3029 57),Z6952,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4071,(R (R Z7749 u28 28) u104 104),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4474 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5362 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2325,Z6244,Z2325,Z2325⟩,⟨Z3373,(R Z7168 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4768 u22 22) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5591,Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6442,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7404,Z3618,Z3618⟩⟩,⟨⟨Z681,(R (R (R Z4900 u53 53) u76 76) u117 117),Z681,Z681⟩,⟨(R u65 Z1695 65),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2834 56),(R Z6656 u104 104),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3868,(R (R Z7592 u28 28) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5052 u53 53) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1923 u117 117),(R (R Z5871 u53 53) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3106,(R Z7048 u104 104),Z3106,Z3106⟩,⟨(R Z4200 u22 22),(R Z7767 u28 28),(R Z4200 u22 22),(R Z4200 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4274 u90 90) u106 106),(R Z7826 u104 104),(R (R u1 Z18 1) u3 3)⟩,⟨Z909,(R Z5253 u22 22),Z909,Z909⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3205 126),(R Z7078 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z298,(R Z4590 u107 107),Z298,Z298⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2404,Z6324,Z2404,Z2404⟩,⟨Z3439,(R Z7244 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4830 u76 76),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R Z1574 u27 27),(R Z5638 u50 50),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2640,Z6510,Z2640,Z2640⟩,⟨Z3696,Z7461,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z707 7),Z4971,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2940 57),(R Z6891 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4000 u76 76),(R Z7690 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2100 57),Z6168,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3259,Z7105,Z3259,Z3259⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4648,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u91 Z1370 91),(R (R Z5536 u38 38) u50 50),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2448 u107 107),Z6372,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3473,Z7293,Z3473,Z3473⟩⟩,⟨⟨Z621,(R (R Z4854 u38 38) u76 76),Z621,Z621⟩,⟨Z1614,(R Z5671 u106 106),Z1614,Z1614⟩,⟨Z2660,(R (R Z6554 u28 28) u44 44),Z2660,Z2660⟩,⟨Z3758,(R Z7512 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z746 71),Z4997,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1819,Z1819⟩,⟨(R u121 Z2959 121),Z6925,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4035 u53 53) u76 76) u117 117),(R Z7729 u44 44),(R (R (R Z4035 u53 53) u76 76) u117 117),(R (R (R Z4035 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4420,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1074 u117 117),(R (R (R Z5336 u53 53) u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6208,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3326,(R Z7140 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R Z4738 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1393 91),(R (R Z5562 u53 53) u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2493,Z6416,Z2493,Z2493⟩,⟨Z3591,(R Z7354 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z653,(R (R (R Z4879 u53 53) u76 76) u117 117),Z653,Z653⟩,⟨Z1652,(R (R Z5704 u53 53) u117 117),Z1652,Z1652⟩,⟨Z2695,(R Z6614 u44 44),Z2695,Z2695⟩,⟨Z3837,(R Z7559 u104 104),Z3837,Z3837⟩⟩,⟨⟨Z782,Z5029,Z782,Z782⟩,⟨Z1871,(R Z5842 u50 50),Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z6976,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4083 u106 106),(R Z7753 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4506,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5371 u38 38) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨Z3380,Z7189,Z3380,Z3380⟩⟩,⟨⟨Z453,(R (R (R Z4775 u22 22) u76 76) u107 107),Z453,Z453⟩,⟨Z1497,(R Z5601 u38 38),Z1497,Z1497⟩,⟨Z2589,Z6452,Z2589,Z2589⟩,⟨Z3633,Z7412,Z3633,Z3633⟩⟩,⟨⟨Z686,(R Z4925 u22 22),Z686,Z686⟩,⟨(R u65 Z1703 65),(R Z5736 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z6682 u104 104),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,⟨Z3882,(R Z7596 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6040,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3116,Z7054,Z3116,Z3116⟩,⟨(R (R Z4215 u22 22) u106 106),(R Z7792 u44 44),(R (R Z4215 u22 22) u106 106),(R (R Z4215 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4283 u90 90),Z7830,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5268 u22 22) u106 106) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z6112,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,Z7082,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4598 u50 50) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R Z5411 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2413,(R Z6336 u44 44),Z2413,Z2413⟩,⟨Z3446,(R Z7254 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z547,(R (R (R Z4834 u53 53) u76 76) u117 117),Z547,Z547⟩,⟨(R u91 Z1580 91),Z5646,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2645,(R Z6518 u44 44),Z2645,Z2645⟩,⟨Z3713,Z7472,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),Z4978,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u3 3),(R Z5782 u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4010 u76 76) u106 106),(R Z7695 u28 28),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4383 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6178,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3293 126),(R Z7123 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4670,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1376 91),(R (R Z5545 u50 50) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2452 u107 107),(R Z6384 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,(R Z7297 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z628,(R (R Z4861 u76 76) u106 106),Z628,Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5679 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2664,(R Z6568 u28 28),Z2664,Z2664⟩,⟨Z3763,(R Z7517 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z754,(R (R Z5012 u106 106) u107 107),Z754,Z754⟩,⟨Z1830,(R (R Z5819 u53 53) u117 117),Z1830,Z1830⟩,⟨(R u121 Z2963 121),Z6933,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4054 u22 22),(R Z7741 u28 28),(R Z4054 u22 22),(R Z4054 u22 22)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R Z4432 u106 106),(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨Z1105,(R (R Z5346 u50 50) u90 90),Z1105,Z1105⟩,⟨Z2295,(R Z6218 u44 44),Z2295,Z2295⟩,⟨Z3337,Z7150,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4742 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5571,Z1461,Z1461⟩,⟨Z2503,Z6424,Z2503,Z2503⟩,⟨Z3608,(R Z7372 u104 104),Z3608,Z3608⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4885 u53 53) u76 76) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1658,(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),Z1658,Z1658⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6634 u104 104),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3858,Z7581,Z3858,Z3858⟩⟩,⟨⟨Z794,Z5035,Z794,Z794⟩,⟨(R Z1897 u53 53),(R (R Z5849 u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6996 u28 28) u104 104),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,⟨Z4091,(R (R (R Z7759 u28 28) u44 44) u104 104),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4546 u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1143 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,⟨Z3386,(R Z7198 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z461,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),Z461,Z461⟩,⟨(R u126 Z1535 126),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u118 118),Z6468,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3645,(R Z7419 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z691,(R Z4932 u22 22),Z691,Z691⟩,⟨Z1739,(R (R Z5741 u38 38) u50 50),Z1739,Z1739⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6698 u44 44),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z3895 u76 76),Z7615,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5206 u22 22) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6056,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3120,Z7061,Z3120,Z3120⟩,⟨(R (R (R Z4238 u22 22) u53 53) u117 117),(R Z7803 u104 104),(R (R (R Z4238 u22 22) u53 53) u117 117),(R (R (R Z4238 u22 22) u53 53) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4252 u22 22),(R Z7812 u44 44),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5237 u22 22) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z6080,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7070,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z289,(R Z4564 u106 106),Z289,Z289⟩,⟨Z1182,(R (R Z5389 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u126 Z2388 126),Z6298,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z7210 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4794 u76 76) u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R Z5626 u50 50),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2613,(R Z6494 u28 28),Z2613,Z2613⟩,⟨Z3663,Z7442,Z3663,Z3663⟩⟩,⟨⟨Z699,(R Z4944 u90 90),Z699,Z699⟩,⟨Z1754,(R (R Z5760 u106 106) u107 107),Z1754,Z1754⟩,⟨(R u56 Z2885 56),Z6884,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R (R Z3983 u22 22) u76 76),Z7632,(R (R Z3983 u22 22) u76 76),(R (R Z3983 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4300 u53 53) u90 90) u117 117),(R Z7851 u44 44),(R u65 Z27 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z5277 u22 22) u107 107),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u56 Z2049 56),(R Z6130 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7091 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4619 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z5513,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2427,Z6350,Z2427,Z2427⟩,⟨Z3454,(R Z7274 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R (R Z4845 u53 53) u76 76) u117 117),Z599,Z599⟩,⟨Z1589,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1589,Z1589⟩,⟨Z2651,Z6532,Z2651,Z2651⟩,⟨Z3733,(R Z7491 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z725 7),(R Z4985 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1797,Z1797⟩,⟨(R u121 Z2952 121),Z6900,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4018 u76 76),(R Z7713 u104 104),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4394,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5303 u22 22) u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2204,Z6190,Z2204,Z2204⟩,⟨(R Z3315 u120 120),(R Z7129 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1384 91),(R Z5552 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6402,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩,⟨⟨Z644,(R (R Z4867 u76 76) u106 106),Z644,Z644⟩,⟨Z1642,Z5688,Z1642,Z1642⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6584 u104 104),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3823,(R (R Z7526 u28 28) u104 104),Z3823,Z3823⟩⟩,⟨⟨Z771,(R Z5019 u106 106),Z771,Z771⟩,⟨Z1847,(R Z5827 u50 50),Z1847,Z1847⟩,⟨(R u57 Z3019 57),(R Z6941 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4066,(R Z7746 u28 28),Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4455 u53 53) u117 117),Z194,Z194⟩,⟨Z1119,(R Z5355 u90 90),Z1119,Z1119⟩,⟨(R (R Z2320 u46 46) u61 61),Z6232,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,(R Z7165 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,(R (R Z5583 u53 53) u117 117),Z1475,Z1475⟩,⟨(R u57 Z2522 57),(R Z6434 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,(R Z7393 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4894 u53 53) u76 76) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5725 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2831 56),Z6648,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3863,(R Z7589 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z805 u76 76),(R Z5045 u50 50),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1920 u117 117),(R (R (R Z5859 u50 50) u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7040,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z4119,(R (R Z7764 u28 28) u44 44),Z4119,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4264 u90 90),(R (R Z7823 u44 44) u104 104),(R u1 Z15 1)⟩,⟨Z864,(R Z5242 u22 22),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6098,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),Z7075,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z294,(R Z4583 u106 106),Z294,Z294⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5395 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2401,(R Z6310 u28 28),Z2401,Z2401⟩,⟨Z3428,(R Z7223 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z500,(R (R (R Z4822 u53 53) u76 76) u117 117),Z500,Z500⟩,⟨Z1563,(R Z5632 u50 50),Z1563,Z1563⟩,⟨Z2632,Z6502,Z2632,Z2632⟩,⟨Z3690,(R Z7450 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z703,(R Z4950 u90 90),Z703,Z703⟩,⟨Z1761,(R Z5766 u106 106),Z1761,Z1761⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6888,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,⟨(R Z3995 u76 76),Z7687,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4311 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R Z5284 u22 22) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u57 Z2089 57),Z6160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3255,Z7100,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z327 71),Z4643,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5528 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2437,Z6360,Z2437,Z2437⟩,⟨Z3470,(R Z7285 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z615,(R (R Z4851 u38 38) u76 76),Z615,Z615⟩,⟨(R u91 Z1598 91),(R Z5667 u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2657,(R Z6548 u28 28),Z2657,Z2657⟩,⟨Z3750,Z7499,Z3750,Z3750⟩⟩,⟨⟨(R u71 Z740 71),(R Z4992 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4026 u50 50) u76 76),(R (R Z7723 u44 44) u104 104),(R (R Z4026 u50 50) u76 76),(R (R Z4026 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u87 87),(R (R Z5331 u90 90) u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2285,Z6200,Z2285,Z2285⟩,⟨Z3320,(R Z7134 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4719 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1390 91),Z5559,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2486,(R Z6410 u28 28),Z2486,Z2486⟩,⟨Z3569,Z7334,Z3569,Z3569⟩⟩,⟨⟨Z650,(R (R Z4875 u76 76) u107 107),Z650,Z650⟩,⟨Z1649,(R (R Z5698 u53 53) u117 117),Z1649,Z1649⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6604,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3830,(R Z7530 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z778,(R (R Z5023 u50 50) u107 107),Z778,Z778⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5834 u53 53) u117 117),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u57 Z3030 57),(R Z6961 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4072,(R (R Z7750 u28 28) u44 44),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5367 u38 38) u50 50) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2332,Z6248,Z2332,Z2332⟩,⟨Z3375,(R Z7169 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R Z4771 u22 22) u76 76),Z436,Z436⟩,⟨Z1490,Z5593,Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z6446,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7406 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z682,(R (R Z4921 u22 22) u90 90),Z682,Z682⟩,⟨(R u65 Z1698 65),(R Z5730 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2851 u53 53),Z6664,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3875,(R (R Z7593 u28 28) u44 44),Z3875,Z3875⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5053 u53 53) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z3107,(R Z7049 u44 44),Z3107,Z3107⟩,⟨(R Z4203 u22 22),(R Z7768 u28 28),(R Z4203 u22 22),(R Z4203 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4275 u90 90) u106 106),(R Z7827 u44 44),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5254 u22 22) u53 53) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6106,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),Z7079,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4591 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5406 u50 50) u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2407,Z6328,Z2407,Z2407⟩,⟨Z3441,(R Z7248 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4831 u76 76),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1577,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1577,Z1577⟩,⟨Z2642,Z6512,Z2642,Z2642⟩,⟨Z3707,(R Z7469 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z710 7),(R Z4973 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R Z5777 u50 50) u106 106),Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4002 u76 76),(R (R Z7692 u28 28) u104 104),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4379 u38 38),Z35,Z35⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z5290 u22 22),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u57 Z2102 57),Z6172,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3260,(R Z7113 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z334,(R (R Z4658 u53 53) u117 117),Z334,Z334⟩,⟨(R u91 Z1372 91),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2449 u107 107),Z6376,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3475,Z7294,Z3475,Z3475⟩⟩,⟨⟨Z623,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5672 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z6560 u28 28),Z2661,Z2661⟩,⟨Z3759,Z7513,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4998 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u4 Z1822 4),(R (R (R Z5813 u53 53) u107 107) u117 117),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2960 121),(R Z6927 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4042 u76 76),Z7732,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5340 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6212,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3328,Z7143,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R Z4739 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1427 91),Z5564,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2499,Z6418,Z2499,Z2499⟩,⟨Z3593,(R Z7355 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z654,(R Z4882 u76 76),Z654,Z654⟩,⟨Z1654,Z5707,Z1654,Z1654⟩,⟨Z2700,Z6626,Z2700,Z2700⟩,⟨Z3840,Z7566,Z3840,Z3840⟩⟩,⟨⟨Z783,(R Z5030 u50 50),Z783,Z783⟩,⟨(R Z1893 u38 38),(R (R Z5843 u53 53) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6982 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,⟨(R Z4084 u106 106),(R (R Z7754 u28 28) u104 104),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4519 u38 38) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2342,Z6268,Z2342,Z2342⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩,⟨⟨Z456,(R (R Z4776 u22 22) u76 76),Z456,Z456⟩,⟨Z1498,(R (R Z5602 u38 38) u50 50),Z1498,Z1498⟩,⟨Z2590,(R Z6456 u28 28),Z2590,Z2590⟩,⟨Z3635,(R Z7413 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z687,(R (R Z4927 u22 22) u106 106),Z687,Z687⟩,⟨(R u65 Z1704 65),(R Z5737 u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6686 u104 104),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3883,Z7605,Z3883,Z3883⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5200 u22 22) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6048,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3117,Z7055,Z3117,Z3117⟩,⟨(R (R Z4219 u22 22) u107 107),(R Z7798 u104 104),(R (R Z4219 u22 22) u107 107),(R (R Z4219 u22 22) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4286 u90 90),(R Z7835 u104 104),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R (R Z5269 u22 22) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2023 71),Z6116,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z316 7),(R Z4602 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2415,Z6340,Z2415,Z2415⟩,⟨Z3447,(R Z7255 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u4 Z548 4),(R Z4837 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1582,(R (R Z5648 u53 53) u117 117),Z1582,Z1582⟩,⟨Z2646,Z6524,Z2646,Z2646⟩,⟨Z3715,(R (R Z7479 u44 44) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u3 3),(R (R (R Z5784 u53 53) u106 106) u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6896 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4011 u76 76) u106 106),(R Z7696 u28 28),(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4386 u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z5297 u22 22),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6180,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z7124 u44 44),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4671,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u91 Z1377 91),(R Z5546 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2453 u107 107),Z6392,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3512,Z7300,Z3512,Z3512⟩⟩,⟨⟨Z629,(R (R (R Z4862 u50 50) u76 76) u106 106),Z629,Z629⟩,⟨Z1635,Z5680,Z1635,Z1635⟩,⟨Z2665,Z6572,Z2665,Z2665⟩,⟨Z3764,(R Z7518 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z758,(R Z5013 u106 106),Z758,Z758⟩,⟨(R u4 Z1831 4),Z5821,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2964 121),Z6934,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4055 u22 22),(R Z7742 u28 28),(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R Z4434 u107 107),(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1108,(R Z5347 u90 90),Z1108,Z1108⟩,⟨Z2310,(R Z6220 u44 44),Z2310,Z2310⟩,⟨Z3341,(R Z7153 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R Z4743 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5573 u50 50) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6426,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3609,Z7375,Z3609,Z3609⟩⟩,⟨⟨(R Z674 u46 46),(R Z4888 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1659,(R (R Z5715 u38 38) u106 106),Z1659,Z1659⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6636 u104 104),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3859,(R Z7583 u104 104),Z3859,Z3859⟩⟩,⟨⟨Z798,(R Z5036 u50 50),Z798,Z798⟩,⟨Z1898,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1898,Z1898⟩,⟨Z3071,Z7009,Z3071,Z3071⟩,⟨Z4094,(R (R Z7760 u28 28) u104 104),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4554 u106 106) u107 107),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1145 7),(R (R Z5381 u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2347,Z6288,Z2347,Z2347⟩,⟨Z3388,Z7199,Z3388,Z3388⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4783 u22 22) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R Z5617 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u118 118),Z6472,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3647,Z7420,Z3647,Z3647⟩⟩,⟨⟨Z692,(R (R (R Z4933 u22 22) u53 53) u117 117),Z692,Z692⟩,⟨Z1741,(R (R Z5742 u38 38) u50 50),Z1741,Z1741⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6700 u44 44),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,⟨(R Z3974 u76 76),Z7616,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5225 u22 22) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6058,Z1977,Z1977⟩,⟨Z3121,(R Z7063 u104 104),Z3121,Z3121⟩,⟨(R (R (R Z4239 u22 22) u53 53) u117 117),Z7806,(R (R (R Z4239 u22 22) u53 53) u117 117),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4260 u90 90),(R Z7813 u44 44),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5238 u22 22) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z6084 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),Z7071,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z291,(R (R (R Z4575 u53 53) u106 106) u117 117),Z291,Z291⟩,⟨(R u20 Z1187 20),(R (R Z5391 u50 50) u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u126 Z2390 126),Z6300,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7211 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R (R Z5628 u53 53) u117 117),Z1553,Z1553⟩,⟨Z2619,(R Z6496 u28 28),Z2619,Z2619⟩,⟨Z3665,(R Z7445 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z700,(R (R Z4946 u50 50) u90 90),Z700,Z700⟩,⟨Z1757,(R (R Z5762 u50 50) u106 106),Z1757,Z1757⟩,⟨(R u56 Z2888 56),Z6885,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z3986 u76 76) u90 90),(R (R Z7647 u28 28) u104 104),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4306 u90 90),Z7852,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R (R Z5278 u22 22) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2052 u38 38),(R Z6132 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3244,Z7093,Z3244,Z3244⟩⟩,⟨⟨(R u71 Z322 71),Z4623,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5522 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6352,Z2429,Z2429⟩,⟨Z3456,Z7275,Z3456,Z3456⟩⟩,⟨⟨Z605,(R Z4848 u76 76),Z605,Z605⟩,⟨(R u91 Z1591 91),(R Z5661 u38 38),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,(R Z6536 u28 28),Z2652,Z2652⟩,⟨Z3735,Z7494,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4987 u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),(R Z5794 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2953 121),Z6905,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4019 u76 76),(R Z7714 u44 44),(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4396,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5308 u22 22) u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2207,Z6192,Z2207,Z2207⟩,⟨Z3317,(R Z7130 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4715 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1387 91),(R (R Z5553 u50 50) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6404,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3563,(R Z7322 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z646,(R (R Z4869 u76 76) u107 107),Z646,Z646⟩,⟨Z1643,(R (R Z5689 u53 53) u117 117),Z1643,Z1643⟩,⟨(R u20 Z2675 20),Z6592,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3824,(R (R Z7527 u28 28) u44 44),Z3824,Z3824⟩⟩,⟨⟨Z774,(R Z5020 u106 106),Z774,Z774⟩,⟨Z1852,(R (R Z5828 u53 53) u117 117),Z1852,Z1852⟩,⟨(R u57 Z3020 57),Z6944,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4067,(R Z7747 u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4466,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5358 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2321 u61 61),Z6236,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,(R Z7166 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R Z4749 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z5588 u106 106),Z1484,Z1484⟩,⟨(R (R Z2530 u50 50) u53 53),Z6438,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3615,Z7398,Z3615,Z3615⟩⟩,⟨⟨Z679,(R Z4897 u76 76),Z679,Z679⟩,⟨(R u65 Z1692 65),(R (R Z5726 u38 38) u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2832 56),Z6650,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3864,(R Z7590 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z806 u76 76),(R Z5046 u50 50),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1921 u117 117),(R (R Z5864 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3102,Z7042,Z3102,Z3102⟩,⟨(R (R Z4191 u22 22) u90 90),(R (R Z7765 u28 28) u44 44),(R (R Z4191 u22 22) u90 90),(R (R Z4191 u22 22) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u90 90),(R Z7824 u104 104),(R u1 Z16 1)⟩,⟨(R u20 Z866 20),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u7 Z1996 7),Z6100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),Z7076,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z295,(R Z4586 u106 106),Z295,Z295⟩,⟨Z1222,(R (R (R Z5399 u53 53) u90 90) u117 117),Z1222,Z1222⟩,⟨Z2402,(R Z6312 u28 28),Z2402,Z2402⟩,⟨Z3430,(R Z7238 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z4828 u76 76) u106 106),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1568,(R (R Z5634 u53 53) u117 117),Z1568,Z1568⟩,⟨Z2634,Z6506,Z2634,Z2634⟩,⟨Z3691,(R Z7451 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z704,(R Z4951 u90 90),Z704,Z704⟩,⟨(R Z1762 u106 106),(R (R (R Z5770 u53 53) u106 106) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2897 56),Z6889,(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z3996 u76 76),(R Z7688 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4370,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R Z5285 u22 22),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2091 57),Z6162,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3257,(R Z7102 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z329 71),Z4646,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1368 91),(R (R Z5532 u38 38) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2441,(R Z6364 u28 28),Z2441,Z2441⟩,⟨Z3471,(R Z7287 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z618,(R (R Z4852 u38 38) u76 76),Z618,Z618⟩,⟨(R Z1603 u87 87),(R (R (R Z5668 u53 53) u106 106) u117 117),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2658,(R (R Z6550 u28 28) u104 104),Z2658,Z2658⟩,⟨Z3754,Z7500,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z742 71),Z4994,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R (R Z5806 u50 50) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4030 u76 76),(R Z7725 u104 104),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4418,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5332 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6204,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3321,(R Z7135 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4730,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u91 Z1391 91),(R Z5560 u50 50),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2487,(R Z6412 u28 28),Z2487,Z2487⟩,⟨Z3570,Z7337,Z3570,Z3570⟩⟩,⟨⟨Z651,(R Z4876 u76 76),Z651,Z651⟩,⟨Z1650,Z5701,Z1650,Z1650⟩,⟨(R u20 Z2686 20),(R Z6610 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3833,(R Z7547 u104 104),Z3833,Z3833⟩⟩,⟨⟨Z779,(R (R (R Z5025 u53 53) u107 107) u117 117),Z779,Z779⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5838 u50 50),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u57 Z3032 57),Z6964,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4079 u38 38),(R Z7751 u28 28),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4486,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5368 u38 38) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2334,Z6252,Z2334,Z2334⟩,⟨Z3376,Z7170,Z3376,Z3376⟩⟩,⟨⟨Z440,(R (R (R Z4773 u22 22) u38 38) u76 76),Z440,Z440⟩,⟨Z1495,(R (R Z5594 u53 53) u117 117),Z1495,Z1495⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7407 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z4923 u22 22),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5731 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2868,Z6672,Z2868,Z2868⟩,⟨Z3880,(R Z7594 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z811,(R (R Z5196 u22 22) u90 90),Z811,Z811⟩,⟨Z1959,Z6032,Z1959,Z1959⟩,⟨Z3114,Z7050,Z3114,Z3114⟩,⟨(R Z4204 u22 22),(R Z7772 u44 44),(R Z4204 u22 22),(R Z4204 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4276 u90 90) u106 106),(R Z7828 u44 44),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5258 u22 22) u38 38) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6108,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),Z7080,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4595 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5407 u50 50) u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2408,(R Z6332 u104 104),Z2408,Z2408⟩,⟨Z3443,(R (R Z7252 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4832 u50 50) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1578 u27 27),(R Z5642 u50 50),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2643,(R Z6514 u104 104),Z2643,Z2643⟩,⟨Z3708,(R Z7470 u44 44),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z713 7),Z4974,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R (R Z5778 u50 50) u106 106),Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4006 u38 38) u76 76),(R (R Z7693 u28 28) u44 44),(R (R Z4006 u38 38) u76 76),(R (R Z4006 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4380 u38 38),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5291 u22 22),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3263,(R Z7118 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4659 u53 53) u117 117),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u91 Z1373 91),(R (R Z5542 u106 106) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2450 u107 107),Z6380,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,Z7295,Z3501,Z3501⟩⟩,⟨⟨Z625,(R (R Z4858 u38 38) u76 76),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5673 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,(R Z6562 u28 28),Z2662,Z2662⟩,⟨Z3760,Z7515,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z749 71),Z5001,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u4 Z1825 4),(R Z5817 u50 50),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2961 121),Z6930,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4043 u76 76),(R (R Z7736 u28 28) u104 104),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5341 u38 38) u90 90),Z1103,Z1103⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6214 u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4740 u38 38) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5565,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u104 104),Z6420,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3595,(R (R Z7357 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z657,(R (R Z4883 u50 50) u76 76),Z657,Z657⟩,⟨Z1655,(R (R (R Z5711 u38 38) u50 50) u106 106),Z1655,Z1655⟩,⟨Z2706,Z6628,Z2706,Z2706⟩,⟨Z3841,(R Z7568 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z787,(R (R Z5032 u53 53) u117 117),Z787,Z787⟩,⟨(R (R Z1894 u38 38) u53 53),Z5846,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3055 121),Z6985,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4086 u107 107),(R Z7756 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z247,(R Z4524 u38 38),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5377 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨Z3384,(R Z7192 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z459,(R (R (R Z4778 u22 22) u50 50) u76 76),Z459,Z459⟩,⟨Z1499,(R Z5603 u38 38),Z1499,Z1499⟩,⟨Z2596,Z6460,Z2596,Z2596⟩,⟨Z3642,Z7416,Z3642,Z3642⟩⟩,⟨⟨Z689,(R (R Z4928 u22 22) u107 107),Z689,Z689⟩,⟨Z1712,(R (R Z5738 u38 38) u50 50),Z1712,Z1712⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z6688 u104 104),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,⟨Z3885,(R Z7607 u104 104),Z3885,Z3885⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5203 u22 22) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6050,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3118,Z7056,Z3118,Z3118⟩,⟨(R Z4226 u22 22),(R Z7799 u44 44),(R Z4226 u22 22),(R Z4226 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4294 u90 90),(R (R Z7844 u44 44) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5271 u22 22) u50 50) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2024 u104 104),Z6118,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7085 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2417,Z6342,Z2417,Z2417⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4838 u38 38) u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1583,(R (R Z5649 u53 53) u117 117),Z1583,Z1583⟩,⟨Z2647,Z6526,Z2647,Z2647⟩,⟨Z3716,(R Z7481 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),(R Z4981 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u3 3),(R (R (R Z5785 u53 53) u106 106) u117 117),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2949 121),(R Z6897 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4012 u76 76) u106 106),Z7705,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6182,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7126,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1378 91),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2454,Z6394,Z2454,Z2454⟩,⟨Z3519,(R Z7302 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z631,(R (R Z4863 u76 76) u106 106),Z631,Z631⟩,⟨Z1637,Z5682,Z1637,Z1637⟩,⟨Z2666,Z6576,Z2666,Z2666⟩,⟨Z3769,Z7520,Z3769,Z3769⟩⟩,⟨⟨Z765,(R (R Z5015 u50 50) u106 106),Z765,Z765⟩,⟨(R u4 Z1834 4),(R Z5823 u50 50),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6935,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4058 u90 90),(R (R Z7743 u28 28) u104 104),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z4436 u107 107),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1113,(R (R (R Z5348 u53 53) u90 90) u117 117),Z1113,Z1113⟩,⟨(R (R Z2316 u46 46) u61 61),Z6224,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z7156,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z4744 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5575 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2505 u104 104),Z6428,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3610,(R Z7378 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4889 u50 50) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5717 u38 38) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6638 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3860,(R Z7584 u44 44),Z3860,Z3860⟩⟩,⟨⟨Z799,(R (R Z5038 u53 53) u117 117),Z799,Z799⟩,⟨Z1899,(R Z5855 u50 50),Z1899,Z1899⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7017 u104 104),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨(R (R Z4107 u53 53) u117 117),(R (R Z7761 u28 28) u104 104),(R (R Z4107 u53 53) u117 117),(R (R Z4107 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4555 u106 106) u107 107),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),Z6292,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7200,Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4787 u76 76) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1541 126),(R (R Z5619 u50 50) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2610,(R Z6476 u104 104),Z2610,Z2610⟩,⟨Z3649,Z7421,Z3649,Z3649⟩⟩,⟨⟨Z693,(R Z4939 u90 90),Z693,Z693⟩,⟨Z1744,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1744,Z1744⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6708,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,⟨(R Z3975 u76 76),(R (R Z7623 u44 44) u104 104),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5229 u22 22) u50 50),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z6064 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3123,Z7066,Z3123,Z3123⟩,⟨(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R Z7808 u44 44) u104 104),(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35482 ok35482)
