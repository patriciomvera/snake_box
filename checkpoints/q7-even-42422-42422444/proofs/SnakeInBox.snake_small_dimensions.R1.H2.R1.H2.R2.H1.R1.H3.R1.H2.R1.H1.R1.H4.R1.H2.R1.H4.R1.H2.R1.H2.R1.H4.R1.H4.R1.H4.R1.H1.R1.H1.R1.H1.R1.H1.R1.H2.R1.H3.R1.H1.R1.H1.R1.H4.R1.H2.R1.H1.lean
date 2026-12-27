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
private def s41122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8781388851895389683734) (lf 90117)) (node (lf 87046201075363972919787536) (lf 85767946993688) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931139) (lf 102260621656116) (lf 13758931139) (lf 13758931139)) (node (lf 59930564976683) (lf 1130507970812559392) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1138699) (lf 102263641554968) (lf 1044939577892519968) (lf 1138699)) (node (lf 1333088032240467976) (lf 1026943867054456856) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 112163810721930) (lf 8486511180285328752694) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 138004280197194) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 837764098019508268) (lf 114361558761552) (lf 14027071633)) (node (lf 12550856883) (lf 1116978477548617756) (lf 12550856883) (lf 12550856883)) (node (lf 6107586579) (lf 1117004865827717196) (lf 6107586579) (lf 6107586579)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 1116994970222805003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592311) (lf 123151745499176) (lf 4362592311) (lf 4362592311)) (node (lf 123709622460577) (lf 1130522262853320712) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 8781541968785162420236) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138823) (lf 3539307) (lf 936849887629803542) (lf 1138823)) (node (lf 2885984291) (lf 1008900880973791256) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1117004865827602484) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 138000521805862) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 85771235426332) (lf 891809494249029668) (lf 95118293082253)) (node (lf 837764100167843978) (lf 85769020833820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 9150503897146556252218) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 5682263782215928414216) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 102263909990452) (lf 972888582535184458) (lf 14161207443)) (node (lf 101717107957927) (lf 1008900880973791272) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 1035951066443415638) (lf 5839052823) (lf 5839052823)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 112159515033676) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 94564040212524) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 6051225691885624573972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 6051252716781923729434) (lf 1409392645)) (node (lf 55528894275619) (lf 1008906378532012056) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077639) (lf 1117018059967332404) (lf 15638077639) (lf 15638077639)) (node (lf 61030076833839) (lf 138004279935018) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385035) (lf 1116978478555529244) (lf 8781587017975575740452) (lf 385035)) (node (lf 130303739125901) (lf 819740899860201500) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1026922976736215098) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315186392) (lf 7969669054559328321544) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 47830836387863) (lf 136348502523956) (lf 1044953874765119568) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 100061329932328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 126450951569498) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 7453160222693544607756) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 136347495612427) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 8265060173910305767468) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497435301) (lf 1130493676490096662) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342661) (lf 7969741118750436147220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7453223284083444187168) (lf 7231862348606289805445)) (node (lf 56628003282983) (lf 112155958018072) (lf 56628003282983) (lf 56628003282983)) (node (lf 972891882010476680) (lf 918834385582129206) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 958547) (lf 138004682702958) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 123154631229480) (lf 1071957877524906022) (lf 1187857)) (node (lf 4228243495) (lf 8265006121918684200988) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1116998268757950528) (lf 1712209) (lf 1712209)) (node (lf 974911) (lf 792723703497785352) (lf 974911) (lf 974911))) (node (node (lf 48930482233367) (lf 100064887128118) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 1035933474257109032) (lf 105015911211163) (lf 105015911211163)) (node (lf 745559) (lf 138004682154094) (lf 745559) (lf 745559)) (node (lf 3277089) (lf 828753600296828940) (lf 3277089) (lf 3277089))) (node (node (lf 253975) (lf 123154362876000) (lf 253975) (lf 253975)) (node (lf 13356277955) (lf 1008900881645305900) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 765696606900404250) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 7969687076654419230742) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 7969741119849947774998) (lf 155659)) (node (lf 106113677893777) (lf 3489988632) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 105558888153140) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164705535475754) (lf 1130522264463933472) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 614411) (lf 9060401176) (lf 8781587015776552484896) (lf 614411)) (node (lf 32438747504683) (lf 1035953265466703896) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132727140427) (lf 1026920777712959542) (lf 51132727140427) (lf 51132727140427)) (node (lf 958565) (lf 1130534362850115672) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 1071965574777389126) (lf 1543675923)) (node (lf 12550824083) (lf 85769021243420) (lf 12550824083) (lf 12550824083)) (node (lf 14564352149) (lf 9150593979034708475980) (lf 14564352149) (lf 14564352149)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 105559156588555) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 136347495645224) (lf 4228341815) (lf 4228341815)) (node (lf 123709555343520) (lf 1130485979237498892) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3441009) (lf 7305766419586253045782) (lf 1204363)) (node (lf 11476967587) (lf 105557411659800) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 126450683002932) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906480301) (lf 1130511269750145062) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 85771235524636) (lf 127555161325604) (lf 112710479093893)) (node (lf 59926403964941) (lf 8264916049926136627228) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 1035930175722405946) (lf 130305886871693) (lf 130305886871693)) (node (lf 136356019617974) (lf 792714907404632072) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29138736029715) (lf 5771788295) (lf 1071971072872398928) (lf 29138736029715)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 125351439925334) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521685) (lf 9060434006) (lf 51129505521685) (lf 51129505521685)) (node (lf 21475368992) (lf 819749695953223724) (lf 21475368992) (lf 21475368992)) (node (lf 1876069) (lf 1130493676355878932) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 6125039689778361270292) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 792723704705744922) (lf 4630683653)) (node (lf 55528894341157) (lf 864793387331960856) (lf 55528894341157) (lf 55528894341157)) (node (lf 15637995657) (lf 837769592289312822) (lf 15637995657) (lf 15637995657)) (node (lf 1958118) (lf 138001864065092) (lf 1958118) (lf 1958118))) (node (node (lf 647215) (lf 9060122664) (lf 1044928583178731558) (lf 647215)) (node (lf 130304007577741) (lf 819740901202378780) (lf 130304007577741) (lf 130304007577741)) (node (lf 647243) (lf 8265060184905422045248) (lf 647243) (lf 647243)) (node (lf 1153058409375531192) (lf 6125012661583527231496) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 84023517546408279848181766) (lf 864791193073483830) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644513974) (lf 1035927976698888232) (lf 16644513974) (lf 16644513974)) (node (lf 6510321755) (lf 1026943867457142880) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 6051225687487578062860) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413228684) (lf 125351037190155) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545776) (lf 94564040491052) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062975421309026468) (lf 138001058545686) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 972874286468104212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 85770966892568) (lf 828753601639006240) (lf 581639)) (node (lf 88859811084653856798556166) (lf 112157300195352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874766004360) (lf 100061598629942) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 811091) (lf 1130517868430622782) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 9060565032) (lf 8781505954281794551846) (lf 2214731785)) (node (lf 105564995944592) (lf 9150449837458353291292) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027448525) (lf 1026926275271098432) (lf 14027448525) (lf 14027448525)) (node (lf 17249018049) (lf 828753600028393480) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945329673) (lf 864793387331960843) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224218816401005428890) (lf 112156226453544) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7453250294686092181516) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1117018060974129252) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 9150611975841031946284) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1130507970409906202) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 792721505414021142) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 7969759134248457289750) (lf 548883)) (node (lf 864779649745649808) (lf 123151745089560) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931077) (lf 105560230330420) (lf 13758931077) (lf 13758931077)) (node (lf 893035) (lf 1130496975964553252) (lf 893035) (lf 893035))) (node (node (lf 1663115) (lf 9328869400) (lf 828753601907441700) (lf 1663115)) (node (lf 58827831894059) (lf 774704900767809564) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 864793388808405050) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 5682227753418909384712) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 94565113888779) (lf 891817192172601406) (lf 3422773267)) (node (lf 11363716796102272647188) (lf 1008892085552283676) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14497235092) (lf 1035940071595622476) (lf 14497235092) (lf 14497235092)) (node (lf 3293449) (lf 7969903241739952013320) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 1116998269764829248) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691405495) (lf 1117015860944044072) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 1130494775330652172) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 6272568606372032331796) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3359091) (lf 7969876227838769135638) (lf 1597587)) (node (lf 12013854883) (lf 123151745187864) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 125351037190196) (lf 15503843527) (lf 15503843527)) (node (lf 909419) (lf 1130534359494672422) (lf 909419) (lf 909419))) (node (node (lf 7526974222789667537028) (lf 85767678558219) (lf 936849888569327652) (lf 7526974222789667537028)) (node (lf 11068532857727317475340) (lf 85767678754844) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 1026922976333479994) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583256) (lf 8781316786604770230280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182728842672787832836) (lf 6040223755) (lf 7969885257028256448574) (lf 10182728842672787832836)) (node (lf 105015642841239) (lf 6040223784) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987498008) (lf 136347495776342) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3195157) (lf 7674512144379207122956) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875818004) (lf 123154631229526) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389089) (lf 819749697295401004) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604253569890156580) (lf 138001058529300) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 1044923084412551188) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 7969741122048971030554) (lf 11074084997)) (node (lf 125355869642914) (lf 1008908577555300376) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638143173) (lf 837769593363054646) (lf 15638143173) (lf 15638143173)) (node (lf 16040902862) (lf 16846225584) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302673) (lf 102258474024967) (lf 127555161341990) (lf 1302673)) (node (lf 8707709976289488486564) (lf 837755298369716252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 909391) (lf 1008911876090413120) (lf 909391) (lf 909391)) (node (lf 2105595) (lf 6125039683181291503624) (lf 2105595) (lf 2105595))) (node (node (lf 86871553228934) (lf 100064886964278) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576115755) (lf 102260353220648) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 1035953265735155812) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 7010456379322219577356) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 7114276871) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 94565114232876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 1130514567211335702) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7674755343157132083220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 9328459800) (lf 972874287273410592) (lf 1630343)) (node (lf 127005875298467) (lf 126450683002904) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 100062672371766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 1130512371275055172) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 136348770959400) (lf 127555161374762) (lf 9731940489)) (node (lf 12886352016) (lf 8486421093999130017820) (lf 12886352016) (lf 12886352016)) (node (lf 14027432081) (lf 1026932871938097228) (lf 14027432081) (lf 14027432081)) (node (lf 3187075) (lf 101166882029576) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421438472) (lf 102260621656075) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12685107357) (lf 112157300195368) (lf 12685107357) (lf 12685107357)) (node (lf 6510288977) (lf 1130496974085505032) (lf 6510288977) (lf 6510288977)) (node (lf 3408169) (lf 127555161128972) (lf 3408169) (lf 3408169))) (node (node (lf 855771900802187414) (lf 1117019160754192486) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15235375299) (lf 100061329932340) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 1130522264061280282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 7969714098252183502870) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1071953478404653078) (lf 1138821)) (node (lf 1008911880453079184) (lf 837764092583575576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369609413) (lf 1008918473160097844) (lf 15369609413) (lf 15369609413)) (node (lf 893029) (lf 1130512369127571492) (lf 893029) (lf 893029))) (node (node (lf 80999653353768227677749252) (lf 9060565016) (lf 7453250307880231714852) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 85767678656540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140365) (lf 9150449853951027707962) (lf 51132727140365) (lf 51132727140365)) (node (lf 974935) (lf 7231754255613330292744) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 1071961177267748926) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 94561490010152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401671) (lf 126450683035734) (lf 5973401671) (lf 5973401671)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 112159514902604) (lf 1286173) (lf 1286173)) (node (lf 105565935583414) (lf 126450951569448) (lf 105565935583414) (lf 105565935583414)) (node (lf 6778806307) (lf 1130507969470382092) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 7453160227091591118868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3539315) (lf 7969930271034297679894) (lf 872488965)) (node (lf 8338730055520019054755) (lf 864791188308672536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253893) (lf 1026943867054456884) (lf 14564253893) (lf 14564253893)) (node (lf 909391) (lf 1130511270018580522) (lf 909391) (lf 909391))) (node (node (lf 139275) (lf 1026906486007955484) (lf 7969876235535350530084) (lf 139275)) (node (lf 97318390292621) (lf 1116978477548339228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 8412724206189379584058) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956185305) (lf 6124994647185017716744) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85771907383428) (lf 125353386082356) (lf 8781623065464292442182) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 136347495333928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040025) (lf 1117015860944044122) (lf 2040025) (lf 2040025)) (node (lf 3162391) (lf 6272568601973985820684) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 126453166162006) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 837764095804915756) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425541) (lf 1130517865612050452) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 7969732111551181389844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 936849887898239002) (lf 13221601413)) (node (lf 125355869642884) (lf 105559156588568) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335753) (lf 8265006136212335362102) (lf 14564335753) (lf 14564335753)) (node (lf 202317522370640) (lf 138002266783818) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1302663) (lf 105557411561483) (lf 909828290939273254) (lf 1302663)) (node (lf 8707709976289488437388) (lf 9150422815860589019164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 1008911876090445888) (lf 13893198023) (lf 13893198023)) (node (lf 2105533) (lf 7674566185375712411656) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 1008906381418037302) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 102261695397928) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 137999045009434) (lf 794715) (lf 794715)) (node (lf 3522845) (lf 6125039685380314759180) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 136347495645195) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 1035922479141044268) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643239) (lf 1130534358420930582) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 6051225692985136201750) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9739988966106397196292) (lf 9060122648) (lf 936849888300892192) (lf 9739988966106397196292)) (node (lf 126456052375686) (lf 125351037190168) (lf 126456052375686) (lf 126456052375686)) (node (lf 113813212455107) (lf 1035927976699183158) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 1130517868967493702) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 819749699509993516) (lf 127555698245674) (lf 10805715081)) (node (lf 3557187603) (lf 1008892084881113116) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1008918473160212556) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 127555161096200) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1026922976333217799) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 125351037157416) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 1130511267736879112) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195179) (lf 127555697999884) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 85765396856856) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459208065340948484) (lf 1035927976698888244) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15638257893) (lf 1130494776672829472) (lf 15638257893) (lf 15638257893)) (node (lf 3277149) (lf 6272631657866327261206) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 792724803948953622) (lf 155653)) (node (lf 106113677910173) (lf 1026906483658555416) (lf 106113677910173) (lf 106113677910173)) (node (lf 1614019) (lf 1008908577555300404) (lf 1614019) (lf 1614019)) (node (lf 61030076604459) (lf 1130512368859136032) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 102263909990424) (lf 7969903254934091546656) (lf 106507)) (node (lf 162730472685576) (lf 1035951066443415576) (lf 162730472685576) (lf 162730472685576)) (node (lf 113263322349706) (lf 1008906379203444790) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 1130534361910591562) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 864785690750451723) (lf 118759605272664) (lf 14027202705)) (node (lf 12282388643) (lf 1008892084881145884) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 8412724216084984234060) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 127555697967112) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 1116994971498381370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592303) (lf 125351037190184) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441441) (lf 138004279656456) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391789) (lf 1044946173620207628) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204359) (lf 3285391) (lf 972878684648833046) (lf 1204359)) (node (lf 2886000675) (lf 1026915279751708696) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 6040502324) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 101166210785318) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479126669) (lf 774704906874748956) (lf 909823892758544420) (lf 112710479126669)) (node (lf 102266058326154) (lf 774704901304713244) (lf 102266058326154) (lf 102266058326154)) (node (lf 130306155323595) (lf 102260621885498) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130791) (lf 5903624711100845686792) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 105562176487476) (lf 127556906319946) (lf 14161240211)) (node (lf 105015777091751) (lf 1026915279751708712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 123152416637014) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069845) (lf 1117004865827602443) (lf 51129237069845) (lf 51129237069845)) (node (lf 21475369022) (lf 1008900880973856812) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 1130485979774369812) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 6125012668180596998164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 6125039693076896153626) (lf 2483134469)) (node (lf 29140078370853) (lf 1026920777309929496) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027382921) (lf 136347495776308) (lf 14027382921) (lf 14027382921)) (node (lf 7449960495) (lf 1130534359763107882) (lf 7449960495) (lf 7449960495))) (node (node (lf 385031) (lf 1116978477548142603) (lf 8781623046772594769956) (lf 385031)) (node (lf 103915728511141) (lf 819740900128636956) (lf 103915728511141) (lf 103915728511141)) (node (lf 663631) (lf 1035930175990972474) (lf 663631) (lf 663631)) (node (lf 1153058410315186360) (lf 1044917586049024008) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 47832447000599) (lf 136347495333899) (lf 1071984269159415896) (lf 47832447000599)) (node (lf 136902151184567) (lf 100061598367784) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586635) (lf 1117019159478976602) (lf 6107586635) (lf 6107586635)) (node (lf 3326231) (lf 7674521151578461880332) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 136348770959446) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 8412634126500250615852) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062977070778040516) (lf 1130494776001740822) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162439) (lf 1044926382947483668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3441023) (lf 7969732118148251156512) (lf 73735)) (node (lf 56628540153895) (lf 112156226453528) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476048404616) (lf 8265060179407863906358) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 958515) (lf 1130511271360757822) (lf 958515) (lf 958515))) (node (node (lf 1140957193) (lf 125353386082344) (lf 7305766428382346068006) (lf 1140957193)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 8412724209487914467392) (lf 6510223437) (lf 6510223437)) (node (lf 909375) (lf 7969732104954111623176) (lf 909375) (lf 909375))) (node (node (lf 48929945346057) (lf 1116992772206690358) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029098) (lf 105560230330408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745551) (lf 1130480481410842632) (lf 745551) (lf 745551)) (node (lf 3326241) (lf 828755799320117260) (lf 3326241) (lf 3326241))) (node (node (lf 516127) (lf 123152416636939) (lf 516127) (lf 516127)) (node (lf 13624713411) (lf 9150593961442522431532) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1130496975293464602) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 1044919786011836438) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 1044926383081701398) (lf 286731)) (node (lf 123705863938193) (lf 102258474024984) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369543875) (lf 105559156588596) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164705535279146) (lf 138004279853088) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155211) (lf 9328836632) (lf 1044953871543894048) (lf 1155211)) (node (lf 58827026571307) (lf 125351439925272) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928820162635) (lf 1035927976967716918) (lf 59928820162635) (lf 59928820162635)) (node (lf 958517) (lf 130857453920366) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 1026915282100977708) (lf 127557308907600) (lf 1812111379)) (node (lf 837769598262853778) (lf 1116978477548650524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14161584277) (lf 8486529206778466173004) (lf 14161584277) (lf 14161584277)) (node (lf 3211529) (lf 7674728314962298044424) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 1008911876090232843) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341807) (lf 1026943867054456872) (lf 4228341807) (lf 4228341807)) (node (lf 140752589619360) (lf 1130488178260787212) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375413) (lf 5903633724897170210836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3457393) (lf 7969849206241004863510) (lf 1335435)) (node (lf 12013838499) (lf 112155286732824) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 7114244148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307430383788) (lf 1130512369261789222) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552835717) (lf 819740903148535836) (lf 1071953479344177188) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 8412490002516081475612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 102261695627322) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 828743704423596040) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 9060401204) (lf 127557845844056) (lf 29139004465171)) (node (lf 135802102669479) (lf 100059182432296) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 1117018059967332438) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521677) (lf 9328869462) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421881) (lf 819749696221659180) (lf 106115691421881) (lf 106115691421881)) (node (lf 55531981545509) (lf 1130494775867523092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 828752501724708890) (lf 4630814725)) (node (lf 125905692565667) (lf 918836583665713176) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335813) (lf 8264979114614571089974) (lf 14564335813) (lf 14564335813)) (node (lf 16040902862) (lf 138001998282822) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370723245044590002182) (lf 9328558120) (lf 101166882275366) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 9150404801462079504412) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 918839884214009920) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 792718205939564552) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279781031942) (lf 864791188308672523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 100062672109608) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869901) (lf 1035951066711900256) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 125353654517850) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545760) (lf 1008900880974135340) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1062977070777794724) (lf 1130507970141470742) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 85771235328024) (lf 7969741125347505913888) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 6040502296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1008906378532274230) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130522266477199422) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 9329000488) (lf 1044953871946547238) (lf 5435957257)) (node (lf 12886352044) (lf 918820091930968092) (lf 12886352044) (lf 12886352044)) (node (lf 123709085573325) (lf 1116998268758081600) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 7969741112153366380552) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233353) (lf 918836587893719098) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 1008918473160097832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321753) (lf 1130491476527284232) (lf 6510321753) (lf 6510321753)) (node (lf 3260711) (lf 8781415867995595816972) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1035922479409578028) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1130512368456482842) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342681) (lf 828750302432985110) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 8781415873493153955862) (lf 548899)) (node (lf 1008894837821505680) (lf 125351036780568) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1876165) (lf 1116998268757737524) (lf 1876165) (lf 1876165)) (node (lf 7315742821) (lf 138000521789476) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155085) (lf 125353386082328) (lf 7010510435711887654948) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 85765396955164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 864793389076840506) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147479) (lf 5903588682303826657288) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 94567328989228) (lf 936853188446388286) (lf 5570256915)) (node (lf 1387172460461588500) (lf 9150593952646429409308) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 118761350267028) (lf 1117004865827848268) (lf 118761350267028) (lf 118761350267028)) (node (lf 3326217) (lf 7969930263337716285448) (lf 3326217) (lf 3326217))) (node (node (lf 837756402579759242) (lf 1116998270033264704) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691372703) (lf 1035953265466703912) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 1130496974353940492) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 792716007721582612) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8781541974282720559126) (lf 1597603)) (node (lf 15235080355) (lf 125351036878872) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 126450683035700) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449960527) (lf 138000521838634) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 85771235803164) (lf 972878685588357156) (lf 7527046280383705464964)) (node (lf 1351139264859242508) (lf 85767947190300) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1062963875027697860) (lf 1035930175722438714) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 206716307144792) (lf 5682272789415183171592) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10182836929063844724740) (lf 9328869428) (lf 1044943977952362558) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 123151745187880) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297240) (lf 1026943867054456922) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3227925) (lf 7969660049559096819724) (lf 3227925) (lf 3227925))) (node (node (lf 10478164982626875817996) (lf 125353386082390) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744825) (lf 7527109346167288709164) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076771388835266596) (lf 1130507970007253012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 6125057704176870785044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 1044926383350136858) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1026922976333217816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564237449) (lf 7527136373262611120182) (lf 14564237449) (lf 14564237449)) (node (lf 7449976913) (lf 138004682637422) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695889) (lf 102263641554984) (lf 855785095410728998) (lf 1695889)) (node (lf 8707655931444491223180) (lf 837755298638151708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 1026926274868330560) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 792721504474497032) (lf 2056429) (lf 2056429))) (node (node (lf 100065692762246) (lf 100064886997046) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576050203) (lf 102260621656104) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1117018059967381604) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 7453178237092054122508) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 9060565082) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1116987273641639980) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 1130517865746268182) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244363) (lf 7969903248337021779988) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 94567060045848) (lf 127555161292832) (lf 1122313)) (node (lf 100066766635142) (lf 7114244120) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291179273090748661770) (lf 1116992771199778870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 1130517868833275972) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 94567060111404) (lf 855785095679164458) (lf 10805715085)) (node (lf 1466419) (lf 918820093004709916) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1035940071327055948) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 891809492369981448) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 102263910252602) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1117004865827602472) (lf 12953559213) (lf 12953559213)) (node (lf 6510288929) (lf 138000521560072) (lf 6510288929) (lf 6510288929)) (node (lf 3424553) (lf 1071953477733564428) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 136347495776267) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 100061598367796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266164902) (lf 138004279803930) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 1044923084546768918) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 855785094336987158) (lf 1204357)) (node (lf 1008911880453062800) (lf 918828887084204056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758931077) (lf 1026932871938015284) (lf 13758931077) (lf 13758931077)) (node (lf 893005) (lf 1130514568150859812) (lf 893005) (lf 893005))) (node (node (lf 81000833945388945089052676) (lf 7113736203) (lf 7969759141945038684196) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 85767947091996) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132458639373) (lf 918836584605384762) (lf 51132458639373) (lf 51132458639373)) (node (lf 974903) (lf 7453115184498247565320) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 100064618266676) (lf 127556503666756) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 819749693805658152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401623) (lf 7114276950) (lf 5973401623) (lf 5973401623)) (node (lf 3260685) (lf 5682263784414951669772) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583390) (lf 819749693805723692) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181492323) (lf 1130512367516958732) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1044953870872805398) (lf 1409359877)) (node (lf 1351717) (lf 918834384642424856) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 123152416636980) (lf 15637995717) (lf 15637995717)) (node (lf 909359) (lf 1130512369530224682) (lf 909359) (lf 909359))) (node (node (lf 139271) (lf 1026906486276390940) (lf 8781532974780047196196) (lf 139271)) (node (lf 130304007577771) (lf 6863008536317934354460) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027648652) (lf 8486511182484352008250) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303956185273) (lf 792716006916276232) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 125353654517812) (lf 1071984267951456326) (lf 1237015)) (node (lf 9076653869361651925142) (lf 837769590141796392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1035953265466703962) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 792716007184711692) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 7114244107) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 864785692495446060) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132933) (lf 1130534358286712852) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 1044925283435839508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 972878684917268506) (lf 11074183301)) (node (lf 1368103) (lf 1008911876090232856) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 8486367065097252634678) (lf 15638077577) (lf 15638077577)) (node (lf 24696946768) (lf 138002669437008) (lf 24696946768) (lf 24696946768))) (node (node (lf 1695879) (lf 112159246352424) (lf 936849888703545382) (lf 1695879)) (node (lf 3154468903) (lf 7527136358968959959068) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1026926274868363328) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 7969714090555602108424) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 1026920779927552054) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814563866) (lf 1116994970222805032) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794711) (lf 138001460928574) (lf 794711) (lf 794711)) (node (lf 3178785) (lf 828750301761896460) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 136348770959450) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 94565114265644) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 1130491477735243802) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490125) (lf 6125012669280108625942) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740061023700435124228) (lf 9328558104) (lf 972878685319921696) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 126450683035672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 100062672404534) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 138004280164422) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 837764092583575559) (lf 104465954111550) (lf 11879456905)) (node (lf 3959873587) (lf 1026906483659030556) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1026932871938129996) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 855785093397463048) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 1035930178205564986) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 126450683002920) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 1130512367248523272) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 7453340366678639755276) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293657) (lf 819740897712504856) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940561512599404548) (lf 100062672109620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016103) (lf 1130496975696117792) (lf 16712016103) (lf 16712016103)) (node (lf 3277151) (lf 792723704437309462) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 828753600967917590) (lf 286725)) (node (lf 123705863954589) (lf 85769020735512) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543875) (lf 1026922976333217844) (lf 15369543875) (lf 15369543875)) (node (lf 58830516477995) (lf 1130514567882424352) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 105562176487448) (lf 7969930276531855818784) (lf 221195)) (node (lf 162730472669192) (lf 123152416636952) (lf 162730472669192) (lf 162730472669192)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 138004280246352) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7674638256168252833928) (lf 94567328825388) (lf 15570763952) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1026906483659063324) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 8486511192379956658252) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 1071957875511640072) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 105562176667712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 126450683035688) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345375905) (lf 1130534357481406472) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 8781559983183671934988) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3375473) (lf 127555698081814) (lf 1335431)) (node (lf 3422904355) (lf 94565113888792) (lf 3422904355) (lf 3422904355)) (node (lf 12027664488512300269574) (lf 123151745466420) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676941) (lf 138001058676774) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 774704907143184412) (lf 936845490522816548) (lf 112711552868493)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1008908577555529786) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 6051198663690790535176) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 972891881070067792) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1035922479140667432) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 1117015860944044118) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 792714907673067532) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 1117004867103031372) (lf 51129237069837) (lf 51129237069837)) (node (lf 175926223028256) (lf 94565113954348) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1130488178797658132) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 828747003763834900) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 828750302701420570) (lf 4630618117)) (node (lf 55528357437477) (lf 1035927976698888216) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143175) (lf 7527109351664846848054) (lf 15638143175) (lf 15638143175)) (node (lf 7449927759) (lf 16845832368) (lf 7449927759) (lf 7449927759))) (node (node (lf 385055) (lf 1116978478823964700) (lf 1071984265669754916) (lf 385055)) (node (lf 97318390243469) (lf 8264961085922410414108) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 918839882871832640) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315055288) (lf 8781325793804024987656) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84022336846697872777953286) (lf 837769595309211702) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886417590) (lf 1008906378532012072) (lf 12886417590) (lf 12886417590)) (node (lf 6107521051) (lf 136347495776346) (lf 6107521051) (lf 6107521051)) (node (lf 3490073) (lf 7969669056758351577100) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 123151745499147) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 918828889097732140) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062977070778040484) (lf 1130496975025029142) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211591) (lf 7969759133148945661972) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3473791) (lf 1044925284241145888) (lf 188423)) (node (lf 56628540203047) (lf 1026932871938015256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874094915720) (lf 918834386655871030) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 974947) (lf 1130512370872401982) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 126452897726504) (lf 7969849215037097885734) (lf 2214731789)) (node (lf 7449600047) (lf 8486367050803601473564) (lf 7449600047) (lf 7449600047)) (node (lf 5436448785) (lf 8486511185782886891584) (lf 5436448785) (lf 5436448785)) (node (lf 210014640652350) (lf 1044925282630533128) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143619751945) (lf 1116992771199516683) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 1116998268757737512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 712783) (lf 1130484879457419272) (lf 712783) (lf 712783)) (node (lf 3162407) (lf 7010528436916257636364) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 123154631311456) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8486529189186280128556) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 138000521707546) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 6051252714582900473878) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 792727002972241942) (lf 548875)) (node (lf 123708011454621) (lf 5771690008) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679557) (lf 1008911876090232884) (lf 1679557) (lf 1679557)) (node (lf 13355929156955920744490) (lf 1130534359092019232) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 6039994375) (lf 8781623044573571514400) (lf 1269899)) (node (lf 58826892337187) (lf 126450951569432) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921869) (lf 9150620988537844842550) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 138004683096174) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1035922481355735084) (lf 1071975470382039128) (lf 5570207763)) (node (lf 1387172460461703204) (lf 8412724189696705167388) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564237461) (lf 1026932872340865100) (lf 14564237461) (lf 14564237461)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 1035933476472012864) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 1035951066443415592) (lf 4228341791) (lf 4228341791)) (node (lf 140752589553824) (lf 1130491476795719692) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391797) (lf 6051207677487115059220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7453367393773962166294) (lf 1597579)) (node (lf 15235063971) (lf 5771788312) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 136347495612468) (lf 13893165251) (lf 13893165251)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 819740903416971292) (lf 855785095276511268) (lf 112711552966797)) (node (lf 1351139264859291684) (lf 774704904928591900) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114912724033677) (lf 1116994970223034426) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583256) (lf 7969660047360073564168) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004497941) (lf 5771788299) (lf 1071975470918910040) (lf 29139004497941)) (node (lf 135802102669463) (lf 112155286732840) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977304) (lf 126450951569494) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3457297) (lf 7305577262904345001996) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 123154362794070) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691421873) (lf 8264961094718503436332) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382426180) (lf 1130496974890811412) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375425) (lf 7674566191972782178324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7969732114849716273178) (lf 9463472261)) (node (lf 125905692565637) (lf 102260353220632) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077637) (lf 8412553067204515938358) (lf 15638077637) (lf 15638077637)) (node (lf 1958094) (lf 138002266718282) (lf 1958094) (lf 1958094))) (node (node (lf 1187979) (lf 100064618266664) (lf 891809494383247398) (lf 1187979)) (node (lf 130303739076749) (lf 7084387479601361141788) (lf 130303739076749) (lf 130303739076749)) (node (lf 647239) (lf 9150503900445091135552) (lf 647239) (lf 647239)) (node (lf 893021) (lf 7010456377123196321800) (lf 893021) (lf 893021))) (node (node (lf 100615985488019) (lf 918834388870463542) (lf 100615985488019) (lf 100615985488019)) (node (lf 16644571321) (lf 1116992771199516712) (lf 16644571321) (lf 16644571321)) (node (lf 6241869853) (lf 9150621011627589025888) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413179532) (lf 126450683035659) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595480224) (lf 1026915279752052780) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892455) (lf 1130511268676403222) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 936849887495585812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 9060024344) (lf 1044926383752790048) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 123151745466392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 1026920777310191670) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 138004280098878) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 136348502523944) (lf 936845490925469738) (lf 5436088337)) (node (lf 11879678096) (lf 8265060165114212745244) (lf 11879678096) (lf 11879678096)) (node (lf 15101206735) (lf 112156226535500) (lf 15101206735) (lf 15101206735)) (node (lf 141303889002688) (lf 1044926382142177288) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10330320810210796666888) (lf 102260353220619) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953559227) (lf 1026932871938015272) (lf 12953559227) (lf 12953559227)) (node (lf 6510321745) (lf 1130493675550572552) (lf 6510321745) (lf 6510321745)) (node (lf 3309863) (lf 101166882062348) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 126453166194790) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1116987273641803820) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 1130514567479771162) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 7010483406417541988374) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 101166882144278) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 136347495235608) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613957) (lf 112155958018100) (lf 1613957) (lf 1613957)) (node (lf 7315742797) (lf 138001058660388) (lf 7315742797) (lf 7315742797))) (node (node (lf 24740957921293) (lf 126452897726488) (lf 7969741127546529169444) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 819740897712603164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 8265006138411358617658) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 6124949611188743929864) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1116987274648551468) (lf 972881985465417790) (lf 10134659219)) (node (lf 1499191) (lf 1026906484061798428) (lf 1499191) (lf 1499191)) (node (lf 14094467220) (lf 123151745499222) (lf 14094467220) (lf 14094467220)) (node (lf 3178765) (lf 8781623031379431981064) (lf 3178765) (lf 3178765))) (node (node (lf 837755303000948874) (lf 112159246434380) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911309471) (lf 125351439925288) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 138000521592844) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 828744804740546580) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7674755344256643710998) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 7113965592) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 7114276916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909415) (lf 138001058709546) (lf 909415) (lf 909415))) (node (node (lf 7527046286980976582794) (lf 85767946993675) (lf 127555698196516) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 1008892084880834588) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 102261695660090) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905775456473) (lf 5903633718300100444168) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312403) (lf 123154362794036) (lf 1071984267414585406) (lf 10537312403)) (node (lf 105015642742935) (lf 125351036878888) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843417) (lf 1035951066443415642) (lf 1843417) (lf 1843417)) (node (lf 3277077) (lf 1044916486805815308) (lf 3277077) (lf 3277077))) (node (node (lf 10478164980977407000588) (lf 126452897726550) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 837764094731173932) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604257418382180388) (lf 1130512368053829652) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506497) (lf 792723704303091732) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 828755800259641370) (lf 10000375941)) (node (lf 125355399856260) (lf 102261695397912) (lf 125355399856260) (lf 125355399856260)) (node (lf 15637979273) (lf 864791189785149494) (lf 15637979273) (lf 15637979273)) (node (lf 202317522370640) (lf 138001461477438) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1302667) (lf 102258474024971) (lf 882806693175001126) (lf 1302667)) (node (lf 8707709976289488486540) (lf 8264979100320919928860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 1035933474257289280) (lf 14027448519) (lf 14027448519)) (node (lf 2056381) (lf 828750301493461000) (lf 2056381) (lf 2056381))) (node (node (lf 100066162565254) (lf 1008906381149601846) (lf 100066162565254) (lf 100066162565254)) (node (lf 32439015923739) (lf 1008908577555300392) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839366271999406604316) (lf 1117019159479009382) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3440925) (lf 8781343810401557757964) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 7114276875) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1008900880974168108) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 1130522263792844822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260747) (lf 8781623037976501747732) (lf 3260747) (lf 3260747)))) (node (node (node (lf 22541666230281) (lf 94560952975371) (lf 1071953479075741728) (lf 22541666230281)) (node (lf 126455045701766) (lf 136347495612440) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385855918090) (lf 1008906378532306998) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 94561490010123) (lf 909828291207708714) (lf 11879456909)) (node (lf 3691421747) (lf 9150503880653881835548) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 112157300277324) (lf 15101206673) (lf 15101206673)) (node (lf 3219847) (lf 909823890879496200) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 1008908577555300359) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559197) (lf 6040502312) (lf 12953559197) (lf 12953559197)) (node (lf 6510223393) (lf 138001058430984) (lf 6510223393) (lf 6510223393)) (node (lf 3457321) (lf 855785093665898508) (lf 3457321) (lf 3457321))) (node (node (lf 35736342732825) (lf 136348770959466) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1008906378532012084) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1130534358689366042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 8781370837496880168982) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 891813891356016662) (lf 1335429)) (node (lf 1335331) (lf 94563771711512) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1035940071326974004) (lf 125907840311429) (lf 125907840311429)) (node (lf 892973) (lf 1130534359360454692) (lf 892973) (lf 892973))) (node (node (lf 81000834017446539126980612) (lf 9329000472) (lf 101166882258980) (lf 81000834017446539126980612)) (node (lf 94569476931722) (lf 1008892084880736284) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939109294114947084) (lf 8265060181606887161914) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798679) (lf 7674476113383164837896) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 100064886702132) (lf 972886383511928902) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 94563771711528) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 136347495645270) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 5903624713299868942348) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 112157300195335) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550622) (lf 918828887084269612) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504023779) (lf 1130514566540247052) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 1044917586854330388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 8781623039076013375510) (lf 2483101701)) (node (lf 29139809902627) (lf 100061329932312) (lf 29139809902627) (lf 29139809902627)) (node (lf 13356277897) (lf 1117015860944044084) (lf 13356277897) (lf 13356277897)) (node (lf 7449960551) (lf 1130514568553513002) (lf 7449960551) (lf 7449960551))) (node (node (lf 385041) (lf 1035913685531148316) (lf 7969885242734605287460) (lf 385041)) (node (lf 95119232770189) (lf 7084369465202851627036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1008908578226700346) (lf 1695823) (lf 1695823)) (node (lf 141303956054201) (lf 828744803935240200) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 47830433718291) (lf 126453166161972) (lf 7969930299621600002122) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869899) (lf 125351439925338) (lf 6241869899) (lf 6241869899)) (node (lf 3227927) (lf 828744804203675660) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 9329000534) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 864785693569187884) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307766132901) (lf 1130488178931875862) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 792724803814735892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8781559990880253329434) (lf 13221666949)) (node (lf 30239321546787) (lf 1026926274868150296) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638143113) (lf 864791191127326774) (lf 15638143113) (lf 15638143113)) (node (lf 974965) (lf 138003206307928) (lf 974965) (lf 974965))) (node (node (lf 1695903) (lf 9328869416) (lf 972878685722574886) (lf 1695903)) (node (lf 4228243499) (lf 864776896133988380) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1035933474257322048) (lf 16040714439) (lf 16040714439)) (node (lf 140754267504828) (lf 1044923083607244808) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 48929945346069) (lf 1035927978913873974) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414162721943142426) (lf 105558888153128) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794703) (lf 138001997799494) (lf 794703) (lf 794703)) (node (lf 3211553) (lf 7453205258689818394636) (lf 3211553) (lf 3211553))) (node (node (lf 253979) (lf 1026943869403299936) (lf 253979) (lf 253979)) (node (lf 5570650179) (lf 1116987273641672748) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777095) (lf 1130493676758532122) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 828747003898052630) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061028098951421958) (lf 100064618266648) (lf 127555698163744) (lf 9740061028098951421958)) (node (lf 22542605918217) (lf 7114276888) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 1116992771199811638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 1130534361642156102) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 837764097751072812) (lf 107764488994884) (lf 14026940553)) (node (lf 3691405347) (lf 1035913683047989276) (lf 3691405347) (lf 3691405347)) (node (lf 5839151123) (lf 1035940071327088716) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 891813890416492552) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 102263910383674) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592315) (lf 7114244136) (lf 4362592315) (lf 4362592315)) (node (lf 12986944727638820388896) (lf 1130514566271811592) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260715) (lf 8781532961585907662860) (lf 3260715) (lf 3260715))) (node (node (lf 87045020344130017658339344) (lf 837755296490422296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1459221259480481796) (lf 918836583665713204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016101) (lf 138000521756704) (lf 16712016101) (lf 16712016101)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 7010510428015306260502) (lf 548869)) (node (lf 123708011454623) (lf 94560953106456) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 1116994970222805044) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535475786) (lf 1130517866417356832) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 352267) (lf 112159246352408) (lf 1044949473497317408) (lf 352267)) (node (lf 1400875) (lf 1117015860944044056) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 8486529194683838267446) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 1130534362313244752) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 94567328858156) (lf 130854233178222) (lf 1204243)) (node (lf 12550824099) (lf 1035913683048022044) (lf 12550824099) (lf 12550824099)) (node (lf 14564352197) (lf 1008918473831350348) (lf 14564352197) (lf 14564352197)) (node (lf 3383707) (lf 7969849198544423469064) (lf 3383707) (lf 3383707))) (node (node (lf 87421711769747) (lf 105558888153099) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148511) (lf 7114276904) (lf 34638576148511) (lf 34638576148511)) (node (lf 140752589619408) (lf 1130484879725854732) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457325) (lf 1071984264059142156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3408241) (lf 1071957876451164182) (lf 1597575)) (node (lf 11208532131) (lf 1116987273641295896) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 125351037157428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 1130507971215212582) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 85770967089180) (lf 972874287541846052) (lf 95118293049477)) (node (lf 24741897609229) (lf 774704903854850076) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1026922976333447226) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 6124985639985762959368) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 112159514787892) (lf 127557308973136) (lf 1220629)) (node (lf 135802505339063) (lf 94565113888808) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348761) (lf 1035953265466703958) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 6040502279) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 1116987273641361452) (lf 175926223028256) (lf 175926223028256)) (node (lf 1035953273856082082) (lf 1130491477332590612) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 6051252713483388846100) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7010483408616565243930) (lf 2483200005)) (node (lf 55528894308389) (lf 100062672109592) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564253833) (lf 837769592020877366) (lf 14564253833) (lf 14564253833)) (node (lf 16040902862) (lf 138001461411902) (lf 16040902862) (lf 16040902862))) (node (node (lf 647199) (lf 94567060045864) (lf 828755801064947750) (lf 647199)) (node (lf 130304007577765) (lf 8486322014807327686684) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 918839883140268096) (lf 5302214727) (lf 5302214727)) (node (lf 1121531562716496056) (lf 5903651732698609958920) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 84023517438318590189256710) (lf 837769595577647158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136352328261814) (lf 1026920777309929512) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765561280206010400794) (lf 8486529217773582450784) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162395) (lf 8781325796003048243212) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413228692) (lf 123154631229530) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7121298999747529801888) (lf 9150503889449974857772) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1044961022799544484) (lf 138000521674774) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 101166882127892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3539327) (lf 792724804620042272) (lf 319495)) (node (lf 88858040197222780681601030) (lf 1035940071326973976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044953874766020744) (lf 9150503894947532996662) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 974899) (lf 1130514569895690302) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 126453166161960) (lf 1044939578295173158) (lf 5435957261)) (node (lf 106114751766673) (lf 864776897476165660) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502292496) (lf 1008911876761583680) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249018081) (lf 792724803009429512) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 1116992772475125814) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150619963546) (lf 112155958018088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153246644708950046) (lf 1130485978969063432) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3211559) (lf 7305676342096147333132) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1026915280154820652) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 138001058578458) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227993) (lf 6125039690877872898070) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 828755799991205910) (lf 286739)) (node (lf 123708011454609) (lf 6040125464) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369609413) (lf 1035933474257109044) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 1130494776941264932) (lf 1941613) (lf 1941613))) (node (node (lf 1400971) (lf 9060433944) (lf 6272640672762163413028) (lf 1400971)) (node (lf 58827831877675) (lf 136347495776280) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688581) (lf 1116992771199942710) (lf 51132458688581) (lf 51132458688581)) (node (lf 991351) (lf 5460866824533992112136) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 1035922481624170540) (lf 130857454403694) (lf 1812127763)) (node (lf 1387172460461703188) (lf 8486511165991677591580) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14497235140) (lf 9150611993433217990732) (lf 14497235140) (lf 14497235140)) (node (lf 3260681) (lf 7674755336560062316552) (lf 3260681) (lf 3260681))) (node (node (lf 6862900449933387776138) (lf 105560230330379) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 123152416636968) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214162190496) (lf 1130493675819008012) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424565) (lf 6124994653782087483412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3539313) (lf 7674728322658879438870) (lf 1335443)) (node (lf 11476983971) (lf 6040223768) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 123151745499188) (lf 15503777987) (lf 15503777987)) (node (lf 7449960551) (lf 1130517866820010022) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 837755301926486044) (lf 891813892295540772) (lf 6346382602072256233604)) (node (lf 1351139264859291660) (lf 918820090991247388) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306155323533) (lf 1008908577555562554) (lf 130306155323533) (lf 130306155323533)) (node (lf 206716307161204) (lf 1044916486537379848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004465157) (lf 9328836660) (lf 130857454469230) (lf 29139004465157)) (node (lf 105015642841255) (lf 5771788328) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248486510616) (lf 1117019159478976598) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3178773) (lf 7453151215494289850380) (lf 3178773) (lf 3178773))) (node (node (lf 10477894764999764770828) (lf 123151745466379) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 8412535047308448284716) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604257418382426148) (lf 138000521658388) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408193) (lf 7969714097152671875092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 828753601236353050) (lf 10000343173)) (node (lf 94569074278532) (lf 102260621656088) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027366537) (lf 8486340043499488362550) (lf 14027366537) (lf 14027366537)) (node (lf 16040902862) (lf 138002669371472) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187975) (lf 100064886702120) (lf 972874287676063782) (lf 1187975)) (node (lf 6936768500368374268044) (lf 7527109337371195686940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 105559156768832) (lf 7449731143) (lf 7449731143)) (node (lf 208914994790492) (lf 6051252706886319079432) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 819742003734659206) (lf 100064618528822) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 864793387331960872) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 1117015860944126048) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 828747003226963980) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 126453166162010) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 1035922479141011500) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 56631493189671) (lf 1130512368188047382) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 972878684514615316) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 2684551179) (lf 101166882226208) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 125351037157400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1035927976699150390) (lf 58829979607107) (lf 58829979607107)) (node (lf 13651122103079349665842) (lf 1130534361105285182) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10035389081661512712200) (lf 136347495235595) (lf 972874287944499242) (lf 10035389081661512712200)) (node (lf 105564995944592) (lf 8412634117704157593628) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101206733) (lf 1008918473160179788) (lf 15101206733) (lf 15101206733)) (node (lf 3162371) (lf 792727002032717832) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421454868) (lf 102263910219834) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12685107373) (lf 1035940071326973992) (lf 12685107373) (lf 12685107373)) (node (lf 6510321697) (lf 1130494775062216712) (lf 6510321697) (lf 6510321697)) (node (lf 3326247) (lf 972874285931233292) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 1117019160485757030) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 918834384642424884) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 1130517866014703642) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 7674566193072293806102) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 972874286602321942) (lf 1106053)) (node (lf 8265006124671624773776) (lf 94561490010136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543813) (lf 112156226453556) (lf 15369543813) (lf 15369543813)) (node (lf 7315742765) (lf 1130507971080994852) (lf 7315742765) (lf 7315742765))) (node (node (lf 42334217805837) (lf 126453166161944) (lf 7010528450110397169700) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 918820090991149084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 8486367067296275890234) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 792710509358055432) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 127556101013566) (lf 10403094675)) (node (lf 34638307581975) (lf 1035913683316555804) (lf 34638307581975) (lf 34638307581975)) (node (lf 14497120404) (lf 125351037190230) (lf 14497120404) (lf 14497120404)) (node (lf 3195149) (lf 1071984263790706696) (lf 3195149) (lf 3195149))) (node (node (lf 837756402512576650) (lf 112156226453515) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327646) (lf 1117018059967332392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806339) (lf 138001058463756) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 7010438369321756573716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3473779) (lf 7969903249436533407766) (lf 1089541)) (node (lf 15235113123) (lf 837769590141796376) (lf 15235113123) (lf 15235113123)) (node (lf 14027382981) (lf 136347495645236) (lf 14027382981) (lf 14027382981)) (node (lf 7449927727) (lf 1130507971483648042) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980775231620) (lf 85771235835932) (lf 1071957877390688292) (lf 7527046286980775231620)) (node (lf 103915728511147) (lf 1026906483658752028) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697804) (lf 1116994970223067194) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905775456441) (lf 6051207670890045292552) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 123154631229492) (lf 1071984267817238596) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 126450682724392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 123152416637018) (lf 16711950553) (lf 16711950553)) (node (lf 3326229) (lf 8781316788803793485836) (lf 3326229) (lf 3326229))) (node (node (lf 88521223397525) (lf 126450683002891) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 8264979109117012951084) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132963) (lf 1130514567077117972) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522881) (lf 7010501419716539875348) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 101166882177050) (lf 11074117765)) (node (lf 1026915284114751620) (lf 105558888153112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143185) (lf 864791190053584950) (lf 15638143185) (lf 15638143185)) (node (lf 24696963180) (lf 138001998348358) (lf 24696963180) (lf 24696963180))) (node (node (lf 1695883) (lf 105562176487464) (lf 891813892429758502) (lf 1695883)) (node (lf 8707709974640019669132) (lf 837755299711893532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 1116998268757917760) (lf 16040730831) (lf 16040730831)) (node (lf 2105581) (lf 7010483398720960593928) (lf 2105581) (lf 2105581))) (node (node (lf 819742003734659206) (lf 1008906378532012043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629418) (lf 1026922976333217832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510305367) (lf 137998776573974) (lf 6510305367) (lf 6510305367)) (node (lf 3490077) (lf 6051252709085342334988) (lf 3490077) (lf 3490077))) (node (node (lf 270367) (lf 9329000538) (lf 270367) (lf 270367)) (node (lf 5033730115) (lf 1026915279752085548) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 138004279771158) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 5903651740395191353366) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 94567328481304) (lf 855785095008075808) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 123151745499160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1026920777310224438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 94567328546860) (lf 972878685991010346) (lf 14026940557)) (node (lf 3959857203) (lf 85767947468828) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 1117004865827684428) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 972874285662797832) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 1008908580441292858) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992669) (lf 123151745466408) (lf 12684992669) (lf 12684992669)) (node (lf 53332555800657) (lf 1130507969201946632) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162411) (lf 936849886958714892) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777241) (lf 774704900767711256) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150531) (lf 1026920777309929524) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835916005) (lf 1130493677161185312) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178845) (lf 6125057705276382412822) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 909828289865531414) (lf 1597573)) (node (lf 2617548835) (lf 94564040146968) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 112157300195380) (lf 15369543813) (lf 15369543813)) (node (lf 7315693645) (lf 1130496976098770982) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098442) (lf 136348502523928) (lf 855780697230000164) (lf 81000834017453136398098442)) (node (lf 102266125508746) (lf 1026906483658653724) (lf 102266125508746) (lf 102266125508746)) (node (lf 100344827939107644646129676) (lf 918836585679126586) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 5534689829625983565832) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 102258474123275) (lf 127556637884486) (lf 12013723795)) (node (lf 105015777091763) (lf 94564040146984) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151175) (lf 1026943867054456918) (lf 5839151175) (lf 5839151175)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521691) (lf 112157300195339) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015844192414) (lf 94563771777068) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789635) (lf 1130517865075179532) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8781325800401094754324) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 1071984264730230806) (lf 4630585349)) (node (lf 55528088969251) (lf 100061598367768) (lf 55528088969251) (lf 55528088969251)) (node (lf 14564335815) (lf 1035953265466703924) (lf 14564335815) (lf 14564335815)) (node (lf 61030076833871) (lf 1130517867088445482) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647185) (lf 85771235967004) (lf 8781541981979301953572) (lf 647185)) (node (lf 130303739125925) (lf 7527091322972686172188) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 9150593969139103825978) (lf 5436465227) (lf 5436465227)) (node (lf 136904835801273) (lf 7010438362724686807048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30238650343447) (lf 9329000500) (lf 1071984268219891786) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 918834384642424872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869851) (lf 1117018059967332442) (lf 6241869851) (lf 6241869851)) (node (lf 3277079) (lf 7231799293808627335180) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638229) (lf 136348502523990) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557105825) (lf 918828888023990316) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 1130491477466808342) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 792723705108398112) (lf 13221798021)) (node (lf 30239724216359) (lf 105560230330392) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766020804) (lf 918834385313693750) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 958563) (lf 16846225592) (lf 958563) (lf 958563))) (node (node (lf 927828394321723526) (lf 123154362794024) (lf 127555698212902) (lf 927828394321723526)) (node (lf 7449468971) (lf 864776896402423836) (lf 7449468971) (lf 7449468971)) (node (lf 1071971074416656582) (lf 105560230543424) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974959) (lf 8781370829800298774536) (lf 974959) (lf 974959))) (node (node (lf 18143619768329) (lf 1035927979182309430) (lf 18143619768329) (lf 18143619768329)) (node (lf 105016045559979) (lf 105559156588584) (lf 105016045559979) (lf 105016045559979)) (node (lf 794655) (lf 138002668888144) (lf 794655) (lf 794655)) (node (lf 3244321) (lf 8781388846397831544844) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 8412724198492798189612) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777063) (lf 1130494776270176282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 7010456384819777716246) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79174032212100) (lf 100064886702104) (lf 7969849211738563002400) (lf 79174032212100)) (node (lf 162730472685604) (lf 136347495645208) (lf 162730472685604) (lf 162730472685604)) (node (lf 113263389532298) (lf 8412724203990356328502) (lf 113263389532298) (lf 113263389532298)) (node (lf 1859795) (lf 1130517869235929162) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 837764092583575563) (lf 108864000622662) (lf 11879587985)) (node (lf 3691405331) (lf 85769021210652) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 112157300310092) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 936849886690279432) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 1116994971229945914) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 136347495612456) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345441489) (lf 1130517864806744072) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309867) (lf 7453376395475658784780) (lf 3309867) (lf 3309867))) (node (node (lf 87046200935750735069642768) (lf 85767678558232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1459221259950268420) (lf 102260353220660) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 136355080093924) (lf 138001058627616) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342687) (lf 1044925283570057238) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p41122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c6fe8de51b2a384c7198e4d033a15141538aa6a48f01bc923822724d24972946d28701954a0e94180caa51720ec39e52898a423722943c73d250b20ec39252838e4e465c0a2525da48e089c02b806f04ea397c113925ca503001c213527f810a021c6f1527d811606f4902527190961ce2923d24700de49c4139523580ca48d293dc06f00fd49e6032803d01d2057c93bc07724eb032c904d2090e1149ce290814aa4d30c8c13952478daa1b4c045923905a21bd400e803324e6034406e81cf016602bc2418485033238cc017922f010e49a46f28e4d021e13442a2860308ea491c0c0474d90461d32939c6cb073e49c61918e44a4d31b2c934839f06460cd46e4526983de371a592cb270c7a2c9291cc6cb24e51bd636a86d30d9648e437a808b24d2484493882d124e708bc1515271a422495c730526f8b9a10aa936c3a103f949ae1238d1ea4af1b2c1d78323073148469348e1d0cf638c4908827d1b0a3a3490fc45508ba143a908d21f242238349248e52a43f38c4729925724721bd415c8e4305b6021c03386cb2406032c39286f90ed2483418a921ea4af1bd472992491c1a495c0748d85009a086a90fd21f073149a637a9239058a394a933c3a1062a0e62913d2270ec949960ec8144a4c706e4920525d8bf20952927c84b0ec91bd637a80d524c51bd66d0923924b6492470680e501061b54369925d1c860b5c927926301b207bc0f68dd91bea067437a815f02b2499237ac10f00ca480c908923301960b6c7188273062a051439c873b0de21bd43ad874903fe15640c05263a472496c3659262a4cb36ec6c2805b2359493e91c925b0d96493c931d21f0735493e6d0923924b64924706802f245e37d40ce925d1c861b5436982d7044e38c416d806700660394908808301ba07bc2418dd91d06480c0878545249d49864268748a4bb368491c925b24923834072921101060a9436582b5054638740178033008648bc6fa819d01321c54378874724ba0e6c06e81ef09063764741810f24bf15140c0525da472487c92dc6d50da61b2c16a82d924b3023c11482a2a4af48e436580d107360b9c7295255890a469c25384a51cfa39d474383d524a1494e42587c2a4a3130403481dd01961c8439286f10df21f743e384e70aae1092927c181019649363a4924b909a1c8a924c1e90d960ed41cd5239a4723982923c74d10461f52922c75b03fd48ce08780652465490e365839b01be0e8425e81fd019648243ad52418d9648fe0468192a40f481c0ce808b1b4148f6365839ea47719f4338806d00de0cf48ff52398d96394c1d7839b01a20ba291bc6cb03d20ec41cd5235821e032c919c7210e461c9437886f50df21d6c3a4873d03fe06042ab8146a46303c403f522f83da479a916c73f10461daa915c14500ee48a639c922790961c22912c75d24472134398522190be20c290fc3af1cc14876365921b811e0a7a90cc4a508fd485e37e876ca42b013403f521390c220664298818a4171db406586fd0e510966365920a84a3094400e8258a423073c36581d103a637d46ec920f811a482a906c22304cd482e08e8196a413212c39052078332066c0ce8dbb1b42481602a80aea407133426492019cfa469c74151ff8d9603641cf51fd8d9647ee068839ea3f301bc1138272a3ef01bc11382749057195c381c703105547d6369867900a2014c2e451f38d1e1b948aa86aca3e3007c019824e90bb1b94383c85d0e0e213e42786cea3df19ec8f551ed81f201fa8f5c4130a1d47a627084b2a3cf1b2c8f2c08d032d455e3479156a3c717ec2f651e181ba0e6a8e3d1c70f3508ce11882330d09477e29c91dd8bf61b028edc0a3097547660bc81b0a3af20fc8eac8530f19474e206850e8e03210438087b10745474635286e906861b128e7d18b0069473638387aca39707ec1d251c98f5a1e5e42f87968f1f1e3c1d287010f61471e42f878aa31b0c3c41ac6cf231a1e3a3f6c14306351d4e41a866e8e8b1fb442f87528e0b1c143a251c590be1fb28e1c20d0b1d47068de86848eab1d548dfc8430f1d46f601780310b4d46ee33c916ea373189420c84b2a36f14dc37386c08a0314048dac3f9002a1eec42586eea36708ac114919ea363467c8d7c08f04520a728d6c06b235703ec03f51a9823204e223dc3e908f5469e04884d907d2120a8d2c1150271468e37386c8a34304e4017825486d31b2c1b78368a33f1b2c1b4519d86e61b728cdc0d301ba084a8ccc7c9232f208c39f519581ae036c01a51938c32464634485b5231f1b3c404918d908621528c5c22b045a1a128c4c0f903ce08428c3c6a30d8d461607c81e70425460e07c821b80d601fa10ac21b01a208528c0c53b0d9145fe07f917d87820bc223dc09109b211ea8bdc5451af945e637586dca2ef02441f184a109a611ea8bac6cf0746214442987ae8d631a5429586b0a2e718a433d917186ee1b728b7c3750db945b642f884ea2d71854236860aa2d31a1c35785af22cf20fc403c853100d45962a58623055a458e3678787105a215a8b0c67b22bf18a436e515d8d0619d40f581ed0675456e2a5846d0a8d456627684f501bd455e35786e522ab20f48a9c85f10b9454634386930a521ac28a7c6870d2a1ac28a6c5030a0a00d28a5c61d0cb54526117827aa28f1874156514584c609fa356c6870d59) (q (ReplayFast.packedGroup 6 0x36f40af8ddb26e703fc178536f8fc64db63d5871ea6a3018c3cf83150d9649246ed839b26da03a40e781ef1b7a057c03c870910961ce43e78149028a148400480111bd6469c6f684c90ac211da983cde90d964c1a6f8d36f1be21b4436592491bb60e6c0f78dbd0b164d429b7cde926de0bc29b8c77f0ffa1c729b7cdf10da21b2c08180ff1bde376c2c7857b197a0df4673536d807200f46c5936b9bba4da607a9367858a0ba29b2c8230efa0a52955c08b01ea0b149555363a4923792980d3410f61297e3658a5514be0df4982478d8f1a379c980834ca60f29541be8a5ea603049c33d85390a211e366f3878d1ad24c0451a8df31bca0f046ed816726c94c063c68d691bce049c99b9363025a4c046ee8247260e37929b2c45d1be14c1e03586d5078203ec0e3807f23ea2c52980c78d1ad2379c093930726014d8e3c68d690d9629549b18ddd260a0de4980536380d64cdc1238a8b1bca47d48d553018daa1b449b19183235a0f323c6c79f1bce0d0c0938d590d964d9452a889b146a2a3c3c68853107e47f23c6c2f700c635643cf8315266e1e343ce830d06b20d7411e824304fa0e2c1c682951bbe1dec194883b1b7a1cf4980536582ca376c1e08de4a6c7049c33d805f0a294b7612c92dca6c31b8c6ec535f858a0bb29aec6af26b71b3c41f885310a14d6620c85c8a6af1e443bac82d0ee94d560659209a41201e28ffc01b009a07340ca479f8f3e47fc9aa838918e14d561c4856118f54d4e9a98dbf02d6359a9a9c16302c235aa704cdd51c12057c6c053518a3615cc691534f8d7e0d229a4c0d101b24a3a9a3c06d022a054a9a1c6d12632163296ec0dd0dc6491e3268dd88f3f1e7c8ffc6cb23fe32d291ec6cb075e0e628ffc56119551e7e3cf9348a3fb1a3c357479fa6861b2c17d879f047647f41cc8d5b25ba30428fed1fd1caa48f40f68de6a3fb1b2c9a3839f268e47fc8fe83b10f3e08ec0f681ef1bb636f49a6815902be491c6b453478f3e4cf46f48e47078238049a3931d811a1b2c0cb931d03254d1e11d80d901a24d349a3815f248e35da98ec6d5005e006c08b824f058a07323f7c8530fdd1e7e34d82fb266e4c74615868b06b21e6c3cf885f10861e2c3cc830d0632091c1318d310cf21b4c9a7934b1a821584696534f9a7a1584694534b8bee1712615cc350ac230aa98ec69b0d0e1abc41f88530f3a4c729a3d34b02b601446bb53079b4a0ec46ed815902ca36f46b48051260d4d0e9a382fb268534c66a285611a614d3653e856114e54d2e0ac815b1c02460c6bb534998f61584638534797f64d1617b9343a39a0d629a0c84310814cfe39480caa67b37a412c8dcaa4b7492492d533b9b924ce612c8de6a66f2e1c2b08b7ca66b1a2c17b830ea667120c7335331854638da997c6cb196a156465e532d875e379a8e6c3a3239a1e6a323c5cd0c8d4cae17b830ca6530234365829ea64f07b41cf53258782498c6ca82a71c254c8e0f2926284b307ac12c531f811a1b2c98f5321811a1b2c01c803b1b3236cc98fc1170376065298ec2fb07120d6293ec0f324f94c6e0af815b1b4e498c6c3531989ae193298bcde30c0637b28bdd17b1ad14c56271846d1cfd4a4e26b80dea4e7019471d929303c249ca970c4cd09924b82972c6cb25c94c4e07892bca623045c917530f844e093a902c0d101aa4812986d30d261e361c0cd8d8aa61f069c0ce8da4a61b369c6ed81a11b194c163459304a61703743265309897a1932983c06b064a47f403f530585ee4b72969d2d31b7a07446df53038c621bd2980c145021e04246d2464580ce1c9c3b580cb0c8a09ba97fc2950196492c3bc477790961dda97ece3d234e38ea97dc63117314be623f92d7090a00e404d52f78446174413752f590761da2979cdc51b5a35c4978c15b02894bbe0f7832525d14bb63af92eb90761c32974c06d02a94b9e6be91a71af54b960f78325073d4b8e2a28b08a5431b2c0408085010e377c70f81ed25414b8671691a71c554b7e03280cb250e052a96cc107021e4b6296ec30d238e0d6296dc85f0f354b669178ddea5af02448d3847f1b36129473c52d58d160c348eb86aea5a7074c0ec8ddaa5a3146c68d4c8b8c6a322a967c6cb0cfa19c40f49237067a0e7a966ce2d0ba239da965c84d0e2d4b266ef8ded0ba2469c6f5516d8cde1b3c8b68830a58f454c40252218cde488440252ab80ae02ba3b3c08700ce088c95582950ece4b164268778a50b4a143b452c380ce4aaa960c1d1033a032c04d92bf8e42212c38a52bd8116013405752818d9618c466152198daa013402781ca8ecb134c90c46ff8996133c73b46fd8f9a032c37f872a8de31d943b686f10dfa1c243e592808df31be495dc72501954ae606587210e4a1bc437c87090f8e4a06940807aa56f0f5495ac0cb084e1c94959c83b0f8d4ac63b687fd0f954abe03380691c554ab610e82a2a557088c134521981164862954c1bd04214a9e1ed92a58a4210aa951c5d1084d4a868f3929f805e0a8a94ed2631bf94a6e26584cf253339348d38e4aa52f180c1ed854508ed09660468258a52b1cf40a25293820e043c9178de2a52301dc0018144a48f01fc02780511b514876923921d1c894a3e027807ea4d3024492ec4d301bd487692d921d00de1b543658323246e0e7c13980d501ba07b401982270392) (ReplayFast.packedGroup 6 0x9b40059394a76b13449014e0ba7464ea495293b52762382a942d28504d9382e0f280dd1c154ed69d192a504b207b433e867104b60d045a153a9a54a07b40f281cf01aa018c36593211c0203a40af80770e121c34425883b0e721d7c0a28149020e156c9d453b38d960df462453b18ec21cfc0e780d500c61b2c0af81450292041c2ab93a9832a06640ff53a381a20bc40f2827d26be03741d093a327524ec432686e31c394ec68fe80dd0c9a4ebe3718e42a75b208c3d353ab9bf647f46fb535f81a203a40718df726be36329d4d2a502e6064c0f281cf01ba018c31f88230e7e1d8470593a1839e035403186cb02be4e829d1d2a502e6064c0f281ed039e037406a80630d96380470b80e902be47f471b863f10461cfc3b093a1828a07f408393a0a54b05cc0c981e503da073c06e80d500c64b7418b93a31c0209f412f826301d2391c70b91fd1c6e021c3268e6f09a2180c0658e670e4a469c241883b1cca0f4c3e392a4a5bb09640f692dd1b954e9e1d082a505d136269be8d88a74b13242668dd1234e373a9d1c1e503da035403186cb062e4c8470080e902be01dc384870b1096213439087390e2e4e7406082db1c8e38dc994937d05460a946cc802f01324e860cc8194a73b07b40f28e0102be03a40e78063273a36cc08481470a4239948d38e6701124e7e26480caa73b07b40f28e0101d2073c06e80d500c61b2c98f81171b32065404181990196132426184cd25f2399a9c9ce47062e371a936c1cf01a21b5436982d71bee49b4174463f85b6088c04387270ed6032c13785cd0c7e4e4a9b3c0e101d2038c6ed8d8b07824d9a9cdc6cb264d492e00a80cb24961bca3bfc7fd0efd36c633e867102ca057c6d88dc9022a01b40a8815303de0ce29ccc6cb1c264964719472984461ca41c78353272f1b8c3268df48e531e943d4883b0ffa1da4394826f272b032c2e684d12727193c901538fa71e37d28fec22923f94e460368152a71f0d4c721538d890639329c3c06d022a4e1a3dfc83b0f7d4e2e11482d4a71301b49c3c1e702a14e163d587cca70703d49be8e1f05ba389c9c0c3af05e14df604586cb05720a7a9b2d2bf01954d4e114824ea6a31c8c065524d86a6032c926817ea64703a40718df9264636429a2c10b0212377c12c8dc2a68738cc1a98e46a66f023c91c5325a6020ea292dc199033a4aac6cb51fd8d96023c15a82a09c8b056c9be4e1186460f32704d3531c11297e03180e314bd36a60ad8db094bf026403c8a55a5d61c6251ac10f028924461a982928f371b2c9bd4563810e0a4a0c9c79f0f1a064c2b1879a913709fc3ba88448ac7096404686d50cfa19c436981e524c6496c2b1833a90831a1c8fe423da3ce045c0e64193908208f470a878d04b208f44208dc10f36023436581e5032606dc6d4815b0f1a07949948e11146a28949928a5e90831e343cf879d049e096433e8671005e089c91783408f3b023436a86cb0036016c02b8195032e07940e64563868248e48bf82d4847b08f43cd438d86fa0e8a11ed33711361a1c8fe884110861ec411d878d04b202343cf81f303ca29548f39263005e3914994823d04860ea46089325078238ca11ec78d011a08ec0f2926323ce00bc72286cb266e226c34391fd107e214c3ce8063174a2f6c4888bb9047a0bdc1ac835d071a0e2c14a856300ea289244dd33704761e3412c808d0f3e1b2c3cd81e523ce498c0178a551856090c7228bb917da226c1a18bbc9c8b1b5436986cb05460b5a52ac67d0ce20cec9248e4491370df49a245638ef22134391856301951e6e3c6889b14aa1e6a38ec7290e3a032c26184c9099a4be47024a5583da037452a8e011c171b8c547c64d1c1929560f6815f25ba4cf23cdc78d113607b40e7879f1c161e6c1a183a104b229f451a8a8f26ca295499e85590dc62a149a18dd894ab1b2c52a868b270204249a8538181d229f4031879f062a051439c884b0eb61564100536594fa38042ac86e3150a4d0c706489b8f3e382c1d080630f1a023418a86cb0326479c0cc8107022e368c44d931d1b4e07849b28144a6ff214c3ce536580761ce4425872f02614c7603180e903a607f40a2931ba5161d7a44dce0b0f361e346d18a3511361b2c52a82591b7e03a46e3878d04b236fc04686cb032606643cf83a1266e19f433883af263a0d0499e8dc103aa0e2c11e8243247207f46e293650ec1368e36a808d0d96064c8f38117039a024c12c8da28f371e3412c808d0f3e1b5433e86710d960cec98881ed03260734049879b1b474c6c6d1937d82ca36fa3cdc67d0ce21e3412c879f067648ec19e922f005e09d436583790da2295451a82f706b21e6c42f883d26fa2a3c2fd86c2a6fb1a2c8fe4e0b8f1a09643cf867d0ce21b2c705833b26f707b41cd4e0b8f1a4d3412c8e0aa6f303441784e0b80e64d4c704937926ee382a9bcc15f26ee375a3c6c78d1bc94dd6035804f23d937c62908dea8f1b1e346d28df1260f01ac02791aa9be335a46f8932d1be21e346ac879f0cfa19c436593071b7a0cec1a183c11bb6057c52a8a8f146a4d4617b830f0f2a1ee442491fca60f37c43c68da5022a1e7c99b86d50cfa19c49ba83391bbe0f0413e8ddd00b604e40e480f526bd37c63cf8df126a24c1c9ba867d0ce20ce46f993778d7e0d329bac79f0652379a983d351260e))) (q (ReplayFast.packedGroup 6 0x1324266871b25f23962135c25b0c7e37946f383af04d518fe0e7815f01d2018c042810f146a4c7439c873f03320674425882304d61c24393876b24da18fc1d7925ea4db018c13e803d00ed497e6cb92ab1c2939ce1a9838e86ff1b2c1d0837f062a0e646eb4e45a4ea01f26ebc25b03e6375a707c0d50d96087411193309bef12b40584dd7827607c21bfc3a102be03a412d81cf01a2018c1bf826b1bbe021451a87390e7e212c41187150e4e4b840658df71c1e00f47108e2505d24e0c1528dd71b2137de12d8ddf010a0e8407480d11c424aac1748d91054a37c601c8dd684d7096c068826b05e23792135c1cf04d6057c0748063010a28d439c873f1096208c38487270ed64de46ca863f007209f403b4dd7833a02626d3ce4323fa3872135c15f01d2073c06880631b4e021451a87390e7e212c41187090e4e1dac135827d05e218fe0e780dd2732088c16d80cb04de4a6c2e686511ca50dfe1d081f304b61b540e4837f1b4e021436a81f304b60724031815f039e369c51a873d10761d2c087819924be18fa135c15f01d2073c06e80630e2201dc16d82e3000a00f49cc826b26fa17343288e429b4f057c074825b039e369c38882db1bca4df46f14da784b609f46d3463f82be096c0e780630c7e208c39f8a35029237b48d38df08c7f057c074870f0c7e2a3a6d3d36b1bc918fe39386d503e6096c0e480e9039e037406a80630d9600fc31f91a708fe1d9425380ad1ce239cc14f84c11c720b6c065463f807a18fc70d4a8f80c601e231fd3691c990dfe36a81f304b607240cc815f01d2073c06e80d500c6377c042810f146a1ce439e884b10761c243a581810a8a38b423f84a71c5200fc03c425b839e037406a867d0ce21b2c12c81ed03ca096c6eb837f0c7e0d049918e271bf24e549528e1f26520a8c152802f0066065424181991c5a022454793b31c424ec49be88231b221c6c04c4a8f82be4e5499181fd263a1d849a288231b561c6c98f80991b2118fe6eb81e501ba4cdc54792ad0c7d2a3e3688087010602246fd8d931c7a4bf43b285210b1a38fc2ba89ae8c7f4cdc1bf8dd703ca07b40e780630c7e38dc6fd80e902be369c0658725151e20ec00192949b4f4cdc06e82e50c9a390a547cdd703ca4cdc6fd815f01d20dfc0e780d101aa018c36587210e4a212c41d87150eb61cf40a293a1020e0e840ca8e3303320ba49dc82a5013118fe6eb81e503da09640e780d500c61b2c547863f1c8a057c70093a91b4e0b7401c811701960654390819910961c5404c82a5054e49bc6fb463f951e0dfc6eb81ed039e018c31f80032642051416e928c8c7f2a3c1bf8dd703da073c06e80d901aa018c365863f032a00bc01881070906051439f88230e4e1f2406582dd05be09d47338e6f0b9a17a49538e64951f038c547463f83ca49b431f81ed24da4ef40cc837f1bae07940e7806301961c84392884b10761d6c39e8149276e37f29dec2dd1c8d49b60cc81ed039e0374031926d151e4ee406582dd05be193473753bb8aea148465253b986fe375c0f281cf00c61c84392884b10761d6c39e8145029204249d493b78ab607fa9d4cd8d263e369a547c1730326079406e80e901d6381c6c68765151e3812936c199266e05cc0c981e5039e018c04980e314be0a9414582a701961c84425875b24da49be113879d049d1c5e2f4865086ff375c12d81e503da073c06e80d500c61b2c93793231c4e37e40af92e1272a4a9470f932905460a940178033032a120c0cc8e2d01120dfc4268717013236449be8e2086ff1c8c3ae80cb06fe07f2952c25b25c207b4713932302e6064c0e780dd00c6021c16e80cb0e4a20ec3e392a51c5a180c9cec64d1c614e5601c803b1b224c7c6d552a584b64b846eb80dd01aa018c8d38483254a38aa937c0dd24de4ab6268864d240549be99b8dd703da49bc3e187c70f92212c41d88230e2a1c9439f92ad1c6e4e7416f8e6f0e3a39b2956d26f0f8e20ec392933703ca073c03193951bf603a49568e4101121c7406593a385ca390a9cad26f0f8e20ec3928173032607940e780dd00c6021c16e80cb01d24ab4547c603151d4b7606e80d500c6386c8d384831c324a961e98521084949be95292ac84f7037406c80d51cce469c2418e6500660f4c290926f04f54ab699b83151bae07940f681cf01ba036406a80630d9609cc0178033032a120c0cc8e051cce38f4074815f010e0b74065872110961d6c1c081fca54b4cdc18a8dd702e6064c06c8063254a180c13c8e410b9a178c9538e3aa54b0c546eb80d900c609e42e692a7254a39f42f18e8ca54b17a438e8e7aa523173413a4dd784b207b46e5825b1b86375c371871d1bb1382e1d082f08e3b03742ef865084b74b740f28e0b04b618fe0748dfc84b7382c952825903da19f4338825b068205cc0c981e5039e0374031871d04fa391c6fe93990c7e208c39f876127624ecc9d0471da54a079412c81cf01ba035403186cb27520b843888e4502be369c98f81171b1a0654041819924561db43fe871ca4570354365920d04ce4ab46fd471180c61c443fe876d04ce003c002922a9c174e54705471180c61c443a09290a72b4e8c9d482e1254a07940e7806301d2038c6c6931f26fa369c6fd815b0212483491681449c174e8c9d482e1254a073c06e80631c16208c393876b04ce) (q (ReplayFast.packedGroup 6 0xc541395251890638f2923d2571b9148ae97587e0a40704ec9018e47243a1c74728520b8c4645b214cc2dd06a60044009818508de0a62901ce5102761c74714c6e31ca509ee03192b882a7073c0a980cb0e4a20ec3e38e6704f6469c18a8e651be3148496f4dcd82764cdc71b825b24fe037406a8063007a088400a829507a6180c9994da590764a526c4c15f26391db60af8a348dff1bfc73e84c71d05134639080ca84db1d94733413b81ba193409d425f86a632ba0a9c4c9099a399c8d38e64827704ec0f78153033f067c17182e51c4d067e71882e11cdd054e136813b03ce07bc12d81cf01aa018c36581531c6237d47068e6f2406021406587210e4a212c41d87090ed2067c72182a3043a08a470e827d24da099c0b583151cc23a249a78e8c833f096c6fa8085039e018c90180cb0e4621343bc874901ba034406a835304460a4c152920702fe060c00880030a8a3a0c8d3847f1cfa12149608da10eca4944743415384da04ec0f78153033e1db412f8d8909a209f49cc4d8983de1b8c70744d189a2073c031808503de1ca42e886e30b9a037406c80d50d96399471b82a3006610d23b6c13b03de096c3718de8833f054c12d819f1bc9054e268826d04b6073c06e80d500c6054c0c98ddf0eda49fc6f193170196180c8d384830e4a4b246f583d31076355e3e384268edb096c0e7806326fa47f46c58ddd010600e413e876b81961ce6390884b0e1201ea0a9c4d104da04ec0f381cf01b2035403186cb010a032c392883b0ed2067c39c8df91bf64eac151827d005e48ac18a81528e73134413681cf00c60214065819f0e42212c38a813b03de1b8c04280d50d9638dc14f937d054a37c46cc419f89a209b40e78063010a032c392883b0f8e1c8c42687d10ef21d24390884b0e2a04ec0f381ef01ba03540cf91a708fe120c24283d30e720f8c27087650ed6355c3b68d9b033a4be26abc0851c52364401f819d01351db603192a28ed7018c3b5473981aa037409d81ef03ce13440e78063010a032c391884d0e921de43e8819f09060f4c8d3872510761f1c39c876b9bf24a8c70147398276079c06a80dd03de13440e78063010a032c391884d0e921de43e8819f08fe1214390884b0fba1b8c734857509cd067e04284d1039e1b2c12e86e31c4e383c6ad8e670a8a180c65a829508ea11dc1aa86df033d0976365825d1c0109b609d81e703de096c36580e901c603ac6ed8e011c1a37f46c68e0726fa1d946fd825d9c0a0d4c3018545196904ee09d825b039e035403186cb1b7a370c042825d274a09b46e282a3006608a46e0827d2616376417187390e52038c6c48dc68e73037406c85cd0ba210d46e74729a41609a2136c13b01ba491c09d8dc305b64e9412e825b1b7a02146ab81cf00c61b2c1368dd10a8a180c65a86df0dc60d546e592cf1b7e03a40658723109a1d243bc87d1052a11d423b819f8c4600441ee83df22da067c0c0426d81ba035403191a708fe120c6e7848507a60f8c2e88dcd007e109c135c7c310961eec1fc425d81aa1b2c10e82230546371209dc67d0ce204ec12e826b0ed636941bc83410e524a6c1bc813b04b607c4087831705c2037406a80630d961ce41a9876d04da099c2e6821d0ca20a8c9d7476d839e1db43fe87410296156c2b0837f040e31d294dc25b129703749cb4729862e0b8412d81cf01ba018c13e929b1bb6379c6f28ddd078247f49b3894b0e52378a94dc27d062e0b840e780dd00c6021494d8dfd26be4eac1118353071e1e943d3883b10461da4322826f0c8e383294dc27d062e1ce41a9939924be0f041bf81790ab22af41028c58a4bf38d48fe8e148e731b2c39c8c489b4b09746d28e011caa391c1e0925ea4df180c71b4da58276097496780d11bfe4e046fe476b8ed60e8412e813b01a2497c9678da4a4bf03441788e469cbb1afc1a3483390a620cc337476b84d604ec33e867106f20d043b54df786fa2cea6ebc22306a60a941494da585e237f23b5c31727660df439cc6cb0ac2311a386c381188d18fe1c093b284d70374135939c86ff1b2c62b8389192509ae12e8df902764b3c12fc6e31c4d09761bf8dd704ba097c1358315247a3892135c25f06fe375c12e92e125b24a8412d8ddf02be03a40e780dd00c628d498e873f033a208c6c8872726fa032c70f82df2739097e6eb837f1c4209760af80e904b6073c06e80d500c609ac31f87390ebe1d8441d88230dee1c3439e87270ed601dc12f825d1bca021408780cb002a13241e9938c8ed7057c07481cf01ba018c00080030072051c3b5825f0196148426184c925ae39323b5c15f01d201f6031807c8e7318fc135815f01d2073c031820103fa06643b587390e7e212c41187090e4e369403b8037007200fc2ba80d101aa36547248df71c9d3696074825b039e018c12f8de5010a15d40658e4f25364c64729476b839e03a40af81fd0332080472e825b00c61dac6ee855b028e041c0848da52467016c09c4e5d8c7e057c074825b039e018c93687090e1a212c41d87390ebe08046f2876b839e043c2ad81468c7f09ac18a815f01d2096c0e78063247a379c087863f1c2a49b4384870d109620ec39c875f028e0804290851b0aea395c72e843f1cb518fe12d8de7010a057c07481cf01ba035403191fd24b638d40fe923305b61d8406588230986) (ReplayFast.packedGroup 6 0x38ca0bac0630d96381471e80e9011e48e40a9c2a31c5a08a41708e1b019609f401e87388277037412d815301c603ac09d8d8b1bde1d9432692c8827704ec956815301c603ac06e924725ae05dc0f486cb1cd632d496886e302e94b4695686cb1cd603740a980eb0c9a05dc0f38dd91d0e328c28d855b1d1216046574e6b827603740a980eb248e193495680e325ae05dc0f481e706a6372c7378e670c064d149688e6aa68b05dc0f4815301d6491c09d83531cd210fc732413b81ba04ec326817703d24cdc933524782ee07a40f3815301d6038c09d93370d964c2c9569267268a0d4c65a8ca326be180c9239202a6bf14846ec53459b9639bc7348d990a421d940ba8d1aa55b4c2c0bb81e902a603ac071826d248e151490152478dc6482e6d087651d0d480e3718e8284db39a46cc854504d909766c98e3f0a8a1d9471e417782a603a409d8dfd02ee495c6ff417782a603a40718d8d01d6381c3b2813b266e37ec985825d1c19054e09d825b01ba054c0bb8deb234e1c5c964417782a6096c09d933724fe073c06e806302ee480c0f381e9240a4ab40658723109a1d243bc87d126d21c5c905818126be491a905d369234e499c9b09345021e06141a983551ab6399c30192a508ea004c1ee83df0aa61b7c9058294a6c337649b08e6ea6d3373c71d8e6526c3043c1a98184a6bf06040c1810f06a6372a9a2cdcb1ba20a64952520382764cdc9a2930b01ba054c90286f505be480c92b8e34a68b4c2c09d920302a64ab40bb825b266e49fc0e7806301964d1492b81ef0dea4d849af8dff234e096c09d933724fe073c03180cb0e4621343e8872110961c240bb8dc902be4d9c9528e58a6cf018c0038078a6c3054c72b535f82764cdc71a53458e4621343e887790e9249fc0e7934503060604008926706a6399473791a7254a399a9a2c1cf01a203540cc9267240e1b8c7328e01234e066c0ce8e671b663664301805508ea121405852079c1a39bc9038353054a06140078292a4cf4ebc71b472b8e56032a0bbc15302ee07a493353038a8a374294bc545240148d63718e7ca40b481416e82df1cca1c5c7375205a66e38dc71d871725450a5e951936682ef05dc09d933702a6373412d929703e24c0c37a82df255a49fc0e78545240a469c70282971ba148160a9825b02764cdc93f81cf1c06373c14bc15f246905de0bc819904b604ec99b927f2406054c95681cf00c6373494b81f126061bd416f80cb0e4a20ec39e87c70e4621343bc854502ee469c7028dd1033606746db8d9d25564814152829682ef05dc0e78e031b9e15849505303a40604ec12d81f124ae054c06e87171cad4ab606e92aca52f054c0f79267a616382c2a286e32401382e73291a70a8a399a6e6c54525f9054e12d813b266e49fc0e78063261613340a98df51bc64d1416f80ca82eb180c733415382ea054c3658e0b196a3734985825b260607c2705c1751b9a1334985825b02764cdc93f81cf00c607c437a8e0b01960b7c94b9247821e3712705ce0b02ea499a705c1751b9a13349858177252e4d7a0bacdcd1c164c2c09d933703d238dc73781751b96148473386030a8a346a0a9c1531b9a1334985825b02764cdc93f81cf00c64da492380cb03e24d8437a52479b9a382c901825b02764cdc93f81cf0e4621343a48181021e491c6e5536982a63734266930b04b604ec99b927f039e018c0be9267252e032a9b3ce3705be39ba94bc13b266e096c0e780dd01aa018c0f886f505be37ec6e285210a8a4a8471e873f0906208c1e987c90849499e392883b0e7a1c84425875b1b9a480c09d825b039e018c36581f124ae37fc94b815f03fa499c51a52979b9a133409d80dd01b203542a2929b1ba1373670584cd2616096c09d933724fe073c03181ef1c6e39bc16f80cb0e4621343e88175252e399a0bac25b02764cdc93f84cd039e018c705930b1cde38dc16f80cb01ba036406a929a82a7382c985825b02764cdc93f806302f205d46e681e703d2372c71b8e6f0a420b7c68d860302a537369858dcd0dea07bc09d933726be4d8616f8dc50a42190c68d535f9b9a07bc901813b24ae133412d933724fe073c03180cb0e4a20ec39e8dff1b9214849504dcd8332382c266930b2406096c09d933724fe073c0318e371cde380416f819b033a032c6d98d990e464aac902884d1c2e0a9437987791b994d3e93f92dd030a043c9b052dd8dc64e3a14bc25b02764cdc93f8293052e088470e860325b94d16266930b0276037406c80d525924a6e94d8482a66737ec0cd8daca663056c03c5329890a139a991c15b028d4a86031815f028d382e09d933726164ebc98592a12592096c09d933724fe13340e780632546032c391884d0ef20d4c7058293054a4c8a705d30b25424b241a9825b02764cdc93f84cd039e018c95180cb0e4e208c3d3920301a2036410e9337254609cc18a8e0b071d4c8e90192f981a20bb2970c06301961c9c41187a70e4a20ec3e38723109a1de41ea84270b9a09d413c821d062a0a4c9d3838ea5b314846e852c982764cdc12d92c183264ae698b8df4a54b180c23b52a385ba4e8a950c4cd2616096c09d933724fe073c06e80d901aa018c24192a31c860b9495052a3899a096c09d933724fe073c06c806305ba4a86065929b8e4a20ec3e383d30066018c9488426a52b)))) (q (q (ReplayFast.packedGroup 6 0x49426e0c7c50f8e213441d87d10e4a11c4065848d05b61f366cc937d1c6d054e260842109c2021409d806303b6054c0cf84df01961c84391884b109a1f743a48df91b824d3c06d80d702a21f34018856924154d3e06d817502764ee26e0c08503b6018c0658723109a1d2406b817502e61b2c9a7935f23fa0a8c2908dc1043a37346e14df98e4a20ec3e38723109a1d24390884b0fba1c240ed80d301ae13040ba80850276018c212842907a6001c008848100f206140c0848506a606642738da70ad207dc2e882131bf1054e0ed80db01ae1304042813b00c61b2c0a993c101960b741708e1f0a420a8c6e1802f02a11f3606980db0cfa19c40aa821907820ce20a9c4db03b6035c260808500c61b2c9e180cb05ba0b840a98e1f07b64df414f84251b220a943e6848d26da4e0a9e1c0630e461c94426883b0e921f1c9db8424a783136c26087230e4a213441d87490f8e4edc70d8e6aa77f036c9dcc1512667076c06b80850d9600bc0838115054606140c0835326654ede0ed8175010a00441ed818506a6054a9d9c64d1cdd4ec60659287028d4ea60b986cb03a24b4c70093a7866a0e7a9d2c0f527294e8e0488482a74348ec06f539d9c0a36246e8539785c638829cac06f01bd4d166cf937d1c7d4ca6721937d1b413876048848307c6009c23f86d325a2387406f523981a60bb26e6c0630ba209f43944da78e4a20ec3b48e43011e48e47188379033e04ec03186cb1b4e09f410f82a304ce00940178315062e053c6ec46f9862e1c42136c26d1cee12fc98c8e7884db131c26093191cfd09761708e2082a74c640a9425b862e4b7a0bac17502764d1412e825b1b9a4ca407480e301d609b437c921ca65309740ba934504b63734994921d1c8d4ca60ba93b5010a077412e934504b6373473782df00c6032c392883b0f8e1c8442587dd02764b449ca9328a71f18bc972c09100c64b92994ce6924ae396a972ce6b08520f4c2ab920ba652120212dd3450276482c12d80e901c603ac1369281a71e1be696892491c0d096e12e8175241639bc16f9345234e4ed40ee808500c6032c3908725109620ec3ee92e51c961da43e380910df24a04269848307a618d412d52e582ea4ed404281dd04ba482c73782df00c6032c392883b0ed21f1c390884b0fba4d148d3813b25a24b949cad1a702761b2c37c8e6507360ebc72b52e5a50239e2968c0911b1d4a0616f813b00c61b2c7178e69044617441cf831504dd482e0ba934504ba37360ee80850dc6373270ec0f5097537366e680e301d6482a6e6c2dd276a018c06587210e4a212c41d87dd0f8e394c8d38e7d01224ed409d86f91d0e363e269810319574b4424146f980c602442b08559084a139c1e98485090109769a28175276a0774042813b0d96387473786f9266e373471b839f0736487412e8315066a0e849248dc51bf6043c2908d8925be05e43218caa8df31be40ba8e1d1cde4d1409d86cb04ba363c0cf82e3073638841d78e249b1f024436582a3006612042428229053e0a9433891a70cf217d49da81dd010a018c065872110961c549c18d8f015a18c431a928102f22c5a737c6f51cdd1be670e9345234e05d49da81dd010a018c7218e1f1c6e0b8c12e86f90e7a04ec365839f062a49cc6e292e51c694e3e6ab87651c9d38769a2817504ba38749c6d337275d0976048813b0d96038407180eb04ba0a8c01280df09a6393c9be8d9e9c3b05d41bc819f268a4ed40ee808500c6032c390884b0e2a1b8c70e5383807202726c7cd911b36363c92ac5d104fa09ea70ec091010a1b2c721829f05460a940198229090238742429255007a02746d0534582ea15149a28e82a5af03a496b536b81a60bc29a2c13b0d961b8c733839b252339641d78e4ca4a312fc03183db084d39ae03184269c3717343244d5781c6365212dc0631aad05d698c864d1c3605d42a286d10d96137426d8e771cce39ac98185210ab23294928858c82eb4c64964817505ba4dac2a281dd1c36021403193031cfe043c07584c301961c8439187251096213441d87dd0e921de43e3817f0c9a39fc26180eb01ae036c06984dd1cee4a4412d829282eb15140ee8085268a05d404884db004e120a9b5d31900da386c0ba82dd2592193404285451cfe03ac0ee80630986032c392883b0f8e1c8c42687790e921c8442587dd00da04ec06b80d309ba39dc948829304b605fc0838150a523018c10e80130446109c9488e2c84b7066436982a504b602bc05a80590965096e73f84c31b3a025c2ac84e682eb15140ee8085268a4ab497e825b02e94d1673f84c302a54b4601380de9c374b2470d854525a205f40bc813b0d964c0c733839f07360c541d08d8925af3814928d2371cb1386e2a286cb06a6386c0128021004e036c1519250a5a301b470d85451cd64b2626d864c9cd7399c9728e589c3715140bd80850d960d4c7358dcd011e48e4151821d04524ab473b8e1b09aa1932956c6cb248f023c151803309b6120a70dc0631cee39fc7168e1b09ba03ac26182e104fa19442e687289cd70d4c0bd81752632096a39cc09101bd096e2668545010a04ec36981530122136c23f848307c612ec0bbc0f301bd054e03186cb1c7a39fc047923901d6054a0bad319099a1514042813b0da605d404884db08fe120c01983e309761b2c06f82a301ea) (q (ReplayFast.packedGroup 6 0x38563188cb49b23054c09d8e1503b607646c88dca9c2b054c99b8d5d052e35740a98175010a04ec03180cb0e4a20ec3e38e151cde39846c8cd911ca939866e585211c5f346c31e84289c2b021403180cb09c2108426f80d301ae054c03793ab06a64b843718e7507c610342404d9180de0ca4139802f02ad35760a9933702ea021403186cb09b613740ee8d911cca357471d8e7706a60b7465a80cb0c0218143708723109a1d243bc87d10306061414c8db19cc211c26c8c08500c636c40658d911c2a0b7472a4e1582a64cdc6c88e34939f138436881f30aea16344e74db189b606926c8c4db01a6054c99b808500c636440d280cb22fa380416e8dfa9b2313840a9933702ea021403186d103e616340d280cb0aea273e3658caf1a6e0a441c58e36834b386c392883b0f8e1c8c426874924a239ac9db8e6682a7173c0a986cb02760e6c1d7923b02ea06946c889cf1c5e040c968864d01be38b437a808f13ae180c70f49cf82a605d40d28d910c9a1bd4365813b07360ebc91d89cf1cae396c8d381031cb2037c04789d70c0638d24e7cd91034a054c365813b07360ebc91d81750cf219c4210864d0dea17d42e88e5b139e040c06f4d91834a054c1bc8d91276506960ee81a502a61b2c09d839b075e36c472b84d51cb506960a981a50dea36466eb84e124921b442c68d909baf04ec365839b075e49246ff4d9182ea15d46c84db1834a054c37a86cb02760e6c1d78e250276054c365839f062a0e6c1d783a12492021403182e30ba2032c6eb872104fa212c6ff8e150eb636c492d81fc834b04ec0a986cb07360ebc26b81a51cb5375e94280ca834b054c0ee84dd0d9604ec1cd83af1cae054c365813b07360ebc0d28e249b2f0b6c90641a582a6136c365813b07360ebc04281a505b6386c72c83db24a21b2c09d839b075e05d404287c5109a1f44238848d1c6a4df46cb41a582761b2c1cf831500c6032c392883b0f8e1da470d8e6b002609ba0a9c153034a39a408181750276375c3268e6f1d12399403891a7240f399c90380dea46b154c8b65207811e49bc4eb4e899cde389c33c867108424db26ebc153034a39a471381750cf219c426a84d7270639920d2c1a50b9f4c249da41a59bae193474481db010a018c0a98dd70c9a067c06581a508421b8c2e74da7820611fa2e7c1db010a018c0658723109a1f443bc874902ea1b2c7438da72402040c1a98223053211c44b981830526121404b8199054a02d46d041a5833e054c0ba86790ce217d491a934f0e4621343bc874903b605d404286cb1ac23a1c6d3810306a6088c65a8183030a0a4c65986e1240e042c0898111054a185c2e7916d1b76069493e8da09baf054c6eb819f27714f063718e86a7731b8c0ed808500c6032c391884d0fa21de43a481750d9635847438da709a6480c1a98299196a060c0c284710c0218143708e618aa6044c088916c9baf036c0ed815302ea021409d80630cfa19c426d84d709ba39fc7178e7905c2032c3918725109a20ec3a487c71c364a9c6e993bf22fe0ce40aa4d9b909a1f4223fc08f01bd108e048847e82a705d4042806302a6108c2618dd71cca07748d38e670c9a067c73780cb0e4621343e88d9b2415375e211864d033e02140ed806301961c8c426874903b605d404293ab06a6060c0cc86e30276097c6eb8e60a7571b8c6d34dd781fe375a92fc0ff0425108e0a98175010a018c06b84bd0846356c73281dd234e1374733819f1cde032c39087231096213438a87490ef21f4490580070022004c1ee83df030a497c71b83550c060a5423a86df0c4612248b6525f8d964df414f8d99054a123404e520ba54a11c471b848d26fa36626cdd1a71cce0f5c731843b1cd9108e0a9806302ea108c25e808503b6067c0658d9b1d1139c6391884d0ef21d240ed80852402369c14c8e709d131b8c7184d9b9b361b8c738c723109a1f443a481db097a034c06b8175010a48046d3847106a61214243848d030639d46d0819900b202c26cdc723109a1d24390884b0e12076c0698175010a04ec0318007002201e403d8185030209f41a9819924be369c6cd8dd7878208426cdc4e10da216349d581f71b2318c469b442383b612f406b80850d96136c26e8e771c560b8406587210e46212c42687150e921de43e8842308e2001c14c8e3b26fa0a7c6cd82a50139108e17080d301ae02142428487091a39c46cd937d00b238ec6eb80b282a705d433c86710842054c32685f50846389c9a78e6e8847054c326819f0982021409d806303b6032c392883b0f8e482c21180ff1b2232ae0488caa9b231c9441d87c70e4621343e88421098205d404293b91cd63a2496685d108e24a942468e1f26fa3642744c4c102ea4ee4391884d0fa20214741851908e23a242438e8d08a239d29dcc3db2405108e03184c108421934392883b0f8e482c391884d0fa21d24390884b0e12076c33886790bea097c211809109060f4c31a8e6a88471384368858d098210840ba8085084639ac966862f08ed097e27086d10b1a05d43658e0d1b4e15d412f442382ea0214031800700220f6c2118079030238140fb8d34a4171084212842907a60f6c9d192cd1d05054e21081750cf219c40a98e2703ba482c9c1ce6f26db17d49a7c5d10c623502905c4c102ea021403184db1cce0f6c6e08df99c36) (ReplayFast.packedGroup 6 0x38c0759344946b022425e807500c6032c392883b0f8e05d46f78e1b04b24a9c6e947c380ea04ec3658deb06aa38ea31fc07502761b2c6ef83551c3d0dfe03a813b0d9637b471e8355a53e065a0bace1b0227018c04486fd24a101d609d81750226038407480eb00ea0d546ab8dfd1c9e022c3e184d7246e4e821aac075022603a46eb407586fe28d46af813b02ea044c075837f0c7e4b441aa8e6f1cce180c5c381750226357c1bf83551cde03ac09d863f25a2399c301807514f937fe7138e6f0cf219c42fa8e650ba235026d8c82f1ac31ee43db83a886ab1b2c0ba83551abf0dfc51a811301c61f3408980e306fe1b8c994463fa78239a21bfd31906fd122e93087c486ff044c07580e302ea1b2c7278e69268a0d561a98b53022605d43658075149d069631f837e8227069408981751c9e122c1aa87c38f86392c2208e508f8748747108e530daa19e433886d30d9610842e885f51a8232cc5c2827d27320a1c301828f1c9a2f643b282d48917044c51a83558226069498c8e4e834b130c0d2425f86a60c5c62441a5834a044c12f8355243a484472587c3010a018c710848b03ba032a245c13b00c61b2c3918725109a20ec3e88769091638cc04782a3073e4e6410e831504fa099a245d1a71c9a05d404292a507ae392421d8e5086ab044c51a825f834a044c72584dd0c99069608981750cf219c421081a504be487490885f5269e388212fc113146a0696326811302ea069499b825f243a1b2c9a18e151ca5097e0ee84db034a4cdc08981750276018c365825f073e0c5419a83550916173c68d82911945122e042806301961c9441d87c70e7a38bc24592d88b9f14846e34355884238f46e283db24e614843a193850849097e26d8113010a018c1aa81a5266e097a0d2c1dd022606943e180850276018c36580cb0b9e1c9441d87691abe0e7c908831525ee38826afc1a5022628d67148e468f87067c9cb92108b9f044c0d280851c424e6492a8e52834b077408985cf034a1db616d8e20834b04ec36581a50736136c948848b810a018c24580ca8b9f1b2c26d80d7022638cc151802f01b6044c09d80631c4239349cc83db007a09f403d870910961f0c212852102a2371a0d2c4db0226391c089808500c609740d24355a77a06960d280ca84bf38cc089c5cf0225054e25e84c1098a12fc90087171c3a39da089c1dd04be054c99b806f02ea02140b9813b00c61b54365811306aa49241cd839f07420c5419a8a350c9a1bd46af82df01961c9441d873d0eda040c96880df0116275c0e48603116e38140ce8d9c9abf04ec71f8dfb1b8a040c0af810f01be4c74045819d1b2528d604280630c860f7c16f80cb0e4a20ec39e876d09aa37fa3b6c0631c0e1db46e943558226097c0a9933700de05d409d8a350c9a357c1aa92669abf39a4737810325a2481a1aac6cb06a928d61ef86e31cd2135473243df87be3a1c26a8e7c8c8738fc26a8e3a87bf135c26e8e78822705d409d86cb02260e7c18a83df0c9a190a1efc11302a604ec365839f066a0c54924825f266e05d41ef86438dea190c089815302761b2c1cf833504be4cdc0ba808500c6374c6e292d105be37440658e611b361c8a321c085021e148468d864325bd0f7e04286d109ae163471f8dd31aba043c2908d1b05224b7a089c25f02a64cdc0ba80850276018c089864d052e032c391884d0fa20f7c042806302a64cdc12f81130c9a0a5c065806f02ea04ec36593ab06ab0d4c4b986e301be040c743411384be054c99b8175010a04ec0318355052e032c391884d0fa2044c1efce371cd239bc9688e611ccd044e042806301961c8c42687d10ef21d24069825f02a601bc0ba86cb27560d4c65a92e1030a060c37186e11cea004400781130222358474391770526480c30b8605246a11c21aac0850d96136c26b8e7f1cd2357c71f83db05ba0d4c0658cb50e46180430286e1109a1d243e881851b62060a12fc1dd04be054c09d86cb073e0cd418a925724920de41ef9337146a4eca12fc08500c60f7c0a98e71240a032c391884d0fa24cdc0ba86cb1cae097c1aa4e7187be054c99b806f02ea02140318e57052e032c391884d0fa2097c71b8e6f1cc2399c048929a84bf0f7c0a9933700de05d40b9813b0d96097c07f80df25ba25ca12fc6e304bd395e1ef864c88eb12344cc43df82a64cdc09d86cb07be0de4924839f24ae4ea418a833508ea395c51a86f49bff373c3b68e02946b02140318e3505be032c392883b0e7a372451a815f1bfd395e26e8e568dbf4c6c100447587be054c09d86cb073e0cd41bc92492752495c99b86df08ea1bd2730c3db254938be212801107b6052c6e8447582ea0214031847505be032c392883b0f8e4a2471746df87be054c09d86cb073e0cd427092490da216341bc93a9266e05d4042806308ea1b7c0658d5d052237e669b8d918ab6346a6aec6cb195e356e2ad8ca28dbf136c1ef815302761b2c1cf833506f249249d480630e4a20ec39e848b1c0a37440af810f0a42051a245c72510761f1c6fc447589c21b442c68dfb1b8a15d42908d1487bf07746c88153266e357414b8175010a018c36580cb0e4621343e88e6106ab356c71b8e651cde469c7338603241632d423a83dd07be0d5436f8489091645b2730c153266e357414b808500c6032c6c886e31ce1))) (q (ReplayFast.packedGroup 6 0x26da2e7ce4d2726371c2e7808925bd36262a1853d22d9355e09d80e9253a355a241cdc31b7236aa04fc64d00f2137472580790d96035c09d8153032e00bc15187c3022e09640f184d701b6120c13a85cd0bbe027a3e1d3bd1c65027e04f8e848c8700ec998448380f2135c7278e4d097a01e412e81e309ae381a0a9c0751bc901e603a81930276018c365815300f237a499e8e6f011a065c9908031022e36cc0ad8643010e0b7c3018e67090612f4269846f03c24d52321cdd700f3054c03c813b0e7e137e36a86cb1b3d0f7e03a92c080f3054c03a8193027601e40f184df266e4a8c3e183df0c86180c6d08e7709aa39fa3e1c0db02a64cdc3e182590d96035c09d8197005e041c9208199097a19f43388273062a0cec6c492d108de374c71f8521010e4b7a6c4c0d300ea064c8bf82f1074236746c48603273936266ec8d891c1936766e28d891bf51f0e03a8193027637bc6fa92d1262d137e03a807903c6035c0a9819302761b2c0cf84df07be1f0c12c8197005e041c08b82a30c86180c6ce8da1a34e4b4473c4d9d9c3a11bc26a8e768f8737bc26a8dea89bf054c03c813b09be4b449e044df80ea078c0a9819f01ae064c09d86cb09be09640cb802f020e045c1518e1d01d2038c9d787c30c0638149318d9c89bf12f406b807503261b2c6fa8ddf1bda4c5c04491fd26fa0a8c6ee8d8b043a038c6e64079897a036c06b81530276018c36580eb00f2078c71593372546368412c8197005e041c08b827509be11ac8d392fd1b9e36d4043815b019636961398725062a369226fd33700ea13840c984df0bc6390474686031d0138ae03c81e302a6067c07584bd01ae04ec03186cb1b4209640cb802f020e045c1518e1d08d6469c97e8e2b1b9e36d4043831702b64a0a70ec4bd00ea064c0318e1d010e032c392883b0e7a38bc3018e2d1ba2096c6db4e2f80c637646dd825b1c61387625e80d700c601cc1bf8e1f1b8a022418b80cb250e4bca6d0c0eb097a035c03a819300c61b2c6f58df5234e4c5c6f691fd26fa0a7c0448ddd1b160a94065803d091a4afc04e409f81d612f406b806302260dfc6e88db7010e00ec0ad935480f319f433881530e7e096404f80db0d96035c09d8197005e09d4139833b0b9a0a8c95180eb097a018c0f19267010e032c3908725109620ec38487c7084e001c8bf8da300f1357e0ef8dd91ba228d63018dc484b70c5c978409f84b219c421086790bea1b2c06b813b032e00bc15192a3020e00c4920819901d6138425e80750326018c0f184df0902121412d9267010e032c390884b0e2a1f7427385690aea3574147809f071618bc3e1ce0d24c636821c5c55b1a31096e95180eb00ea064c031838b0f86021c06587210e4a212c41d87dd0f8e139c9c785571bb2096c71847c39c86174470f438ba54603ac03193af010e0e2a39fc0750dc637d21c5c0cb0e421c94425883b0fba1f1c972415380ea04ec36a86cb263211bc0a98de9011a49040cb8023022e28d403a933d1bd21b2c046813b032e045c6d9815b2642018c25e84db09ba399c73283db1c39054e0a9864c82eb1b4c046808b0122362c25b84751bd9054e0a9931908de01d409d86cb01ae12f426d81e30f8605d46f78e7f04b2065c0448dd3020e1484651838b0e7d1f0e03a81e309ba12f406d80d7263211bc09d80630d961f0c6f5808705ba09640cb80cb1b9e041c08b87251b6a20ec0ad873d028a392418b8e2a82eb01d40f184db097a035c0a9931908de04ec365817506fe37b404382dd04b2065c6e881070a42328c39fc38925bd05d66af933703c612f406d80d7263211bc09d80630d9605d412c8197005e041c08b82750b9a494408987c905ba208c6e28dad0e7e36e6290932282eb357c99b807503c612f498c846f1bc60b740ba4d5f80ea078c26d84bd01ae4c64237813b0d9636e4716837f1bda0b840438d5e9b73078c25e80d702761b2c6dc8197005e0a8c71782dd1ca30b8470f4e2fa632381e23781749b7301d40f184bd263211bc6ef82e102e9054e98c846f00ea04ec36a86cb02a637a40469241032e008c08b8a3500ea4cf46f486cb011a04ec0cb81171b66056c990819300c612f426d84dd1cce38bc7324d9f811a49040cb8023022e28d672880de82a74c6423781530c9911be03a813b01d2038c0758e071b3e498c6f7415380ea078c26e84db097a036c06b815305ba021c98c813b00c61b2c065872510761cf42378e49146a37bc12c81971ba6041c08b8521264636e2724c0750276018c3658deb04b2065c6e7802f020e045c6da815b252a051251ac0750276018c36581751bda09640cb8dd1020e045c29093231b6d11be0a9808705ba078c25e806301961c8c42686f309ba136c06b931908de392451a8e7e88df021c03a81930276018c3658deb1c5639dc0cb822308de041c08b8015007636d2724c07503c6136c25e80d702761b2c0ba8ded1c5a357e12c81971ba2041c31fc3171be1054e98c807502761b543658d5f0c7e4cdc71f8de302a602349208197022e39249ca8e5181ea03fc0e64e4980ea378c12c8dc50d96023409d8197022e36b40ad803b0326018c26d84dd06fe1f0c717c46f1c3b148403c84251c2b494c3844dd780ea04ec3658de91c6e0d5604683548c7f19346af80d709b6137431f87c306fe078c1708a349abf) (q (ReplayFast.packedGroup 6 0x1b4c12f80fb01be022c25b837f1cce382c73484751b310dfe3658353128e25cc4be896b260611b418b8e2c813f4c6433e86710682027c93f92af0c9a12f41bf8e671c4e39946e58e6907b614842a28c691caa2dd4131842b1b8245fc145437f8c9a4c64365835306fe0f7c98185451c5a39dc18b8521188d0f7e36581a51892328c1e08a4f028637221bfc4bd0da216346ae93030a8a043c7168e7706fe18fa12fc67d0ce20d0403a86cb1ade359c6bb917b04bd054e98c867d0ce20d0403a86d31ae238dc71e8e1f1b8a01ac07d831702a6137406f808b12c2254c148c4b708da25320a9cdc51c7614842a28c6880f3054c03c86f509060f7c0a980790dea0a4421084830e42399c7058e6f0c061cfe2218e010da2163473485751a6d1c8637a86e308424a5c22186438da2190a148c48300da1c84148846f88de4622148c06d0cfa19c414847218ce219e42fa848301f601b436587211cce389c7328e6f1d121744301873d998605e458b8735a43201fa390d20309bf1b8c368854509be116c321c58d0c863a1a37ad2b90f19190e36583530dc632bc2ba8e0c89bf1b8c746448380ea1b2c6bb8d7d1b0a0d4c301917b19690a461e0833902ab0a440a7407982aa01e2237d21923d90f7e03681510523006c8f6415581fe01b433e867102aa45f419c4079a632027c1488def1bb603b403c864c8523193498c8153013e01e4145829106ff39fc0768e0485230d4c368858d0a8a3572145ce6901da380212dc0751ad603b46bf4153a4ce01d46b880fb00da054c06f802902a1054e71e93191c7e12fc70f806700ea35c404f927f09ba054c06580e71b26064e026923082a738f471d83db1bc6151425f80751ae249fc391884d0fa211c4243848d1c72364c0299230813f027c16e82db1c4d027e7288e3680f3137495784bd24fe032c39187250e4e213441d88230e921da43d38079013e4daa09dc5451cb1027e069806d00ea027c18a813b02a635a209dc0d300da01d409d8d7702a701fc00d814e8277034c0368075029e006c999807f22f5027e1d084dd255e04ec739809f1bbd04ee26e92af1c4e027e1118e1b04dd01e6391884d0e9238dc71e8de30a8a4efa03ac09f00f2054c09d86cb073e0cd403a81e11b8d054e12d80792492054a04fc193013d067e4118734832701e412c92cf02a7096403a81e103ae36fa03ac07900ea064c0a9819f259248720cfc07900ea064c0a9813b0d960e7c19a831507360e8499b809124921c849208197033e137c0cc810709b6367416f86f4832701e409d80e901d64a0203ac07900ea064c09d86cb0c864cdc1cd839f07420c5419a828b08de4b5c241808d2482065c6ab8199020e492498c8d9d0c061bd2145c0790c8604ec365839f066a0c8c1cd93370daa1b441bf83df24824c440cc829107a2498c6e380c100ea064c6d78e331b2a00ec0ad828b14bd0a4636583df011a04ec0cb81072482066403c9311073e0c541cd83a100ea064c36a86d12492368c6ce81cd05be0a4414586f5149e286498c80ad0b1a292c98a8a5087bf01e403a819307be378c1488de524924c643268def1bb636f436886cb09ba16349dd8dea86ff01e4321813b0d960e7c191839b00de018c36a86d10e42023492081972622041c0cf83d10412037c25e873d0196021c044837e8e7b01e409d86cb073e0c8c18a80630e4a20ec39e873f1b52051239fc07902761b2c1cf832300ea4cea0cfc6cb011a04ec0cb8107005e49040cc8079073e0cd418a839b07424cdc03780632492137c6d18d9d01a612f404392430196067c6df472180f2190c09d86cb073e0c8c03a8de68c8701e433e867102a6120c12c8d570c671e6c9cd83af0679120e074807900ea4d8c6ed415380f204ec33e86710d96054c1cd839f07420c5412d808d04b249040cb92cf067a06640178107075e0a8c3b68d9c84b71b2c03c813b073601d49968de482a7054c03c80750326096c31986f484b74c240a9c09f0d96023409d8197020e00bc920819904b201e4031839b073e4b3c15183a1062a368c6ce808701961c84392884b10761d6c39e81fd028a36fa04fc15300f201d409d867d0ce21b2c1cd839f075e4ce419e407980f2027c723419f80c6369204fc079013e4b24714409f80ea064c04f819f266e0f7c12c8d5f013e067c99b83df0d96023409d8197022e01e46ab82592546018c12d8dd11b6e38f401d815b010e120c9da80ca8907018c904425b813e067c99b83df0d96023409d8197022e01e46ab82592546018c044939f00ea064c99b8a3500c61c84425870904b6180c3218dac84b71c84425870900c6190c6dd419f83c601e42419299013e067c03c815309920224365808d0276065c08b81071aae096403180cb0e4a20ec39e80631b8e36bc12d8e208907027c03c80750326120c99b83df04b2355c6af92a307be1b2c046813b032e045c083825908421bfc03a819300c61cfc04480cb0e4a20ec39e8a351b3e180c9af93231b75367e0318db91b5928d651a8dd88e7f018c71e8dd11b6e021c0ad85212761173e7268e330c06394a241c1e3013e067c03c873f011a09646ab86cb0276065c083811708421bfc0318d9f01961c9441d873d0906027c03c819f0e7e0964365808d0276065c0838d5708421bfc2e74d9f8ce2108433c85f501123a0c6e892cd0a42) (ReplayFast.packedGroup 6 0x2340f281970036008c07f926302e61e7c12c813b00fe069603a8d74827703fc1e0807f034a01d43698d6f1afa359c6b8831708da180c09d8d85263212da04fc079013e01d41ef8d76813f01e404f83dfa35a0a66027808d0daa1b2c8ff414f839a490209dc3df18a5032e1239168813f096404680751ade35f46b58d6705c2075418b81530112019c03a86cb263235fc12d84bf01961c9441d87691c3609bc10e8223054635c203cc079266e027c37a86490bbe37ca04fc13b00f2027c7238075084235da09dc09f00f201bc393814f053211bc33e8671067604ec0d2429981f219c4368807f243208541a6853b0d820a2e22d8586829f027c39380f90e4201e499b86e10f86076c93f806f0daa1b441d083c900fe007400d828b029e1cd418a8e730f521ff43a782991c991cd603786790ce21b441a482770bf61b0422385ea8533076c2a286e326c1053e03781e70652053a145c72700f201bc04f80f90da21b8436a83c900fe47d400e86d3266e0a4c16883a10e420d4c3e181db24fe1c5c13a82730516173418a83291ce61e943d487a710761ff441187c70e9e1df472681db053213242a2842726d11c9e37081748e4701d48bd472180f24cdc71986e1813e01e499b806f0daa1b4c07f87230e421b8407f82ec8e4703fc30082f088431c8c02684208e4703fc99b86d50da61c9c390c06f00a247b2300c075078235d22e7c5df0c91108607f927a813f108404f8e468843027c7268079013e1084300938d02ea4cdc22c85ce8dff089c12a45cf8da20d4c2c585cf265d18fe25f84cb1d0d180603c809f266e10843008e3288434c6403c8717013e076c99b87c324fe38cc390863f0e461c94426883b0e921de43e382990c924cdc38b87210b9a177c21084271cf5108626384bf1cf10a2e365806911a225e447d82451c3109b603a8d82813f01e499b927f00de01d40ee809f1aee399c71b8e0101f613242a2826d1cde0a5c30189d10842399473087d1109a1c8c06580e5242a3662136c4c900ea35dc07d8e01266e01bc98c87171cd20a2c73289cf00d20f6c0658723109a1f4423884871cc6014c03f409f80f2027c37f826c8e4f0b5c176409f80f24cdc98c86ff013d1c86368858d0d9601a471d8e791c060d4c2ba89748e2f137438b46ff8daa097407d933700de1b4c17686e1a42a0b5a12ec0512359027e03a809f1ae101e603c8de504ba01e472343df86fa0f7a26fc075043635ca12ec07904ba38a214fd28f2619097636986d500f2097404786cb053e0a8c11482d9004a007403a92311ae5097698580791c9a01e412e84df1c660d4c08080750daa1b4c365867b1ae615144b9829305a2384c5da82a71b2a0134059845923a5190e39380ca89bf01e40ba86050daa072471983530d9637f46ca819d0a8a2b4a12ec25d00f2388212ec07902ea097426f804d23051816026806b2461137e36984b71c660d4c6ca8e4f0d9612342a28c9a852701448c1425d80f205d412e84df01e2019c0ed80851c660d4c111863f0e4621343a4877905260a9495e86050332060c0bf810f260518fe72784bf019603b46fe460581e201ac36a92bd038e04540a844df8da21b5403c83cd0da612dc0e486d50da60b5436886cb0b1a38cc1a9854515a6326c6578c93176a025c0fc8d8c82eb01d46b9409f86a6137a03cc079013e252c6f4409f80ea05d404f8d77089239b2300c5450dc6190a26fc6d10b1a01d4365917b1afe35ac2ba8cae87bf1b2c6288c4908da31120bac08500f20374957864d0dfe027c7338e271cde399470783db0ba205d46e5810f07be180c71b87cd23fa385c02180150de621343e292a687bf037432685451bfd05d671380dd0c9a39bc73285d10ce219e42fa86d503ce38042a28dff0c0638dc3e6937d033a0724583409f80f2027c06e864d2405027e04f807901ba193406880d901aa1b2c0ba826d24ce0a44151409f80f2037432680d50d96079c13684df07be499a03cc09f00ea01e46bb44838c5e322a23ac10309aa037a03cc079011e1b2c1efc3df0545027e04f86cb00f2023c151826d07bf03ec1bf426d80ea054e3718d84813f1b2c03c808f054601d432680d3013e0dfc6b4409f80f2193426e80d30d96023c1518075013e0dfc6bb409f810a027c98c8079011e1b2c14f82a526fa47f4957826d02a6193406986cb011e0dfc151415380ea054c6be437f804a0a4600e807e82a701d46b78d7f1ada358c1708043091a039c9b2809c80f301e404fc1dd03c637a203cc07500f2027c37a8153052201c41bf8d771cce39bc3018e5507be108603a8d770842382c39f43df81f60f0439a821086ff480c1a9867d0ce20d04365837f0a8a32d451a8603062e38c21bfc3530d961514624429182a6027c37a867100ea19e436585f5052235dc7338e271cca39bc03580fb0ba2180c39e8dfe852319c404f86790bea054c37a867d00f20d043658353052238b46e88e83259a0c5c627429182a6027c37a807902e9097e55d8381159905d61a9867d0ce20d0412f84df0a8a0f7a0a9d267013f19f43388079068201d43699319013e1e346f48ded1ad2377c6f18dbd1bde01ac07d831702a6137406f808b052205d20a9cddf1b7a0c5c3c686050c0235643658deb0a42311c63486e106a2362204fc07902a6027c038842109ba4c6433e86710682))))) (q (q (q (ReplayFast.packedGroup 6 0x18a425c4d71813235c40ff4da583be0c5c0a2491185b6088c488409d81ce011424b809c9b4703fc6ce92a89b4307bc0a84d9f82060bb26ced27d0592364a6cccd9902b605a481b4d999f32058c7e943eb87da0fac3424d97810e0b749264d95875e36226c9c3c5077e1b726c6d18303ce006c0a84d8b843e49b491382669b13040c1784d85898613426c1c06d03de037a6c0c02f027135fe1dd86dc9afb00e424b8a8f14ab295404d4d7ba4e249126bac39b073a0dc46ba4d798a921fe26bbc3b526e535d6180919e9ae70f542124d71a5961d726b7d22b09cd35b697681fe9ad70bdc1ab4d69892e026a6b3c30d1acb47546b1c7af0745357e2bd81fe9abb17740cb4015828e465c00a4d5981a20e6a165c2cd05961b726abd2db109d0ece1d9834c99870ecc36e4c8b800e1092629c7bd090a0fea628c7bd07f92ed6290814a962f1344922419f833e00521f0c3e1032d2b36012824e95770d3c1cb4a5fa316095a525d2eb00f528d6028821a94330f5421342d383d20842167c2d30db60b3a4e7c6190fcd25e620786252376170a4bac727151d25ae0f792e8929b16fc128494b81ee12b4059491181324dc414a48fb8e321ccc09848d18d9e0f9e3db83a487cb0f9c1f2868490bf01dc91487d090b70c643cb878a90b3152c3f34857809e086a42ac115269205423bec11502a110860af87d0867f01540de8420866f0cdc33b833e8e534ac4213438f8efa4eb41c7464580ce1ca2280c2e30c8913fe27f85008227131c08946f180d21bc2429c1d324f121460438910909b03ac273484b81123982421c06925ed20ee26492a69073020c52f483180b6468223ac07108e920b60e992a090471304735476785b61d9a40ec05b049d01ee031807a80ef018c03b45b18d1216c22d9c6890b6505fe042817e84cf019c133409d8106027214ac087052906060428180830b02140c2442780d2109a04cc083013111ce0448472884b01a4212442b80d210aa214c0690851060e042818284df019c137426980ce09a20a5c0650295051e0328146829301940a4414580ca0512238c08908e1026e041809a86231a2c188430f8d160c3a189c68b06250c36345830c88ef022423b46af8d0e1aba359c6870d6516d634485b48b5b1a242d645af8d1216ba409c06d251d1d4e42187529013210c409479990861e623b9c8430ee5200e42188088fcf214c418478390a61e0a37bc83b0ded1f3e41d87e68e6720ec39944d190961342377c84b0ddd1ee642587ce8f6f1ee43db47a38f721e8a3cac7b90f291e263dc87888eb31ee43ac4801900620023fac8030fe91f6e40187da8eaf200c3ab40ef905a03ba40bc82d103920564168814901720b4405472d90be1cb2407c85f102d1ffe42f880e8f571eac3ff47eb8f561faa3f1c7ab0fc51f063d587c08df7208c37d47fb90461fea3f4c8230fd11d8641187608de7213437947bd909a1ef2367c85b0d9d20de42c86ce9063214436747fd90ae1b3a3fcc8550d9d19be41c866e8fef20dc337472d906219ba2aac7f70aa91bee3fc855481df1cb407740158df6005237bc6f700291bce37980148ddf1bbc00a47d780ce365a3e8c10f00ca499237ac1d10de91f36345932a8f8f1a8c8ef47c380b646a205bc08b016d02ce04580b284e701bc139447d812211f2240c091090109de037827684eb01bc13a427980de09e2151c08f05450a76047829c8543023c15043658d960d920abc06d02ad02c604580b0815f022c05740b5811602d20a8c06d02a10dae365836a86cf1b2c1b343638d960d8a0c8c08d0321063e046818e832b02340ca413b88d604ea03ac07525cd1ea603791488f4f01d46c247a580ea36023cdc0751afd1e1e03a8d7c8ef301d46bd476d80ea35e23b4c0751ae11d3e03a8d6e8e9301d46b6474780ea35aa39fc0751acd1cf603a8d648e6b01d46b4473180ea35da393c70b109a1cc409847258c4a1b7214fc06d053d1c860b581fe8deb0214085819b02fd1b863c88633905a1e1a210c0f3011602c40578211084218a41b982d088df084c1e78210886b079c974442181e6022c05880af0426084431482cb22f10f7e31482d082ab01b40f38154879f1bac1e3c37322bd0a7e02691ec852318a4259419780e210d20c9c3cf0db20f1a09dc0790cfa19c409d82590c65053e2ad8bc8827701e409d923b029e03ec0c9808f05220f7a0c9c14f00f204ec0c9819724921e3436a81c901f648ec947930d25c5064e03c923b0325065e36a8079249207240a780fb027648ec36886d3032e376c37a8d8b263212dc6f7858d0aea123414f8aec85331eac3eb41978a8a01e409d923b029e03ec36a924903921b4c3658e35251e4c34569828f154e097416b414f834a04ee03c86cb075e4de41cd409f90961d1a03fc023005e09ca03cc09f00f20234365807f03ca065c011801b23da05d203fc09f00f205d409d829900d61b5403f923101a2053a09dc1172692479a04fc09f00de01e412c808d0cfa19c4365813b03ca065c017827322fe0cea09dc09f00f204ec03a8d77053201bc8d5415385ae03d4178413b813e01bc03c813b01f60a6403f413b813e01d40a985cf04d9027e03c808d0d96027c0f28197005e04ec1efc6cb054504ee3658079011a027c0f281970036008c07f82590cfa19c41a08075027601fc6bb413b8d96) (q (ReplayFast.packedGroup 6 0x41261878ff98f2a21243564fe38c1e1b727edc5530a9a26627ecc6270db93e5e30888b29f2314d42874f898b5e3b3640587909d930bd4759c12d061d268617a830e91170dd4045808d111524fe30b897c90ff1a1c8f6891d12b221fc99a87950d9e15244a9493b912204b4499492f9f4e067478f49278d2a1a444af4921906a1f32470c83f23aa1f32398c731069123761478d5691771a54459c68726b922a606a8091073e01e2445c20d039121c630b89a08e634844048801900561ba4139887106ea48741e083b1041a01e444588a91242232c398824f11ee22cc122893b127e0a3c36e893701ae03340478625124e13dc27190ec9167023c45d473187620f041ba808f11661cc2454c09106ea48741d88079041a0f04374808b011a1a2c36e81cb0c1e049c45488b31202241c48493350a9220d2459c0190056485431382549153183c17a868b003200ac152824f061e1e443ca91bf101622a445986ce917b11b430348bba09222ec1a9909e9177425c7fc8317211d22ce048808f0a9225dc4708243209227942a0828f213122a6307868b11ba271c12187f90a9e266431289cb13ae22862ca85ae9117251c48e89590d160bdc43f830f0f2a024403c86dd12a6183c913487f8116023409381ca90e300ac13986e924223e24450887110fe04b448e48718052006409c80cd04361ba406a88a910f6220c438889102f2222c49788b3117a22ec29b8213241924be43880cd0032086c015808d1fb63acc131827d112e3f647f185f704a922f606680190436023445988bb0a36414245dc31704fa4c12459c08b011a3b247488317034e3b341d88ec6915304b449088cb126605e44548143125d22a60468fdb04c61f1c49e48a18052006409c802b04e622b443588a9114214e445981431c061f1c45d8255117a091c1318ff69f1300a400c81392422023c0468f89115a22bc43588a905f60c3c3c5879711660bec91d4f898052006409c802b04e648447c88f892462220a7c4cf910052006409c9211011602347cb896f02863e241e08f929f2f3e440148019027248da7c8c029003204e4066821b2422022c047808d128e21fc48e8f9105ee0c3c3c987571f2e15344a94f97a4823e5c0fb815f12b214dc756524182c23e5e0d8817912a53e467c88f8907623e5a91dc6a102863e4418d4f899f123c640ce8f8aa46f4844015827324620bec047808d246e0c3c3c592351f22050c18b89ab02f23e8a7c8cf9106a63e2291bc08d126624bc0bc81431f1148d617d879725b60d640bc89ab0fdb1a843f6523185f6023443d8891061e05e43c58f891f464b6c18b8358a44f1524367521d811602340e45049811a412290ac3750116023c04682cf07820722908c0d50052055a2ebc5d70d094836045808d20863e8c0d38f4a9bc31ff438186549aaf023c046835d1bc2355a905c617051e0d743049209902e1e82903c82b0ff948163fe880b0b59480e40b8608a4030e244a951ff85aa033417851fd803200ac12a51f59bae18228d5c795235547b630b8960a1ef0bdc8c6505b811e023482d90f706a644528efc0cd05d946ee3438dc6a357212435751a98dfa10928d0c22f04e945f69148144a2f7016405951798c2e0a3c42792db06ad08d611a82370d09452606884f6a107040c27b4fd58ba210a27e9c10f1cad3f1604484c909a13a2602a8e889f3f058c0a44f998ae215d48414e8981ea0ae40594e8783da0d840c74e858d2e1b92741c1e9076a0e5a740c6191c6139fe2ca91689cfb16d473dd1670d5d39e62ca85b29cef12342438f2a9ceb37243044e738cae39c638188449b6736cc2124e6d9b3239b40ad8169207a180c8084e6d9cda058c7c886031f3d39b67e286031fa939ae79981631e3139a608080f31e61399e2a2847082ff0764087817e9ccb200441b4e63809204c2730c109021e3c6a72cc6f30e15395e03293b09cab017c2df82549ca7017c01a4e518b46393e35386849c9b0b9c1b98629014a0b52725c5c90c4a189c05b4e4983d604740ab4e4783a64a340a44e4383da0d841cb4e4186c20a8271fc6091c7b0de414383629c770b2471cc0f5016538de8df87b08e630b4416a829303720b2c39a876906a61cc271ac39106020d8a719c0ad039938c62c985ae9c5f1754716c7ff100938ae37486dc9c5318c43724e27881a145a710c619109d387e33f85c29c3b16b470dc8031035386634587fc9c2f1ff4381865a9c2b20843c491469c2703dc0594e0f85ea1e541864e0d83e6162a705c83f1081372e3098dca8c171844305435b86fa0d6a703c84126821a1c702c61b0ff1380e20985169c031bac2c34dff85ea0e0418d49cd8ffa205c30649b7939a15844db460b8c62182a6fec20d07951f6640787d89bf70fd42874df38b4200d26f7c40f097537a63de87de893b138c30d849c9bcf04dc28a4de58b42167c01a4dc58aa237126eec6ad1bb74c041d2420b8416081406f4dd986de1b726ebc8170ff9374e1bc83a49ba34b6c1ae4dcf86da1b726e6c2f706b9372e04480871b8537269a0881a9b8f4d6c3564dc5810a020c0fc81b29b8716543064dc186c24c9a0bbc08b02ed36fe00d824e8fef175440a87f69b7b01640584dbb80b609526dcc4271c2a01ea6dbc0650a4220ec8cc814a9b6b00fc2138db39c2a2a3a6d7c04d016136b626b864a9b53) (ReplayFast.packedGroup 6 0x1f249599197257600240a351458b2a184c2d750f58b3a1712876c5930b5917ce8ea83128bdf17cc33985ee91f7069c47d50e9a4e20512872c629015a12ea7e9c1d91fa527a648a8941049227a2763c83f1d4347541864e919d223a8c7478e93833a3a82748ce911d2606847634e91834e066c74850e3849218842da48fb91f6026a864c78f266936e600980051b7121ee310887aa13f3f6412a4d6785ea359a6dac3d51b694266123908ea12f09f477b508f9d024206766830ca0b70f541fc50559ffa3b8c0af9062a0a705a47da50519d7605747545009a012057c835504b80de01b4035904b1d7205a47c7504b80de01ac0b1815d1d4d3fde0b18ff6a05f1c2c3de83f8a01f1a8c8ee495592aa277c13188dea00f3c040b08ebc9fbb056475e4fab9f56057c0b28f949f573eac0ad8fea9fb709bc916814a9bb31b2c6ec4fa587463d8e3db88669c670ddc7194f43862e420279fc0cf05e138d61b683cc9c3b090c123890a9b9f09f484e4d578c4e172a525c017004a09524f8c21b003a09ca4f6c70f0f924d9c21246f18de209a24f2c67f0d0608e24ebc30113970dbc1b249b183d605424d5c21f12f70b8c134497389ce292c3f047d38f7e1f4a4b7c5e323ed259e06e80d30431258615d82ec92bf034c327495b87c611f24acc23304e5254e1b886dc830b15140c2495180ca078499f494787620ef41b1493f87e21a1249ec01d027124ee16d826e926f14342334933883e016c2e449278392073408b91e492431ff440b86068fe7205c3f9491d901e1e2a489c1510681243e1b68e349213242447182431271242612482451191241e03782750056037a482c83f100e16b23a2c745036524063658dce91f31bac8ce48f78a72474a478c66b062123762ca85ac919f233c40585af0cca19ac35791d70621233e3c888450622232e33386ae918b07a423f48bf904e196a45bc6db0392071c02a80b290ff167443f457f8dae12ec2bf850e915f186431885951c3a181a456c6311cf21654402880f0c0d21de317859b0c0d192e1bb8629015a0b52202c405082e00d2154c3810749035e02c80b6812b0aa439880d701aa025446788e7073e19441c486352231025643b864b12be02544ad88ad1d02091c48e48ad90ee192c04a895b0c32257c45688a9900e225e4138656812b0254374837311523f6235ac68b1241192e90887310c96225c15480d5011e02344dc8143201e3f741a9839f2035192e131873110ee22bc06b864b055221dc0158273242203540168197073e22dc35a8389200e43a487190e50c5e14744de48b7811e0234864905306a6439a457c6e90a721b1243bc2a9012a0dcc39880d70116023c43b85ff0c4e192c16b823b005609cc45789f112ce23c44fa82630c5e4382457c9270d5e20fc42291d50eea1f3448e893d228a232a43bc73110ee239c06b88eb0c9618bc89748778e62035c048808f10ee43e4891864b13da180c89748778e62035c325802b04e621dc89788ad8c5e258243bc26321bd0aa64a3887712fa184415488bb130515060938310812b02542a08983128e1a5435788770d0e240449f935a9107104c232487790ee25dc44588af0a9a25ca43bc54912e5150604a82a9855215044b742a98a6e1cc4374896f128e484406b86c50d4625ec328897d0c7a409c0a18882812b1cc415488770dd6025445685370d8a244c06b80d50d46243c328839f0c7a0e2488c48ad8e62222c06a808f115a22fc147839f071243ca456c731115a05e445b828f0ac226f245bc08f011a4152456c731240222b414789d6915b0354047839f21e5224629b86c4812b21dc154809513b6246430e888b118a0bec0bc854d11ba27d243fc5f90b8521ee12285b490ef15044d5855913611ac63588f43090e3cfa358c48d092240ba2a0c5610ab6271a1c3c02b04e50aa61548953070e2562154c73112a6222c45681790a8223e204ac73110ee025435882a9115a254c0bc8541811e023482a828f12c10aa6908873110ee025435886950a8221ec154861d1266024404588911fb612e41fa841910fe272a448c6870d9e1e5449d933485531a1c045808f005602342a6817905f641547a78fdd05521b3c3d18359062e09cc827487b90ee025490887310d62150417d868701160064046860f10f615340bc86cf1aae3d3c7ee87a3054e0d648258317261e413a43dc73110ee02543588541138e224429a887b20b614a44d5487b86f226ac91a883d22a1150645b86950e6221ec3438091011e023445f828f0d5e415487a883f0a821f9a43fc2491cf921c6277858e90d7454c37246b19116256417d888b06ea022c04681cb024e24dc99a878b25b62794147838906ad025643b809510fe1a1c43888b710d61524358883f0fce21ee30b88be90e31a1c045808d06ea072c09388f70a9221c436787e70f2a20fc358933510f521c6048808b0c1e188c828887091ef1a1c4488933211e1ac243fc569115a0dd443f4095812a254c1c3c55712a10256908873110ee1a542a886870122022c040808f011a18743f3883f0d621ab429289bd05f61544147917920aa403c7b190f5070e0e1404a84c91fa522967d58fa5033a3c9a43bc8f90e624844483808d10ee23dc45281791fba050c48248f78d0e022c04683751116072c48481270d6223dc847c83f23aa4cd2828c40d0971))) (q (ReplayFast.packedGroup 6 0x347a9ffc66706194ff6019829ca7f707e49a153f981e602ba48ec91d06194fde2908f2ca7eb20fc09685f2a7e70c0448783910d4a0d0c55b8338a7e31ffc41e53ef85ea1a7c39653aba3aa20649d5830e9be7172c2e2841d1be54fb67668312a7d73e949b453e986024f9e353833ca7cb024c15953b78492453e9db914e92a71b2c4a953e3956e4b0a9f0c1f307514f7e71e86e4a7bb1a4435753db84924f6617a830c927f0fbc49f4bc38c262f0a5cec6170c2a2e72707ce0f0d9d4f5e3ca8310a7ab0db4180839106c94f4e9e986210c3e2f129e9cbe70c4634325e1c6170c2a2f0a9e8c05701614f3e0fc88d0a79b0e04468534387024d0a9e5c0f701614f2611d830ca78f19cc2e153c589a611f2482c61f12094f0e3458dc6a7831b2c1808e5088bf117c02984669d8f3b1c42043e787ce219a9dfc2f509f645b29dec301072a0d8a9ddc5950c264ee68c785aea76f0bd476349218b2a184c49053b58942134c287850327454ece1e0821b03494ec606993a2989b4cd418782f518994ebe0fc81f515014eb699686aca75719ac30653a981224534287851107c64e9e09a8034a3af475c35953a1a746134c25d52dba5b62b8a9cfc0dd07394e762ad8d16a737155c69453998836379a9cbc3731c554e4e08b8138a71f1a1c3448c40a6bf03749af4dcd82e637329c6c61924b54e0e093830ea6fb0bd4188536389e2037a013c02726c54db637386dca64b4c943564dc38c26370a9b4c69b07021b929b3c12702e6072a9b2c18903914d8e06d93a2a38f0fc49d14d6ba38e35aa87bc68b21ed4b6699a91d7108127364e6865f0cc218343f98546939b213c4e691c525b14d8611b82290b894d7e151803327454a76348929d1bd54d76207887ea6b70cec9aac1eb023a06429a7c38117f54d1676386b2a6871e3c4d0533d8fce1fe441f91bf241a1aba998c5f70b3a4cc299dc5611a4548de2fb9236a673206499bc8270ca94cce2ca9256a6631a8c2f5532f8f160c32996c5f3107d4cae2b08d20a65318f48f953279c6e0ea2991c59501954c863098ce2a63b007c12a531b804a0a8a98cc2e705b14c5e6e691c70f994c5611485c8a62313bc29d8586a61f454c973530d8c6247ca985c05f09754c2620884baa40348048a753038f2a268297ec60b0c62205c43286e4a5ef1074979c24d0b914bc68df830ea5cf18d474252e583ca037a723c0651c8d4b8e30c86cea5c31a3c4594dd78c1618446eb52db83ee29726e4cdc90c154a8e34492a2a58308bc15152ad83ca085a951c6130b2a27326a9c6191aa5496e9ad86b292e703ac4b94d7181ca35c26cbc1db1b2d2a8e0748aa28dfb133437e52318d2e48c24f6c0eb13d922b630988ac919f1864467472181d21c826dbc1e11b6d044e0758112a4af1864960525580ce495a0c2c1dd03093f562678fd49ad3039c6b44d7d81ce35f2428c2dd10a1212e263884a90870b7c421483b80d220ea8abc68722ad48fe11892a2a303017c92d4d7b897e35ea73cc04124a937d63098e789bdb07bc9d349b1823a26c26f5c61110ed378e07d82ec9bbf1b9c8c049b7810a02246f691a71bd6021c6f193371bbe4ab46fa86790ce226da0cac6cb032a00c491f80dd274607b403c51e780d601c48f38778a50f176494350a389520b0485192db01654b761f18514a5b7007414e46f18ba21bc296cc6690a8d4b5e04280871b99428e069829d006611f277ad0a304fa3bd24dbc5d10bea26da968c1270a294b3e4dd855713a94b3629a85868b1b08342c65163a2c60aba961c30106714b0612385aea57f1b5c95ec50f0cea1b1295cc6310ca94ac629a86d709de161a957c80f0c154aa612286211c614a9e122862105030a0471888070ee14a96017801b04a94a8e1908276a543089c13b529f8c3216b294ecdc90d5939c632d8e710d6548a6341833c9b4748a4547433f9b460cfa05ac0f701694a6e26d86508de336e4378493b844624ea87cd123225e180c87c52998c22186c30c8d0ca52f1a9c2ce85eaa52b03ec1785291a33e0ad48d8528f82464792946c21f05c2099a6d7c0f11b5d496e15a85bf0452094a8ecc54d23b143362d280349af70f5c2438470956f08bc14e4aaba4b64332551c1d902be35ec2104a9383ce03cc9544a9195222a4c551824715552a4e1218245156d2a465488a9f04922a4a944c6350dca218c3cc8809063219ac2ea4e2f8b263a0431a8e2ea50f19cc33c867f250b08cc13a426b892e011426083d5250a09ac6b95285892e011407385271bd30fe46f484e68dfb0214034851903ba1bf46b95281842623e4108527f8c3e16b2482c6910b262414357497b8ba225ea93dc0db0c9949e66bf834c9ccb39942be5273862a390a937c1270a2d49b633a86830681499e0f092658a42051a931c1c10db9496e13e90a0959b005c5665255834e495292bc08704461bca92ac0e50135493636092458cea144247dc04101ca23ea921c5c3248319fc28a51e781b60364036806b004e008c39f93a323ce148439189a8a4771acc7388654a46f16742e15235908a1aca3d5c5670f561d0a6bfc3c31afd48c631a85d2a44f1abc8eb830e935b14844d652159d9a16d2787c2db2585362e13e8d8a827704ec3c34e9d9e1e124474e52119ff24cd249ac24712694836333830ea40320fc8ea89a0a3db1ab4396883ca33b) (q (ReplayFast.packedGroup 6 0x3b1c2ac855b0d1633b42a7925b0a5629aa98ac20907993b1e177838b0d56189443b91b909721bb4270855913a61a3c9ae49d38152022c31289d3262a41747638c7aa70713e43369382a5ab156c667466985ea1a5496a438ba67619a4209838a8a0f19d428386c0871718c49068d39071633649f98c7528da0bd409386e91a2a1a64345830f0f1651bca38c5390a1d51be27c86750a121cb4360859b0bee34d2a36c5390a2d0e2ea33838b18e9519e68a869928ca0de4a31cfa50dc9244e1c8830112254e9e3c182b2a0bb19fc2d0859f274e1452334d05d08324cec308868b06e219a420c9458a2d7090c186505da6764834177905d0c221a2c1b894590cd31ff4427881722a64714a34863108da45ac9d58607050e0de4334836702e6456aa2cc54b28d1417634591b90c4a12e49fe84e110ee1844318905d03764f04692505da0ba37829fed1b10c91417629e853f20b94f0628b85150d72387a906c6112661375e236854b1bae1ff44278287102e454c9068362a75313e4287539990524d04357535d8d5e211438192b8a66318c4909ce73108146c6312935c90ef18944a9438ba6d20e047d242ef87160bbc1f7c559029d0e2e17791a7288a1a2c235861707de46c421184db26621564909854f0ffa205c43b838aa427156c67651b186e21b2c312841927321b742e186b9276a143c28b84bb037646c21f7d44505de484c30b868b07de1ff438192dd8c62195a1f7c0270a9e152496e84811a123184019801f07de0f8c34782f527521454291812720914b761b892dd28ce4eb62ad8d1ca5bb156c63452138c2e1a2c23592dd28ca0de496492130ffa213c40b93aca42715248d393310c2e11ac909838aa5bb4ff4180861706e21b2c23586ed0dba1894240803307de0a749e0836306f2484c2ac838a85df5174a2282ef27fa185ca3192dca7931a5435752dd8d16213c8e291530d9e1e543fe881706e211aca2c82f527924b729c1d3830a294f2617a862508324e649e485c8a8b3516463a5463a88a0bbc01383710d96518c7158625090200cc00f8539275151ae63a854b18c54b5611d92d4a8c751ac1219463170151aea2282ef27fa518c69c8c751a2a0bd418687951092454453b54638a96518ca34c56119dd518ea2282ef27fa0dc4a2d93991d8e34929fec90f28c64ff424054679d8e4e6633f9398a8c710643129315a62a243a177c2ef28bb2f546a6c56117950bbe1b8868b08d6185c17787fd109e205c8a991c51a9a3364a2cc6310c164eac303828706f219a41b381730a8d3536235868b0c2e0bbc3fe8817109e454c1b88d4d28b251749d54d4d8d161b3c3ca86cb0dda353436e82f50c4a4b761878481024e0fbc96e545988d65194906c3792755353634587fd102e1b2c23586ed0dba189424083ef07c648346a693c119090bbe30b83710d9611ac177945f28c65174a2c83a2a8c7469ca3194658d4a0c04a15c3712855518e235837907464b243d787ad266220648a98deb1a42518631886990dc9517e66c856119a151761c08c7528b7158463554598f5e1eb440c93ada2a64eae31886070cca1b921d3c3710f0a1ec48a382b3050e024c1b181cd06f207cc1d342ef804e11ac37686dd0c4a342421184810d1e034c26d8033003e0fbc1f1863101660bbc9d4851527563dcc2918127054e4eb2a2bc24327b14f0e34a93c2a8ab1f9ca29c7af0751514630e8beca8570d941b18189031650aa8d8c67f0d060fbc8d884810c4a17229f1c90f07224f8aa27c55b15fd513612493458d1e4d12a25c5510a9e2bcaa24c3e30901511e30d861d1789511699d85591b214cee99d8d36a8871ae42e154418c3a18645f34d678492359a9ccc4190a2a189401386810b420fc4a1193a3022e0374269939903214d164209169107e3a863358ea09cfb2f846a482490c3a233c0938e7d07ea4d1273ec2490c3a39f4871866721014d1628b85231a464d14349866b22d150fe02a80ae9d8f0bd4312935904763b1aa1ed32d0d6550ee2a7854919fd50e65ed855717a14e6e9cd8d3ca86f15442a48b08a86b07dc0d854338ab24e72a18c249048e2c829a1c12d03ea4d0a684d4310a96152468454319a72153c680542fa37e23c2a16cc7d07023382a15cab7122550a62538516a84f1a9c2d28684a84b09241238b289a4b15842ac8d249627509469c854d162550962a485511615306660c854b185d507633f867528394c260549308a73302449cc803507c612ec0dd8514a8470a748cf4ab5a8462ad42a68c2ea84715242a88ab2a5e31a1c9784cc9a84633242a58cd8a84715242a78cc6a843092458f541f8a922a6a570cadf0a922b829d5c6cd0a1e145429181270d5a4eac41f541d84e217d2906c6870ff246fc28785150a46049c90693c2a5a346fc401831125a216caa0dc3f51cf5506609389a0a5e34f0c3fc866725e1505e1218b8aa82b4fb46fa5413848a2cca968c3f525a13e267c48312a823504457a854f162550462a985511a11353643b8d4ca81f154c54e42a983f20aa2a06d40d1832154c55a540d8a9e1544557540b80be016c28a4e0f8d16383aa04c38122e9484e31e887724263a12a03c6cb06021a943425315a62a0a72380c7010d5d50161c08d669cf7184c73d88dca807091c6b3518fa31e237298ac5a126294ffe3ca93fea3db0bd48f654018ac2) (ReplayFast.packedGroup 6 0x201c99b52d1a752337a37dc631048e1bea70ad2d106e22f7468e86990c6230dc12494ab0dca0de41b182871c2a52da9d6c6990d3631ca9d4cbdb2882529c1248c349ec73d8c37251dd9b361f7a73fc6a30dce14ec8ee48718dce14ec4384e7da4423a0261dc37105de1b2c315936c87bb13cc27580de85df0f741778c3b1239353e54085291a3d1fce3f9915a98770f74a604b218a4a14ac53747d58a96341a1eec7d5275a2c841ee8d4f05de39f231ec54b0c792c8661d87d5275a184c2ca868f01962c8461d868f0faa09243098e7ea19b168c8664c3ba75a0f746928d38984b0fd49d447d58faa28c4a2c47d5a75a30eca2c93ad1746309434987d4a8b7101c28a5459a75a0f7461e53ad8ab24eb250ec52b0a4a2872a09c127277d4fae31093eaa8030a1c40c94b69b2336442d753ada75a51dc347941317b6184c2ca9400a82751dc1248621268a4eb2a00c0cb163d42068408df4a7e7452c2bcc57907514fae34482490ff2200c8df8313061a049c33594bf0a294eb62ac93aca77f0fd428b53ad87ba4eb22d9c3f5100616ca9c6c56119ad4dbe3c187ae9a9b18c46a652d18c42184c5f65235897e492a8f6d36f09cd45b63dc87149b23202c91a4d4d8c42228634492068fab184c3ea88a099931a548f64c2f8d124e32450c6ad22ce228248ed4011a650f766c882ef07ba2474699486b90d6209248ec3dd1b220bbca0047fb870218c49f543dd9b220f7499d45678c861fec2b347d58492504a37dc613115222821eec5950c261a246c8891d27e60f7437d8561179631ac6128cef04921a6c17a854b0ff24b448b646fb8b2a1a246178bd51a2a31d4124869905ea0c343c8878b10161cb46fa84f907ea51c21eec91d27e6364424283dd1a9a364448e93f30b2a1bec6358c2505ea092418687911016495c5bb46fb9b2224749f984850ac20f762ca86130d1206646178bd51a2a31d4124869905ea18c466486fb29921f5440d8607061a15943c5847107ba1cb2664c68929921fe248ecd9106e22474664830128ca0de49df94591b223324a2f8d910c62519a9dfc6130d12213c8a994cd0ac2375c6774cc99b223324a2e4e0f871634d2664cd910d12184c2ca891d199251d41248631299e516430986891c1e24842368c62999333249df491d9b22516ca328379298e517ca3994611a9a0924309863129561b9429e8667123a4eaaa30cfa528c1531ea2f86130d1245d2a30d461184951ce6178bd5299a092431894aaa8b71654344945f28b62e8c5ea8bcb175a18c427d9369298e218aa2dd4cf0c6251cc12494ab26d2516aa55c5950c26218443288070f0620643818df50566181ca558658a99f30bc63a94cb1acd4efe66c8cd1181a316434c93bea99b518468a54cb870231d2a5ecb6b0a962e029edc0a9039936461779433297a51dc9ed85491b2252f4a3b93db0a924fcc2ca855b179231a412482f5061a1e44405925716e9532617a8689298e4b4627c92d0a7b7156434486e91202183c3fc91bf27e6156c5e493db18d150861239420a98f0bd43508752a98b05cc0e34e6589c63992a5ec2ef288252f2a61c15b202d52f6a5e94c185de50caa5fc3f50b6552ae04983f508d652aaa5ec689297252fc2a4855b0ada346c3188659105e1edca5e54bf8fce1ebca5ecba5297715642ad8a6aa973156496a51418c624504a5bc5950c11450640d8817237e21948a0830ea96b18c430454b3848e52caa20c611288128261228a08a9674f6476688a0a9630924a57d081114136c66d8865aa95b52841d152a784c64a9aa55c4e10969480e3fe8595240552a68e58e37061d529e69e8bdb0b6a200c1d354a58b361a7c31794a384c617529e9c4db127e4e8a9b1c4e926c5423e12382f5211d2f0e5e193d287d70fac0cb53bb8d124eeaa50c7030f65527e0909390a93b040410c80dd09ed526e30e9498a3d311ac8f454998c6a484aa48c657104e5244412549789a6108aa4ac46b07ea12caa49d2230f89524640c91530715523ea3f948d80b2072aa45c63126d1522655b948786460d8aa42c39d06c9520e3ff8824a9034f641218b888ef7088437b877b0ac5510e2ce85c6974b07ec1d44b9d973a510c5d2547f838e072c07980b29c9f16747274e759cea1aba20ec625003e02a420e8e3ea5131a6c94451578c62455a8a0c6670dc9008604680212781422e8a08575211551f61848362a8f704d428a53e5a7ca12ea70fc50f0dae387a177c2ef28f351d4a3bc55b0ab2308aa3acc2f28e715846124a31a8e628c42948c24a8e714ac2928a2c928f251c0e6546f86e241741b2946d83d2071aa28c68724b5510e3118c1ea7fb153c2a48c16a7830d941b3808f0611289e513852717a54e86046808f06cd471606680d504324872184c307061200d28c6c68b231941760e381cb01e60862742c54f0a92318271fd3a1097118f642791c522b50bbe20982ee8717166c31e8e3f1d090bbe1c582ef0ab2274e308861d17b515be308945085df51b44e9838b05de156c3458d910c6233b42a784e31bc10bbe34582ef237213846c886310ab63784177862509724ff4054808b10ee15ac2b78d1d278226a493e905d28864232a36c5590715511e2fb86c69d8f1ba43e349d387160bbc1b886cb0d563b1c30786dd0dda15644e9935d8c22511a4e9c60f097218444e94ec78716)))) (q (q (ReplayFast.packedGroup 6 0x49eca7489e113ce53b44ef863500e201b41a189dd0bfa40fc4d6913a868753b44ef863529ee4b9c1bc834312aa24d4717434380de01b41a18336a9ef1864415c82b10c953b6038806f0bf617ba4f0d4ed13c2277aa7ac41329e7189c92085c893c32784a78c6350c22484aa77c61d242553b603780710bde17e44ee861929d953a6a74806f00e217bc2fc89dd0c3217ec4f394eda42618c44f054eb8d4e17d2a74c0cf05e2277c038806d0c6a44244d69018a99f104c43f4e2f8d2e38baa5bc0ad1b5151c63099470a71f184ca5b458d8dd6163297bc62925ed237630988dca6b318949ac52838c4e533a917c68b271d4676365922ea0a701949414db380ca46724bdc27d20a51ca62e8872912f527b601f8a8e905b057c4f69197105a00440018db2a9cf01448e75327a64e4cd2a72c6890fcd538e17380dea9c3152c3fc51d98a6a162a3aad1d90eaa4cd26edcddb0d5d537e17b94dd825a41227e7c6110c36344a780cfcf1e02056c81154db85460b5a98cc0a1263153661be94629aeb022c04884b8991f023404580cd01aa323a092c6750cee0492010c371011a023c06a8d7500414ff607880b298334ff460c54d78b3e102c2e154d5838a03440595249a49201e2a69d2610e1553461ba820d039928de1be8a368be31a9c2f852f186124bc401a54cf8b42092c2e25361a6c20a8aa66c1e523c9532606e842300f1531e01a818b2781530614782ac9fbb38341d24a27944e2f8a7d5cfab1daa3f74755546f85ee51ba9c6c243271952fe20585030a2952eea558caf0a963272a55c5490a9e326aa3ac6e3215951ce046808f233d519636c81cca1df0244a324f6fa1de3dbc15390a6a8df0df41ac423d8dba08f40e44d69808a35a2a33c1ed23c936fe0178dbea8cb0f8c01a4faf8902167c1f185c89d5b50ac7d78ead02be3e6a844c5730dc615c484454598212051aa15cedb1d8205947f84edb82b2056c76d4c4398862e9a14ac603052948be019802f23ca48bc06e93a300f1368619e8da10671505633f85c8a76f34949d6cd1d0ab634e23c7c78f0619061e0c381c703ce04926ffc69b1bfd3f4e2908fd2a7530df41d2538d874638dc3e64a0b86a6282a9a7d115261b1b8c89652f1826a062ca374ceb851e33aa968c6a722961a1292dccbf0ab632b26fbc62305652d3e4078608967b2d3c6fb8b3c84ff090c13f51f384861f328bdc33d22af04843424c43980e0a3c621514b8606452a5fdc06f17f5252e02c894aa2970c1401a4b4f87020e245a75141a29a00d409a8510a24302b425b50e38d060ce2386c37d0e1928b65178561145942cea5d8e1594ee15845364dcfa196373c7784d918d4a36426fac11902361a126e3c68f2759364618283389ad707a41cd4ceb8f9a0df46b54cc985ee0bd46254c8f8432071261ac8e11081307e1be92e698231bb41654bfb80da03641cd8336978b17cc413425784ae148c5fd48cfa2a638a242cd14b075213840f9858e8c1b0e048ab45b3a42a0c3212bc25705de14d417784ab8dd608342c5425784ae12ac3418c8f0a1e14442d98301081a2f0c0938c11119d16ce12b84ab0d06323c287840d17860fd434486b3107e201c2d688dd0cca16ca22fc46708be086a2d9cc351b8e307a255c2570d125104647860d0b66332425585170d660fd441f880711ba438c9688859178912ae09384ab119f233c9788249178a152c5ed4cc985de323c31e45b384ae323c30694410d66304441f8849276e47543db85b317620e041d14c118b2a1a243598d91107e092440388dd07ea143c27c8cc9175615845d4460d991e510412b86890c1a2fec2558c35183e152c92d44ab8d6620fc40388dd07ea12ac2874bfb85de18f620684ef0a2e161c36b84bb037a1622306c2570c1a2fec60886950d5a21243db934f07451836a20825706e247ca255c67528560de498643a7850e183212bd4751a62095c18084ab28ea5104647868906e218f4a128ceb0a2e0fd46fa880b10061ff4a32854b178e0e9c6664ceb86e251d4a2084ab04ae0c04344863d284a323c0938cea9baf19d42874ceb86020c4ca0a91d507ea1ebc287867528564e345f6c379074512aea3a84ab1a6116ce1248313061a049c33585170b660e9a255cc8f1c4e0bbca20947504ae0c0470a8bed191e049c67581bb0956474c281850b1c7d12ae36b84aa99d70dc41b2919f06f20a1c8a04bed8ac230b231ecc371bae308212bcc8f288251d4a398bed04ae1a0c17985110a1e33ac09383f528b250548c6854b2751095e1778371191e5104a3a947317da1a246759459284a18f41a3858904ae145c0e680f722f5095e8598127026e0c4c12b879500661b3c240853d224118f61b88205290a05cc0db851109f218f4a33547385de51cc2778588a94f140ca3bc4070a1d51cea39868323a551ce1b882ef040a51cca42547585de0dc4365936d0c564c463739310a8e706dc7134ceb985a158461b4c8f8a6a0bba5f6cc8f19d60e045f6460d88d618326b3c0d107392fb65f68c43191e359c67544ab895606dc2c553a9a7522f1aa38c5950c0d519e2b08cf6a71b4e34670546599c20e9c5ee44ab8a2e12ac2c353b798222ef49db8c5c9b8f152c6e354018d4e17b28f9c63123e61acc1bc883f28020d8aa30c63128bf39cc359545999c22f7463e942d1acd4ea61228b72a66f) (q (ReplayFast.packedGroup 6 0x7340c855c9875e3c9aae3c1571e3157162248f34ab873c949b995c187823c9aadfc5192b7b117479955bb81d601eaadcc3291e4d56de1918f26ab6b0c54721cf231c863c6aad9c45b1e6156c62ee8f348df33c6473586f8a0f746847914feb9c923c6a4a5c1cf25d1176e162894a8baf176c2eb4f4f86ee02840e64c5b874638dc8b548a59e9e2292627cc5b07020df46274ed5a0f63b540b18feaab5f31641c48c949f17058c0b4816b1f1528e61b78a389e773fec1538f3a9fa356bc7e884911e6156be24b84871e5d1f4e24387d2ab5b057c0a455ab83a614740a45597810e565aad4c7df1b3611caad3c3151085569626e8196ab47004421255a1a16a437c13e8f0294730da40f68362946f28dc51c4bf597ea2eb41248c7e9e873fcc7a1906cab3f0df41c08c4a9ccb10dc2e148378a9e39920d8c1f5106e1d5c0d8559d81160234a9e499b8a6a380a4ccd59d133615244cc559d8a96153c4e3559b8d560d32accc08b011e1b5c36c82d6ab2f0b74829547386da51caacac54b13b524863448920ab2718a48b84b4fa9820a3c5a78780a79f18444fa4fa18aa24f3a497c92f1f413d5e7ab904103423e9aac8c62711f1563e0fc9454ab1b18942078d749eb3023c046830106d13bbe0d08f589d273a4c7514e979dde3a5c1538ee0ab17033400c821aab1306740ff483b87023bea1b3c08f011a0db41b3448b9076122c0c2558785e20b3a6f9c6251be5561629c8e26a65b4cb442054ef8c6253baac1c6250b85490620c924126b1560630a85530fcd52ce30994b2aaff1b34aa648af915e32bc2a88ad2915f15342a48ad4896f12ec25b83f508d622ba570cae10aa2153466c557d91ee10342818e3eaaf71b2c65a543b8a9e154c56a47d5a8761f5469b52f38c4e107c979557985ae55de07a80b0aaeb16841259358a86f50dc588854d1a6d535e3138419015a4394a5b93b51c7e115ca6b55738c2246ea7b1c37d1ec64ea2187c2f902560c3aab8c5510fcd53a6a7493a8aadf186432b5167a2ce3a02ab6c61f268946ae34a91ab27b1505e5998c39048a2e8a5efd431282e2f7a935d26b16ed55ae335830caad3494c3f255678c324d12ab2d2210b59558e92987ba81e3119423380f12ac312b46de555f8b264812aaec0eb13d9542e114950aaab7186430d8cf0a31f184c8c74ddb8d2a376a078c0f701e2119aaacc04920b5555e353834086bb0bdc147835caaab091c61a54a38d3e528a88bd0df204a0c5c88b4e758b3618bc73a427fa6ae09fa2eac2f50d3e098c8b585d50fff1ffc3c55553848a4512197c127065d45ee19c833d03de45ec0a8432fa66a148c8eb42338d0a17d4119832eaaa30a6c1b4432f865e09caaa7c055016d55361239344aa971674aa4c62521a310642e145c58c4e171277cc4190a1d1af677c90d104fa42a21d9c6bd0765551e36d81c8a7fb00cc0158025003a0dc4a3e47d387ae11cc3e983faa1c701349fe504580ba143a7a7d0e3208a3d3a9d5c6250b95438e0d38f4e9e97069c0cd8f4a992f19d48714c5b992e0e2462d46f1899e1bc29ccc0e300f51c1e3089399102e181c9d5865f0e0d4e6643287fd0cba1b927d1c5870202162a7adcf211f4606747d44f4f9eb6066c7a7504583424112594cb97167209245944c41848609146204bafa732196a5cdcb9b17ee090c5d74b9b848e09145cd4387870e037aaa2c03d151d401e803816b02be408aa7dd4fb02d6057c80b54fbaa8a3aea75bceb702d653eaaa2c1611ded3ade77181611d6d0cae13c8275065608ca90ad2150621550e0878146aa8337d409c553fa31636ea0c0c10f030154f61ba81c8a3b31bac8ec55398dd654e2a9dc1d302be4bb2a9cc1f323b13f7e0ea8fdeaa6f1474296553587b6131c2135533a3564cd2a98c039151d54be375952d8a6a163a7a6c087010a3d3236fc1d30dbe0512a95c1591e4d54a6227858eaa4f087c1345525a1ae0c5c888471f8f821c7aa91c05104aa093ca90c6270b8503e607c81e70431547e373858e9abf03b46af534b8b3a4d2aa8ec22f04e5417682e81e7038d546e07c8218aa3313641f48196aa2f12641594fa59f4a4b9a4ffd51703f607e44ff551794ae07dc56e5515a6d6193a943d28723ee1722a89c06500ce0c72a26c61d2899544631893372289404e31a88a91c613d1e80982a71e8d543e65c838918fd54368a6850e8acb159432152c78f2a1f321c7d2e7258e3a021a8c54d0fcd08961a88225071e158a99cd3390c0d542e02f90eea4071a24901511f8ba2447aa84c6110c362dc292ec1e5011a040492e476b80c61daaa83c03b0216066c07494d38302534c547523fa47e065c1f58033065609daa82c1e10a365162a81c4cd1ae55406260851d1ae553fe26383db08491c862b981d70e4125d601d8974976b07845da54fd8162007c23e54e9a9d21ebaa7dc15f1ff940ce86e8317222921fe209862710fd0d0e8198342a9f3153c3f354f7a232174488854ed86e20d92394c4cf043e1ca2a74d37f06b15066a0c8512936724144d9435985ee0d62976c0e903fa44ee9768a8ea067156c44449a98686156c2ac89a89cb30c541a449e7a3ce036401189010dba0dd40c749e182b6056476e49df80de01b434086730679277617b872c935b475417b93830e59255677485d11df924d631a903291bf396403d434391be) (ReplayFast.packedGroup 6 0x53479082e104ca0984794871d00fa08c2280c3331e5a14042f08f2b08763cd22f0d60d029a3c8403381cf007e27b42f0870904c649c4268808500123c6c0a281eb1e3114061998f2d0853111479a433382923cc40a68f2100ce073c06e84c106663c640f781eb03ce3ca478d8f1d05c2021407692bb256610a428c8f330a023cdc323842707aa3cd42288f2a8a03052479885011d1e0534790806706663c640f38f1d01da13040f58f1b010a073c0f78f2905c24aec97592b32c1217445478007084d10a60a68f2106663c640f78f2905c2073c0f58f1b010a052479881e71e3a03b403384c125764acc06e84288a03052479884c106663c640f58f1b010a073c0a68f2100ce079c78e80ed03de3ca417092bb256603742808f330a3210a62148fd514150cce29083328af71404747433382923cc4ae18f1d098203b44168e8f06663ccc280c45d1e690cceb05851d02923cc42bd8161066610863a187eb0a5905260a48f34866705840a68f212b560ccc21041498292116c74741499e6a052479481e903de07b438e8f1d1e323984074844d08823cac796803f1b46499a0a4cf35029a3c840e782e102923c640f581e71e363c7404280e90a023c944f88e550eb61d0272ac14d1e42019c0e784d1099a36ce2208f2c93e30e846c44741840215cc22b8f328a03140479a41499e6a0524280c4572c1905260a68f21062e073c28081490a361484799843f1e5914060a68f21062e073c06e8741232e485c4f8827d1e3e3c947938d9f22fe0ad478e8f2301d2021c111893b0a02282e2e695d093e305347908317251a1f5c78f8f231e4a214e15a8d9e8e3b07a40f78f1d02be3c622f0d60d029a3c8403381cf24ee021478d81eb03da178237cc2350545178637c8f2888430c5c7944333839e07bc0f68f191cc24992118c1e903de07b478e84211e3105360a695f71e4d05360a68f190e3a3cdc1998e8f0bc25824429823086673c64ae18f1d1e6a36cc199437fab6e3ca2199c37f062a0ccc78c496f8bc609d22f0c71d1e6e3c640a681cf1d1e582411880e912de3ccc2f08f9f00fb465c387807c84633c740f48f290462583caf942319e3a07a479481e51e360534118822f14163c8a4b7ce551d1e057cb0289f1007a25bc78f49f182be053442980e9039e27c403b800922f927c6b048063029a073c074885310be49dc78d82e503da3ca22f0c51b1e650dfe06889f0829b03442f0814d13e20dfcaea45e186fe3c6406893511d1e086c00e95b904e50dfe2f0837f1d1e4d440a645e181a209cc00e85e104363a3c9a8d6091cab1c7479b45e184e60074068821b02990dfe1bf85cd2b863c7479a85df0bc63cdc79685e11b670584ade45e188aa3cac18a95c31e3a56cc26783d501da36cc2138f290f9207b48cb8e6117690dfe068837f04e90cceae18f1d08ba1154224845b1e663cac7968f312b564664a80414d839e3a3c0a691f7234209e478f871d1e460c547298f37010e0b7c7928f191e4e58441918d891caa3cc478e95ed01d607947309052829b3cd47478063039e03442e685df0bc6178479b8f2d099e584c78c81ef03d6079c7948f1b1e3a0b9404280e91b6a4d4479592c5029a09cca8e821d1e46214415282ed1e49053606c80d51b0e09c47298333029a0f9478f561381a23c9417896119e4e3c941e083af1caa3c72b07d5e504e9282e1b58a0a8e3b1c7479a46fd9e660344b068e8f2b863c7410d8161003a3c6479386fd1e420ca413946fd9e66570c78e81611e3207ac78d82e11e6a05ac74784551e56112422d8f2d1e6203b437e560d9e6639ac0b581e71e395826b04960bab863c72b04c15f1e3207bcb03c6e31e5157de19495f6ac0b133c2628f2d087e3cc291fc5210851214e18a951d1e460b7c0438273044e3c7c00e827901a2086c74788531e6a133c2f18f2c9cab3cd474780e91e52073c0318e55062a47e4a8e82791e3e3c8c2f185df1e5a3cdc26795d725d6551272acf351d1e03a479480dd1b0e3c9c38e8f371b663cb42f1923e9b67073c17284cf0a4236cc7238087001a3c8c21585cd234125be79a8e8f01d2089c4b791f71e5a17342ef8f37099e36d472a8f2a8843108478d5603856a0bb2b00c31504e557fe075876aabfb148478c55eb85be3cdc79295e52bd557ee1728f251e6e040c26b9394abf3547479155f784e600bc9c855f5a3ee09e47298f1eabe71b8c79b400f83be019418b8fdb25764b7c97a800f04dd3f6e004800b1fb5549e13e9526abe3074c0ea95ef9e320cd47945157823e455aaf5c1031e6257b407d8e8f02063cc407f8f1d2bd63c84af88f2d2bde09d2af8c0ff1e3a03ec74781031e620384290882cabdf00cc0698196abdb12fc2608f2f2a323cb2af5c08705b609f42618852abd3057cae355e78a42571aaf2c5df1e69578e798922d88823cd2134c0110026051c9168268abc302447978f3508b63cc422495bf1e59577e03580fb01bd577679195db856a0baaaecc199031d575e04382dd2575369e16d8f251b4e3c8aad8ce69098212fc2628f2d1e5e3cdcad895189ca709f479383291e410f961f28e52abab3c9cae9c3291e3156fe22a8e7701da12fc2ba84e70fc24accadf94feaba3193c79b55cf9e3257364d88f1a9fd707747f58f18ab9708c41178227059e0dbc1b18d77045e0dbc1188369005e))) (q (ReplayFast.packedGroup 6 0x3f6c96f41259e4a01fc78c81e100fa3cb429080131e360304083800f06be031c96f8125062a0c5c78e8f29076a03fc1cb818b0421031e01880c6824b3c941af807f1e32078403e8f2d0a4203040838e5725be057ca9583171d1e09ec79440c781123cbc26d93a280273c940098f3700fe3c64042807d1e5a03040118029001e0d7c06380df2bbe03fc0818e8f1e3a3cc40af84c11fa5031e0098f3700fe3c640ec808500fa3cb403280c1097a136c3958f2f270a0f6c2908424802701f479681251e42174403f8f19020e008c014800f0026031c07082310bae037c7988f25062e134c7948f271e5e0ebc55d848a818f3c9403f8f19024a3c842148f27062e3ca4009800f018d004e03e8f2d099e049479085d100fe3c640ec808500ca030418a85d7267e1cac90b938504de004c21345d780fa3cb403f8f19020e008c014800f01c208c406f8f3109a636dc7974125805e09d401781250a0356dc139412580fe05cc092802f1e6a14041188f311e4a09cc22d8d89060a0cec74783c101d23c72280cf350bbe3cdc14c842980fa3cb4267807d1e5a01fc78c808503b2041c0608df0817f1354798407d80fe3c6403e80bf1e420dfe79383171e520c540078f25018f0ebc1ce40bf817e178c79a40bf8062065c03f8f190182041c25e84d909aa3cbc79881e1011208c405f8e570a023c6205fc4d51e6208c403f8f1900ca12f40f080c109b23cbc04484d10e1201f40a1851b1e6610e42238f2b13da3a3a03ec07f1e320304083807d097a136426a8f2f1e620784044823125be146c2148f3280fb571474780c7232e1c3c03e8f25017e0dfa03ec07f1e6a111421d8e6b00f9031e2eb80c706fe3c922ebc07f1e32041c0a285018a023a3c2148e6a8a03570c22385011e390dfe03f8f190182041c0118029001e037caef80e101fe3a3c78e815f03a60514829919700021c3c5474299805e58020c2d22d1e5901fe0148023001e061406f807f1e523c947938325075e359a0c2c0d300fe3ca479295c905e101fe08e8f1b023e041c01783792be601fc3a6837f09b63cbc0c2835305310dfeaf98121023e361c1bf85d71e690dfe32795f280ff57cc08e8f1b03b60214060807f1e42019c1af864309861334af18f2c86bf008c014800f01c208c406f84d71e610a6679180c38546272c14e407fab7201fa060c0c1005e09cc06080c31e6e0b941bf414b82964664a7f40c3818200bcb0740c19e420b8c79b864d1e420b6c791802f05460b8c79b84db1e5e137479683db0046252c79882db1e463c941708f29018603040838031003600a41a7830906c20d7c78d8545030a1d2c3a882991af63cac9488f1f043e1bdc01e8e8f08aa3cd24a5c2e31e6e003c26b8da68eef078c4a583251e511d060f081dd2b9d0a560318571098608c426887dd109a0a54242847a8e3b054478c44738066065ca8c95a5097a3cbc79b84731e4208bc79186031e6a1114224843b1e663a3c7958e770ae20f5cad4884c88e712f479a8445089210ec7998e8f1e5639dc2b883d7007e21344b987df04fa366c78f84730452180c79147178bfe3cd2265c4c5099e132c7988f2d1e5e024423a46fd83be4bac03282312bae3c8c384800909a20b8479095e5234117860ef80650462057c2f486470e124bac9299271028a002400885e11e6e1c5c79684c11046575c2e6907a8c8f08c454745e983be01941188001000e000c01e81451e3e1d0c94591f7270a17344118f2d0bd23cdc2f0c4c505ca4aea2bdc0671e46021c38484d10ac73ca40ef8f1903b65732199c00f02a107f63858d950882113422b8f291e5a3cac79982e107aa214c791822324aa041c4298f231b2a3ca438787610e121ddc0078d891b3e45fc1d082a51e3a158c428816b03aa0d3c78d95d903f9073e31a857503e63cb426084e11e6a117479985890a3218ec4d781ce852b08c42708f2f1fa212fc273427b81f64e02132c0e902d62a3a130c26103c6075c7948f1d2b924dca130c231099e01a416f80870c86134439591970e124e1413082650ba23c848fb82791e3e0c5401e807b2bea3c6429095a31769099604382df099e09840348231267e485c3959385001e09ec91f8f192bea3c84ad392e884c301a4118872b270a003c6c385cd04f648fc78c815125d20c140908e531c9e4a9478f41cf846201a4ae184551e3a3cac0eb92b6829b3c8c10e814985be0a52007c1491e62130c007407d93da3caa007c1491e62073cae18f1d04c23a3c0078f2903de07b478c8e610aea01f40a68f330a3610840a3414d84c215ea03ec3331e5a0584132400f82923cc4118807d04c23a3c00795c31e3a0ccc796814d1e42019c0e782e10c861d842ba85e10402111c37e45e181a20e841788f248a030584799400f82923cc411883331e5a0534790808501823c6c0f581ed1e323ca4007851b04cb111c7994261ab863c740a48f31046205347908261010a00040048f1b03d607b478c8f2902be368c6d242619e6a570c78e81491e6208c41998f2d029a3c841308f370bba10ec795826505c23ca438e929b13da3f442ba8d6e84cb0ccc796843b1e5605247988231029a3c8403381cf25764bac4f684452c1909860a48f3104620ccc796814d1e42019c0e7960905c64aec97589ed08763caa118c0ed2c1501f61998f2d00fa5714747407d8a02) (q (ReplayFast.packedGroup 6 0x384031924f0016134408981d90fae3c6c79183611ab1002e043808500163c8c78d927304cd05167928007024a031c78c807d01c2073c74780ff1e3a074c3888f27062a0ebc0a28087010a390a0a2c0c71e3201f407f8f1d03a603840e78e8f00c63912003c125018e3c6403e80e1039e3a3c031827d1e4a3cd478f8f27020603fc1d78f311e3a057c0e9814509a24aec38492b313da052479580070006414c131882308763cb20a2c0c71e3201f407f8f1d03a6073c747815f010e0214ada8144829301f407081cf151e3a3a092c0c71e3201f407081cf1d1e018c79481df1e4a03fc78e815f024a3c8418b8d8b1e6a052478f41259e4a04947948141839e3a3c8fc8f1f007a01f40638f1901fe3c740af81031e62077c07080632a3a3c8caeb92eb0c8d04960a081251e41088e8be8a8e824b049403e8f3102063c92092c1251e4907f611383e4824b01f40e78e8f01fe04920a0c315018e3c6479481df00fa03840e78e8f00c605046c58f1f1e6a3c940a4c14509a2414c3848003151d051603e80c71e3203840e78e8f010e002479181452302465c795870f13d905060638f1900fa073c747815f1e3a03fc792413f807e56ea089c3150026003c09f95c6817f004c00781410e3901f67928f3500fa044c79880bf1e42178c14c40bf82263cc4792807d00e2003c0a480bf097e098205fc223029207f479182db010e073c7478f2702263cc41188f2500fa01c405f8063001e4aec97a893b062a0bc406f8731075e0d9a130c7391e5d088e7938f252702158a0a4c1fd1e46088c16d81cf1d1e3c9c0898f3104623c9403e8063097a136426e8f2f1e6e05243bb81e11e310526043933f0efe05220fec1cf1d1e07f413e837e83fb044c79882311e4a01f403880bf001e3c9c130847f03fa12f426c84dd1e3e3cbc79b821f011226ac171921704de1912130cf2702263cc41188f2500fa01c405f8f35039e3a3c031800f1e46021c16d8f0f242e098406f84bd267e09be3bb89511e310986791809111ce3cbc2ee8f370c0623aa0fed6031e49044e7928f35088201f605f8f351e5a01f40fe8f3705e2113479583d5039e3a3c2268f2b007e115c79984cf084e4e14389829480fb01f479680bf001e3cc41308f2f04f63c8c047847f272a3c841af806d1e32073c747833302260b84137433383a6077c239427b9e5a02fc0e78e8f1e62098479792510f96485c178827b1e420b6c49d833302260c547f5427b85e20a1c79680bf039e3a3c79882611e5e49443e28d9b00fa3cd4007806f070e09ec9ca890f1e6e023416f860310963c6c089817b12f90986798826105e10d7e0078f3f08fd098603e800f01224e547908f2d04c2193479b43338982073c747823100c63c9c1d78f290ac60c5caeb92f51275098626081cf1d1e08c405f80630026003c171826104fa3c7c79383c1075e3c7479481d52c063c8c2bd95d725664bd42138843000e0c54af48a8e84df57247944261839e3a3c11886f0829b54748fc82d6824b0c8c78e407d824a0bb425e81cf1d1e018c009800f054a053436d82f105760b1c7918f1f010e088413e8f211e4e45fc1d78f1d039a3ca407481d500fa0b7499f82730efe572c428835e829b0bc46c3814c824b02fc79681cf1d1e361c0928f3104c20bb417884db1e5e49449c287132b7600f478f82c70299098679681cf1d1e04947988d871e6e0984791896105e205366bf8f26824b02fc25e81fd09a63cdc1768f2f054a049479084751e3e214c79186030ecd04961ed8d89039e3a3c245842b0f8a1f249629197029a0c54199826f1e3256b4092414d84e654740a6448b8026003c245447587b61ca2239c4751e5102fe05f82ec852b099409240bf817e3c842e68f350bae3cc42f08f2d08e63c8c04382db08763cac2228f33039e3a3c3a0829488e73cd421d8071039e004c00782b508fe018421684732329178605f8f210b9a17443248f368baf3cd40fe8f370ba236ca05fc5cd1e6a47dc8d08279017e3cc46c482ed06e60b5c313871708ae474205fc5cd23423c8c00786491e6e241c05f8f2d039e0984747448b9e4e1484ae995e6817f0a6405f4475876a3c72214c0530435073e0e78f3486ff3c94b018f1e82930bb41528148839f3c94ae18f1d2bc20dfc0e78f3686ff116c79895c31e3a003cae2837f1e5a56fc79741cf88b63cc4ae18f1d0892073a1bfc4db2bbd0d7e0c78f1a866b130450c433383c2078caf742999e6a11cc4b7407d9e4e3c9416e8087066657c40748315001e0ca414c8f191e6201f472395971cc2023423a93f680fb040c00784bd00fa4e52199c15f2ba90c8e7938299862a0ca41918f190bc23ca20fec1fd1e4909ee2ef890683fb3cd46d685df1e42116c74785cd08ae11347998f2b007e3c9c8bf8d951e3a3ca4074826505c21c240fe924f2a4e3c7a137c3352c0d0496ae08f1c818f004c19940c183ae3f1203fc103252501f60488f2f1e6a131c6d9401380fa3cb4266802f024a3c84b0081251e42031c03f8f1903c201f4796852100263c6c060810704de4b7c0438f2306c24b02137c02f04f5031e0928f21005e09bc063827b8bae173413a40c79e5201f4796810700fe3c6413781e10a42030496f80c72be509be09282991e41049603f8f1906fe01f479681251e6e174403f8f1903c2148406081070bae) (ReplayFast.packedGroup 6 0x3be433f9358874b05cca74431986320e924e7c689139d3f6e344918e9fab1a549134fd389c6196a7e8c68726793f162fc90f49f630df47cf4fa39f16059c74fc1611d3d3e7e1d2930110813e563088c2a9f1300a409c4f718c2246327a7c61911e139962c581e71e9d2af62208e6484bf097c1be838915793d3e7d182110b153d3664e8551159d3cee31a84ca9e6f3ec44f08ff29e6b1a0449e4f3385ee3972798c2cf23421af2797c61916d93cb69908ce69e5707ec0fa8ad49e5302ac09c4f278c3218445454f258c322992791c2e105ba431a790c19b27513c7e1fa89ac9e3b52cc5c44df183a237c278dc61d0cad0dfe182837e909707444254f1986ea4c52787c61129693c2e30b94c09e130dd498c4def8c4a37ba12bc5a904ad18f629a863c9e0313046b94edb81164e9276ac0e32a613b3601c93989d570574a824e8f8a32540a010c02d0041190e0de86428c8b06dc3224e8781063d3273bc1eb241d39ae07b95609cd301aca734e6786e2531a730c37329b5397630994ae9cab1a8c8f14e538c2e52c2723c15d1db5008600c8020893b153c24e4e458606509a3d5c7ab28b1390e1b693c09c8303cc6de4e058d0e1a2c61b4dfd80b6473a6f8c0e52b1136de0ec95429b67132424385751af647744264da783da11fa1dbc3ad076e1b726d2c6752451368e29b8d9b8dce161a6cac137026a43326c5c4e10cb5361e1778d858c52254a6b7c6351bc121ae31a886a9abb11a41f084668997186c2654d5584e208e2645ce730d5d2f8e09394c4976b16749ac4b4f8a9622ca55dc61d25c129263148dd8946f164ca514a198c3a1fe2505cb9d237527c63089460862316bc766831093db18c431a8d5493571864318933711b921ae435865492fb021c97f497581fe0862188c2f7062125be9f68e3092a34fb4740494b848e4fb492b493da50a0cf249dd069200a057c7744907a61e20123f9c46d0fe6181a18cd1c9063123c6123889a91d720a440494a28e3f01141fc871f0135226e34587fd0d9e202c3ca889a91cf1884124880723aa226eab585ae90bf091c58e482d898220b2429c1d303fd212e0b2950690870a642d391bd127919be2c9869d0cdd16ce17b85b29047103c9d547d79e16123478447cb8d6240b23bfcf3b20191dde37589008edf18c49c74767899a15cc28c84252ad214b23a8c47b278a11823a0c1671abe48947314739821625d2395c4c91ccd1ca606e91488e3b072402a81c68e2f016c02b81ca842f033406a82168e23182490483568dfb170c2cf8e3e8de3045c0c8464780aa4f2a322c11703ca0642321c0f30bd3015405845e1848e3e222ebc70d18a915ee680862317b9158e82f8ed304fa419a280c61d0c6a22a495444cb89c61952245c80723aa23c42d744758c3e184c67f44738c26480a215c68b22e90f265c3859517050e1e6188b3117424aa4619437fa7aa243c1c8811d23420d021b3c89b0d5d0d7e0fa812d264d0cce2a986ce86470ddc0e342e58aa63812171c6192a990b6ea568656856f2adcaab42998062007c09c429597c6138c5e3400b80163dc213dc6d70db60f22137c4ef0975099e68c855b1a69098678082611f2a05a475e426182c6057475542318cea1a0c19d41fd8dd60dd46fe41cf80de07f20c2d0071da9052617a94dc828b18bc32a41418c4e172209fc67523d5049641a945682270fd423594b6820b18a417740c981ee02ba063c629224103163408673067102fe30e862f0b362d3a03ec4a72891004e51b838107122922007c3750799002e87882a72151001e0768d84800b001c18a800b1e42031c78c800500fa47e478f95eb2bf1001e792800b1e4200140638f1900fa02fc79480071e4657ac78f82270a01001e05f8f2900163c8400380c71e32073c74795c31e3a057c03e80e1002608bc0078f1b10be00dc01e8f1f056a093a05fc07d02063cc40058f21000e031c78c81cf1d1e570c78e815f000a032406280e105ca17a479b80770e121bf4874400f9d0e3d3c720400b9e4e031c78c81cf1d1e570c78e815f00fa03840058f1f007a00141708f291e4a0ebc16d8f23000e004c17582b7068a0c5442f8f1b039a3a1a005c00505c23ca479283af05b65772003c005039e3a3c0038f2105c20b6c13e8f251e523c8c78f8f27075e576a003d5c31e3a0014064807d019a073c747800f000e3ca4afd8f251e620c8c0a04007800a0324003400580fa0014ad88005039e002c03e8105099a0612005c005099a3cb403e80d3001e040c2658f311e6e12fc79783e91aba3cd2002c125000a3c84003d5b7018e3c6403e80e1039e3a3c13c8f251e6a040c07f85e31e623c7479695fd105900160a280c71e32001478f821f000e02fc384924f04ce3c9c092807d01c2073c747806302be044c78e84d10762002a05fc0051e3e073c747803d000e031c78c807d01c201dc0af8f1d2b7639a2002c007018e3c6403e80cf039e3a3c009814502be3c7473481490e1204fc79580050ede4bd49c280bf010e0224791950b1e5d02fe0e78e8f00fa031c78c815f1e3a39a409f8f2b1cd6038403192bb017e10e47968c8b2b750016003807d018e3c640e78e8f028a057c78e8e6902921c2400281251e4e0ec47358267062a397479a4005839e3a3c00295ba829304940e78e8f018e3c640a28f2702be3c741d8800700fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c1768889024e21e44a08535068614a449548898332221e06782ed00de01ac0118017004a093c09c85ef9f7a3aa413e8fb485d3396429a85ef05d24f249a088890d0e009c375858f09de221c30d94e1111d2226444802700de01ac106895d112622645258dce9133186434a802723ce033c03682ed076a364c5d78629059240a444c88871e7a125c73d495d8046005c41dc139133517be44f82e9804e005c036806b04c2008c0c2820d0271009e41d82e926ee009a1a5c06d00d61dfc0af8e96804f36ec013434380da01ac77b814ba9863f22013c02700d6052c79f8ef682973cfc4ae402793de36ec9b9895d13de4dcc036806b1d7627bc9b9806f00d63b9c4f785ef01b236ec1a19373019e08440db82e9107601c40358ef31d961474013831504c60d2c2fd89b4804f043c0ec806b00e23bcc2f7814b004e3bd21a1c3430bde01b48258f9326e637727c9c16902c609f47c64f1f82d2058c7c94ddd80da01ac8284dbb804a005c12a82e91bba20ea4f7c2e9068620ec036806b004a3c7c6dd8fa313dd3c7e79f83430bde3b76037806d00d63b4ea7d85629b7736ec6eec5fd06992fee7698fe902c641c24aec3430bde01bc4ae8163214e09f4867495d80de01b47fd892384fa400a442ce971ede058c3bf42e9804a005c44285ef00de01ac06782e9049e1af246bd1b70a6e491244ac06f00d6419476e827d20d9221603580cf05e20d0c41d806d110a0d3444a907312ba53ea44ad1e701b2033c10c8923042122162f7806f00d6033c1788a4b0d790d0e5fd8343110a46dc41d8bfb11121afc2fd8f3f11ae2252442c83b17f639fc44a86a50d6e22124dfc4c10849220e31391708bdf26a44df85ef0a7623b22f7c5ef110623944df85fb11d92fee1a6883a8bdf2fec038806f24f617ba5fdc88311c9221606c839d0b9a036c327888510fa18d41c0913493df01b40358f8b1d6a057475148839106238c2c98619019e0bc4436888500e201b403589ef29f636c43d784e1100e11841fa929e910726fc44185fd11d9220e038806b110527be442806d00d653ec1d449bfab3620ea4d9c5ff0d79265640391d52ad6495a4bfc5950d5e39ec41f8f1f1079258e17a8fd492930ddc056862905b1248e1bb862726d9235e06d807100da18d4327892290772524038806b1076227c4d4853511121a4c46b846109de223c443861b169d235e4a4883b113e0fd4209840d1126221c4828895107626a4444853500de01b446b887d27d22fea4a7c61f116525160eb81fe90772524442806d00d620ec4a0891b04c2401c093932712fe25144b188d7137d2516037806d066e4fa41bc83e713dd235e44280d9062a0e041ce88d6907701b4035883b030a246e29a89a890770364067806f00da086429a891b062a0e7441d9033204520ee06c891b062a0e74442806d00d620ec1c081632035246e06c80cf042201b403582190a6a09840db81bf024e07cc442899512361a3c9938945290a0bcc8248529129d265606c80cf00da086429a81f300de0cdc6d28bfb06f2143c8e993e907ea104c3478ddd0a5226d44d989949bbb3774442502991ae01c40379525062e147486e48d780da235c80d851d22292526037806d129236944ef940717f524d649a90ae91af01c4037806d11ad264635186c492bb14dc4d44949929217ec06d864f019e0bc44c8895d203318d48834991910a03641ce80cf05e20e0487d4923a032442428e910c91af54948144885910a033c037806b002e00944918991129217f446b82f1131b09546e749499bbe26a2491d139131a2214067806f00da01ac46b82f127ba373c41f883d047647548a9892312920cdc8e7c37925cd248e9ec8922a27344e444280cf05e2441289cc0cf002e00942fc88d705e20954442898580de01ac6e749358ba242da0a2c611028922164d48885126a0d32358c6b1205524d606d807100da39fc29d898d0c9e18d44c291390a4240f2442c0db00e201b44c28885132239fc4c6864f0a32146c49a4885930a14a444251c980ba52328ccc6910d2a2d228c7d09d0d7e429a8c0c6250832490a70fc5fd082614e470f86c0a2ff5294a418656892b125432a517d8cea14e48f551319bea142c6fe4f498b3e47c420585c89c37237470d947097bf2f7ca0b492f9e9224ba890cb030ac22be27abc08d25c93d267ab81a703363d22878c7891e150fee24b804507aa0cd4ab183fa9ea7020c0448f528e0f18c4383503586de0d8a80ec5350a2d1f2e8a68514899f0f5426746b18a42146c89844cf80d2133c95a45e78a3240722f2c6b10f9640d47a045dfa3ee448411385e70bbe1794a9145e7a1e211242f350f1a3f201448fb822721e140d624b9034a1e343c412a45e7a3ee448411385e72a4545d6314826ea29343fc28e9014a2430144113841304a9447e02882548cdf1a2c12393d70cdd444e40388190fce23742478dea9ceb1a4473a50f580ae0952835c54f281d411e0b1908c9fbf058c8354fd79fae07640e981df208d3f5e7eb81d103b63fb27ebcfdf1fad43c62fc9296a1d3136c23e508b8a3636da2d8c593048e16c224ac495090e181a470c8e10d59421e87490870ae2422a874c573211541ee897911f21bd419e1cc9112a0a70bac8804f67810e020c7b3502da6ae0a121f3c3e725cd403628c851b20513fce28281389fd7) (q (ReplayFast.packedGroup 6 0x37a6c1c3391b060cf2749c0ab1c7d39f633f88f30a21399e16890f505a939668228510841f225410780de9c870c041c8935b27a938de34188ab1bcf10546f34e1d8f9a38dc1c64e1b8c365382709c9b1068109c613885f09bfb04d43e548378c3620da6f9c39301bd379631884ca9bbb38344684dbb86ee02b40e44da78dd608340074d9583464b626c5c61925c120ee318883a959b40ac783815f20fd2a8e16a918b21e9292e9aa834093df1a2490249e98aa222ca3a2c7450a8d279e402880f271d277e28b81cd00b238ea4dac5110a0a0d2a4d9ceb7135326a483181631fc926a675b8ece931b0bdc7294017802e3a7424384971d350d2e1a581ca930b4794a9e497f9c26163a4aecd8b21c925064d0812712734f84719485186ee21420a9c15305a124ae4d8905c92374a3c0e3491583da51b2486c2f51ee1242e01c92ec841f083c2c74003800644c23e5c0030f9524260018f56920b000c6fe48fd8006390a479c0031b2923b60018da691d3000c86648e5800649a21f2c00307c901fe001807e91c7000c96848db80063792469c0032a192336001947c9193000ca7148c780064972462c0031ccd230600192f0917b000c87748b9800645021eec00307b922ae001914a914f000c9b1430980060c22451c0032781227e0018df2880b000c20248998006231223fc00308fd05de00181768417000c10540df8006037a44ac00322b100d600180349127000c8a6488f90322042444c1f90751221e0fa83a89103292412b487d83ea04b4864487984764512439c5930d3a39f2436c629272d21a6123859305ea4fbc99747d78fae4512428c629015a0b5a41dc7032add1f5e878880c82fb11b470d417b82f605f4925477f841a54f236fc0550a2911964138f1a876b0ea4a508f1a869753340e642e98c4a12ea0c7c1e5036e084206cc003011600d48a6947680e3190c0de81390236474a021c043054e088404c937110a101be3538196804f09c4a004023a2ae054200bc7d71d31000e48d89a9004e005c011806f1352246c28b800300e211346d140718006246c01386e90d8219d44d48023002e1444037c4ab027101b617a806b824e489a001c003004e01b40358023002e01bc436891b04c2061406c813880df0ba40c7800311da0d2448d88c900e201ac23283f5135213bc46d841311c6241403788e485d3063c22b82e9135212ac01342e9831e008c00b8139089a145a0c7c003119201c4035818f1236119a0c7c003031e0d2c01391e705d2189c47c89a885d30ba4001818f119a000c47185ff00df1a9c03788d30d0e1a3c4bf88e88697231c48d807100d61184a26841311c50ba60c7800300e201ac48d8461082601ac038846107ea1a54357883f100e238c46e88e885c7447486e85d12259080630f94e0831f000c47640db8c22514206cc20d1351033e30a88bc80df009c037806d06020e441a04003800626a2012c2632511000e01386eb0ad2033c037806d00d6005c01282e90006063c06c82ed049e036c439887910d2090c106800f1ff63b842b1837907222a8c982888081b7000c06c80db0696230206dc0db024e080445188a7289a266c45c4201804a005c12780cf05da009c10685351db9036e06782ed0696009400b824f0046228c09c88a704863ed206cc02723ce23e401386eb031e036c100837300060364307862705c60f0415d82c9121e0ed40e4928f0a6a143c2c7844d2a7222521dac8c11172553445342e3804e1bac0c7820105c60d2e01383438a6a12aa171c62700de01ac35e85ff0d4e18a401380d9019e008c00b80b1059e244c98d4201804e0dcc8f38017004a427a06dc18f004e1bac8f3806f00d6005c012820106e61b7431380db13190806067806f00d6005c01282ed049e373a06dc9df01b601c4037806b058e1934ad094eb0bfd063e17480031156009c106806d00d60d2443e85350309000e1008349076a000c449889f05c621e2001c0030402009c1a183b5002e008c0cc813900da01ac1a5818f1f6a3e3475283c102be3e9a1a5c12d203a250449c892b07ea1a4c73d8c2a831f005c013819923ce033c0c783cf0161063e013802303320364037806d00d61b7c1a5818f121e0c041c882bb2aae26ca1a5c017004e008c0cc8139000a01bc035802527aa0a8c1a582ce8dbf009c8f388f886970f041a543b5802e008c0cc883a86973d6c13e8e928687005c0118199027200944cd8254840308040018025002e009c8f3959104a908060cc82e9040221f40cc806d00d6008c00b81390a6a0982100c98500d601bc013806d0046005c19b83b5072204e47d5889f110221e4aaa899b1125000e067806f00d60bb45668dcf159a000c0cc8201019e0bb4036806b0046005c4f48ffb1dc204e41a1889e840301ac06782ed00da0804484834b289a3fec770887902b6221a1a5c90900da01ac01180171ff63b8409c88930687056c7da420191e60b8c485400380de01ac06782ed159a0d0c00b8199015e0ba401386eb0ad2479c03680251f8a1b7448089e7077a0eac15085631fae000c44489148007009c1d0806d00d63a5c3bf834b01d21b7c100800322752226479890d11fa1a4417b8873025a489a1a1c60f019e0bb40cc8023002e00941a1824f027222247da812d113e266caa688929113005c1a18023033204e44cd8e1c8687) (ReplayFast.packedGroup 6 0x14ac2948ac118d6266c0938c690a9a18447e88bf08483043438080470a522b04120854d18d10906825819f8c264b82086c7010a46011c294852b021a31ac5f8863d1c06317c093861518d2152c7e8410d8e02011c294852b18d6148c8258bf10c2618f462f810d0a9631a2086d07f28263f42023c19f0e020434023824105f90bfe30b861514350bf634a86af107e47549a085230d0e0bf430b88bb1c06049c4d082ff145e386c51542fd93ee287c2a686f68483011c086819f0d2a1c04343831b0d5e20fc9a091d5133618f409389a1145e2e74a708a2a808f1c040cf810d05fa1a54357883f23aa148c12080470c2e22ec17fce27024e26848ab89f885fb04340cf8701063618f4023c6950d5e4d043438bc3008e2994a708a78808f1a5435793410d0e011c51594e1145d090650b804714450436380819f0a5214ac086824105fe0bf434a86af10921edc41f91d52682266c09389a123ce1a1c31e8c151c36308a17ec6951796329430b82ef11662be42a68d1484830434380852b0a52334434a899b024e1abc41f91d513423022086c7010a460434294860d03321aac1a382fc821b2d8c38040478d2a1abc41f91d5134246ac023883d0f2e0bd4a8988190d0e16546e58e7b04820434419830f229a0f648da46f78c2222ea306c6950d5e20fc8ea91810c2639ec1fa8517024e268455890af1845067e3068a28821b011c357883f10321a1c2ca8dcb1cf60904419810d07b2067c731431b94621a54357883f23aa201c29189a1024e145c884841316410bfe34a86af107a1e5c17d837b063605846ed42fd8c7a1a545d882fd184e0bec44342fda5321a54357883f0fde408c5d88c27182a24a44968595110e39ec8b4866d05fe0bf41fa804b07ee3e4437b850318461d2c240846d22b605fc80f4bb18d2a1abc9a0868705ea221c6788e1b1a2d2d8e29585290d2a1abc41f91d5100e148c5188d1f1342049c8844a2996c628a417a86950e022ef43578845102a303452c8561176130364438a5c977b296c2928a5697632ef45ae4b6397621c0429585290d2a2d8c3578845102a2ef643f94a519a92d8e34a8b630d2a30346718f2d26452ec6380852916b92d8e5b182f518112d8e66988878d5e20fc34385951cf620cc1fa91ea8e0327c43808b4b18ba291c4438bb1242e30aa443c9f10e02291c62e86b310921edc5b1888715912d8e4f88c2b13e21c0435993410d0e2d8ca6b8c651c3631ea5b1c9f10e022d2c6448ae32a991c065b183810e012d8e34a86ad107e47544f88b6319d22ef4a2b8c2a99d327c434a86ad107e47546749205185533a65b186950d5a20fc8ea8ce91856486612393d8a42f1acc42487b7108a1dd41d48243050a0594a1e47018d2a1c02907ce3324134dcc4a45205a7b2268411d812729e9480e093899aa3d713e47c848bd826e04d446d40c7a1ca22f406351e7910e2ac28f1c62f0995470ea0687e6874f37ac244814486d708ec1fa83a68187030c1b5518b8c2e55c28c0cc2715f63b24537515991260a6c4f24187a7224ba408f8186a2af1534517506d8c2a2a92501d06d15d5063650193af25b6338a014c02903194536345958093bb1a2c4ee4e758c2239d2416c0e91059227e204889ea2971bac8e140278b4a009a2cfc61921d910262cf84089ea702147a951418a06516a89cd2190036065436a86cb009a013c1a549ad8d1626b246fc06311bd44c630893388fe718543f946fd8c4a1bf20a4c69502911ce60b48738800f075c003511d8d164fba112c2dd0449443630c9510919b4e844664ae38c32184464443a790a20e9ca5b4a0395c6280c0fd8b0ca2134efc46e50f18a9a305a877c01f0156017471f50cd90762112030c0a900c143262a688b2a15f153445d509fa13e2c242a58af2a13f15342a98cfe8773512c1dc85531a0d41fe34387f91166200c33286930d2a16b46364dfd9bfa00d2838c20d29a2045ca9e4b219642353a835c6d70db20b4271cc2c51c71408e9c893470a0a1442577caef0aa6408a54bd05d20d62a5a836c54915d941ae2a58a9aa0bb154c2a68b68a09731b42948a42a09315242a88b049e53103431491d31c4e140c2828f291c7d3bee80d81631df5410e20684ba9eb7105402d85169e9704e401a84030f952476a19891c831b0dbc018801b1146063406f4eef9eb63d2c7779042a08b19fca3d88da84cf099c2ac932a913322642a8855318c540ce8358b6b0aa22a5a462cca50a52294244ccabf0a9e2b121dcd44b1621035e5b88553154102d605a80d681430ddc0c588c503960da40e380a10b060ee44b38898a057152c2a78d3483fb0d240fe50298aa615346304aef960a152c57750238a9a33ea7f4c20d05dd102620495829faf015c02d81cc9fab1bac8b74fc986020e2a7e2d24902e93e8e2e3867f0a1d3a66ac19181127b19cc34086790cfe24f408a815103de3e8a661ce990b8d0eae1d58cc29f7b15342a98cfc9f6b034c6ae4fa38b4209d40624f93aa3212d206bc0d721c611a27b8c40311713d5e30f94f884a700cc00f82529e7f006c0594f3da3e62e0a783c23125093bd642195408e3b1c74059953c9dcf11f476ec03305413b3ea108b30856f0c041c882ef056d3b2e1808391056f4f544879355056d3aa609d81749d4b224c4714e9d882a11a402785169d33177c2314e97872a))) (q (ReplayFast.packedGroup 6 0x233c3a585230d2a01b4701474b9476036c467874b0c4e3ebc54a88832b32104c578c141117a53ca3a5c6950d5a4d047fc868726ba2a843a58bbf0a9222ca550cbd529c22f0254ec6eb1faa452c878844d04d92a5633c80790282171422a81a5247a05d2542c61b193d299e2099216948f53bc5d14a3b81b60d0c02348cfa41a30aa44ac379119e20f2348d06d155918363088aa08293184430d8af281b7104c90b920501b60524306852b0d2205042c88a3f148a28ec7978a468d2348140a4889926ba4b820a4c6950d22104c06d8523240a1abc41f91d5112a052434a86af107e4754a2b935d154a22ca44ac695281a3e5c615469181b6148c2099217240a4664357883f108a1a443818b2d152a47542098a9d0293050433f941881b7104c90b920523c61acc41f884523aa1c0c0a48899112a299c06d8c6523fe3f4a533d22518c522565fc94f11855052635988450e0620fc8ea9229150a47ac30888951fa6299c0a48af0a3d747ac587c61b1fa52a165428149161e22545885229a81a036c61551e38826485c90286b3107e21143488703165a478c54acb3f152a45345a551e38826485c90286b3107e1a444228703165a475481991ff27852cb65968c2b23c62cda90bc5f928852a7634a935d206622ca348cb33153a485c5b5460d8d0e318c3488c830c1a1aba912cac5229a320a306c6150c19485e8a68b8e9ff31a547fc94568d231a4434a8c80a40b104c4cd8f91024e19fc0a0868f26ba1abc41f91d523ce22ca8ffc6110c3647aa306d34129c220fcac0860d0fcd15b62b686549e6f3cdc3f351eb98562bcc6328ec914d147a634387e6893f154c24f51e7945626841ec4a4b9496272a8e3c4ab08ae1632512d1a1290d0bfe17f8a24a35f0a741d783628f5707843d54f4da8763d325d9c61d0c362eca624c6111891402638b834b00ae40228c0c8a70975289e5138684a2af023c04580cd2b0d289e11c8892943b287451351098c0a097416a50f180a6460ca944ef38576369a50aca11142a2dfc2938b90950b2a14541889514812aae5558ef285574dbc15549e793ce451251cca3903211c5e38b947ea19f225465e4e3980ae38e2857c61b1a05419685794bc9e5f18bc23684e322612bd630d8f2e8e031c04585854b15e91c062a9854d1a010fde1fb8700918b419446250c9824e03da6f5c5950b362e4a447cdeb111e529244ad3c927e252922c7c8950b1d41962958525149932368328c730d3a3232832c69f0d4234ba7ffd35d28a1287650e8a210a522f2a508ca110a5614945064a1196ee14a45084ee5a0ca3ffc0af8ee4a15f15242a78b6889eb4dd427a821aa12f187430d8bc6a093348c2948a848def412437b507f8b2a1cb26a9c6111aa535ae9bd8d6b0391415623689cc8c8f190c323858ea09717a432380d31ddd032671f8055019202bc25980d3238d411655294509a5734ac1b24adb8cca3c820a2c14523d24a7255fc65509c22afa187c30f096527f656d8529149e15344fe49f7943e15344fb502bab3e56ba7f6d4cb19b13b5e344955e8de3508c3788ebf853a3942757ceaf02d6058475f4eaf9dae058c7f64e5186c607b48cf49e19ca2278475744f589ea163a814c44d0b1d407e46e90ed151940261a580b301a247925b1d2e704cd174e2c985d31c5a16ba386c68316c5175e2eb83890e1a32427ded57905a13bee77d91149a1f186c30c8d0e9f3b1b9c3624f258c363c9279bc54d1e5b154467c4f218d124ee2777c19708c121ae34b886a9d870f14a9e44018802229c23149f19e0641f40af902487e711e41f943b9877227c4a084e9183a2074c39a82590e7d37de04b8df6925f24bc7484e85a0aa09f48044e519e6e05940af8f9c9bb7167449e49e193c23b0a497c92f04fa3bba695c9b1066d33f61478e7499d3167472786d30b8529fe53a856114fd26463748990991343740b1900498e3174478a4c5da19e425c8534c498c3a2892606c2b5235d2ef601d803900092ec669585611a7d2d8e34083f2969f0f441e592f9073d23ae47584ca9643563420c904481ef03dc9204b0da05633f42a48d0495f33ef45784aed8a9e152c2a98b0281ef563420c8625297e38fc02b87cb2aea02bc06980f7274646e256dcad10a9a328a1ecc3d90aa643c2552caa50aa6152c5534aa5954a15345df4acf959e154c2a58ad2959f326c2a68ace8ef71dec663854d15b52afe403881911ba5254a3845558a9a152c57644718aaa1ee42384aaf953a15345c048e99ca223a44714aa18c363192517d46f1e424cd2515d029157e152c5614a29aa3212ca50dcac50a9a31d24fdc7cd189127e6742946a925b023c04591fe9253486455048bba4821064aba824d0f95221e047808b05ad0dae2ca8e7b06d645123f7c4e122611dee2a9854b15bd1d2e2a788b28e03372ca388dc305be1dea37bcd330a9a2c32306c54f16050f66557854b15650d1e27d911c8637189c3769170861f5464230410d86de043217ec5950b5a309439642418c221f9a086c3070536467c51c86f0808f1c04023810d148e14a4638410d808e4d3438080470d2a148c35590230d5e20fc8ea8523068e30ac4d0812702ba145c13084552049011e023810d147a1a4c51f8611048243244fd4241808e1c040868a3d0a4a29043088a3f0d2618f45a78a3a821b043438080470482) (q (ReplayFast.packedGroup 6 0x2e3a501cc8315c61e7e2a892e0834730ac4948aad06e6280c420883f23aa1bac30c92e10a9a31ec4d081a30f3e457a494cac91856210441f91d512512ab655685a928824b842a68adb26622f6a56dd44d29de30aa556c841107e201c2d48a91228a30aca268aac9437286c2a88ada955f2abc2a8941e95532bc42a4854d15512bc65ea8551154d2b6e2a48ac28afb156c57b452b8a5615f2501ca031543035c11d9566940718645018bef0d2a035c11d8a9da2d216546154a3b847655b2501c0d70476187c420883f100e16d41fa91d5268a5394501940c942320fc42491d526fe1edc5174a03a03a049c8f349df8c32277a4fec5192461277e30d8c1a933f2bb4501499d8b4a2c322aac5490aa924f68be8e1e9237106474c417b810a05ea445c61f2225220e344956490e7186480948698db6277a3a2c54d0e89036602a80d890b31a24439407180aa01c22ccc68b10d1165e0e6811728cd08c612391aa82530bd417b8b3a81972164420883f100e1a3c11880c525322474441888b048e032c8a285b50916165c2cc8a69133e267402481292369220e42088450e0620fc40c868f1106511245ed39b1a9121661a180d78462031494c885901ae5534445d33116e1035e42088450e0620fc40c868f2a9a4b8406b88838b2a0edc73d485995de1a3c94c88b28d033704aa345cb8dd6254c1c88ef3121d149682485250a5629ca118c231092b186444143b78c621252118c0c5183630ac30a933082832b6c45940c594ce01b2059c6311a2101b61db80c500da02cc1bb8413238a2bc2059c06d018a1aac0598a31143a0bac1a68a1104864272059c06d0d020eda036c3b7018a01b435584130a6a266c7c891ef026e0d3433a867f0d0645ec0a085c9156e1b5c36d85cb10b208c46ac80b31ad521669c3858a8b970084728919f036e163a238c53d08e10ee61808e1306c90ede34383b90b961a3c357883f10b222cc57683b690b3148c062806d0d56183c20985c90cfe144c1a6893c8b970ee429180c50d1e1abc42288490e061edc42c84131f2219fc0a085c911662a9436b85ca90b3183c20994151f210ee635586b3107e216444583b923d1222e20980c50d5601b4307935d0b920d346ed94f290b3031435988490f6e211438184130a6a3e4433f868f028217249ae86d7237641142e5c8590ef50ede79b8a02875b184430d8cf4818b299c0628413075a189c1db8af10056022c73043ad818a01b41d683910726222c45e86ab0b9522f6062806d0726222c1bc8af31ffd222e375820d11161f5629a858e875b104c06286ab075a477c10785c7238e0bbc2e583ad018a104c8ef820f0b8e471c340c2ef0d1e4d743438fff0d5a4d0483294bb183228ec54e4647923614521d6c0c51b4e0bbc35583ad0b97287451888c5147628421d6c0c51b4e3ffc1bfd20d0fa9083e33f88bd0a290316533841300da03141c88647075e0eb410786270282172c943867f0cf21a0433986f918c9083e03680c50722083c1bf4647882601b40628391041e2f041bf42ff8cfe19e479a40c5841e01b4209921705fe148c7d18647154227f406292f90dae1b6c92f83ca9543191c20982ff0a46485c107806d07762a841bf862702820b9c33f85a10a2617a4730437f86fe382a550c30127aa289455046478c8e382a062c0c50b910bfe2099217041e1aac03683b91a560bfc31389fd0b950bfe59682fe9a57104c359883f0c8e0eec1e18d2b028219e47ec4d2b841e1aac359883f0c8e0eec1dc806d25f20bfc18093d5235e00bc0c846478826485c0368d5506da34ac3234d558826083c1bf8bc18c4e0dcc5e082d086ff1a1c1bf940d1e9a40cc51d8aa49a57104c90b830106da4f5451289b1068219d433985c90dae0f34322851495434d546eb834093fb189c06281408d23243c9ea91a11541191e180890f234234aa1bfd35d0fcd083e03686eb0c8e148c10783930826266c8f78f91242e19d433f86830a0a1a42107c6470a461bac2098f910cfe050410784131f2219fc0a0935d0cea191c4cd8127242e01b41bf868f11660f64a9989fc8c8f1bac03684130a6a266c8f78f91242e19d433f86830a0a191c1c986918272007400c82750b1e0ec48bd464788263e4433f81410a6a1bac323820fa4724be48ef820e8c8f104c7c8867f0282141433a86eb0a6a266c323921700da0dfc09c801d05421a42632cda100363ef25fcc14108a217125e0c1410b420a8a1bfc6eb06da4f541bf83cd040e06425dfc01b026e0d2a5cecf3f13091c7610683750e392cb6180836d0722243c55b8d2a85ff514434791d705fd2a869aa8336818b4a1c06242ff95420bfa586c3031aa92bce3ea932916191a463478f6f154a22cc17fcb9d0d222ecca6f82fe95432e745d986170c4647cc5b84985841a41c44c24a3b848630d220fc4512051036e10686eb06ea2d3a036c0db008e01b41a1860d13f24b821dbc62706ea1b2c1db440b93f21f9a1dbd1712b322bc4205841f01420a6c16883b7119901b60368a3b0d2a1a1c357883f20ca2a82050c309117200d428680a0954354243f34a858c222a1254ecaa10a9e15245df4a3b81b628ec29184ab008d28ee06d8a3b0c4e011c47c8679028217142288a9c947701b49ae933128a228ec67f8a958ac233d251dc54b170d220e9988c2a8e971134228858680db) (ReplayFast.packedGroup 6 0x25e22b6c8671c51137e36686310ad912b60e582871b990dee1bd83a4881f21840f9890a87bf090c3668827105220bc3c191d50ee61edc159916b06260a141d482f902ca23ea16ac7af104e4fca09dc6a30d810296318861123e901e633c862721a21b2c03c80a504960a8a052c67d0cf219c433d840f1b0101e633c92f70daa1b2ca6b8627054a029416b8e4b07be01f42568455249201e409d87690f0e1d2412d8e9106f237b42e782210c7e39bc39f860305be01944be40a58daa189c2df8d751fe6029416a8da91b1e12ea052d4d7255619e497b80a509bd3a4674887469fe7189c2df94d701ba3fcc0188e3f27464aac259845b02e93fce31385bf1aea092c33c92f729ae3d2a6b2c6ed2b251c1e1bc88cc88db11b438343a5874a049c6b29334874b02b41bb8e33039607cc1d24fef83e62b8a1acc37d015a0e343d791d526fe4cd49b383589fbb18a44539309018d350e30e945704861e4431982b29a5f34bc2b08d429faf2e2c2ad8b789b03172436986849247248c62e46b1a01a1ac2395c3d709221cac8b6809a988300746c04b9781d203ac7f748db91b6560a594cb9716512fa67eb824e974f04dc4494b97972e3104a128ba6972f2e5c6208be89f7b1a1c7de4fdb8d46511a7e9c29b05dd3ef636793ff11653ebe3f687990f623f72790c6a31e413e7617a838129513e5e11d80ca8eab04b40fb875484ff098c13f94569f170c0451283b89ef3091c70e4f0b91ce119272ac247228e1e148df880322d619ac92b46e184863c2c37091f2936b359c17849758a32148481d41cf8bf63de428286830cfe19ec33a91b712ce085429c86c10a2e1b5c36c89b5039606244ba864d05de39540e782d89ef339fc06a80cd043128be3db87950f4628ba7b8c3450d4a0d325decbbd151d03ce07993d0899f021c16f84ce898f01a404484c725753dbe36b84ba801f1ba40074ebb8db21b5c175937908fe0b5a60dc5f70b8921ee02f805929b51dfe347941a8cab024c3bf449b8d12188c40387830fce21ec24d82b28c0f184432a8c1b0c0d3ad629a8e268fff52943ff89a09af721348ee8d7a9d5f4d64062484d897e121c4264eada4e2494c29084cd2b46499a38bc2cb0e2d3a8e9c892e90036034410d4e9f92ce193a723c16912f6058c7c74aab9d5a3e2c5558e4702ce3ad2555cf8b1d3e3a8a52dca410702296a491caab0a3a3fec4918eba959b3abc56649ff93fe29b274cc1cd1d32072a7abc63507693cfe5a2814316ed3afe75f819128453cde3528f9c9e6b018c0348efc83cb1b64a3281cb03ca546a030c13700c10c1618291c080db208c0364f2fa48201b25f7c67517dd3cb626690d6971f1a245c749f5811e43e44fa4f218bee1b0a783c5a11d9e3e42779c29b13393bbe29c91d0913f15642be4433a50600d4126889e87e710cc1f945a18c4e168412585c89d9f19fc97988929d3307944ba48918d4a224274bc61d174d39ce4138093274d398630e8635240d16e62dc820e9c871a2c59a4b598d4e2d625c8cb910ab62dfa70fc5ff2151384e3448f569b874574947469187221a443538e4291231b9c44841139356044c89849e78c62279a6e0c6970d322dea50bcc2b048e285a6d0cecf284209145d04d6ba3ee36826aac68306060c1472c8511143a04e250bcc2b04922c9a504c6a51e0e0cda503ca09140e091c50b492b8efa24aa0bcc179186d352601191bd02a134ae14c9140927f24fc2404c65826e472428a4c1b89c211ac1484bef8cfe1a0c8bd4907920e167a5f1ce5914392f86a5388b9083604dc28b4bc189c24f925cece970051267e576899e971f3f6c8c8955f185609245f5406188360182504c2491411267e4cf85551e5909b6344826c96b34f9c08a8da0965b034c2788eee957f18c46154a9daac6416a208c0ab082245d2518c6190c622afa4fed3bb1855204640889fc943b3dc44694915a3a63fcc713490ba3aa4dfc57148c981b6011a44ac0a9261509be206826e8c8f13c48ed426d8ff250bc7904209873e0f2a06dca9d081a068c136820904062a7406d94b711ca4392136ca9d0346036c420883f100e0dd4ace8e33112a049c09a826d07ea101c46e803523aa30ac2f98247266a08ec428829b16b109b60d18a9d01b6210441f90e5296e134c2358e33024e02b4a9e959d103209b40c488c90c962524143823b1b8617cc615426da1ca52dc9da8459015a54f472483a103322cb413695930c8e0f0c32592591291191e83e8f0313e240947bc81d31215036e06d81a3041a210441f85a928824cc450e40db8d56191c37581a3153a22041a480da8c8f068c54e82570c8d225609b93da8c8f22540d183750d56210441f8807122a287446e83f50c8e0d2497c8192943b30ac473943917c12456420883f0d1e049c50e8b8f0b5251043188e72912b068c54e825703460dd454e8895122a103432348958d1e2874356883f024e22545c74a1d8d5623142928a1d131a28c25c7cc2b11ce48445dc4b2d88a2115c8724b0d81fa476a57bc6710db92bce2ba8bde953b032c11d9567019608ec30c868f15392bc6019931c95c74cd45f183588e3b1c745ce91e49593113422b850e955b44cc2e890e68347068c023470d885e1c32501c4ef259924a61b986eb22c23e420d1c841219a210441f91d50b5230ac49481a31406486430c92e10aa2)))) (q (q (ReplayFast.packedGroup 6 0x26e04d900503321c5c24284970922436ca4b90d88e2f01140218007028e204c774409b8a3601140cc87170f921c6c747809b21ae12142488dec8e2f066429785690086465c3b08db710a6413c0db9068828f3b540718a548023494c93884250022051a38ac0ed00861f849758ed52a8a3d8484892ab219519f628c80431daa1c3c3f486798ae214b2332cf01008a125c54e4637aaba121c1eb902e8a5f010c859446faad214ba0edd0d7013b110486f407ba76e232448e4043808641a40ed8ee9013a01ec47d90da878b10dc86b41db80f6436c22c81da840f4dd483441db808641a40ed93751f7d046e09c811b0a1d076e03d90db089e49ba0bbc45b21bd01ee0038177008641a40ed807b040e084203dc07b0c0a010c83481e71dd214d4644420783b605dc03d804320d2001c7128207078a3ba4237927d27f23efc00d815b02a24012237ce25000e010c834807b02ee076c10392810592432a1e2cdaf08de4c4a0edc07b0c0a010c834800702ee084c0f39005042a01ec7128ee902b63efc6ce90ca82ef01ec0219069000e38940de8fbf078a3ba40ad900503ce05dc10c81db25d22fbc28a41db9c4a076c0e0cd93219505de03d804320d206f47df83c51dd205a486e81c11c4a160c36e817721aa076e02c84b11c76432a0bbc07b008641a40dc904f037a3efc1e28ee902d243740ee85830ad2056c80281e70076076c085808521ae05dc31b90d90a8a35ea31bce25008641a403d81c10dba0f1477480eb037a3efc0dc904f021606640ed90d7098201a425490a30e2e431c6e78d971aee434a0bbc3d501d613043b5897311be121c6dc817721b2159626d863721c10f16302807a83b701ec302807b008641a41e28fbf24fa06f43218ee903b6001c2b281e7152624a410945659dd219f464443c59dd205a433e90dc83b701ec0219069000e38940ed8fbf02d237320edc643037a49f4258928103ce1434644407b878a076c802807b21aa199477443c580f60efe86a8353800e10a20edc35303b63ba21a9c04320d2079c0a8801b0661076e0219069270e3efc03d90d502d2123486e409da1ba32240b493871f7d01ee7b0807b2196010c8348ee900c635dc1a99373008641a41df83c5054a027438a90d3098638940ed8f2305761b720edd0d301ce020c26881df03b61dca1a9c00705d901ee7b0807b21bd09ae9c4900480f7117422490dd04d6435a021c00700863ba403d900502b2215c7df4331800e086a03dc9b100863ba403d8fbf02ce087686e819d88a643548278fbf0336116422390db1e5a03b42ba8e6f030718147b0407b80863ba40038812808707cc039816502d624ec7df90dd022a010c03d939102a226c45ac80dd209e0f84a8c90d521b210fc2a28db321b501ee021807303e605ac86e81651f7e24ec08a80e921ae0cc4827835300f6143486a803f07aa04e414c80551ec20674395871f092e436424293c521b501ee0f794ed022a143486a939106721a3486b83d5007e06640f790d301ba413c79681d701d2018c0f9807b1ec207243a6872b0e3e0ddc0c190d9090a3b9a03dc19903de434c86b81d701d2018c2b2851f03063fcc1ea803f03de03a40318073045219e4213821d0e1601ec6e782b925f108761149091043a0f5486980851c461ef437983fd022216ac37187f68cf31f143de905b090a3a248654565a1ae0f5401f90d303ae03a40318d730aca14d43e293851fe651e43de871304520ff403d824721210d4e03981f30cf10cc603981f3136224ea021c07303e605ac86e81651f7e24ec07486830cee0d4c7b0803919460cc4180830321a6143486a804321ae3cb46c781d701d2067486980630fae0a8c0c1d0c71e46060a021c1151c4a05444d880d5209e067439590d907d2241484882a30086431a651c07303e605947df934712751f5e3eb874d8072001c6b987c52596026415282ed21950d4e03981f302ca3efc49d80e900c638841a993468acb435c8638d972bae0044959842486a707ac827808503de434c02a808b03ae04541808303115604e41e981991fe6431c79183530306328c2a290d907d2435c79691a8830715841a9808503061d342b24ff385420ae48654e79890a256a737c49723da35a2710c93b023e05426b6c44721ad20b628e882c8ccb32240ad866492f312fc86c448d88a2437a003c48d000d1e1e86b867d888a437a246c97921b615d424640078cfa435c7108f61000e123683480ff21950f8e9c39004800f001c77480fb2195001e003897921b6130c07087870fc2139c242848d092e436486a83e321d11e1e03981f301a21e1a3ebc50d21a9001e87090cb01f603fc034863b000d1e1e9758786800f41a4041897921b6034400387090fad19f633e91a721b11f7e6b68ed48cfb25e486d84c301a239bc3f087df25d64b2c86580f501fe03ec7b090691dd2123473c867d1da93a4621e8ee89cdf25e486d80e109ce121c725cd8121a9388607a90ca9bdb11ec86c4dcd887243726c7c9b1209d360621d90de92fb112486f49798206432a485d0dd11f7115c86f47d79dd241a43c3ced50cf324ec0b286788ee7413c388c9b1200919f649d86798efa3efa332c50d1f7d18fe3448e208227165405684b709c2044a2b6c69f070218d4a3143578c621b341ab87110f4619942b64603848a1f5a2e7c6e90bfa) (q (ReplayFast.packedGroup 6 0xe5a03bc45300df076c7b0817f00de4354253847a80df02e40cc817f07d2136403b806f209e07740088fbf0216076c7b090dd0086398c39792711d56401423e84a521b61d0405d417f83b63d8403b804d21ba00447df800721ae14640bf80b1090a129425390db21aa3c04ab1955882ff437486b807700223efc037904f0216010c0cc81d9077d01de037904f03b63d8486e846b00ee436c86584a5038238e486b817f033208120bfc519008639ac06b90d508de3a3a05dc29f20d101be10390db03b63d8486e80111f7e010c2b8806f017206e483481d701da07fc3af928b1d5640140f580ed0ae2010c0eb81ff0ebe1f3c048846b000e05fc06f40b983b63d84235820721b601dc00894291b5d01be0ed8f6108d6081c86d8077009a43742b884c3012200447df8043000e06646d78485094e435402480b909ce1f8495987bf0f9e3a3c1fc83ff0a66435c1e981a309b201bc4558d828173081c86d90dd03b63d840cc846b00ee36bc25390d500223efc0248485262615c42618173008602ec05c80ed20d2432c14482b92556401486390910a3608843d584ff0e8901de77480eb00ed081e0ed87651ec1076e0ed820720d1076e1c2846b03b50e168d38011070a45dc28b4385a1ae43740088fbf0086436c09880e7033206b414490050ae214742608ead0fba1f942738e070a610a268c48e012309081e23581db00223efc86e804301ca075c0d38573026207fc8bb875f21aa4acc747828883b73ba407180768383129423d4077a1ba43640088fbf1dd200ec021807721b615c42618a8f0e121c3c38992530fd21f8c273848502fe070486a8e8f08f6435a0bfc57121b2010c26c817f21ad070686e807721b615c477484c3008600447df803b151e1c4c3f18e7909cd01de774800709a601dc27b80111f7e00ec02180071c4a121425284a31ec2051c0cc81a7034241a482781c1255901de00880770942145a03bd0dd00223efc774803b0086081c03b870924a609940ed90d484cb113486f42079dd20e1422691052b4210dc71c90d71ec20994103904e870b43740088fbf0076010c86a8a8f0e12494c0edce8f03b504c60088fbf070a00447df8041008604c477487271da904c61f1843d21b6108486e80111f7e010402190d702621cdc3f585190cf110862108ee921b6039c0088fbf0082024c02187271779108622983e3a1b600447df8041008643546b487190e660e5e09880111f7e0e16084810b0ee50d4e0088fbf209e068477480e30086001c86a8d7d0e72436c86e84d3069f160427b433186621164774433189a600447df800701d20cc43878761069e06640d394fd1ec10d3e269800709ee010c2b48944866303a40088fbf0076010c54742898886435a132c4d30ad2001c132890920d109960088fbf0086001c0eb80e5034e07fc3af88e5251607ac802852128b1081e0088fbf0082020c26680690ad2010c0ee81a1040a43742c0906901ca37c46b88b170eba0a9493086f5069e0a249e28edd218d08160088fbf0216010c8bb90d503b33a3ca498e6282ef1484388409baaba48ac42640118a5e026c008900502ee4e1c2c4417782ee076a008c011209e026c86e852f0ad2010c28d842121150046322809b21ba146c0bb90d7002243542978569008641a42c484431dd2074c38787e90a59074e01f826482ef026c86e852f0ad2010c0bb90052a6e3ab43f241778022026c86a83d521ba010c9c3876720d100460bb90db089e3ba40088e6b1ec2360486b80431daa1c3c3f4809b21ba14bc2b4804302ff146429641779b02435c0088043000e0d4c77481770fc24bac76a8f61081a17a20bbc09b21ba05dc33e8f6082ef004473590db000e17a4297856901d6027a04dc5350a5d004629785690086066404d8f6100aa06f40dd9069209e074400890d502ee436c07681ff0ebe4bacaae83311dd105de00890d501363d840de90690376413c0e8852f033215a402181771dd200fc074913b03fd004604d8f61037a41a40dd904f03a20664297801102fe06062278ee882ff15a402180e903fe1d7c975817f2a8a42420bfc5db2195004604d8f61037a41a40dd904f03a2066429785690086436c07681ff0ebe1d8c97587e300223ba4aa2809f212238e48654011a1b605fc86b84c101363d840de90690a5e15a4021819901da001c229801121b905fe748809b1ec206f483481bb209e074429785690086066486d80ed03fe1d8c3f1875f25d65514848809f1c7210ec882409f890a129c4bc84e68137027c83481d31dd2026c86a817f0a1a43720bfc19900863b5438787610e41027e0e9809b21aa066429781b7040a083482783e30086076404f858121ba422c39d9261030215148bb90d8813f3ba407180630106436c86f817f013e130421d90d682ff3ba402187091da9027e0ec804324e2027c26887d102fe0e1418a834f072e434a0e9c2070e2e436c297809b21aa125c003845321ba06642b48043087a435c26080118022204c802401183a6214c28e80110eb51c5e04d844f21a9125e073844f21b5026e04d80e301ca081c774409b833214bc2b4809b21ba1c5c802849708b2111c86d90d7098239ba24bc1990ad2010c7748d7d21b61604834849710a51c5e04d90dd0a5e06642b48043000e204c7748d7d21b6160483481d70fbd125e3af92eb1da9) (ReplayFast.packedGroup 6 0x22ca1a9c247050a26543b8434f8d560d3c65d8c4b0b3a19a4757434f997e433c625433186622d5219acc4b192a1fec65e43319976300c664909885871ba4815429f98560a7c16188dd18090b0e5168c2b159a0a7c46e838917ed0a7e6158807104e4b72144c7911016407c10ec21d150109ae7a78b8884cb091c5c4423f847e14e453a85350ab62a1a11fc5351c2a148c2ad8a730d1e1ab4422870309be55ca10ec55b14dd081e5408a5314ca153c35a413b8bee04ea102c6cf1c2e1edc27083a903e6547a0ffca371c5a43b20f5c36f1f910776209899b0a6a076e02d811a83b310d44b583cc83af2bec5588ad11e662bfa0e9c6750d0614146b541c18602292a0cec2c300f23f620cdc5530c461fe20c3c27d1269060e5cd8b2b163609245a340b9940e02e20c0cb292169044e3188629022505fe9a3949f0a2905de9a3949f030d051eaa484192b1a083a09ec28f06ae45e2098c4f323b504960b9837913ad047630886312475044602a8117037604e2085c377015a12b442840ed8c6a2b1a075c9551e09039e345812481bf0df431880c18d32518a05ec62f22fd027e7ef8ed0812b0e04a31408f8efa0544090851280ef01dc04f8095011e0274a26885e813f025404782eb013e023c04a86190d262ebc64584c50d5e20fc91782eb069a281c88285ff08ba114422285cd1de243f487f8f35007a16ac1ea84270f8a4e1438995bb048e091411f88f50de604f427e9015106626c40889056813f0d345038529220502765978245173d02561758095013a17fc2e680bd04a20d3484e906f0172027c778816302d240549c38fc6813f115422d8449013d02f604a825105d60d3484e80b902ce05ac0b08fc71de2215480a40b9944628cc1218a1281634294850882d1ff5027e84e90fd220243fc02583fb066a0f547b687c518a6438a04ec2eb0139025617580950bfe02761a69104812b01dc17585cd069a44148818451088a115c87e90ff2202012c1ea833518a21f1203bc25105d601da047c2eb04a22ca403bc34d213901be44d89fc80c72e545ab8b2319fa2e4a024c8e312b1002e045808f23be002c48c4043a8e6025201dc63525f5004689b8f87092244fa003c0071c9600447df80491dd200ec003806f21b2010c31b809d21b501264be8007813e01dc024906900c6079c0038535042501de024906900c601bc86c80111f7e010c0cc80771dd200ec04f80e70162413c297858121b607742a280eb29a5027e024906900c6079c0088e2525d2026e5f7851080ef01248348d8d00c7435c802852100de436486b900529fe00447df810900861f248cb92668093018c86d857501da01bc86c84c900223efc03b90d500920f5c2438de880ef01dc6c090d680ef018c03b8f6121b615d407681d700de4364021800707b6026c86a848d21ba14644df87c925661d843f0809f1abd026e03790d907b6018c86d857501da132402184870136139c77487e101824acc4df406383ae01bc86c80111f7e010c03190d5009202f405c8459087e3ba486b80e9151e4bac26340b9a1ba01bc86c808900c6435426481d7017a02e477483d70086110c3b390d68183004428c8177043902f605e809d21ae146448540bd817a030477480111f7e018c86a804900de43642648043151e1c2438792530fd235cc86b843f21ba15cc29640c180de436403190d507ae010c221845921ae1d9c86e406382160474827808d026207ac0c0806f21b213240eb80111f7e010c0038063007603a454787090e1e494c3dc80c10ec207fc06f84d709aa438486b83db29fe54d42ab864108ed04c60088fbf008640142278ee9007603a454787091d5a0f1208ec06f21b200447df854510960602085c0111f7e06640d38e6b1ec102ee3e08736813f066404f8dbc8173018c074927503a501de0088fbf034e04c2037c0bb1ec202e483480111f7e069c098807721aa012403780430662121422c81471dd102ee05c906903ae02ec25290db0216066405d84a521b602e483485750986047486b80ed090a01bc27384470e2a3ba2085c0b920d203b4021810b0aea07fa08ec0bb094a436c26080b920d203b424280111f7e010c08581d70aea07fc273819903361f748278ead26aa401205dc0b920d201dc86a80430176436c076811d097a136426d90d7021643840eb857503fe06646d78ee90c6a36d208ec0b920d202ec86d80ed0086001c0eb8575021607fc0cc94fc821701dc86a806f00861d7c975955d1dd235b4021807721aa1d7c975955d1dd24acc05c906900de00447808177033902ee05c9069066201ba05cc06f000e02e47b080bb09a612941a740bb80de436c3c3804300ee435405d8ee92aba1c2492992eb01d6018c19a810b200a02c40f3904f010a07742608091000e4aec2b280de8217039c021807721aa02ec774955d0e1249c493340e780223efc083810904d502ee0c180b9802201bc03b8fbf0172413c0d0813108b23ba486a80490086051c24283528173231c058900500223efc084807721aa010c00390db0172435c26c89088173130493385210e864e146b9407780de00447df804300ee3d8421c90d704ca436c09880e7034e0684834904f08a63ba45de870901623ab480240b1823a4e2203bc06f00223efc0218007094e0164058819900ee3ba401d844b21b603ac547870b2446))) (q (ReplayFast.packedGroup 6 0x2d9a1fbca6914c216543498e7b07ea145c09384950bc2131a126c24d0aca18f417c854b0a460fdc2738e030476049c99685a518290fde17c854b0ac233c217cc24d0aca18f42d5868f0b6a39ec357883f100e451402583f50d0e148c41e82fd0b2a20641fb8529184633b44d3944d05f10fde403914500960fd42ca881909fa28b44468a6305f326b417c848f07ed16d668d852914f916ae2d58d170a5229e22d5c68f0d5e20fc8ea852309ce08ec70181270626308c2d2c529145915ae2b2863d0499159690685650a5229f42a68a048acb2bfc2a68d1a8a7f5534615435da66a08c2126c56506ba148c29f89990ad62474273824b049a28722b5c6ab28f255fc50a453f86ba15ac29194d7015a18a4a5385a51a9e38fc3bf8d2286bb382c2b5945d0aca0bbc118937f0b4a3454691853f06ba51e22d2c529216515969069436897f12fc2b28aa88b4734ac0644565a9de50da25fc6870d6620fc25f945d28a2185c99d44bf913e156c2ac83ef2316346a0e8c1d120a23bda0e8cf1f0295005e2f28163002d043e7239050813f027c7f3406583a2021403290391d8240dc25f95fe80cb0744042806502be043c7898f1107ae48d2242cedf208e3fd2221c563124627fa1f1c93d088631fa136c539127a31fc2b2861907c6318c24283f50a2e049c4fc826c890b12144fc9192874f168c63186190f8e32047188805100e203c4138c83074e226a2d1cd871992397464145898f9a08c21f1c8c9190a0f8c20685390b0318a405694a71c7d1596a3c868914822b14096856506261e5430c8a1b0d9d1596a3c82471689110e1f194791482036c64286e9168a1f1c1238c8108862b1409689508887036c64286e919064514402880d101e1e543e682311b0a318c31780cf18e90f8ea3c85a914822eb45fa83e301b632143748b450f8e3204954880d0f2a47cc1898231025a0bbc56243e3a8f22eb431085a917ea0f8c9a28c8487c751e462c85a917ea2eb42b28c6308862b141f18df68887316463186210d1231d44fc91650d6a10ac9f5828704620de434184428acb31645d6853928f218842d48bf51c4e529c09389510626069c640879123aa2b143e386330f5e04dc36c82ad071a0e8c1438707046114ce09384a48a634514615452f85ea216c4d0452da3f6086a289c53b0dce17f43608f710d91143620c80f703b63faa27fca4d0ac2293a27ed553098d02f630880bc8237046c28b44f389e628b227ad1bf2682232c18644f3848e131a273cfeb018913462b08b4287931b9c3e383c916d22dbc49e8b6d0b2618d45b8853d0fde368a1e4c54b152e2dd45c3854b0c62139c2cd83c909a22e12273c6990a9614dc37384ab1b46162c5af84e103e63d8c5a98953076a44c458f848f0c4e26ac5c144d98d1214dc17e44d38c42226a052c5950149134635185f7236d13263399548898f28342b08a0e898302e43e642c38dce0b0a1f9c5a307e512b62098f0685ff19cc17f42718b4a09c2253c59d18351296ac688ba83db1a3c646419d832a1b4c36a86d1233a2fa4162823d03da1e7412a819d29910bf630982fc876f18441db44a380e63a12250d54b1235125e02784f4891b35d48c04401805a1002245c321144911de30e82ae88df08341c885cb1b4e11966cf952e88a304b42a8943486d7184c1b5444b8f9a277411d85911d5d110e1b8836288670dd471543c780f20f1a213cc8107023392067c59b019d072e5d381ca88434be497441ad87fe30f455f8ba3166630ac30b8657104e201caa981ac8813206423243ff948e30aa1fdc38902790fe64908de1090e27ba0d6c93d187106ae30c90ae834f0f8c310824905661a2c0d58313034e06b4a2a41ab8f2a475436787af03560ea21f1c2490c421a2c3c287890c6646fc3d98313075206a436743dba9120ee21dfc40d09de14d45018f6f24fa16221cbc40908650d3e121902d22d50cd61ab833484632d541a7823119710d3e1a7893d197d0d3e1ab834f180508c61ab8231197e0cc47638334870b1864123921484630d5c625823118050d5e6018357197e0e14093893d2b0a32e45aa94bb1e9d0e161c28c9d0c360d5c65f8c03127a32e45aa82470be60c4c41387911e9e196c40584930b690e161ab8cbf070a24f465c4385980618641ab8cbf12ee14e45aa82470916226c4a88827115e32ec32b8be10bf618b4013435798061aac1ab8c95070a0e5c1df840d194a1a4c357883f108a4754381831304760f1465c944d0c322edc4ae8a51118a3cac99243c5a6b20d346ed43bf870a300c64e861b29763f421cbcc03072e3f4465286930d5e20fc8ea8313047652ec65286930d5e21243db924107b622ba1cbc9770c32187430d839719710e161df8127194a1a4c35788490f6e0f1464e838507b70f6c65c4385918a329434986af107e1e0c9a0838487b7300ca268939176d0f1665286930d5e4d04601868b1c3632ba1dfcc03078a2b521abcc03077e2b541ab83c5825a29421abc3570826300c65286930d5e20fc42291d50e060c4c11d8a671d5e032c65d806d197a16dc4628144877f2d545288c03194a23148a8883f2682201c3c183851972495c1238ea0870b25dc209820f195e3abc11d8384869f0d3c5aa4397993a22ec5db43858d0e386c64e86250832535c5db861d178239c21abccb918061a3c5aa86192afe) (q (ReplayFast.packedGroup 6 0x14073883123a22bf46148a7118de349c09682f50a2e0fd41c24005a3a200146378c29127a349ca598d2c800b0014093893d016a474404e805918be31b430f824712dd016604e91d1000a049c49e86e90d3e098c02c9375260e0e9c1b983cd06f214ba02cc263013a14a48e880e7000a310413b8059127a16d408780f1013e0f040eb83a681e303c477581611d71075e02c852923a2039c0028c4104ee098c3a7809d024e24f479886b7108637d409c8e5909f216643ff8d28813b14a48e880e7000a310413b8059016a24f42da810f17e2305461382630c3e03c404e8e95185618bc447849103fd0276294805923a224f4073810f0b6a0014620827717e2098c04e83730dd24dd498385b7079903c603980f118ba0f0425140f182c605ac7f383c120050276613809d01e23fdc84a4005a3a214a40738059127a16d408781d7076207640028bf104c614a48e88279016e16ac2d24005a3a214a40738059016a24f408785b503ae0ec40ec83bd048a2bec6368cf1025a098c76480050f22025c40a8bcd04f236ac2cf4245848a423c56042458b2604b44a541d995fa30a46378d27025a091c7c68fb7062e09e47d941d7a3a214a40738059127a16d408781d715fa30a4693812d048e18820ebc52901ce075c02c91d117e2098c49e80b50b6a043c5558073184e305414185930ee2201c9df927e83af474429480e700b224f42da810f03ae17bc096908f15f5075e310824704f231b41318fa91f8205847c7410fa5de39249a39391086a3a8c017801b006209dc47e892f15a22ac45608afd15f6098c1238389212502d637480b50bfa132436040b5816a039c4188e26816b039c05a8e2701e7013c48a40f197e230a45cf92a7184d02d68e880b5293e23da05ac52900b202d41b9862905b20f048e885b50dd238248af40b5a3a214a407380f107760f0443884211c4e474c2da80b518821a0c378831101e607dc4d482f9048a309a079ca9103ad03c68e882790b6a03c49a38435093103c68e88529016a039c02c827918ba16d407880b71da622148e983b1077a19143418365054103c60178c412722043a05acbcf0bca2e7a02cc0e70dd2474430280b504f2016205ac5fd0d8203c43399549016a189c2e28abd1f6a4f4202cc60501ce474402c8831254a4e4471380f30c81016607380591c4e015448a40b795560f041a7405981ce1ba48e880592722076400d8373016d016630280e723a218dc72080592aee3b4c2da46378a52181407391d10c6e19a41e08c5d021e16d2334c6370c832aac2da41d9a722076400d95768b6b28b451e85b514e118de14c904a8c47058c7fd414b82d2052a24cc4990ac518867d38fb902c23e322fbceeb02ce057476884351d7117be5f8812d1581167e3748fd9294a34a224ccc5d02ce17ba1a7c10f18b904fe106887081cf04fc37480e7201e30a2073c13f01ce12642fe85fb1a4e091c1a78cf3022634b224cc0e7027e1ba436086710d46564c679893d1a4e091c1a7cd2d221a12ac2718d2081cf04fc37491d1069e01cc2cf86c10d4631bc5e78d430c3a515c07387910e06126432c85e98c6234b224cc4e1093211a42068cf28b3f04fc8e885fd0bf6349c6378bcf05ea394c696434f827e47442cf85fb069d167e09f86e923a21b04351834f98de2f3c17a834e85f3091c17c4311a8f231ac69194b31a3d04fe2cf91d1062204fc2fe83a78bca09fc2808c6c827f1ba43608675027e0e9c6f391828bcb2ea48478bcc827f474429483110dd21b042e6813f0bca0f042f045e5874e0dd490e86e90d8219cc33b8675062217348e8813f0bc209e497c92391aba040c23f823917c5178613c86bc827f04fc12843a7862247441d38857260e03f4007914b05de47ea1d3c6e924990c4637483a706221b0433a85110dd21b0433891d10c0a0dd442b9375260e3c6407e83792296176c8b7823b0c4e0e3c48e45db85b21a041674311874e1ba42fe85ab024e215c98383111e3216de1bc80248b57115428b44cba7421cc21d3c5ab0bfa167c37491d1099631b412384ab074e156463444cb8b3e16ac2fe908f0b6e166c69443118c6a167c37491d118da164c30c82470be60c4425583a7104e311c6c384cb18bd16de2cf86350dd200948478389194e361467884ab11d6347a2d5c59f0b9a0dd48e885ab0c4e05dc3248635207e3c5c8a18163147a16d68478a6e8b571ba4360867122dd071e1ba91d1041a452c0e3845b1c922aaa2d2d0eb201605740b181611f863bb49ba8f428b3f12aca3c45298a5216922b5c561166114a62b585290b6a0fd42cf85db0b3e16d42b586e913221b248e885fd0b562de42ad874b1715167e2b585b50dd21b248e885fd0b6e167c2ad874b18fd167e2b585b50c6a0fd430c88a90b3d176e2cf93031019172e5e28f1a8b6f2d04636824710e516d637492bc8b57098c13c80068ad726442b582668b4b51e42b5c6e90d921b1433a874b0a1d15968e890228a531ba4362812724891496653837d19a513f63448e42892b113c287448f9f7a30aa1fbc6d10b150be61218bcc849b0be4126861125c10be629283f705f2148c273824d091e14a444e84ad18924b82247c23b137a12b45e88c2b0c3a3ef21fbc24d1b150be66948529151509362b5824d05f2152c29186cd07ee14a467a85950efe145c0938c150bc2) (ReplayFast.packedGroup 6 0x91c04e891c816f14a46208299000a47449a3809d001e1ba41e0919b04e6403c0cb8922813f0274a3c4025813a00e4294899f001e001437491d1004a027c1dd83c1075e03c449e84152aee03cc03280b7024e04e46bf8119022e183c1b2810f136651e43458247106a3132087c99f145a43dc27f40b7804a474437485290072027c07883c1001e1054abb8005013a03cc05b90b281e739249a3892f0ab64482078d00f04f1027e374809f201e474413c40e784f21a8c2f186c0813f1594012800f000a1af421d8922804b1ba48e88ea3087a113c22a80530852403c49e85072306034407d907301ce38d41bc8511024e027c843809d001e4744a3c83e3048e00946a3409fa0e6027400291d1013e15cca3c83e326fa0bd43c587970fda42ca073d1d1013a0014374839f079a1ac41b980e7013e15cc118838907c5039e5ef80b903ee2a42067c517016b013c08d409f9ffa148485e409d8dd2162c49e809f041a14a41e091d10dd2001404e8e7f001e125c620883104ee248c35e84411c01027e37485170e96235a01cc03928f213bc70040398dd2280c01c409d886a162a04cc7a50e7e14743bc407f88823e4a032c7a50a361cfa01cc00f000a1ba48e8893d0f8e389c20691d3024e13e433d886d04a200e41ba8d8701320274032809f00fe09b204fc68b0d420bd49be87910f16202c3cb872d013e02d48a28d4b0a4e2a3205aca890a4e351a04fc2f50d42098c337859b063a050c545409d8486091c5cd8be70ffe2f92032c06521710266302937526924a3c0e440658a5247449a38ffd03320e84771803f2a76418c1e090a6807324f48e9867b10da094400291d11c4e4d1c093840d0dd21f1ca53800f01e631045968277007201945cd807f05da317203fc527148625445224065a3a24d1c620827700ca001429390b280cb14a4128800f000a31741e090b3007b050c2518ec0807324f412886e90f8e003c00291d117be09b49be87930e0a00f475b8143007205ba01eca8304fe288201cc0050a523adc0a18fe502da0f04311400f800a15ac8e880050dd2131c3e38039127a13f4007803d05ea019409689a10f221e2c405807f17262e145cc84fb20fd01fe002893d0dd21f1c03f8b83172a37ac1a3407f800a24f437487c709fa474401c82f50b260d1c17e8b8680cb158454d403da3a21344002400f800a131c00785270dd2474449e87c709fa00e401e85111c4e145c27c83f50a0e071c57a8b8b168a51e45c685930b5a0bd4910403da3a20014263800f0dd21f1c01c893d09fa149c1ba803d0c0a4dd49a48497047a2e2c5a29479171a183c17a807e807b049c01e91d1000a0dd40bb84c7001e1ba43e385270e7e45bc3078065166e2d245c682f5027e0f248c640658dd24744294800506ea04dc09384c7001e1f1c49e852700ca02641d8820d036e132c5c59479143a0bd401988a306624cd43c5879707121fb204cc0650dd200f48e8800506ea05dc39f916f098e003c3e38039127a149c90e8279095651e404c84fb170102665c5860f05ea164c09b8127013237ec441409985ea164c27c911d10b21e2c11d9431266a4564118407f8b2620444038833184a43b2032c005098e003c29391d1019d00f600284c7001e149c8e884ab1e7d003e49e800e80731a743508b48801f0194007800516d2155c2558b6a801f474481180b50a52003c1d79016801f02d404e8375001e00e404f8103007a181442b81cc807b02d404e800f00724be41ba921d013e01fc81e80652472420c73f810304a23ff42638aab007a0264592409f84a23ff48a5903909c62f7a04cc47f116e40440dd82a71e8900e604e800f05ce027c05a809d001e0b9c01c82a51fe2066476080e9007a0b247a280990e324bac766403d816a37542194039806e086c760803d00723ff41628f44819f12ac5a240b5800a131c0a191d109a1027e21488570a2d02762948065000a47441e0820d086a07cc263901709fa050c79f8837167d01961ba8529098e001437491d102ee173c04e959300ca0f047f4901702862cac5a38b4b1676263458d40658dd2173c04e959309fa09441ba8e2b23a200140bb84c7016a027c067921b01ce1a840a18ffd2022019458c8b23164e04a44d087910f16202c17e406584423fc429484c7054e405c7a283af260e12bc08884b109522b347608fe120620b745cb803d00c9039e1288b4b16762c6c0c1828f2135033e374813f1b0d02d6093942b0c0a073204fc2511f363ee40a18182813b1b4c33887a522721b0422a8b0d043500160028b2f23a22d0417a86e90f8e24f45bd8b790d3e02745b38b7d0b261a2c317809f0a1e0fd40be8b74813f13e43a98b751036033a04ec005127a2de4374809d165e47445a082f523a62df48b98e53163902760028b2f23a22d0454c84c7025a26843c5879110161a2c3ca809d16ee0bd473f893d16f62de434f84d916f902762a8893d25c62de2002c00500b31ba4807400580b2474429480e7016a24f4002823b013e098c04e92a527224a8441880f1021e2aac2fb83c10295043e49e91d10b6903c602c91d101ce02d449e80050476027c131809d254a4e4495088311d4e3f047c781630b69027e5f88a3d0bde317c636861f12dd027611d80730b6a4a6404e8bf10bde2544636409d84c60a046138afb1a5204b43ff4059927a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b437380bb010a022404381b310421e8c0998001010215340e8408182b602140448087131227241ad92a312e2154c5248996800302ec0b686e70366207c09987db10421e8c3ac8817010205f40ad8085010e06d44c4835b000225c44cb81d986de1c920dac0bb0366207c3fa8133101e0214044854d0a8e1984308884e83670224043860b026727542b089ba8177020445a85611161003600680810ab222d2006c551001a37143ac855912621a2c367861113a900360ad85591311002634492e2800318440068009000202140448083010e154c24f8e19254606d40d981f507fa02ec09941d18c2227320b6c16d010302040e889d883af14d450e41d1810215844e0413f8106021c0e8408182b6020409f41d18c3a458a0b7c6a51f1504fe09f82ef02de021404381d106b60df48e641d1827e08c447f8083010e13fc48f88d503f6090c15583a882df04fc4818969010a021c49293170486236209fc1d103b205bc7a980830112021c7b4813f03ae3dec6ac88ec83af02240b7808303b2082c0ec8083011205bc09f8f5326f63dec0e88e771e82081c2908f7f0ca2020c04485dd1f05074609f81d902de020c0448f531cee3d049bd8f7b03a2137410b8f7e83a30224041820a82df04fc0e880dd09b60e6c0b781d683a304fc0ec81d11d0e020c043937b1eca08b4325937903fd08b604380831d0e39dc79c847b1ece085e290820683ff4794018811726e638cc23e41d783b23a1c09f937b010607640438f6b0dc63d920e8c13f248e075c1cd816f83a20764042808302dd075e9af813f83b204fc082957c827f07fc09f81d683ff076409f837703fe259c0e641ff83b2020c0448f53010e3da41b082171ef504fe0ec80890106021c09f8f691ea60d847bd81ff042f020c044864d04171b8c7c241ff83b23d4c0c5818901a602240418f530c8a3d740a88f412166057c42b8e9a827f1b2c09f81fe840f261c1be896c83b302b40a5813f83b204fc96741d7a892075a0ffc0850112021c4c589e30c16208440b87a310ca0d6ca45823112ae1a94180893e83b315644cb41d78a2a140c24041d1a6be0d520e3c64312fd020629d86e71b36162c2768081041505be7a886e31ea9056e0ad816f030714dc001417d832a26da0b7c16f02db230c042808913b215340be87f502da151a0bec9f30112021c40f860a82f31b2c47c416f93e6250c0b783790112021c0bc89eb1b9620843d192d713020e444b2869b25f905e60bc80850112021ca6b802513b2268c2a589cc82f3245c4f988ef1286185c0418087048605e43c082b082f3022404392ae82df250c0ad808702de260436581792b2223bc4f5824713ce27ca0bcc15b1b4e0834232416fa5ae1e8440b80870112182c4f9416d89f627020adc14b028615644ec414b935e15844e241438a72000a09fc0890106021c24e87d90c1504a62d486ab00ed0466a2682a507fe210442287031856137c6a6410f84a23eea079cfc7202a056c778401980323e22078ca2d266a13fa073c35d28f1033655182d0816f18a487740b582f2301a04fd38b05b102761898f94813300d4184955080cb502c12a405f84ea0ecc1a04059a38a085a01ec035238a04e201cc05f00a21182012cd531f9e535c2b740179c220f42007c6eb0fa9001611390f48007027485986e9004a00f428786750d8200142818517026e14a403291830782000c00791d106ea05dc01c809d00b224f413c8923088231743a894790c8613e4293801707c634142cc8d0280cb1ba48078003004a00f42878517026e0dd490e88d323a209e44f2809d1fa6000c012803d0a1e145c09b8375243a234c8e886e904f2279433d916f24360aec16085db079900f68e8803d0dd203c201ec6e9201e14a403284550d6e0fd4001802523a200141ba8177013a00e400786e908760264491916f07820ebc30785bb243a21a409381370a16100c50e8235119a027c324829f048e00f427f8289266900f6566950f0a4e00f42518f0d1dd631c4643409f936628b427f85b3040d0196001802506ea1ba48e886c10a0e19dc33986a315ee144472c80650c0a10a498393750806033478c954704f222e42968361047101968e8800f004a000c37486c10d46141c28881351cb2100c03285e1004a1ba42838e5906ea1b0457b86730cee000c04e80390a5247441e080f10206487427b923911720aec11c4065804a1ba41ba86c115ee1a8c33986770006003c8e88d5d08ce034c8ca80e70472258435e4003804a0dd4374800300ca143c2e085bf15ee1b02032c003004a1ba433a867b0d8216f48b740038476000c04e86e9201e145c093826728f2254448e40038a5247f45788251254a00948e8800506ea05dc374805f04aa08a4115822d00ca1adc22a843b0132000c165894706950196374900f004a08ec8e8800506ea05dc04e800f0d82141c338868d0a223f8c09383f504ce25d4a3c891d070a174c17a8482804b1ba4012806500a224f4418811b0a2211542834065804a08ec00286e923a2027c1fa805f016a16fc41892a504a209549c88373201e0194715860f058e02dc0e8809d145a13fc14487cc816f08ac1148a39236502d6012809f0dd21b0428386710a223104418881d0b824e5a04fc025127a20c428b4025813a42cc0128517004a02d449e80b723a24d1c007809f1366) (q (ReplayFast.packedGroup 6 0x49c287852323761844a3c896318f50e5e06b823b1166186c60b91ab18c10e260ed81a307120f640358a2a871312941278127156a258c50d41db8346076c1c4806b28f10e4e2ad8c2287131a3c5618c75175618744f441db8346266c209853503b6139a0d1c1a318ee30c45828963025a29e21c2c0d710f2427a1bfc3bf1d690dee30981ea86cb522c318882a86c3044c12b435f8d6a08c21aec6311aa10d6e1be88d086ab18644ca8f4f0f5e209c2bc865a869f0ea44e787ae869718d432b42db8c6a2282043c6350d2e021a13bc6350d9a0b6a074c0e902ca09da1a3cc1f145e219a043c37d010e307a199c59507f10cc61c08fae863b51d485b43178c6208f2188cfb103e60df457143098d165022163c61b066508f640d886327be1dba0f0c1e10a4208f210bc83f23aa4d0434382c71c36085a181cf950f9a2a120c0c25103010bf63128bb51d5e3cbc20c85a285f30dd42cb953c85cf2f7c16ec58928f10b568af8aee85a31a1c096835114f10b2e20684b48593186c7de42c7a7b21f3462242b18d6201b455691348543227c890426da3aa1f348e1411783c209b2036c2a11a4e01b408b8d2f018a08ec614868b19e613d4696861529c2346208bc2a1127a349a036cc2900da33541588795109247543d7811719520a8469382ab29ae2bf41af8a70822f0a8469382ab137255d47678ef9083212940368cd529ae2bf41b78a49058e4eac1cb87c314e2045c0fa8dd306c90b1e29186b90d6634ba158c2ab0542349c2528127137255d47678ef900da2684189933518de08ec654882314921ae41e242a185622dec1638d2118520a847a742c7858e01b466a8c290556224430c8f7919520dbc0b783791a5a18c416d42c798de01b466a8c2905560b1c69082c919e618a44648d2f0dce3764654837b15fa4d0c53842c98c3601b466a868905921b3c2a58d1885930e043db83a2858f01b466a8c6f070230a41638cf30a9e187c21542c780da335461482c7291634b2163c06d19aa0aac430886723aa1edc4a082a915f90aae1558c28851f239c16a828e85570aac6938bcf0bd23c2a155cbcf127a0aaa160c6a5057717f48db42ab857634ba036c06d1a42156468c406d830601b2150c5491a3101b6614806d1a4e0a84697806d1a4e210441f8807055501b66978c2900da2f3c1608d211a32093c062823b19e6186c2a58fbc85830ac46938d2f05821a3c42088450e0626e41638cf3083255d4a6b8ecf15fa143c2a885232ae634b2163cde51a590b065e782bb80da30a2158cd2f1852210441f880716f6091c155d1451a590a861238b7a80db0a944dc82ab10820a8441f91d500da08ec3e682ef195101b603685b91d5d01ae17a8695235608ec062806b24810aae57e868b10820a8441f8d21231634b2150c841107e4754150920306250a861218b7a853f39ec2ca83b6851f092426942898b361fca141ca0b11c22ecca284281945a130427f427185024f8a125c24b1de5093e03c959080931a0c17985410a2900fe138859d108220fc8ea91b11d5e21fca67860f007e0a0c02486830606379c1274049a99e1b6c20985f9236233a42829009026e0122141ceaf04761f345678fbc807f1a9c01f887f2b360a06180839106da0f6a138c59d10fe3abc0248f5b0a6a51e2024c5f9049e09c4024802684ff0a946df861d04763ef4420883f23aa0c4c093827b08de0dd4804427ba9de427a00ac23b09ea20a43c2861d1f7a196c15984e1012637bc1bf40018002005213bc001162d09ce000856684db000472b426380021bba11ec00125bd048636d86d704f60f2c97c80ff272900fe53385f9024200fc13184d70b3a08f2131c59d0bf204842f885df0826118a090c03f009310c4326403f807e17e42ce86a7252e009c02484372a42367c88240498bf2449c217859d0bda46c423d8121087210f402441218bf2448c8d8859d2a42170c88d8ab70dae121c87c8f211a2501262ce85f90bda397c8c38469082e27d40248405024237d41308a7e807f00fc131862d0b3a17e48d885f1049a104ca908cc326ba138491d42638bf200fc316859d049a44ac21c85c30c1e517a01fc59d1d5e17e48d885a90d4e44bc2f692970bbe10c421782631e06449c262824d225610e4a90911b156e11f401f90f90fa6448a131c43f049a44aa122d35d133e514211ec6a70c9a17aa0d4d4fb17f504fe12385931e9e252c74081a9027d08e6318885c83ef08e40fb81f519b108e652c81f914ed08b669c958f19c1085e9ec89fa84170f1492042078d5e20fc8ea8313219207fe357883f23aa1f345698cb5229a326a0e8d54d170d06d69998b88836734ec73f8d32835f07cc270951e82fb031420e8b211d5d05b630e808983f202220adc3e907e217d20a5cc7d171209fc5ee413f9ac22032099c39323ee0cda085d4cf1a5d02ee093810a811355c4a294087881e3d8a042c23f1c4d020e242816102d63b12040d5471ae9000609980010112021c6e48840801b3b3c7274001801a056c044808700021e04407860b131d00060ad800d0002240c041808708ed0036000800d11ea003405d8001010a020c43a81f5025a06bc3ab87b50751003605d8083010e11dc31987b3075207d44378081001a28b2040c243145900363458083010e11dc31987b307521e148df8313035204fa000c00d0296) (ReplayFast.packedGroup 6 0x2f466d83470c3632c45248cfa817b025c00080a50a2604b434586e701c207d49a1932718ee32c4365836f05aa02f2070c0970329029630c8001025a39fc05280e103ea4c9c659813f16a5038604b8cdd0b26252c5af40a58d16000473f86e7012e29240528cdd0ef6331c66f86350665029600086e714920dbc096868b1cfe4d0c052863f231a02f48a9880f05e631e41c58c7a814b154c57c813f20b902260008089014a03062088535122902f60fa88d1024a06c2052c08906fe0002044c09719c22c2c0fa8e051a023584163406787ce30ca004c4e7065e4902000c00900ce00241c98001001215f405281f90aa21a2c0b680891ab60d6c30d837d14224c9c05e8f9f17ba14cc68040bd908234fa044c1f90112183c3088cb50ab60bdc1be834710fa1e3c11d8d17269629ea044c68b011102960fc85510d1618641ad8f4f16a50026a3c809700020cd466c8b0306fa21f453b4001801203040858001170251e404b8cd9014a34cc7f69402814b51e405293d928ae08ec5ea84a71a6e02f469a40a5812e33648ea87af1fda0e8a000c0a502160304a3c800100cf025c96a400185ea1a2c34d8551012e07e41c0934327f605b42ad82a906120f9c18c878f025e04ac3d887b30f5a183c30c855d0abe019c10f823b0f32454c6ff9369000218ec329811704d2038413e80ef012604641b782f105b104665eb934b17b1042e0528009012e2fcc62b8a1b18ea1a2c44487af048231ea060c0971c0a029400480471a8a31f46708d39162618440fc93cc814b002404b8adf15861fec5844009821600245818b0b012e2b7c5598a9b14022e943d7839f127a2c12004c09702160464a3c868b001233845708bbb014a0de466f868b012e1844318885d0d32333a052c301012e40d40918cdf050e029466d400982160464180809700122f540cd8d33018240d469b82870ede20840fb8d60818300241bc8d370c62030468a419b821604640048bd5138e34e418086cb02460de47d28d35001b092c0064009a8f21a2c0858119012e1544004819b03fe0de40918d450c2208b2091c301206a0a6c4e593550c4e3d641b786cb0d4a070419d848b2696393c91b812307c907fe1c48fa0833707e42a883a90f5e09045ed40098aa200245eb8f4f163d00260fc85510d160c040cd86190c7e0024468880f0eb20de44e5903502e60a1c228876f14f9066e2a8868b1a7a09043d78888823351e430e80970d1607fc08c8ae115da267c2a881a71a66189420c92371a6a0d2c1ef8aae8233025c34581ff0232066a0ffcce102da34e20cdc61d0d161f9c3d7809703ee0ea40cac93d19b5046604b8f4f034e2d7a085c841268220fc04b86ab0d0e1bb40858195033604640ff8ae11552069c37b41ff939e28645eb419b812e1aac420883f0dda042c343819b0347273c1208d3c833729244cf419595662c14a268aa114922a9a085c0970d561bb4365810b06de3f62085c10b029f053c5ea410b908221243db88450e06025c0858adf16064fcc55d410b8216210441f86870c3a55c2085c5a910822114381861d06960e9a04bc097034638140858841107e20f49a0868f23aa20648a98397032a081c0ff8b0317aa51340cd8d3319f2187420c938308960d5c180836d056e383c69b41ff83fe081c0ca82fd070907fe0ff83b30dd6065404b81a30216210441e9153107e2064365830106da243c76587770e4a0a1c307876f071634ea0ffc207032a025c0d1810b108220fc8ea868f01ae08ec18681ff05e60db448783b7845236fc75f43b3876606540d1810b10824d047028bdb1612066c67f43b3876618943bb8207032a0bf21d9c207032a068c168810a870b081c0ca81a30216210441f91d5070a2f5c79e8cb0870b081c0ca81a302163684ab342d197b6513469e42079856068c085819529de2e820cac3b30dd606545248097032a0ecc48786cb0346042c06b82bf11f106561d981a3021621049a08e05032a093c1038ab305ca305a103c1a302160ecc12780d704761a3c1034195832a068c0858841107e30c46588b0525b204b479382d0832b0ecc0d1810b10822114381883f100e273c1c28629146223e46158b09196a06546ca878c87670e5c0d1810b10822114381883f23aa4d047028b0305ca33e41d986e3076e039c09384a52ade34ca1dbc3970346025c0858841108a243c69b82871cea20ec1d343b3908220f48a9868f1c5234da1d3cd35007e34ca1cfc247132904665d0811918610bf60d1810b0d1e081c11d82fd01ad0e5e0d1810b108220fc702857d2ae20e262ad86111a35076e7a78a7883473bbc04b410ba75a068c65b810b161630dc7028a7f025a4cd43c88795058e34041278d3f107635120d1c10b0346025c1c88d45060240d414386cb0c6211cc69f9591276d068e3808b130c521dda0a5c6e11711042e085814b06fe1c020a5cb8917ba187470287f9237e30dc04b8e6123e634bc7658cb682172f7430e8c371c0a025c58987f9237e2e2473091f31a5e0adc65b40978346050c04b8d3f18fa30dc78e8d44812f050c0d18c3718fa2c2c0858bdd1712052c6a18d2f012e46c4680410b8286068c0ed8d010c361c043138c7d1c0a1fe44048b891a8a529408541db8a66050c0d1824f162631f461b890d1a89068e1c481db03461a3c1cb958d094a106412795751d9e))) (q (ReplayFast.packedGroup 6 0x4c4423a853b0d1637740128097017e01ac73f82771a821bec5c240bf804a1b9c05e853b017e31dc0608d16817f0094000931106ee11d405f40c185ea0cc205fc025074200040bb853b017a0d146ef80bf09c2116c8038db0817f366c01240bd817a287c012800114fa02fc2d4824919d613fc12b8c3a817f29f403587fb147d02f653e8001017a298ca6b811314f102f653583a1004a156c53b80bd0a2629e205eca7d0d161854318855b14ee009473f80bd14f501ae012806b058202fa035cd17017e01ac5eb8d3d018233ec30a80e101be32c2070c025000234f41bb8569060218c4a4881b2818300041bb80250dce0d645248cb0817f025c9ce8d3280d701ac04b82a500022e0c1218e1d05de32c204bc93d004901ae01286a5057600942b482a50d4a0e8453c82eb0a7606cc8db8b8304a218d40778243214e059c2e5406785de52ea012c067004a00040cc8841107e211442491d50eea1c0c3db809700d6535c062823b0d1e02fc66f8c2b13a233fc5c3861b07522c3c1b383a30626484c14281d505c218e4074406b804a01ac012868f018221044228703107e2064070810b053e305a085c0c118550386012868f0182025c420883f1032201c000836b185503060128841107e1a1c0d180250d9a02fc0e88d3c817f483401240a599b6337c6498631060208f204bc06700ee025c0128841107e475405287cd241a00940338047108221243db883f0f06000466f8bdb196a0e8c8a38371060238f204bc025012e0002049cde703ad02268b3884080cf0094033808901262c7ca268b30812700940338001170e210441f8807228a044c7cb4089804a019c0448841107e201c2d48da1228a0b442984089811202940128067108220fc40393332aaa32d2044c02500ce036c420883f103200047ac890f07224f54143829b031606243b78fdd01960ad46d38df880cf022403380250002024c61a8097847605f2049cc2b0c62009442088450e06024c78d8ba080cf0294044802510822114381883f23aa4d0404980010d0e274c3fc8067012e48343128b8717b60314a2b827f18f5019e00082ef00cd024e012800129ae031411d80a5186a024a052c8cf0049024e01286270002024c04bcfd5241a55ea049c0250002535c049920d19fd024e0128093241a34da049c025108221143818de51bf10226012806ba41a34f2033c23109be32d2012cc37004a34fc1358067000230dc0358c7d1a12009469f853509563384a169403171101ae6a280251a7e18c4035830100020dc461b8d1d0d3208f440181b480d730dc65b80251a7e01ac3c582650f9901ae0128d3f00ce34246a285951a3a1a6461b8cb705ee277427c8f9107ea0994840402580d6019c4ed80890002351431880251c0a481a044c4ad1a1101ae5ee806b012e32da035c0011a8a18c4044806b01263384a3186991a3901ae0448d4518fa1a6c714886123aa01ac5ee408980020bbc1bc808903fa024e23782ee81130de4a16800106e20c041b18ab71a8a18c4033857b0112524469740898d4e0d3419c406780ce34fc20c800100ce34fc4ed820f0126022465b40938126019c69f86250b9208ec6a286310002535c5ee861d05de13ac1748e731e35024e0338d3f0c4a172411d8d450c620004a6b8bdd0c3a0294365837105de3f540988ce11e36209c412878322a60acc156948b01260a1c63e84b9277a32aa052ccb70002019c69f94d717ba025e6a2814b186d02260338d3f0c4a172411d8d450002535c5ee91b1017e34ba035d481186d019e03580010112019c65b8bdd186e0bdc7298d4480cf209c0008067015a095a033c09700ce1b5c25b8d44812f186427092b91a8902561b8820326c902260898d4480d730dc1cf8b8880cf000444088771a7d000603380010c2229f2000c067012e28b452c800100d629fc044868b0a6e0812044c067011229e4000806b14fe28042a985370a1a298a044c067012e2964035800114fe16a43738a01145a131c0ed81a71ef227dc2a984ff1492298a035c06b108220fc0338089073e131a044c067145901ae0338a2d00ce28043478067011201ac04a958d08321294aba8ecf024e3be429186b3107e211491388190e0629f433586310c0d025606b823b012a154c164409580ce298a035c067143e18740358a3f007e526453d408994f2019e0008067012a022406b823b03ba2c1461893f5108102560008089012a019c34783d9129e305a04ac0670002025404480d714762baa04ac067108220fc8ea8001025a0c4c11d80d7011303041bf40678112019c0708095012e019c605812d014a2eec00080891cfe3374124895080cf019c30c85a9012a07d40528001011239fc6d083a90f5e201c8ea85af2ad60e1a033c067012a07d40528089000215a407791b70d4a042a033c09503ea00040448e7f26860e04033410b927a31da077c5fd03663d5c5eb4095814a022455380011cfe2c1c34b809715be2acc31a8f0b012a2c141608ac2814b00040448e7f0a76025c28980a5160a2b7c58386190d2e18d40778ad306fa3d8c0d7886a81df02240528097000239fc58386350a262c1434486190dce29245758b09017b222c44b40a5812e000473f853b014a302c61981f50d2e18d41f38f6306f20e046008bf306de1a9479b848b0381029604b80010a261b9c2b480a50366) (q (ReplayFast.packedGroup 6 0x118c06e84bd09b6466c00b80630a120444026802d27aa0d32031c515283a1f2a026c46b062a142462081390546041c016834d06e6399c93c83af04b601d414b81e10e7d00b60d293e70bb2238a007c02d00fe0dfc206800f236218946f791b92746037400b804d23ee018c28a867b17de49b41d5834c80c74e8c0698057015e0bbc030c23b0002049c9db8687108220fc9a091d5013a35e4073404d8c4a563420693592482083c064400f805a003c03f837f081a013404891a708c617fc03b8251056e01ac90d8061133a37f2026c02d001e01fc1bf840d09660b2c3698063009a022c03b8251056e01ac054889324362672035d44101a10136353840d011651041bf85151c8a01ac02680d080c7103425982cb288200b4007807f06fe00042ff846908c608fc0cb80d301ba48e400b80630a12278410982191fd248bc07440638bfe1b4c28a927d287e27c4082832b04a21af49db8ee500c6483450b402d801e01fc2068503005a037423c842d07e610048dc85fe805b00b43128f48805b4504077927d0a06007c007807f01c2103401684b308d6469c1f884630bfe1734353815b156e028c19083290d0a4c7c96987690eda1e9c12d84cf00e9028e353840d034a08cc03b95410326191c176402d84a64504077927d294e08fc281801f005a003c03f837f081a1b4c25480fd0bfe118c1f680a3022642d483e8af3224d044e1968ee50002042e2ac8bde81471b6c36b86d324fa01dcaa080a31be60bb41e640fd803e00c4016870d11d103be281801f006200b4007807f01c210348218def096a1b4c8d383f108f2118c2ff86a70bea08cc4748321024201da007c07f06fe18148218def0c1e1b6c077840d0c0a12d49d1801f0a06487c8d69105001e4eda077c60501a6086c00e829d00ee243c5df80d080ff1034ac288f70a0601fc027860504364ec425a407f91ee140c77785392b0a0dfc206846908c217ec03f819724fa037400b90b305d606a2070c40d01c223dc29c86a50cf61a0c9e984b30dae403c32440d181820342070c0e106fe19248d8922f056e510400080e981d221049db40e9907e4d048ea8d7905cd038632491b100ed034697093b681832abc5898ab52afe1bda040c6830dbe22aa039cc2d025a2c02029c40d087e28a2026c06111e63a9200dc08b0101005e3be81510a0a1452007d59b049a21044238705107e475430280530196103400d821b01a2123436d840d0c0a086c068848d0da603f47b78def2306562c00780c11bc601cc00b83cd063e0c9c1c8921b144e0b9c140867f0a2a487c09381710aea442a00dc60500a6032c20680c1049a007400d801f009e013428b8eb50a2a490422c844708ba19d433f868305964f4c9d185eb01ba352413a834112260ec417c84be8183103430286291b52410c22c93b480a7562c02885df00a60e44487836d26a608a415f82551d9e0ee4209921f278d014e1498a3501a2562c0079479052628d4068958b001e014411d824d108220fc8ea87cd0462014c229845d018209446df88db0d1e52ac14140c1946a0974028860506e603043139361221103061b98841107e475411d87cd04aa08a404f8e4d0c1e52ac7de4053852628d406880fd00a21814126908708aa00042a4805306e6249c08d4053847609442de868f20860a0a026c6d3003e44e4029804d1c7e035a052c001054251e42a68fbc812f453c34788990c1a22ca035d40b14bd009635286c28003009449e8025018214ec001806b181639fc66e809700023cdc5af908f18ad000601280c10a76000c0358ccf012e2d7c012853b000601ac6058e7f19ba164c34c8001048e0d1430c86350a02495c2e98bbb100a200c28f837713ba0292060c025028601ac667855b19b1025e03580250286336a035c06b0182025c61840c180d651e403580c117e6009430c80e10cae20bc3db838d180220948a98827103200043738881182e03a4615837b1cfe30ca074c61900d62cc40708657104e2e846d0849a81c301ac55f40df85f60fea060c0c100d651e2060c001018218f430c836519fd030630f806b157e02fe4159368817b0e7c45f406b817a01ac012855b127a345a05ec0bf051e01ae05f802501be01ac05e80c118ea1b9c29b813b18f218d470683b4817b02fc15280bd004a0bd41c080e101d21b9c29b8faf0ada0aaa074c56d1a69038605f82f50702316c06f80e10ff634da070c0250dce14dc09d8b8281bf037c05f82490b520a941d080e104a20bac1a2909c81c3009429b80bf049216a415280bd07421a948db825105d6239c85387af075207cc0b5951f08b63b8206fc0bf04920004a028c751c3a0d5c1b88301170239541cf82870f5e2fb41b140c180d631da05fc0bf012e02f40608d331702091c06f839f06260d4c3d781650751037e3c8880b012e02fc69993331a6d030605f83a1000203041bb8097017a07ec06f855b18d2345c17a83811f3a472c3c781270f5e08ec7098ced015a3a644a440df80d6037c123835481bf156c5ba40c1829e02fe05f8bc9017e03045d5838105ea009437380bd0a6e3eba060c097017e2f5c01280bd07421a940608bd9236e36841288b1f05d625447178353231e049c4bd40c19cfe009205fc025012e02fc29d8f371cfe01ac000837701820de41be816f196a1bec5a940c1804a1b9c04b80bf00d6) (ReplayFast.packedGroup 6 0x1f649684ac80131f3411d8009018901c6420934100e21a1c100800080e300040388841107e201c00780cb0476451454a40718c32003c03880d7047605049a283d880e318640078081108202249708569107e2064403807106ee0664126807d11ba18c408e947109860f5c2384089907e206400780850c6251c40cf853d000102060238841011201c41b7830126820202044c00f108220fc615839f16e1021667a855b1a0d0206347831680ff181416c407d908220fc9bf91d5193e30ac1888cca809b101c026407b95ae0e345734075a3fa455a038c12901b6210441e9153107e206418a83a10d0e2b6c03885950d1e18c43b78e2928e2078c112872d0a860002038c61915b614fc593406b8cf62fba031cf992279018603086d306ea018c16c860502ea018e36980611e120dd4365806b29b6018c00e93b280d701841a180ad0c0a0ae43b486010c0a1d243a3806b263e096439e873f02b242ca035c7470442000436587350e461514211876500fa4b242408075097a1e6c12d876d0f4e0f4c034857500960b7c0bd823080c71b4c36594db233a0722030c06104ba1b44365837505260f3430282f880c306940ba837507820b140ce81c880a71584000404d88360282016c36f02a500367ac83010d96003200dc68b240d005600a8c09005a014c668804d1cfe006a029c54f181201346698f4f16b9013649e802d805a335a01ec7cd266a08ec05d402d801e331442093410d0e386c000401b96ba334c123806d0036022466b401b8dce01b466982470a6e006c09385170a220fd427c86750b6216643628805101a31548a987950f9a295c648812d15ba0dc48e7816e8037334c123861919a625bc0364015998a003e00793110029003e00a85390006003c1a280150a72000c007801b005a0e64206817f2b0a04dc47b8675257e1b1c32385fb04360c3c22090b3030a3bec74f85d72056313c13c852705c500b600a9585026e14e400188f70a06014c01088c08037005429c8003001e103400d8345257d006e00a958511ee141429c8c4101b255f200ac00f0002006c00a802d007a1a1c03091b1009a07b429186ad107e4d048ea80f7024e039c2ab8d791f2a48049088c4680c3003c016807a809b189400a840d0a1e389c08d867f126500f69db802da5623ad413780550a6a245400ac63d001e10340bf80150a2e1454042867b005a18940a3834908ba115c7d5904324c61bb46c980f2802b003c03d80150056049c007840d02fe006c00091b10c4a083c9ac81ed0d52191c1a48a35045606943428509061e13849db86af107e211c8ea880101e2039c80385490a5500562068015007a35d45f0904308ae1bf4016403d8c4a00b6007807a802b006c09a808b174e003c185840d002a013401e40158386006c0de81bb0116003c206817f002a1b440168685009b083c03d402d801e00b200ac1f1002a011c9db403d8116006c09a80ad174e070c0de800f06160e6401e8349169d00f600786d10d0a00b635491b100f5006e00d802d007a10340829141009900f600d802d007a006c206802d020a35d402981351b0e0bbc7ee80950dd9014e20681050066013671f803d815a0bba016c63d0037103400d85351d6a0dfc7c89175021a141406c401b801e006c3078625276e232412686f728a1006e9db800f00362404023401b801e1a3c46486ed049a1ab441e9153123a46c407b840d1a5638fc02a811111fa0de45b1401586920822007c03d005a003c00a84f1081a006c03b8d2b2b0a14e4a1f804d201e1b5c71f404d8036003c01e84ef09c2014a01ec0150079006e00a801b007b24f41a6804c803700b4007801505d613bc27884e100ee0944ac288f70a72049c09a81370a06086c859801b00e206fc9c38219007a07a4936822f110a01841f78bde803700b400784ef002a103427880772b0a23dc29c90b3026e086c09382510002138408589b31362006c449806180ee2474a3c89510626186413387910bf6009c381862d0cb1017e820854520c10056016800f09de3bbc00a806b05de00049db8841107e47542ac82e6802b003c206805f002a015c7ad84570df9017e2068feb08ae4eaa00ac00f23623bbc01684ef081a4d4c48793b704761894420824d107e21148ea870328f2099c3e68145002a2ee2026d1b1001e103425084570a1e074c7f5402d801e13bc016805f0a46116429c8457069a06946b2834d0942013202fc40d1c4e160402f40538002247415082670d12153430c8d6e805b10343148d7506e6014c016850f0cf6457c03080ad17c2027c1e18dc31d8501860168f2880bf02dc48a4053881a18a46ba800f09d213c49ea8b9d121e0a6c45381891a563a4c7a5402d801e148c0168eef09de13849db891d0c3239c2026c0c1276e30bc48e402d801e13bc7778629081a35d42d084a529ae3b3c09391d308ae355c11d93b7108220fc8ea809d0149003e206800f0c5243946ba90430c0a02ac016830f00a614e429a84631a5602042ff85a1094a3d2c0888115009a4f541e3806300c22fe4339805e80c317fc03084a480c701e425282ff26b20af41628133067e064c9db8379108245545b1404d801e00b4314840d20861814187853900a6118c2ff80790a6a3044105402da362003c3149043015610341488d7521ca34ac040811b0a6a14e430291a72746)))) (q (q (ReplayFast.packedGroup 6 0x46cc1148e510321027e07380d080fb08540c6856300f90246057809101561b8404f40a5814e0294074804d0c5502963658fd5014903a636b804d008d02fe00080ad8ac2022a053c04d05dd02960268076812703a46f0404d80c2014c0878009009a0de400080a306c202a2026c093000206240b98125068600840878009009a13ec30c8061014a0c0481a8287014e048c05440a5824a0d0c000804d09f60184318810f0012186400a80bf018d01360928343012600040b98021021e00241b8812906c64ff434182f30602371c02680610d1216543a987f110c6456c052404d815a2924026857e825304941a18093000206240b98021021e0024143806101ae165405394b5103e1fd48ad8116814f0a6c31480ad14920f7402684ba814b18c40529369016d024e092834300420dc40538c65025202640198092825300bc04940a78d0604941a1802106e20da414d81cb014e224a092c0d90001045e2b080a8821f1b2c087831b021e0084256410f80020d0c06c410d8216189c1b9810d110e12b2086c10b06860772085c10d0bfe042c1e780ef0c923a32086c00901e20d0c07b82db0221042e039810d0bfe09440878e1f260e042a087c5ff021a043a085c18325f201cc089810d022e3eec1e0877d1dc901ce8ec820d0306044c0298072820b18c403040f58012091c05040838106121481e815f1e29020655f8080816b007443d40a38a9611b2050c001010b1584060408180c2028409280a30252018405080810c0600240858105025604bc335813d06f203d407b8085109e02d46e840f58dd60dd46d392f92436261430280f50ed21c9438e412f88123c3a095c0a10cbe198c787920b104205cc05a8789010a19541574129807a06b2092d4d906fa1974333813c8247152c82a41219e1e38f471440f7801e03da08ecdc110b9046e00a8381168101f654f8b3514262e2c3aa8b5680f701ec184807c8233003c048400980122ec2039c00900e5045e0048180822b002492d4113801229fa05ac0090169002e004800a82230024697410d80122ca2085c009188504160048e9681fb00245c840f780121c02079c009212d03c60048d0e81df00244f640e980120a52073c0092b29038600493ce81b700242b740d98012349206bc0091aa5034600489a4819700244e140c98012264a063c00918e503160048cac8183002461640bb8012326205bc00918cd02be0048bc68157002461040a9801233da052c0091999028e0048c1281430024603409f8012328204ec0091305026e0048ae8812f002456c409580122d6a048c00916e5022e0048bd2811300245bf408580122ae2040c009167101f60048b6480f700245a6407980122c02038c0091595019e0048067049e354a033c0091f9d01860048d308093152c00040478012095c43b8bb0808718d41ae403f8d960c04342402d89c6003c6854009805a010c01f8001005a011c0be823b001201240078841107e475416e93410d0e0c0c6bc4049805a011c021800905de535c03c8000808f00040218009008e01240078078808f011c420883f23aa0024016808104760b743cf807121920272024c04300ce00b4180890f06da4f541c8869129124d541a08673076e3aba023c0090541010e0338009005a1aac209800f018a08ec03d804728f209343548841107e475404b80610092010c2d0820f1d9e1a12023c02d001e031411d8009008e0bbc12686b3042e51e2023c68f008d01ee03d802d00120934007887f048901ee004802d001e031412686b3107e533c36d86d710fe4d7435585f900ce1a1c1778dbf06924e445a791f9220a3a0c88b840a80f3210441e9153108a1c0c41f88190ac20eb403681eb19ea3cec69140678d56002401686ed00ce01e403d800f0c4e031411d8841107e1a1c13687e71bb23d3203dc6270d561bb4420883f23aa4d0434394d70002031411d89531af20b7203cc00900f21844a5c8ce680f31aac7ca806700121bb442088490f6e00b4308807b00fa01e40428b111422076411840858c22002442088490f6e0ea4016806700f607e4a27407d8c3618440a488891a0d01ee30d861129ae0212038c0c504760c0a033c067001e4d72033c68f0012210441f91d5107a00b4970800f00e2104c28a84f9133e019c2258c1880e300b400492e1001e031411d8841107e475409383131831002634780710012011e007935d116609ec5524009805a189c0048179005a002412780c5047601c4420883f23aa0c0c9068c2b213e3ef2004c071008e210442487b726821a1c004920d00f60b940078c9e80134834420883f23aa00b40048c2a808f00b40238f59095901c601680710686189c1bb807c80e300b400780c504762104422870326ba01c432d84e10b1a011c01f8841108a1c0c32d949b29de20fc3c1868f1a22545c4594071801e00b49ae920d00e2210442287030cb613842c64071808e526401f8bea805b48340168071162a003c06b92991a1a08ec2a9848e805b00b41a18071241a22f201ec559000100b63558077119e022c420883f26fe475401e8089012200b4952818b241236ea048c6ab011618a44a986ed008e1b2c9078e330b0616141a688950dfe026a016c629024e43bc189823b005a252414d8d89018d022e420934100e21a1c000920d1c363432044c071241a3302040c00f01ad) (q (ReplayFast.packedGroup 6 0x2b4266851900da006c0098dad2031006e00a857128f233bc30d84e51f4a18d41c181e30036152c13940ad815a031e04d80c681cf024c02140ad825a1924881811901ce02b407e8012815b01b427080ad01263572056c1390ab651e40568d47073e4c346b140e781ce440a09cc55b171904b63248635225904ae05d858a823b0de436c812d02560d8c3d4907a80cf00eca84811c804f1934013404b832e0f84025406380ce018a08dc067023501f6033807c80eb019c03a413580ce3992004c16f001104ce03391e08263019c169405980ce0162097c0670a4904b616180088257019c213412980ce0e72092c0671d75048e0048067039d0486033949c8233019c9b5411780ce3a7a08ac06714b5044e0338b3c8223019c9bc410f9fb60022086cf370011042e033892a8213019c8ab410780ce24b2082c067191d03f60338d8881f3019c9cf40f780ce175a07ac067031903ce033818e81e3019c12f40ef9b460022074c067189d039e033929481c7019ca8a40e180ce546a06fd1b700110086033802081b7019c6b340d980ce259a068cd910011032e3e380088193468c00440c7a30e0022062c6c9001103063608008817f1aec00440bb8dce002205bc6b7001102c63528008815f1a8c00440ad80ce3392055c06715c902a6033839a814f019c1cc40a580ce0862051c067042102860338214813f019c52e409d80ce303a04dc5fb0011025e03382ea812b019c5b040938bfa0022048c6bf00110236363800881171b1400440898a1611a2042c067136901e631a807080b7019c1a24057927a002201bc06726e500560338014804b05ac0b48fac8027002401280132162449c2fd85fd145a131c12380888027002400985fb0a72461a009c0131362002403391270bfa08ec0129021006e28b404091250a360054a028a3c806f408400486a5062a2bc4952823b002605cc0468e5b004a28b46b58683060222ac734953f09fe00dc02b8eff1f9a4c147bb80e30212077c11140138012009451684c70026021403c82a506de449c2fe8089048e42c48d9825500a200dc02b805b1dfe3ddc06888388113019c0128a89220218d4a8a9128810b00242fd91268027004c04480850001022644880088027019c012801320cd021602380258012009477f808920f205ac042408980ce4dcc88040858a724492012c02520f20204892816102ce408442a8fcc810314e400440258012396c042808100ce00249ba8605042a546c07c81e503d200942fd8a08810b4dd40aa8fcd20420574892845d224d020629b8009224a3cdc0408fcd268e40840b081631dfe4dd483c408182ce05a40ae90791dfe0554810407980ce414a03bc237059d01ce34b869900d9019e0a1800880c73e941c78ce280c3409c28d912c80bf0b8c28d85e6808f158402340559d7a3bf4075804d8a3a01b2023c55914d90116344868b09fa248c61340038012000c1758aab01723b8482f80b1231d0046263800900060854221400d93de277c0d58af5048e017c2b980630a8a4132005c77d24d900260928009002212b400880a10d16002c00680092b1a0324065809f013a0384030869906fa08e2008c00101b6003c008854b022d004604280ad0d161ff438181051e350026004800b001e00042b08061002a02a41be80a2801300240528053018900260058011001a003c07b80090d1203c44279153008a0284023809500121a2451786ce808f002c0068079012e1a641be80d8808b002c00680f101ee026c05d80a121ee04b4089401180ee002e00085610022022c092800b008a1a9c13880c501020222022c08b0c3a030434580c705ea011406280df00c1011606086eb00e6463407b854b008e02a2008c0c10d16049403983730686019c03080f700f243dc1a88e19018a4634430881701cd002e02680ef0c92029c0058125001e1bac29a899b00aa071a005c00b008a004422084451c020492025c5030a1d011605391f10b7a04940748fd503b9004605f8111014e01842cd800b001e03cc00886091032225a008c4130b520a1c14680111ebe3df47c0804b00d20f541fe8f730f764be49298263020e1334212852102a23d1a008c4130b520a9c85d90bf2156011403483d525f20ff43dd925304c6041c0088e8f2185004622b81512182400429086648017003c07980a708260444030864901de166c745801100163e8c2e390c50a6a19fc107851501ee553c8fa8093054e3e1a008c0610b36003c8f8910f247238e4606847d002202ac08c80af0122175448780b6814f044400480a701ee186416d40a78216028405381110012164c07e925701ea2034963811481d314d4007867b07ee144424093751f890366714806081af0df4367835b0f2a1e8c7f7408180c21b8404040959e9e025203dce67044e41aa038c56100d90136000810d01b10036006800900c2035c03883010c621654344804d01ee0dbc05087fd109e11cc40b9153050e048481a869906f210ac00a407180c2003406b800d00121654344804d01ee1ff440580a124ae01ea006c0a1009a1a2c07b836f00c203a403887e7109e0c040068861101e0e2c08840e98c220182038c0a1009a03dc34587f9237e213c40787e710c201c41b7806101ce3acc089407181ee01c4184809a81cf19ac1798667024103467bb905903423f32017c02f060e) (ReplayFast.packedGroup 6 0x54406e81110c9e006403892991dad00662aa80a101ea01f400f823b2532010c0138571211900362aa8a2d098e3c94478821c8017012400d80a1005a02c404080c1001e015c00c88311aaa002c1fa850b082a11549c991a500960d0409980010aaa256c0548ea902221a1403e85910019012e0168c41019609d2005c01b18820a64040802d0196143c0678013032e09d406e813300150126016801b01620204060800f01962b2422687290d06145c04780a90682310413a40418d1600545bb837d271a2f2c1d2837719de348c2a5861501ad00f6a96802d801e014c05d9479005a186402b80bb007a2ddc9358cef017a3d3c2448493115a348a016c0570176014c00a8a6f19e2309c68f955b0a9e1a2c0fd9454804b2f0c05c802c801300240078415004a012406c895b022e000428886750d06009402581e903ce460c00d83412342011c03c80411cda0132027c4f30059012e2888001001e1414012815101c201e4000851109f20094023804100e236642a2804b051201362b085591a45012e2ac946880930024288867501761d2c06f40419d623b140ae8f14805b28b427f85b30d6a152c5324009880600940048197086e03bc06c4009a6ea00b2002c009000900fe245800480730ca40024037816e001201ac091000900c61928004805b00dc0168937001e00c4019c0b1003500c606f8120805b00140078403005a015c285805d270e009405b80bf250a00c477a805b037e0d0436e8e3700ea18aa018c0052a7e190c0128ef500b606fc18f86dd0d0a18ac03b85a6805b1b4433884810182492422a8174804b026c04080248053329c7a78b50804f0d7ca3c4025800a016c01280af01821b6436b81070176028473e80d90da2003c6aa81210d0a3a740138892804b02bc06080bb0db21b4402c80a11cfa006c0078d550242009434293750111009628b8511291e06e4091401fa10a009476c401b80b60012009c00508c2024423140078c6a02ca002c0810026001405d80c90116113433a8f90800b00140098441000d00168828005012d004e00980bb0b0d004e0098057000a094405680970ae22f7c84e4007800a025c00d4005800e037401480b1011a024c063808b0da2001400f81330602352419e401f805202c404580070232023404986d90da21b5c00292c3192e1be4066400780520434018801f000e003c8414007805202c40468031003e110487f8029000a001c08680ad018e00b428c806d0ba2441a018c0290162023400280311b4a487a018c0290162023422a88550a2d00b60638650803f00a400280b101161b5c36886d9020e031c0468093003e00b4230840300d602c418280cd046a169c01a803f016900b6063804a803f00a4058808d0126031c04586d90da21b5c002810d022200b4a8c83e1032e0fac2598033003e2bc418094db015255dc0858336805b00a408680b10116044406380e30026023404986d70db2041c0568005000e11841fa8031005a03ac2b8818704fa2bc401c88ab06720de4031402d805202c40468093018e0434020802d1a8d010601480c7021a0104034800f00923412020c6190d123d3c55f9206806300a4058808d012604340028fd700620de419b80d102a100c630c80c7021a241c04a8b37171a01a42154029805200c406e92e8806301040148e49000a031c9c892e90062047c08881971396193c87d812d01d101064b580298052031c002804101f2036c053864f06de0214026813d0276131c23f80a3014a09840db80bb233e19dc045404da206013c0cb812d229201b2020c041018e1922020c0c700820134025404fa20a373c0498af0809b010401480d301ba046426a8013269e0134052818500a243ea026c4d501dd01060028007018e010402686e3220d013600280c7009a0dbc9d08007008200a4088811900be11fc81a8677011602ec056805500c2023413e8093063a0b1402740618076018408d405f822203fc08181850026017c05d858e80bf02b4028c5710229013e08c811108fe40d43418677060e022c03281248053031c002804f0222046407180fb025211fc302802900a2013481a8677060e022c04681250126447a028c04f0232031c1f0844900f50136003804101ee017c0744041a03653dc888804d222900a6302804f01f60464088847f0252031c0718005000e0a9442a8e4902aa055c0e288a5006200a4078819721e641dc88c94f71f963dd407680ab01ca01043fd8910809f013c05d828b00fd013e056807f08aa11240288109018e0014287851721fe21540279159014e1924073407f80a2031436b86d900fd0146028808d0cea12540638051018a01ec21e80c9015a023433b800508be3a8c149895f01b60ac4844811c80f7375c046405180a2024c12a822900f61b5c36c910880f711546eb808a800b04fc03d951d0282044c057810f01160014835411380f609e2073c11302722afc0a190ad048e039a0a1c63501d104e688c8139204d044e01d811280f704fc03d81418222046476d407b828202c404586d90dae0234049807a828302c40a1808c827f04fc058808b011a1b5c36c81410287026c8d0414185ae026c8fb413f84f202bc04586d70db20532089c113223104f60f481ef02770614263401b801e006a09cc51d01ed04b600391070ba243fa034c5770159006e87f8069018e))) (q (ReplayFast.packedGroup 4 0x2c00d8c41019e118400883950e5209d409a8340802300d406784610036143c0008683001200dc007802d0196015c00b858b01fa155413a804506820de40088ed300cd003601a850f0002140c004802d019611242208197007a037408c80170352011a004c02d019600d4004850f0a2e140c9ba800d0026161c06c8196801b00d4004850f0a06141433f8517006e003c02b800b0d9600b408080f3001a007401580990c56254caa0400d806a002428b810101e6143c341800b001a04c4061400d801600845d3400b80ae00b4065800f010200340f9800b0002161c2709299003201c400a886b0ac204bc05e8b50803300642a58c1d002a2ff200cc019002a30fc1a7809c802b21ac1be8561002900662b08bfe801b002c040812a801700b402b800f00164a640068127019651e400f80010a92006411884fb0081007e0168057001e002c94c800d024e032c000918d0cda006600f80190461007e2a490f70aae00a200cd335237e0bdc34581ab29c22dac6778d050cde340a006c02d003602c404080c1001e032c02b80010a2e14441fa8009082a1154282800d155613fc51680251e4a013c1bb809f010e2a22006c9b102a20c8ca6a400b803600b405880810182003c06580570142012400580010a2e14442aa83f508aa14140068aab0072) (q (ReplayFast.packedGroup 3 0x32c005836f007e4562006c007006a001428b800b005e0dbc4a64007803600d4004802d000a145c20f84150a22032c005895306e204140e6803f00220b344a64005800a00b4003800b0d9600dc02b841501963bd2002c00b0d9600dc02b80070a1654fc01a8009005a107c22a80cb06e2006c00280310c92000402389b30106010c01d824728f1001e0938009005a032c01a800b0a1e00344a98371026e006c90e8005007e0de42c580110476001c01680cb00e61b9443085f328f1001e000800f005a032c02b92990086001c2a5806e8023003c02b800b22b218aa006c0350a1e1414919800d0d0600dc007802d0196) (ReplayFast.packedGroup 2 0x1010200b401980c08003002c3658035006e015c00480050a2e144421d844d08aa19fc00d800101aa3d648fe80230005000601a8005000200240168517083e003c003855507ea032c02b800d1786025c3248b8f01ea010c83a400d806a001428b84150a22224c006801b005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41122 : (runProg 6 (evenMask 217) (s41122,get4 s41122 0) p41122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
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
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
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
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h47 h52 h56 h63 h64 h76 h84 h87 h90 h100 h106 h107 h109 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7214,(R u1 Z4 1)⟩,⟨Z783,(R (R Z4743 u76 76) u109 109),Z783,Z783⟩,⟨(R u100 Z1739 100),(R (R Z5332 u90 90) u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2729,Z6316,Z2729,Z2729⟩⟩,⟨⟨Z194,(R Z3994 u76 76),(R Z7459 u52 52),Z194⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4883 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5489,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),(R Z6668 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4200,(R (R Z7692 u24 24) u28 28),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),(R Z5027 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2102 57),(R Z5730 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3333,(R Z6844 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4415,Z621,Z621⟩,⟨(R u63 Z1560 63),(R (R Z5165 u84 84) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2498,Z6016,Z2498,Z2498⟩,⟨Z3527,Z7021,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,(R Z7252 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4777 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5371 u90 90),Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6408 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R Z4052 u84 84),(R Z7515 u24 24),Z287⟩,⟨(R Z1074 u117 117),(R (R Z4917 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,Z5540,Z1951,Z1951⟩,⟨(R u57 Z3034 57),Z6732,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4260 u90 90),(R Z7755 u28 28),(R u65 Z428 65)⟩,⟨Z1369,(R Z5066 u84 84),Z1369,Z1369⟩,⟨(R u47 Z2207 47),(R Z5797 u107 107),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4540 u117 117),Z657,Z657⟩,⟨Z1606,(R (R Z5200 u90 90) u109 109),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7054,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,Z7293,(R u1 Z40 1)⟩,⟨Z873,(R Z4806 u76 76),Z873,Z873⟩,⟨(R u100 Z1850 100),(R Z5406 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2838,(R Z6488 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z309 7),Z4114,Z7560,(R u7 Z309 7)⟩,⟨Z1112,(R Z4957 u107 107),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5573 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3118 u122 122),Z6760,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z500,(R Z4306 u90 90),(R Z7844 u52 52),Z500⟩,⟨Z1393,(R (R Z5093 u84 84) u107 107),Z1393,Z1393⟩,⟨Z2304,(R (R Z5828 u109 109) u117 117),Z2304,Z2304⟩,⟨Z3428,Z6911,Z3428,Z3428⟩⟩,⟨⟨Z692,(R Z4615 u107 107),Z692,Z692⟩,⟨Z1649,Z5261,Z1649,Z1649⟩,⟨Z2605,Z6180,Z2605,Z2605⟩,⟨Z3641,Z7103,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z7405,Z87⟩,⟨Z924,(R (R Z4850 u76 76) u107 107),Z924,Z924⟩,⟨(R u100 Z1866 100),(R Z5456 u109 109),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2936 57),(R Z6568 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z334,(R Z4164 u84 84),(R Z7596 u28 28),Z334⟩,⟨(R u7 Z1146 7),Z4984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5630 u109 109),Z2030,Z2030⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z6795 u24 24),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨Z553,(R Z4356 u117 117),Z553,Z553⟩,⟨Z1487,(R Z5122 u84 84),Z1487,Z1487⟩,⟨(R u63 (R u47 Z2413 47) 63),Z5950,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3472,(R Z6961 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z4658 u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u65 Z1689 65),(R Z5294 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6245,Z2648,Z2648⟩,⟨Z3691,Z7184,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7223,(R u1 Z12 1)⟩,⟨Z798,(R (R (R Z4752 u76 76) u84 84) u90 90),Z798,Z798⟩,⟨Z1744,(R (R Z5343 u90 90) u107 107),Z1744,Z1744⟩,⟨(R Z2741 u61 61),Z6336,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4014 u76 76) u107 107),Z7482,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z4889 u76 76),Z1025,Z1025⟩,⟨Z1926,(R Z5495 u117 117),Z1926,Z1926⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6700,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R Z7717 u24 24),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5032 u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2166 106),Z5736,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩,⟨⟨Z628,(R Z4439 u109 109),Z628,Z628⟩,⟨(R u63 Z1566 63),(R (R Z5170 u84 84) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6036,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,Z7258,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z4786 u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),(R (R Z5385 u90 90) u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2818 126),Z6420,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,(R Z4060 u90 90),(R (R Z7520 u24 24) u52 52),Z291⟩,⟨Z1086,Z4930,Z1086,Z1086⟩,⟨Z1960,(R Z5554 u107 107),Z1960,Z1960⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6737 u24 24),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z443,(R (R Z4277 u90 90) u107 107),(R Z7762 u28 28),Z443⟩,⟨Z1375,(R Z5071 u84 84),Z1375,Z1375⟩,⟨Z2252,(R (R Z5803 u107 107) u117 117),Z2252,Z2252⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨Z665,(R (R Z4590 u107 107) u109 109),Z665,Z665⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5213 u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6116,Z2560,Z2560⟩,⟨Z3611,Z7069,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7309 u24 24),(R u1 Z44 1)⟩,⟨Z882,(R Z4813 u76 76),Z882,Z882⟩,⟨(R u100 Z1854 100),(R Z5423 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6504 u24 24),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4126 u84 84) u90 90),(R Z7576 u52 52),(R u7 Z316 7)⟩,⟨Z1118,(R Z4962 u117 117),Z1118,Z1118⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5601,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R Z3123 u122 122),Z6766,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z518,Z4318,Z518,Z518⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5097 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z5839 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6918,Z3443,Z3443⟩⟩,⟨⟨(R Z702 u110 110),(R Z4627 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1654,(R (R Z5277 u107 107) u109 109),Z1654,Z1654⟩,⟨(R Z2611 u122 122),(R Z6196 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3647,(R Z7124 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u76 76),(R Z7413 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R (R Z4855 u76 76) u117 117),Z940,Z940⟩,⟨(R u100 Z1870 100),(R (R Z5473 u107 107) u109 109),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2945 57),Z6584,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4174 u84 84) u117 117),Z7604,(R u7 Z339 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z4989,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u100 Z2057 100),(R Z5639 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3303 126),(R Z6808 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z561,Z4371,Z561,Z561⟩,⟨Z1498,(R (R Z5140 u84 84) u109 109),Z1498,Z1498⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z4686,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5301,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6260,Z2658,Z2658⟩,⟨Z3729,(R Z7191 u24 24),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,Z7234,(R u1 Z16 1)⟩,⟨(R Z805 u76 76),(R (R Z4761 u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1751 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6356,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4020 u76 76) u109 109),(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z4904 u84 84),Z1038,Z1038⟩,⟨Z1931,(R Z5512 u107 107),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4239 u117 117),(R Z7734 u28 28),(R u1 Z404 1)⟩,⟨(R Z1312 u28 28),(R Z5038 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5743 u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3357,Z6870,Z3357,Z3357⟩⟩,⟨⟨(R Z647 u109 109),Z4462,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1580,(R Z5176 u84 84),Z1580,Z1580⟩,⟨Z2507,Z6052,Z2507,Z2507⟩,⟨Z3568,Z7041,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,Z7268,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4792 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1797 100),(R (R Z5391 u90 90) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6448,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z295,(R Z4087 u107 107),(R Z7526 u28 28),Z295⟩,⟨(R Z1101 u30 30),(R (R Z4943 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1969,(R Z5560 u109 109),Z1969,Z1969⟩,⟨(R (R Z3094 u28 28) u64 64),Z6747,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4283 u90 90) u109 109),Z7778,(R Z462 u42 42)⟩,⟨Z1379,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1379,Z1379⟩,⟨(R Z2267 u36 36),(R (R Z5812 u107 107) u117 117),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3413,Z6896,Z3413,Z3413⟩⟩,⟨⟨(R Z675 u30 30),(R Z4596 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1638,(R Z5218 u117 117),Z1638,Z1638⟩,⟨(R Z2584 u52 52),(R Z6132 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,(R Z7080 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7328,(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4819 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1858 100),(R Z5427 u117 117),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6528 u24 24) u52 52),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4133 u84 84),(R (R Z7586 u24 24) u52 52),(R u71 Z320 71)⟩,⟨Z1124,(R Z4970 u107 107),Z1124,Z1124⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5618 u107 107),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3195 126),Z6780,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4336 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1458,(R (R Z5106 u84 84) u107 107),Z1458,Z1458⟩,⟨(R u62 Z2364 62),(R Z5853 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,Z6923,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4633 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,(R (R Z5281 u107 107) u117 117),Z1658,Z1658⟩,⟨Z2632,Z6212,Z2632,Z2632⟩,⟨Z3663,Z7158,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3980 u76 76) u84 84),(R Z7440 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R (R Z4871 u76 76) u107 107),Z958,Z958⟩,⟨Z1893,(R (R Z5477 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6604,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),(R (R Z7641 u24 24) u52 52),(R u71 Z361 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5007,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u100 Z2069 100),(R Z5719 u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3318,(R (R Z6829 u24 24) u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z572 u28 28),(R Z4391 u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1536 126),(R (R Z5144 u84 84) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u47 Z2459 47),Z5984,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3509,(R (R Z6990 u24 24) u52 52),Z3509,Z3509⟩⟩,⟨⟨(R Z754 u111 111),Z4704,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1704 65),(R (R Z5318 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z6280,Z2663,Z2663⟩,⟨Z3737,Z7198,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R Z7247 u24 24),(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R Z4770 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1755 106),(R Z5366 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6376,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z268,(R (R Z4034 u76 76) u117 117),Z7506,Z268⟩,⟨Z1049,(R (R Z4912 u84 84) u107 107),Z1049,Z1049⟩,⟨Z1939,Z5519,Z1939,Z1939⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6723,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R Z7740 u28 28),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2194 47),(R (R Z5791 u107 107) u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4524 u109 109),Z652,Z652⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5183 u84 84) u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2516 57),Z6068,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,Z7047,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,Z7283,(R u1 Z36 1)⟩,⟨Z859,(R Z4800 u76 76),Z859,Z859⟩,⟨(R u100 Z1846 100),(R Z5397 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6464,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4098,Z7542,(R u7 Z302 7)⟩,⟨Z1105,(R Z4950 u90 90),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z5566,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3114,Z6751,Z3114,Z3114⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4290 u90 90),Z7829,(R (R Z487 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5086 u84 84) u90 90),Z1389,Z1389⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z5821 u109 109),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3422,Z6905,Z3422,Z3422⟩⟩,⟨⟨Z680,(R Z4604 u107 107),Z680,Z680⟩,⟨Z1642,(R Z5231 u117 117),Z1642,Z1642⟩,⟨Z2589,Z6152,Z2589,Z2589⟩,⟨Z3620,Z7091,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R Z7357 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4830 u76 76) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),Z5436,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z6548 u28 28),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4139 u84 84),(R Z7591 u28 28),(R u71 Z327 71)⟩,⟨Z1128,Z4977,Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R Z5625 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3203 126),Z6788,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,Z4344,Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5111 u84 84) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z5890,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3458,Z6933,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R Z4643 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5287 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2643,Z6232,Z2643,Z2643⟩,⟨Z3671,Z7174,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3986 u76 76) u90 90),(R Z7448 u28 28),(R Z163 u36 36)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4877 u76 76) u109 109),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1898,(R Z5483 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6636,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4196,(R (R Z7650 u28 28) u52 52),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R Z5022 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z5725 u109 109),Z2083,Z2083⟩,⟨Z3322,(R (R Z6837 u24 24) u52 52),Z3322,Z3322⟩⟩,⟨⟨Z609,Z4397,Z609,Z609⟩,⟨Z1553,(R (R Z5159 u84 84) u107 107),Z1553,Z1553⟩,⟨Z2469,Z6000,Z2469,Z2469⟩,⟨Z3519,(R (R Z6999 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z774,(R (R Z4735 u76 76) u90 90),Z774,Z774⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5322 u90 90),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u100 Z2695 100),Z6300,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3746,Z7203,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7216 u24 24),(R u1 Z5 1)⟩,⟨Z787,(R Z4745 u76 76),Z787,Z787⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5333 u90 90),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2735,Z6324,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3996 u76 76),Z7475,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z4884 u76 76),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5490 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6672,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4203,(R (R Z7693 u24 24) u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5029 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5732,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3335,(R (R Z6846 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨Z623,Z4416,Z623,Z623⟩,⟨(R u63 Z1562 63),(R (R Z5166 u84 84) u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2499,(R Z6024 u52 52),Z2499,Z2499⟩,⟨Z3528,(R Z7025 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7253 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4778 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1779,Z1779⟩,⟨(R u62 Z2792 62),(R Z6409 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z288,Z4054,(R Z7516 u24 24),Z288⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z4921 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z1953,(R (R Z5551 u107 107) u109 109),Z1953,Z1953⟩,⟨(R u121 Z3046 121),Z6733,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4262 u90 90),(R (R Z7757 u28 28) u52 52),(R u65 Z431 65)⟩,⟨Z1372,(R Z5067 u84 84),Z1372,Z1372⟩,⟨Z2242,(R (R Z5798 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨Z659,Z4547,Z659,Z659⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6104,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7055,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7294,(R u1 Z41 1)⟩,⟨Z875,(R Z4807 u76 76),Z875,Z875⟩,⟨(R u100 Z1851 100),(R (R Z5413 u90 90) u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2840 63),Z6492,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z312 7),Z4115,Z7563,(R u7 Z312 7)⟩,⟨Z1113,(R Z4958 u109 109),Z1113,Z1113⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5577 u117 117),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R Z3119 u122 122),(R Z6762 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z503,(R Z4307 u90 90),(R Z7851 u52 52),Z503⟩,⟨Z1427,(R (R Z5094 u84 84) u109 109),Z1427,Z1427⟩,⟨(R u47 Z2306 47),(R Z5830 u109 109),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3430,Z6912,Z3430,Z3430⟩⟩,⟨⟨Z695,(R Z4616 u107 107),Z695,Z695⟩,⟨Z1650,Z5262,Z1650,Z1650⟩,⟨(R Z2607 u122 122),Z6184,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3642,(R Z7105 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,Z7407,(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R (R Z4851 u76 76) u109 109),Z926,Z926⟩,⟨(R u100 Z1867 100),Z5457,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2937 57),Z6572,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u84 84),Z7598,(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),Z5632,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6802,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨Z1495,(R (R Z5123 u84 84) u117 117),Z1495,Z1495⟩,⟨(R u63 (R u47 Z2415 47) 63),Z5956,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3475,(R Z6972 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4659 u117 117),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u65 Z1692 65),Z5296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6248,Z2649,Z2649⟩,⟨Z3696,(R Z7186 u52 52),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z7225 u52 52),(R u1 Z13 1)⟩,⟨Z799,(R (R Z4754 u76 76) u84 84),Z799,Z799⟩,⟨(R u106 Z1746 106),(R (R Z5344 u90 90) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2743 u61 61),(R Z6344 u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4016 u76 76) u107 107),(R Z7484 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,(R (R Z4890 u76 76) u117 117),Z1027,Z1027⟩,⟨Z1927,(R Z5499 u117 117),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6709 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4230,(R (R Z7725 u24 24) u52 52),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),(R Z5034 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2171 106),Z5738,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩,⟨⟨Z631,Z4443,Z631,Z631⟩,⟨(R u63 Z1568 63),(R Z5172 u84 84),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6040,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3563,Z7038,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,Z7261,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z4788 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1791,Z1791⟩,⟨(R (R Z2821 u117 117) u120 120),Z6424,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z292,Z4062,(R Z7521 u24 24),Z292⟩,⟨(R (R Z1097 u24 24) u30 30),Z4931,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1962,(R (R Z5555 u107 107) u117 117),Z1962,Z1962⟩,⟨Z3071,(R Z6738 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z446,(R (R Z4278 u90 90) u107 107),(R (R Z7764 u28 28) u52 52),Z446⟩,⟨Z1376,(R (R Z5073 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2261,(R Z5805 u107 107),Z2261,Z2261⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨Z667,(R (R Z4592 u107 107) u109 109),Z667,Z667⟩,⟨Z1633,(R Z5214 u109 109),Z1633,Z1633⟩,⟨Z2570,Z6120,Z2570,Z2570⟩,⟨Z3613,(R Z7072 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7310 u28 28),(R u1 Z45 1)⟩,⟨Z897,(R Z4815 u76 76),Z897,Z897⟩,⟨(R u100 Z1855 100),Z5424,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6508 u24 24),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4128 u84 84) u90 90),(R (R Z7578 u24 24) u28 28),(R u7 Z317 7)⟩,⟨Z1119,Z4964,Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z5604 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6768 u24 24),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z519,Z4319,Z519,Z519⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5098 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2356 62),(R Z5843 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,Z6919,Z3445,Z3445⟩⟩,⟨⟨(R Z703 u110 110),(R Z4628 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1655,(R Z5278 u107 107),Z1655,Z1655⟩,⟨(R Z2612 u122 122),Z6200,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3976 u76 76),Z7419,(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R (R (R Z4868 u76 76) u107 107) u109 109),Z941,Z941⟩,⟨Z1871,(R Z5474 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6588,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4176 u84 84) u117 117),(R Z7628 u52 52),(R u7 Z341 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5004 u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2058,(R Z5648 u117 117),Z2058,Z2058⟩,⟨(R u126 Z3306 126),Z6814,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z564,Z4380,Z564,Z564⟩,⟨Z1499,(R Z5141 u84 84),Z1499,Z1499⟩,⟨(R u47 Z2455 47),Z5972,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3503,Z6981,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5303 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6268,Z2660,Z2660⟩,⟨Z3732,(R Z7192 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,Z7237,(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R (R Z4762 u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5350 u90 90),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u62 Z2777 62),(R Z6360 u24 24),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z247,(R Z4026 u76 76),Z7492,Z247⟩,⟨Z1044,(R (R Z4905 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1935,(R Z5513 u109 109),Z1935,Z1935⟩,⟨(R u57 Z3021 57),Z6716,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4240 u117 117),(R Z7736 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5040,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5748 u117 117),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3359,Z6874,Z3359,Z3359⟩⟩,⟨⟨(R Z649 u109 109),Z4464,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1585,(R Z5178 u84 84),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z6056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7042 u24 24),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7277,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R (R Z4793 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R (R Z5392 u90 90) u109 109),Z1803,Z1803⟩,⟨(R u56 Z2828 56),(R Z6452 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z296,(R Z4088 u107 107),(R Z7527 u28 28),Z296⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4944 u90 90) u109 109),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z1971 u110 110),(R Z5561 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6748,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4284 u90 90) u109 109),(R Z7780 u52 52),(R Z464 u42 42)⟩,⟨Z1381,(R (R Z5081 u84 84) u90 90),Z1381,Z1381⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5817 u109 109),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3415,Z6897,Z3415,Z3415⟩⟩,⟨⟨(R Z676 u30 30),(R Z4598 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1639,Z5224,Z1639,Z1639⟩,⟨Z2585,Z6136,Z2585,Z2585⟩,⟨Z3617,Z7082,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7330 u52 52),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R Z4820 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1859 100),Z5432,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2881 56),(R Z6532 u24 24),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4134 u84 84),(R Z7588 u28 28),(R u71 Z322 71)⟩,⟨Z1125,(R Z4971 u109 109),Z1125,Z1125⟩,⟨(R u71 Z2007 71),(R Z5619 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),(R Z6782 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4340 u109 109),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1461,(R (R Z5107 u84 84) u109 109),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R Z5858 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3451,Z6926,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4634 u109 109) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5283 u107 107),Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z6216,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3665,Z7159,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3982 u76 76),(R (R Z7442 u24 24) u52 52),Z141⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1894,(R Z5479 u107 107),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6612,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4190 u90 90),(R Z7643 u28 28),(R u71 Z362 71)⟩,⟨Z1235,(R Z5008 u117 117),Z1235,Z1235⟩,⟨Z2071,(R Z5720 u107 107),Z2071,Z2071⟩,⟨Z3319,(R Z6832 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4392 u109 109),Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5146 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u47 Z2461 47),(R Z5988 u24 24),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3510,(R Z6991 u24 24),Z3510,Z3510⟩⟩,⟨⟨Z758,(R Z4715 u117 117),Z758,Z758⟩,⟨Z1706,(R (R Z5319 u90 90) u109 109),Z1706,Z1706⟩,⟨Z2664,(R Z6288 u52 52),Z2664,Z2664⟩,⟨Z3738,(R Z7200 u52 52),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7248 u28 28),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4773 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z1756 106),(R Z5367 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6380,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z269,(R (R Z4035 u76 76) u117 117),Z7508,Z269⟩,⟨Z1054,(R (R Z4913 u84 84) u109 109),Z1054,Z1054⟩,⟨Z1942,(R Z5534 u109 109),Z1942,Z1942⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6725,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4254 u90 90),(R (R Z7746 u28 28) u52 52),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5058 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2196 47),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5193 u90 90),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),Z6076,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7049,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7288 u52 52),(R u1 Z37 1)⟩,⟨Z864,(R Z4802 u76 76),Z864,Z864⟩,⟨(R u100 Z1847 100),(R (R Z5399 u90 90) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6468,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4100,Z7545,(R u7 Z303 7)⟩,⟨Z1106,Z4952,Z1106,Z1106⟩,⟨(R Z1976 u110 110),Z5567,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3115,(R Z6753 u24 24),Z3115,Z3115⟩⟩,⟨⟨Z493,(R Z4292 u90 90),(R Z7832 u52 52),Z493⟩,⟨Z1390,(R Z5088 u84 84),Z1390,Z1390⟩,⟨(R u100 Z2285 100),(R Z5823 u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3424,(R Z6906 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R Z4607 u107 107) u117 117),Z683,Z683⟩,⟨Z1643,(R Z5239 u109 109),Z1643,Z1643⟩,⟨Z2598,Z6168,Z2598,Z2598⟩,⟨Z3632,(R Z7093 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7358 u28 28),(R u65 Z69 65)⟩,⟨Z917,(R Z4831 u76 76),Z917,Z917⟩,⟨(R u100 Z1863 100),Z5438,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z6552 u28 28),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4146 u84 84),(R Z7592 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z4980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5626 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),Z6789,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,Z4348,Z548,Z548⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5113 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z5918,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3469,(R Z6936 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R Z4644 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R Z5288 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z6236,Z2644,Z2644⟩,⟨Z3677,Z7175,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3988 u76 76) u90 90),(R Z7449 u28 28),(R Z164 u36 36)⟩,⟨(R Z969 u87 87),(R (R Z4878 u76 76) u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1919 u109 109),(R (R Z5484 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),(R Z6648 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4197,(R (R Z7688 u24 24) u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5023 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5726 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z6839 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z615,Z4404,Z615,Z615⟩,⟨Z1554,(R (R Z5160 u84 84) u107 107),Z1554,Z1554⟩,⟨Z2472,Z6004,Z2472,Z2472⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩,⟨⟨Z777,(R Z4736 u76 76),Z777,Z777⟩,⟨(R Z1735 u36 36),(R (R Z5323 u90 90) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2700 100),Z6304,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3754,(R Z7204 u24 24),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R Z7217 u28 28),(R u1 Z6 1)⟩,⟨Z788,(R (R Z4747 u76 76) u117 117),Z788,Z788⟩,⟨(R u100 Z1741 100),(R Z5334 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2738,Z6328,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3998 u76 76),Z7479,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z4885 u76 76) u117 117),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1924,Z5492,Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6684 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z386,(R Z4220 u107 107),(R (R (R Z7695 u24 24) u28 28) u52 52),Z386⟩,⟨(R u121 Z1277 121),(R Z5030 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5733,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,(R Z6847 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4434 u107 107),Z625,Z625⟩,⟨Z1564,(R (R Z5167 u84 84) u109 109),Z1564,Z1564⟩,⟨Z2500,Z6028,Z2500,Z2500⟩,⟨Z3530,Z7026,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R (R Z7255 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),(R (R Z4780 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1787 u36 36),(R (R Z5383 u90 90) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2815 126),(R Z6412 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z289,Z4056,(R Z7517 u24 24),Z289⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨Z1954,(R Z5552 u107 107),Z1954,Z1954⟩,⟨(R u121 Z3048 121),Z6734,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4263 u90 90),(R Z7759 u28 28),Z436⟩,⟨Z1373,(R Z5068 u84 84),Z1373,Z1373⟩,⟨Z2248,(R Z5800 u107 107),Z2248,Z2248⟩,⟨Z3385,(R Z6890 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z661,Z4548,Z661,Z661⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5204 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6108,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7058 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7297 u28 28),(R u1 Z42 1)⟩,⟨Z877,(R Z4808 u76 76),Z877,Z877⟩,⟨(R u100 Z1852 100),Z5420,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2842 63),(R (R Z6496 u24 24) u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4116,(R Z7566 u52 52),(R u7 Z314 7)⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5599 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u122 122),Z6763,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z514,Z4314,Z514,Z514⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5095 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u47 Z2310 47),(R (R Z5833 u109 109) u117 117),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3437,Z6913,Z3437,Z3437⟩⟩,⟨⟨(R Z700 u110 110),(R Z4623 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1652,(R Z5264 u117 117),Z1652,Z1652⟩,⟨(R Z2608 u122 122),Z6188,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R Z7409 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4853 u76 76),Z935,Z935⟩,⟨(R u100 Z1868 100),(R Z5460 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2939 57),Z6576,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4170 u84 84),Z7601,(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z4986,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2046 56),Z5633,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6804 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,Z4363,Z557,Z557⟩,⟨Z1496,(R Z5125 u84 84),Z1496,Z1496⟩,⟨(R u63 (R u47 Z2418 47) 63),Z5960,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3498,Z6973,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),(R Z4660 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R Z6252 u24 24),Z2652,Z2652⟩,⟨Z3725,Z7188,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R Z7227 u24 24),(R u1 Z14 1)⟩,⟨Z800,(R (R (R Z4759 u76 76) u84 84) u107 107),Z800,Z800⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5345 u90 90),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R Z2744 u61 61),Z6348,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4017 u76 76) u109 109),Z7485,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,(R (R Z4894 u76 76) u117 117),Z1030,Z1030⟩,⟨Z1928,Z5501,Z1928,Z1928⟩,⟨Z3018,(R Z6712 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4234,(R Z7729 u24 24),(R u1 Z396 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5036,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2177 106),(R Z5739 u117 117),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩,⟨⟨Z637,Z4450,Z637,Z637⟩,⟨(R u63 Z1569 63),(R Z5173 u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6044,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3564,Z7039,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7266,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1792 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2825,Z6428,Z2825,Z2825⟩⟩,⟨⟨Z293,Z4064,(R Z7522 u28 28),Z293⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4933 u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1963,(R Z5557 u107 107),Z1963,Z1963⟩,⟨(R (R Z3092 u52 52) u64 64),Z6744,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4279 u90 90) u107 107),(R Z7765 u28 28),Z452⟩,⟨Z1377,(R (R Z5077 u84 84) u90 90),Z1377,Z1377⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5807 u107 107) u117 117),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3395,Z6894,Z3395,Z3395⟩⟩,⟨⟨Z670,(R Z4594 u107 107),Z670,Z670⟩,⟨Z1634,Z5215,Z1634,Z1634⟩,⟨(R Z2581 u52 52),Z6124,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3614,Z7077,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7316,(R u65 Z62 65)⟩,⟨Z909,(R (R Z4817 u76 76) u107 107),Z909,Z909⟩,⟨(R u100 Z1856 100),Z5425,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6512 u24 24),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4130 u84 84),(R Z7581 u24 24),(R u71 Z318 71)⟩,⟨Z1121,Z4966,Z1121,Z1121⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5606,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u62 Z3191 62),Z6770,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z531,Z4328,Z531,Z531⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5100 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z5845,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩,⟨⟨(R Z704 u110 110),(R Z4631 u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1656,(R Z5279 u107 107),Z1656,Z1656⟩,⟨Z2613,Z6204,Z2613,Z2613⟩,⟨Z3651,(R Z7132 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3978 u76 76) u84 84),(R Z7421 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,(R (R Z4869 u76 76) u107 107),Z942,Z942⟩,⟨Z1879,(R Z5475 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z6596 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4182 u84 84),(R Z7638 u24 24),(R u7 Z343 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5005,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u100 Z2061 100),(R (R Z5717 u107 107) u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6816 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z567 u28 28),(R Z4387 u107 107),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u126 Z1530 126),(R Z5142 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u47 Z2456 47),Z5976,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3505,(R (R Z6982 u24 24) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R Z4696 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5308 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z6272,Z2661,Z2661⟩,⟨Z3733,Z7193,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R Z7238 u24 24) u28 28),(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R (R Z4766 u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5364 u90 90) u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u62 Z2780 62),(R Z6364 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z261,(R Z4030 u76 76),Z7497,Z261⟩,⟨Z1046,(R Z4906 u84 84),Z1046,Z1046⟩,⟨Z1936,Z5514,Z1936,Z1936⟩,⟨(R u57 Z3022 57),Z6718,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R Z7737 u28 28),(R u65 Z415 65)⟩,⟨Z1341,(R Z5043 u117 117),Z1341,Z1341⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5789 u107 107) u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u109 109),(R Z4518 u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1591,(R (R Z5179 u84 84) u117 117),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z6060 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z7043 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7278,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6456 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z297,(R Z4091 u109 109),(R (R Z7529 u28 28) u52 52),Z297⟩,⟨Z1103,(R Z4945 u90 90),Z1103,Z1103⟩,⟨(R Z1972 u110 110),(R (R Z5562 u109 109) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3105,Z6749,Z3105,Z3105⟩⟩,⟨⟨(R u106 Z473 106),(R Z4286 u90 90),(R Z7796 u52 52),(R u106 Z473 106)⟩,⟨Z1384,(R (R Z5082 u84 84) u90 90),Z1384,Z1384⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z5818 u109 109),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3417,(R Z6899 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R Z677 u30 30),(R Z4602 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1640,(R Z5227 u109 109),Z1640,Z1640⟩,⟨(R Z2586 u52 52),Z6144,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3618,(R Z7084 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z7333 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4822 u76 76) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1860 100),(R Z5434 u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6536 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4135 u84 84),(R Z7589 u28 28),(R u71 Z324 71)⟩,⟨Z1126,Z4972,Z1126,Z1126⟩,⟨(R u71 Z2010 71),(R Z5620 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3199 126),(R Z6783 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4342,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1464,(R Z5108 u84 84),Z1464,Z1464⟩,⟨(R Z2370 u42 42),(R Z5864 u117 117),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3454,Z6931,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4635 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5285 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6220,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3666,Z7169,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z158,(R Z3983 u76 76),(R Z7443 u24 24),Z158⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4874 u76 76) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1895,(R Z5481 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4191 u90 90),(R Z7646 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5010,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2074 100),(R (R Z5721 u107 107) u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3320,(R Z6833 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z605,Z4393,Z605,Z605⟩,⟨(R u126 Z1542 126),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u47 Z2463 47),(R Z5992 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3512,(R Z6992 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z770,(R Z4716 u117 117),Z770,Z770⟩,⟨Z1712,(R Z5320 u90 90),Z1712,Z1712⟩,⟨Z2665,Z6292,Z2665,Z2665⟩,⟨Z3739,Z7201,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R Z7250 u28 28),(R u65 Z22 65)⟩,⟨Z811,(R (R Z4775 u76 76) u107 107),Z811,Z811⟩,⟨Z1757,(R Z5368 u90 90),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6400,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z270,(R (R Z4036 u76 76) u117 117),(R (R Z7512 u24 24) u28 28),Z270⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4914 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1948,Z5535,Z1948,Z1948⟩,⟨(R u57 Z3032 57),Z6726,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4256 u90 90),(R Z7750 u28 28),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R Z5064 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R (R Z5794 u107 107) u109 109),Z2198,Z2198⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩,⟨⟨Z654,(R Z4537 u117 117),Z654,Z654⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5197 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2535 121),Z6080,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z7051 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7289,(R u1 Z38 1)⟩,⟨Z866,(R (R Z4804 u76 76) u107 107),Z866,Z866⟩,⟨(R u100 Z1848 100),(R Z5401 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2836 63),Z6472,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4104,Z7548,(R u7 Z305 7)⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨Z1977,(R Z5568 u117 117),Z1977,Z1977⟩,⟨Z3116,(R Z6754 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z497,(R Z4296 u90 90),Z7833,Z497⟩,⟨Z1391,(R Z5089 u84 84),Z1391,Z1391⟩,⟨(R u47 Z2297 47),(R (R Z5824 u109 109) u117 117),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3425,(R Z6907 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z689,(R (R Z4608 u107 107) u117 117),Z689,Z689⟩,⟨Z1644,(R Z5243 u117 117),Z1644,Z1644⟩,⟨Z2599,Z6172,Z2599,Z2599⟩,⟨Z3633,(R Z7096 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7387,(R u65 Z70 65)⟩,⟨Z919,(R Z4832 u76 76),Z919,Z919⟩,⟨(R u100 Z1864 100),(R Z5439 u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2933 57),(R Z6556 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4160 u84 84) u109 109),(R Z7593 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z4982 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5627 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6791 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5118 u84 84) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2409 47) 63),Z5926,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3470,Z6940,Z3470,Z3470⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z4650,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u1 Z1677 1),(R Z5290 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2645,Z6240,Z2645,Z2645⟩,⟨Z3689,(R Z7178 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z3990 u76 76),(R (R Z7451 u28 28) u52 52),(R Z166 u36 36)⟩,⟨Z973,(R (R (R Z4879 u76 76) u109 109) u117 117),Z973,Z973⟩,⟨(R Z1920 u117 117),(R Z5486 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),Z6652,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4198,(R (R Z7689 u24 24) u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R Z5024 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2099 57),(R Z5727 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R Z6841 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z618,(R Z4408 u117 117),Z618,Z618⟩,⟨(R u63 Z1557 63),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2480 u64 64),Z6008,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3522,Z7015,Z3522,Z3522⟩⟩,⟨⟨Z779,(R Z4737 u76 76),Z779,Z779⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5329 u90 90),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2706 100),(R Z6308 u24 24),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7218,(R u1 Z7 1)⟩,⟨Z794,(R (R Z4751 u76 76) u84 84),Z794,Z794⟩,⟨(R u106 Z1743 106),(R Z5338 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2740 u61 61),Z6332,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4006 u76 76),(R Z7481 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4887 u76 76),Z1023,Z1023⟩,⟨Z1925,Z5494,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6688,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4224 u109 109),(R (R Z7696 u24 24) u28 28),Z387⟩,⟨(R u121 Z1279 121),(R Z5031 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2164 106),(R Z5734 u117 117),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨Z626,(R Z4435 u107 107),Z626,Z626⟩,⟨Z1565,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1565,Z1565⟩,⟨(R (R Z2501 u110 110) u111 111),Z6032,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3531,(R Z7036 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7256 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4782 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),(R (R Z5384 u90 90) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2816 126),Z6416,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4058 u90 90),(R Z7518 u24 24),Z290⟩,⟨Z1082,(R Z4929 u109 109),Z1082,Z1082⟩,⟨Z1957,(R Z5553 u107 107),Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z6735,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R Z4272 u90 90),(R (R Z7761 u28 28) u52 52),Z440⟩,⟨Z1374,(R (R Z5069 u84 84) u117 117),Z1374,Z1374⟩,⟨Z2249,(R Z5802 u107 107),Z2249,Z2249⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R Z4589 u107 107) u109 109),Z663,Z663⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5206 u90 90),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6112,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,Z7068,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7298,(R u1 Z43 1)⟩,⟨Z879,(R (R Z4809 u76 76) u117 117),Z879,Z879⟩,⟨(R u100 Z1853 100),(R Z5422 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6500 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4122 u84 84),(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨Z1115,Z4961,Z1115,Z1115⟩,⟨(R u7 Z1990 7),(R Z5600 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u122 122),Z6764,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z515,Z4316,Z515,Z515⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5096 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2320 u61 61),Z5838,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3441,Z6916,Z3441,Z3441⟩⟩,⟨⟨(R Z701 u110 110),(R Z4624 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1653,Z5266,Z1653,Z1653⟩,⟨(R Z2610 u122 122),(R Z6192 u24 24),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,(R (R Z7118 u24 24) u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R Z7412 u24 24),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z4854 u76 76),Z938,Z938⟩,⟨(R u100 Z1869 100),Z5462,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2941 57),Z6580,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4172 u84 84),(R Z7603 u52 52),(R u7 Z338 7)⟩,⟨Z1222,(R Z4987 u117 117),Z1222,Z1222⟩,⟨(R Z2052 u36 36),(R Z5634 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3302 126),(R Z6807 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,Z4364,Z559,Z559⟩,⟨Z1497,(R (R Z5139 u84 84) u107 107),Z1497,Z1497⟩,⟨(R u47 Z2423 47),Z5964,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3500,Z6975,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5299 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z6256 u28 28),Z2655,Z2655⟩,⟨Z3727,Z7189,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R Z7228 u28 28),(R u1 Z15 1)⟩,⟨Z804,(R (R (R Z4760 u76 76) u84 84) u109 109),Z804,Z804⟩,⟨(R u100 Z1750 100),(R Z5347 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2772,Z6352,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4018 u76 76) u109 109),Z7489,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z4899 u76 76) u117 117),Z1032,Z1032⟩,⟨Z1929,(R Z5504 u117 117),Z1929,Z1929⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6713,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4236,(R (R Z7732 u24 24) u52 52),(R u1 Z398 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5037,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5741,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3355,Z6869,Z3355,Z3355⟩⟩,⟨⟨Z646,(R Z4455 u117 117),Z646,Z646⟩,⟨Z1574,(R (R Z5174 u84 84) u117 117),Z1574,Z1574⟩,⟨(R Z2506 u110 110),Z6048,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3566,Z7040,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,Z7267,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R (R Z5390 u90 90) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u56 Z2826 56),Z6432,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z294,Z4068,(R Z7524 u28 28),Z294⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4941 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1966,(R Z5559 u109 109),Z1966,Z1966⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6746 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z457,(R (R Z4280 u90 90) u107 107),(R (R Z7768 u28 28) u52 52),Z457⟩,⟨Z1378,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1378,Z1378⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5809 u107 107),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3412,Z6895,Z3412,Z3412⟩⟩,⟨⟨(R Z673 u30 30),(R Z4595 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,Z5216,Z1637,Z1637⟩,⟨(R Z2582 u52 52),(R Z6128 u24 24),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3615,Z7078,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7322 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4818 u76 76) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1857 100),Z5426,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6516 u24 24),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4132 u84 84),(R Z7584 u24 24),(R u71 Z319 71)⟩,⟨Z1123,Z4968,Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6779,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4334 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,(R Z5102 u84 84),Z1447,Z1447⟩,⟨(R u62 Z2362 62),(R Z5848 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R Z6922 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z705,(R Z4632 u109 109),Z705,Z705⟩,⟨Z1657,(R Z5280 u107 107),Z1657,Z1657⟩,⟨Z2629,Z6208,Z2629,Z2629⟩,⟨Z3661,(R Z7133 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3979 u76 76) u84 84),(R (R Z7434 u24 24) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z4870 u76 76) u107 107),Z943,Z943⟩,⟨Z1888,(R Z5476 u107 107),Z1888,Z1888⟩,⟨(R (R u57 Z2948 57) u61 61),Z6600,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z360 u24 24),(R Z4183 u84 84),(R Z7639 u24 24),(R Z360 u24 24)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5006,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u100 Z2067 100),(R Z5718 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3317,(R Z6818 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R Z569 u28 28),(R Z4388 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1535 126),(R Z5143 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u47 Z2458 47),Z5980,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3506,(R Z6988 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),Z4702,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5316 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z6276,Z2662,Z2662⟩,⟨Z3735,Z7197,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7244 u24 24),(R u65 Z19 65)⟩,⟨Z808,(R (R Z4768 u76 76) u90 90),Z808,Z808⟩,⟨(R u100 Z1754 100),(R (R Z5365 u90 90) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2781 62),Z6368,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z267,(R Z4032 u76 76),Z7503,Z267⟩,⟨Z1047,(R Z4910 u84 84),Z1047,Z1047⟩,⟨Z1937,Z5516,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6720 u24 24),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R (R Z7739 u28 28) u52 52),(R u65 Z418 65)⟩,⟨Z1358,(R Z5047 u117 117),Z1358,Z1358⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z5790 u107 107) u109 109),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3373,(R Z6883 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u109 109),(R Z4523 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1600 u87 87),(R Z5181 u84 84),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2515 57),(R Z6064 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,Z7044,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3839,Z7279,Z35⟩,⟨(R u65 Z856 65),(R Z4799 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1845 100),(R (R Z5395 u90 90) u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u56 Z2832 56),Z6460,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z298,(R Z4092 u109 109),(R Z7530 u28 28),Z298⟩,⟨Z1104,(R Z4946 u90 90),Z1104,Z1104⟩,⟨(R Z1974 u110 110),(R Z5564 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3106,Z6750,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z484 106),(R Z4288 u90 90),(R Z7817 u52 52),(R u106 Z484 106)⟩,⟨Z1388,(R (R Z5083 u84 84) u90 90),Z1388,Z1388⟩,⟨(R u106 Z2280 106),(R (R Z5819 u109 109) u117 117),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3420,Z6900,Z3420,Z3420⟩⟩,⟨⟨Z679,(R Z4603 u107 107),Z679,Z679⟩,⟨Z1641,Z5228,Z1641,Z1641⟩,⟨Z2587,Z6148,Z2587,Z2587⟩,⟨Z3619,Z7086,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R (R Z7343 u24 24) u28 28),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z4829 u76 76) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1861 100),(R Z5435 u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z6544 u28 28),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4138 u84 84),(R Z7590 u28 28),(R u71 Z326 71)⟩,⟨Z1127,(R Z4975 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R Z5623 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3201 126),Z6784,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4343,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5109 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u47 Z2402 47),Z5886,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3456,Z6932,Z3456,Z3456⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z4636 u109 109) u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u1 Z1666 1),(R Z5286 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R Z6228 u52 52),Z2640,Z2640⟩,⟨Z3670,Z7173,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R Z3984 u76 76),(R Z7444 u28 28),Z162⟩,⟨(R Z967 u84 84),(R (R Z4876 u76 76) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5482 u109 109),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4192 u90 90),(R Z7648 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5021 u107 107) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),(R Z5723 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,(R Z6835 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z606,Z4396,Z606,Z606⟩,⟨(R u126 Z1546 126),(R (R Z5158 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2465,Z5996,Z2465,Z2465⟩,⟨Z3517,(R Z6996 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z771,(R Z4734 u76 76),Z771,Z771⟩,⟨Z1718,(R Z5321 u90 90),Z1718,Z1718⟩,⟨Z2694,Z6296,Z2694,Z2694⟩,⟨Z3742,Z7202,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R Z7251 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R (R Z4776 u76 76) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1758 106),(R (R Z5369 u90 90) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2789 62),Z6404,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z271,(R Z4042 u76 76),(R Z7513 u24 24),Z271⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z4915 u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z1949,(R Z5538 u117 117),Z1949,Z1949⟩,⟨(R u57 Z3033 57),Z6731,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4259 u90 90),(R (R Z7752 u28 28) u52 52),(R u65 Z427 65)⟩,⟨Z1368,(R (R Z5065 u84 84) u109 109),Z1368,Z1368⟩,⟨(R u47 Z2200 47),(R Z5796 u107 107),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3380,Z6887,Z3380,Z3380⟩⟩,⟨⟨Z656,(R Z4539 u117 117),Z656,Z656⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5199 u90 90) u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),Z6084,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7052,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7292 u52 52),(R u1 Z39 1)⟩,⟨Z868,(R (R Z4805 u76 76) u109 109),Z868,Z868⟩,⟨(R u100 Z1849 100),(R Z5403 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2837,Z6476,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z306 7),(R Z4108 u117 117),Z7551,(R u7 Z306 7)⟩,⟨Z1109,Z4955,Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z5570,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3117,Z6755,Z3117,Z3117⟩⟩,⟨⟨Z499,(R (R Z4300 u90 90) u117 117),(R Z7842 u52 52),Z499⟩,⟨Z1392,(R Z5091 u84 84),Z1392,Z1392⟩,⟨(R u47 Z2299 47),(R Z5826 u109 109),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3427,Z6909,Z3427,Z3427⟩⟩,⟨⟨Z690,(R Z4614 u107 107),Z690,Z690⟩,⟨Z1646,(R Z5260 u109 109),Z1646,Z1646⟩,⟨Z2602,Z6176,Z2602,Z2602⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7400 u24 24),(R u65 Z71 65)⟩,⟨Z922,(R (R Z4834 u76 76) u117 117),Z922,Z922⟩,⟨(R u100 Z1865 100),(R Z5455 u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2935 57),(R (R Z6564 u28 28) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4162 u84 84),(R (R Z7595 u28 28) u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1145 7),(R Z4983 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u111 111),(R (R Z5628 u109 109) u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6792,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨Z551,Z4352,Z551,Z551⟩,⟨Z1475,(R (R Z5119 u84 84) u109 109),Z1475,Z1475⟩,⟨(R u63 (R u47 Z2411 47) 63),Z5934,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3471,Z6958,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z5292,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,⟨Z3690,Z7179,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3992 u76 76),Z7457,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z4881 u76 76) u109 109),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5488,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6656,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4199,(R (R Z7690 u24 24) u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),(R (R Z5025 u107 107) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,(R Z6843 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z620,Z4414,Z620,Z620⟩,⟨Z1558,(R (R Z5163 u84 84) u107 107),Z1558,Z1558⟩,⟨Z2497,Z6012,Z2497,Z2497⟩,⟨Z3524,Z7016,Z3524,Z3524⟩⟩,⟨⟨Z780,(R (R Z4742 u76 76) u107 107),Z780,Z780⟩,⟨(R (R Z1738 u36 36) u42 42),(R (R Z5331 u90 90) u107 107),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6312 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3757,(R Z7213 u52 52),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41122 ok41122)
