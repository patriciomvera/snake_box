import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s20045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026926274868150312) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 1130525564072607792) (lf 26941055131661) (lf 26941055131661)) (lf 130307497435301) (lf 3482023)) (node (node (lf 221195) (lf 126456722931776) (lf 221195) (lf 221195)) (node (lf 12685107371) (lf 6494019600652427411464) (lf 12685107371) (lf 12685107371)) (lf 811091) (lf 1116987274916986924)) (node (node (lf 13745439023113) (lf 1035944469642133588) (lf 13745439023113) (lf 13745439023113)) (node (lf 1777863) (lf 765693307493105684) (lf 1777863) (lf 1777863)) (lf 2089087) (lf 125351037239307)) (node (node (lf 87046201075363972919787536) (lf 1130488178931875862) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 66526963769369) (lf 792723701350400036) (lf 66526963769369) (lf 66526963769369)) (lf 3244337) (lf 1144050653250650136))) (node (node (node (lf 1138823) (lf 125351439925288) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 118755511042136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1108016365720846534) (lf 3416479)) (node (node (lf 774704907278172292) (lf 139652607492186) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 17114341535) (lf 8781650052977196253192) (lf 17114341535) (lf 17114341535)) (lf 1728691) (lf 1106016)) (node (node (lf 120407194837147) (lf 1144039658134208608) (lf 120407194837147) (lf 120407194837147)) (node (lf 1495254456089526340) (lf 828753600967917590) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 3350935) (lf 774704900767711256)) (node (node (lf 55528357437477) (lf 1130494776270176282) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224362949183415074970) (lf 1071957877524906022) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522881) (lf 10469769244))) (node (node (node (lf 2483134469) (lf 954857685445673004) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 6124994647185017716744) (lf 16040452263) (lf 16040452263)) (lf 1941613) (lf 9328459800)) (node (node (lf 3288473609) (lf 116554675683382) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 7969669056758351577100) (lf 1597507) (lf 1597507)) (lf 7986798647) (lf 116557561364534)) (node (node (lf 18143888187405) (lf 1130485978969063432) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295916691) (lf 8781650060673777647638) (lf 14295916691) (lf 14295916691)) (lf 3293455) (lf 864785690750451736)) (node (node (lf 88859811120685952419553286) (lf 111058526748704) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510666338460) (lf 972885284000301124) (lf 121510666338460) (lf 121510666338460)) (lf 3490133) (lf 1144000075715575836))) (node (node (node (lf 188423) (lf 15435874358) (lf 188423) (lf 188423)) (node (lf 1396146124410372118) (lf 6125057697579801018376) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 13503584176538181550126) (lf 94567328481320)) (node (node (lf 46730922074117) (lf 1026922976736215098) (lf 46730922074117) (lf 46730922074117)) (node (lf 6778691653) (lf 828744804740546580) (lf 6778691653) (lf 6778691653)) (lf 1007723) (lf 1144016569262653498)) (node (node (lf 6375612447) (lf 1130494775330652172) (lf 6375612447) (lf 6375612447)) (node (lf 9003002018649834291348) (lf 999907975236206624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244321) (lf 1116998268757737496)) (node (node (lf 57727649128457) (lf 134702523793446) (lf 57727649128457) (lf 57727649128457)) (node (lf 1585320401323098144) (lf 8781650087062056714310) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3490145) (lf 12885426216)))) (node (node (node (node (lf 548869) (lf 1035944469373550632) (lf 548869) (lf 548869)) (node (lf 11068532857727317475340) (lf 111063023444042) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 9003074083391570215076) (lf 3473779)) (node (node (lf 1269899) (lf 119860995244116) (lf 1269899) (lf 1269899)) (node (lf 9224218816401005428890) (lf 7969786148149640167432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2023669) (lf 12483354682)) (node (node (lf 48929945346057) (lf 1035947767908532314) (lf 48929945346057) (lf 48929945346057)) (node (lf 1777801) (lf 8191327227616722354196) (lf 1777801) (lf 1777801)) (lf 1720444884832141406) (lf 139647305891936)) (node (node (lf 2886000675) (lf 1130496975025029142) (lf 2886000675) (lf 2886000675)) (node (lf 52232909840411) (lf 972867686445547556) (lf 52232909840411) (lf 52232909840411)) (lf 3408183) (lf 85768349745180))) (node (node (node (lf 1204363) (lf 1144050653250650152) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 6051162634893771505672) (lf 3288719399) (lf 3288719399)) (lf 1108016365720617126) (lf 3539325)) (node (node (lf 647215) (lf 16643981408) (lf 647215) (lf 647215)) (node (lf 139650863153326) (lf 6051198665889813790732) (lf 139650863153326) (lf 139650863153326)) (lf 958549) (lf 15435874315)) (node (node (lf 102815008776339) (lf 1144050653250650208) (lf 102815008776339) (lf 102815008776339)) (node (lf 5302214727) (lf 7969786155846221561878) (lf 5302214727) (lf 5302214727)) (lf 3383707) (lf 85769020735512)) (node (node (lf 94569074278532) (lf 1130511268944838682) (lf 94569074278532) (lf 94569074278532)) (node (lf 6241869909) (lf 972868785957175334) (lf 6241869909) (lf 6241869909)) (lf 3227975) (lf 136349911810076))) (node (node (node (lf 10000343173) (lf 1026915279752134700) (lf 10000343173) (lf 10000343173)) (node (lf 91880723694654925561987088) (lf 7305586267904576503816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 893029) (lf 102258473893899)) (node (node (lf 1812127763) (lf 1144030862041055286) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 101164465258508) (lf 5033746499) (lf 5033746499)) (lf 17114783975) (lf 9329000502)) (node (node (lf 121506572230797) (lf 1130494775062216712) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933972254741) (lf 7453250302382673575962) (lf 48933972254741) (lf 48933972254741)) (lf 3162391) (lf 12482723864)) (node (node (lf 126455045701766) (lf 138004682096672) (lf 126455045701766) (lf 126455045701766)) (node (lf 8523620447) (lf 1071965575314260038) (lf 8523620447) (lf 8523620447)) (lf 3424599) (lf 11543085096))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (node (lf 1573049) (lf 7305649318299359805448) (lf 1573049) (lf 1573049)) (lf 17114718383) (lf 9328574504)) (node (node (lf 117108525670533) (lf 1116998268757999680) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182403) (lf 7453178241490100633620) (lf 125908377182403) (lf 125908377182403)) (lf 2056411) (lf 1026937269984591883)) (node (node (lf 1302683) (lf 138001058463756) (lf 1302683) (lf 1302683)) (node (lf 6375923735) (lf 118754235842592) (lf 6375923735) (lf 6375923735)) (lf 3211559) (lf 116555346771992)) (node (node (lf 90067113590792198824411146) (lf 1130525563401519142) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7181492323) (lf 3424613) (lf 15301640232)))) (node (node (node (node (lf 548883) (lf 1035947767908483112) (lf 548883) (lf 548883)) (node (lf 103915460059301) (lf 138003608961118) (lf 103915460059301) (lf 103915460059301)) (lf 61029942616103) (lf 3424633)) (node (node (lf 1946263557) (lf 14227947604) (lf 1946263557) (lf 1946263557)) (node (lf 12953559213) (lf 101164197412872) (lf 12953559213) (lf 12953559213)) (lf 2023651) (lf 12885426187)) (node (node (lf 48930482233353) (lf 1035947768177016922) (lf 48930482233353) (lf 48930482233353)) (node (lf 7181393995) (lf 6125012669280108625942) (lf 7181393995) (lf 7181393995)) (lf 1148555360443678942) (lf 126453166194790)) (node (node (lf 12013838499) (lf 1130512368188047382) (lf 12013838499) (lf 12013838499)) (node (lf 104576584816600607743361050) (lf 7969786164642314584102) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391803) (lf 1144000075715117084))) (node (node (node (lf 1597587) (lf 119858310889516) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 5534689829625983565832) (lf 7449468967) (lf 7449468967)) (lf 66527500754985) (lf 3441023)) (node (node (lf 1302663) (lf 136354743648356) (lf 1302663) (lf 1302663)) (node (lf 139650460401822) (lf 828743704692031500) (lf 139650460401822) (lf 139650460401822)) (lf 8523817079) (lf 1138794)) (node (node (lf 8043492070650799079562) (lf 1117018059967381604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7449731143) (lf 7969876227838769135638) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 327704)) (node (node (lf 125355869642884) (lf 137999044902938) (lf 125355869642884) (lf 125355869642884)) (node (lf 794717) (lf 792726999885283370) (lf 794717) (lf 794717)) (lf 3375437) (lf 9150449837458353291292))) (node (node (node (lf 11074117765) (lf 1035922479409578028) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 8781325793804024987656) (lf 11879702701) (lf 11879702701)) (lf 1941677) (lf 10469212171)) (node (node (lf 10403111059) (lf 136347495694390) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 828753600296828940) (lf 14161584323) (lf 14161584323)) (lf 1693419988264583272) (lf 954865384912748602)) (node (node (lf 990878240020267148) (lf 1130514566271811592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119311307530437) (lf 999890383049900064) (lf 119311307530437) (lf 119311307530437)) (lf 3522841) (lf 786456)) (node (node (lf 22542605918217) (lf 138001058660388) (lf 22542605918217) (lf 22542605918217)) (node (lf 140202699612319) (lf 118759604682840) (lf 140202699612319) (lf 140202699612319)) (lf 3440987) (lf 94564442800168))) (node (node (node (lf 79790579942186610048679940) (lf 126456320278586) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16644571321) (lf 6494001586253917896712) (lf 16644571321) (lf 16644571321)) (lf 15973843120) (lf 126450682626059)) (node (node (lf 116558702747780) (lf 981901274113589332) (lf 116558702747780) (lf 116558702747780)) (node (lf 1026937276495052932) (lf 909808493555613716) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056429) (lf 1144030862041055243)) (node (node (lf 1826975) (lf 1130534357749841932) (lf 1826975) (lf 1826975)) (node (lf 8120901717) (lf 7305658340891777351716) (lf 8120901717) (lf 8120901717)) (lf 3326247) (lf 1144034160575987736)) (node (node (lf 102815948431523) (lf 138001058709546) (lf 102815948431523) (lf 102815948431523)) (lf 15504007363) (lf 3457383) (lf 6442893352)))) (node (node (node (node (lf 1138821) (lf 125351037239336) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 1130534361642156102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 108203214782563297027211302) (lf 3187075)) (node (node (lf 774704907278172292) (lf 125358956118106) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953542831) (lf 8191246156226359771144) (lf 12953542831) (lf 12953542831)) (lf 2056403) (lf 14228217940)) (node (node (lf 50031738740763) (lf 9372063002007264231514) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624688778) (lf 6125057705276382412822) (lf 13624688778) (lf 13624688778)) (lf 3252619) (lf 139647037456490)) (node (node (lf 15235080355) (lf 137998776467478) (lf 15235080355) (lf 15235080355)) (node (lf 122610245001371) (lf 909828290939273254) (lf 122610245001371) (lf 122610245001371)) (lf 3350935) (lf 774704904257503260))) (node (node (node (lf 1409359877) (lf 11543593004) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 7969660047360073564168) (lf 11745452199) (lf 11745452199)) (lf 109412288176133265261609034) (lf 1105931)) (node (node (lf 1140957193) (lf 139653412798566) (lf 1140957193) (lf 1140957193)) (node (lf 175926222913568) (lf 7969660049559096819724) (lf 175926222913568) (lf 175926222913568)) (lf 8523800679) (lf 17046757502)) (node (node (lf 18143888236565) (lf 1144050653250650218) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107603027) (lf 8191264178321450680342) (lf 6107603027) (lf 6107603027)) (lf 3162383) (lf 126450682626072)) (node (node (lf 56628540153895) (lf 138000118136864) (lf 56628540153895) (lf 56628540153895)) (node (lf 761885) (lf 999892582744703018) (lf 761885) (lf 761885)) (lf 3375445) (lf 981870487788011548))) (node (node (node (lf 13221798021) (lf 14227767350) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 792708304429383688) (lf 1466419) (lf 1466419)) (lf 61030076833871) (lf 1035913685531148316)) (node (node (lf 7748434236364146507923) (lf 8486484160886587736122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235342531) (lf 999900281742016524) (lf 15235342531) (lf 15235342531)) (lf 136905708437688) (lf 1035930178205564986)) (node (node (lf 990895282651824268) (lf 1130534357481406472) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9003002018649834406084) (lf 118759604551712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277083) (lf 16643981336)) (node (node (lf 57727112241161) (lf 137999715991588) (lf 57727112241161) (lf 57727112241161)) (node (lf 17047478430) (lf 130854232637544) (lf 17047478430) (lf 17047478430)) (lf 3318163) (lf 1116987273641295912))) (node (node (node (lf 9740061028098951421958) (lf 116561118134336) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1414197357163462698) (lf 7969741112153366380552) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 974931) (lf 11543863340)) (node (node (lf 86871553228934) (lf 1117009263874277460) (lf 86871553228934) (lf 86871553228934)) (node (lf 126457193447558) (lf 7969732111551181389844) (lf 126457193447558) (lf 126457193447558)) (lf 1941725) (lf 119853881704459)) (node (node (lf 53328528744465) (lf 1130496974890811412) (lf 53328528744465) (lf 53328528744465)) (node (lf 8120901657) (lf 765702103586127908) (lf 8120901657) (lf 8120901657)) (lf 3260715) (lf 139646433230872)) (node (node (lf 837764100167843978) (lf 138000118644778) (lf 837764100167843978) (lf 837764100167843978)) (lf 107598678076773038304280644) (lf 3457387) (lf 102261695397928))))) (node (node (node (node (node (lf 90117) (lf 1035933474257109032) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 138000521297968) (lf 24741897609229) (lf 24741897609229)) (lf 1099008066820260036) (lf 3359091)) (node (node (lf 352267) (lf 12885770304) (lf 352267) (lf 352267)) (node (lf 12550824107) (lf 7305676339897124077576) (lf 12550824107) (lf 12550824107)) (lf 811059) (lf 1105974)) (node (node (lf 48929945346069) (lf 9371981933915436531796) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630345) (lf 972878684514615316) (lf 1630345) (lf 1630345)) (lf 69826975227999) (lf 136347495694347)) (node (node (lf 1335331) (lf 137998775877654) (lf 1335331) (lf 1335331)) (node (lf 16711885013) (lf 972878685588357156) (lf 16711885013) (lf 16711885013)) (lf 3260721) (lf 774704900767809564))) (node (node (node (lf 1204359) (lf 1144039658134208552) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 122053643272286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1108016365720846502) (lf 3441021)) (node (node (lf 385041) (lf 15301640288) (lf 385041) (lf 385041)) (node (lf 17114292399) (lf 5534689831825006821388) (lf 17114292399) (lf 17114292399)) (lf 9224480056518695862450) (lf 786443)) (node (node (lf 102814874558611) (lf 1117019159478976608) (lf 102814874558611) (lf 102814874558611)) (node (lf 1495254456089526284) (lf 7969741119849947774998) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 3449251) (lf 10469212184)) (node (node (lf 10773096719422698307588) (lf 1130496975293464602) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224371956382669815962) (lf 7969885243834116915238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567) (lf 125354795368476))) (node (node (node (lf 4630618117) (lf 954857686116761644) (lf 4630618117) (lf 4630618117)) (node (lf 1958063) (lf 6272568599774962565128) (lf 1958063) (lf 1958063)) (lf 7315742821) (lf 94560952975371)) (node (node (lf 3288604689) (lf 1026937269984591926) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 6272586616372495335436) (lf 4765294659) (lf 4765294659)) (lf 974903) (lf 119856096297014)) (node (node (lf 85837127537679366701088780) (lf 1130488177992351752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14698569923) (lf 765696601867157530) (lf 14698569923) (lf 14698569923)) (lf 3326223) (lf 981879282806915096)) (node (node (lf 88859811120685952352403462) (lf 138002265882656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1826911) (lf 972886383511928902) (lf 1826911) (lf 1826911)) (lf 3539285) (lf 9150620974244193681436))) (node (node (node (lf 319495) (lf 868406) (lf 319495) (lf 319495)) (node (lf 1396180759362289702) (lf 6272631650169745866760) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 110621361574202983892762670) (lf 1105960)) (node (node (lf 10182728842672787832836) (lf 1035930175990972474) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953940565910645915652) (lf 7969669061156398088212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1007707) (lf 981901273039798283)) (node (node (lf 2080595991) (lf 1130496974353940492) (lf 2080595991) (lf 2080595991)) (node (lf 6376071239) (lf 999910174259494944) (lf 6376071239) (lf 6376071239)) (lf 3277089) (lf 1144019866924613656)) (node (node (lf 1400875) (lf 138001058676774) (lf 1400875) (lf 1400875)) (node (lf 1859683) (lf 999910174930747466) (lf 1859683) (lf 1859683)) (lf 3514795) (lf 14227767336)))) (node (node (node (node (lf 286731) (lf 1117009263874179112) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 138002266783818) (lf 97318390292645) (lf 97318390292645)) (lf 1099008066820014244) (lf 3252619)) (node (node (lf 1400971) (lf 14227865684) (lf 1400971) (lf 1400971)) (node (lf 12953559227) (lf 792708308187611144) (lf 12953559227) (lf 12953559227)) (lf 2056437) (lf 12482723851)) (node (node (lf 18143619751945) (lf 119853881753690) (lf 18143619751945) (lf 18143619751945)) (node (lf 118760544960648) (lf 999880488116797460) (lf 118760544960648) (lf 118760544960648)) (lf 140204310388959) (lf 125351439925259)) (node (node (lf 6644129827) (lf 1130500273559961622) (lf 6644129827) (lf 6644129827)) (node (lf 104576584825608357357961290) (lf 828755801064947750) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424567) (lf 1035913683047612444))) (node (node (node (lf 1335435) (lf 11543167020) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 6272523563778688778248) (lf 7449485359) (lf 7449485359)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 81605370723245044590002182) (lf 17046683744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 139650863153310) (lf 6124985642184786214924) (lf 139650863153310) (lf 139650863153310)) (lf 2040053) (lf 15436177510)) (node (node (lf 120409073901723) (lf 1035953265735155812) (lf 120409073901723) (lf 120409073901723)) (node (lf 6375989323) (lf 972878684648833046) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 1116978477548142616)) (node (node (lf 125355869642914) (lf 1130512368456482842) (lf 125355869642914) (lf 125355869642914)) (node (lf 761947) (lf 8781623047872106397734) (lf 761947) (lf 761947)) (lf 3293511) (lf 139648446742556))) (node (node (node (lf 11074084997) (lf 94565114314796) (lf 11074084997) (lf 11074084997)) (node (lf 11215841098488869093392) (lf 7453160220494521352200) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315693613) (lf 116557561364504)) (node (node (lf 10134659219) (lf 1117012562409111606) (lf 10134659219) (lf 10134659219)) (node (lf 5570650179) (lf 909804095509102604) (lf 5570650179) (lf 5570650179)) (lf 139654621749478) (lf 136348770959414)) (node (node (lf 103914386137229) (lf 1130496974085505032) (lf 103914386137229) (lf 103914386137229)) (node (lf 102762974726248130400632900) (lf 972878684917268506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227927) (lf 12885426200)) (node (node (lf 126455515504774) (lf 1130494776941264932) (lf 126455515504774) (lf 126455515504774)) (node (lf 6510338079) (lf 972888582535184458) (lf 6510338079) (lf 6510338079)) (lf 3539287) (lf 837764092583575592))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (node (lf 16644571321) (lf 7969732104954111623176) (lf 16644571321) (lf 16644571321)) (lf 139654017630382) (lf 119852807553035)) (node (node (lf 85771907383428) (lf 1144019866924875840) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369674949) (lf 747678904554356756) (lf 15369674949) (lf 15369674949)) (lf 2056379) (lf 116555346771979)) (node (node (lf 14966579355) (lf 1130514566540247052) (lf 14966579355) (lf 14966579355)) (node (lf 12618104422856315781142) (lf 122052770775072) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3227943) (lf 1117009263874179096)) (node (node (lf 90068884478223274941366282) (lf 137999850209318) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15504023779) (lf 3457381) (lf 15435874344)))) (node (node (node (node (lf 548899) (lf 119853881704488) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 138004682702958) (lf 95119232770189) (lf 95119232770189)) (lf 57731273252903) (lf 3449251)) (node (node (lf 3020005381) (lf 136353669906516) (lf 3020005381) (lf 3020005381)) (node (lf 12953559197) (lf 7305793433487435923464) (lf 12953559197) (lf 12953559197)) (lf 2023635) (lf 12886040640)) (node (node (lf 10330573015638421454868) (lf 9150621008329054142554) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 58829979639883) (lf 101165136347158) (lf 58829979639883) (lf 58829979639883)) (lf 3187075) (lf 1117019160754192486)) (node (node (lf 15235063971) (lf 1130514567211335702) (lf 15235063971) (lf 15235063971)) (node (lf 121510733439179) (lf 792724800862027814) (lf 121510733439179) (lf 121510733439179)) (lf 3440955) (lf 94568469331996))) (node (node (node (lf 1597603) (lf 11543511084) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 666607513789169672) (lf 11879702699) (lf 11879702699)) (lf 66527500738601) (lf 3473791)) (node (node (lf 1433735) (lf 139653278580836) (lf 1433735) (lf 1433735)) (node (lf 1581121) (lf 7231790286609372577804) (lf 1581121) (lf 1581121)) (lf 8121147495) (lf 16644104312)) (node (node (lf 8043618171440365453450) (lf 1144039658134257764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7449862223) (lf 7969885235038023893014) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 105557411561496)) (node (node (lf 1368103) (lf 1130534358689366042) (lf 1368103) (lf 1368103)) (node (lf 6510321693) (lf 909828291207708714) (lf 6510321693) (lf 6510321693)) (lf 3440973) (lf 9371810766343270563868))) (node (node (node (lf 13221601413) (lf 1116987273641803820) (lf 13221601413) (lf 13221601413)) (node (lf 12953460911) (lf 6493947543058389352456) (lf 12953460911) (lf 12953460911)) (lf 15906676909) (lf 10470121500)) (node (node (lf 14161207443) (lf 1035953265466703926) (lf 14161207443) (lf 14161207443)) (node (lf 15235326147) (lf 7453250294686092181516) (lf 15235326147) (lf 15235326147)) (lf 1693419988264583256) (lf 981886979388424203)) (node (node (lf 990895282651873428) (lf 1130522262853320712) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 121510599237781) (lf 101166881308704) (lf 121510599237781) (lf 121510599237781)) (lf 3162395) (lf 15301640216)) (node (node (lf 57727112241189) (lf 1130512369127571492) (lf 57727112241189) (lf 57727112241189)) (node (lf 17047478490) (lf 1071975470918910040) (lf 17047478490) (lf 17047478490)) (lf 3473755) (lf 1026915279751708712))) (node (node (node (lf 9739988966106397196292) (lf 12483117114) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16644571321) (lf 828753600028393480) (lf 16644571321) (lf 16644571321)) (lf 958547) (lf 126453166161960)) (node (node (lf 3691192343) (lf 1026937269984690260) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 972858889278324756) (lf 1630279) (lf 1630279)) (lf 2056413) (lf 119853210615819)) (node (node (lf 35736342732825) (lf 137998641659924) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973385241) (lf 7969741127546529169444) (lf 5973385241) (lf 5973385241)) (lf 3162411) (lf 125351037239320)) (node (node (lf 6862972516324592599178) (lf 1130512369530224682) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15504007331) (lf 3211625) (lf 981886979388424232)))) (node (node (node (node (lf 1204357) (lf 126450683084840) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 999910175803162698) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 131407143526567) (lf 3219847)) (node (node (lf 85771370446980) (lf 126458467762266) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953542815) (lf 8781541966586139164680) (lf 12953542815) (lf 12953542815)) (lf 2056371) (lf 14630838362)) (node (node (lf 85232590831888008332066826) (lf 1035953265466703968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14631395466) (lf 6493992586751244533782) (lf 14631395466) (lf 14631395466)) (lf 3260675) (lf 139646433312779)) (node (node (lf 15235113123) (lf 1130534358420930582) (lf 15235113123) (lf 15235113123)) (node (lf 9224371956933029675210) (lf 972878685722574886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408193) (lf 10469425180))) (node (node (node (lf 2483101701) (lf 136350985551916) (lf 2483101701) (lf 2483101701)) (node (lf 1433771) (lf 8191020976244990836744) (lf 1433771) (lf 1433771)) (lf 109412288176133265261609002) (lf 85771235328024)) (node (node (lf 2214731789) (lf 16643981418) (lf 2214731789) (lf 2214731789)) (node (lf 12953559217) (lf 8191020978444014092300) (lf 12953559217) (lf 12953559217)) (lf 1040503) (lf 17046683659)) (node (node (lf 18143888236557) (lf 137998776573974) (lf 18143888236557) (lf 18143888236557)) (node (lf 745555) (lf 8191327228716233981974) (lf 745555) (lf 745555)) (lf 3211535) (lf 136347495235608)) (node (node (lf 88858040197222780681601030) (lf 138000520839200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832853205) (lf 972878686393663536) (lf 14832853205) (lf 14832853205)) (lf 3391829) (lf 9371927859933582409756))) (node (node (node (lf 7231862348606289805445) (lf 14630469686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959873587) (lf 101164196823048) (lf 3959873587) (lf 3959873587)) (lf 69826438324303) (lf 85771235967004)) (node (node (lf 1220629) (lf 981886980462428218) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 8191264172823892541452) (lf 14161633475) (lf 14161633475)) (lf 136905573990584) (lf 102263910383674)) (node (node (lf 1302559) (lf 1130485979237498892) (lf 1302559) (lf 1302559)) (node (lf 9003002018649834406036) (lf 122058139484192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3440925) (lf 17046683672)) (node (node (lf 26940786647049) (lf 1130534359360454692) (lf 26940786647049) (lf 26940786647049)) (node (lf 139652943790238) (lf 8191327255104513048646) (lf 139652943790238) (lf 139652943790238)) (lf 3375457) (lf 1144008871808172072))) (node (node (node (lf 9195012228) (lf 119859653066816) (lf 9195012228) (lf 9195012228)) (node (lf 1414197357163462682) (lf 8191102041038283653128) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 974899) (lf 837764098019508268)) (node (node (lf 10134634630) (lf 8486529211176512684116) (lf 10134634630) (lf 10134634630)) (node (lf 1630405) (lf 738671709728833556) (lf 1630405) (lf 1630405)) (lf 1941693) (lf 1117012563684425818)) (node (node (lf 53330676293657) (lf 1130514567077117972) (lf 53330676293657) (lf 53330676293657)) (node (lf 66526963769429) (lf 828759099465662500) (lf 66526963769429) (lf 66526963769429)) (lf 3326251) (lf 1035953265466703896)) (node (node (lf 837765199679471754) (lf 1130534359763107882) (lf 837765199679471754) (lf 837765199679471754)) (lf 107598678076773038304280612) (lf 3285391) (lf 1116994970222805032))))) (node (node (node (node (node (lf 155653) (lf 116554675683368) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1130534360165761072) (lf 26941055082509) (lf 26941055082509)) (lf 1099008066820260004) (lf 3391859)) (node (node (lf 614411) (lf 136352327729216) (lf 614411) (lf 614411)) (node (lf 12550824091) (lf 828759097586614280) (lf 12550824091) (lf 12550824091)) (lf 679987) (lf 442379)) (node (node (lf 18143619768329) (lf 1117009263874359380) (lf 18143619768329) (lf 18143619768329)) (node (lf 1777861) (lf 8191264177221939052564) (lf 1777861) (lf 1777861)) (lf 14093884496544902529118) (lf 136348770959456)) (node (node (lf 2617548835) (lf 1130493676490096662) (lf 2617548835) (lf 2617548835)) (node (lf 16644776148) (lf 101166076461092) (lf 16644776148) (lf 16644776148)) (lf 3309873) (lf 10469310492))) (node (node (node (lf 1335431) (lf 1144040757645852712) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1130534363252768862) (lf 1433647) (lf 1433647)) (lf 1071983720075411622) (lf 3473789)) (node (node (lf 647185) (lf 15435874400) (lf 647185) (lf 647185)) (node (lf 17114292383) (lf 5682263784414951669772) (lf 17114292383) (lf 17114292383)) (lf 991349) (lf 1138784)) (node (node (lf 120407060603027) (lf 1144040757645852768) (lf 120407060603027) (lf 120407060603027)) (node (lf 12249124504285399777292) (lf 8191102048734865047574) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 3514795) (lf 981870486713761816)) (node (node (lf 125905692565667) (lf 1130500273828397082) (lf 125905692565667) (lf 125905692565667)) (node (lf 1810525) (lf 8191246172719034187814) (lf 1810525) (lf 1810525)) (lf 3195205) (lf 126454307012636))) (node (node (node (lf 4630683653) (lf 8486484153190006341676) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 6493929528659879837704) (lf 1450033) (lf 1450033)) (lf 893035) (lf 1105944)) (node (node (lf 1543675923) (lf 1035944469373550646) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 7453178237092054122508) (lf 5033730115) (lf 5033730115)) (lf 17114800375) (lf 125351036895243)) (node (node (lf 10478164982626875817996) (lf 137997836353544) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14698569875) (lf 909811792090497050) (lf 14698569875) (lf 14698569875)) (lf 3195157) (lf 94564442800152)) (node (node (lf 95668720124038) (lf 138003608223776) (lf 95668720124038) (lf 95668720124038)) (node (lf 6510338139) (lf 999907981276201030) (lf 6510338139) (lf 6510338139)) (lf 3359063) (lf 9371981903129110954012))) (node (node (node (lf 581639) (lf 16643981366) (lf 581639) (lf 581639)) (node (lf 1396180759362289686) (lf 6493992579054663139336) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 17114718439) (lf 327691)) (node (node (lf 83418980732527781374738436) (lf 954868680561950784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14295802051) (lf 8191029990041315360788) (lf 14295802051) (lf 14295802051)) (lf 1007675) (lf 981901276328181844)) (node (node (lf 6375596059) (lf 1130500272888872972) (lf 6375596059) (lf 6375596059)) (node (lf 6376071191) (lf 111057654333472) (lf 6376071191) (lf 6376071191)) (lf 3227941) (lf 1026937269984591896)) (node (node (lf 58827831877675) (lf 1130512369261789222) (lf 58827831877675) (lf 58827831877675)) (node (lf 6913040483) (lf 999917871512141912) (lf 6913040483) (lf 6913040483)) (lf 3375461) (lf 14630469672)))) (node (node (node (node (lf 548875) (lf 1144030862041055272) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 134704671424600) (lf 97318390292621) (lf 97318390292621)) (lf 1892455) (lf 3375481)) (node (node (lf 1663115) (lf 125358553464916) (lf 1663115) (lf 1663115)) (node (lf 12685107373) (lf 972878683709308936) (lf 12685107373) (lf 12685107373)) (lf 2007251) (lf 12483387450)) (node (node (lf 48930482233365) (lf 1117012562409160794) (lf 48930482233365) (lf 48930482233365)) (node (lf 1663051) (lf 8781650059574266019860) (lf 1663051) (lf 1663051)) (lf 17114783967) (lf 125353654567012)) (node (node (lf 11208532131) (lf 101165137092630) (lf 11208532131) (lf 11208532131)) (node (lf 104576584825608357357961242) (lf 828759099599880230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522871) (lf 85769020833820))) (node (node (node (lf 1597579) (lf 102266124582956) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 6493884492663606050824) (lf 3154468903) (lf 3154468903)) (lf 66527500755045) (lf 3383707)) (node (node (lf 1302667) (lf 126459138850916) (lf 1302667) (lf 1302667)) (node (lf 1144019870952046750) (lf 6272559594774731063308) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 2007269) (lf 1106026)) (node (node (lf 120409073868947) (lf 9150621013826612281444) (lf 120409073868947) (lf 120409073868947)) (node (lf 7449731147) (lf 999900282413105174) (lf 7449731147) (lf 7449731147)) (lf 3211529) (lf 1144000075715018776)) (node (node (lf 125355399856260) (lf 1130514567479771162) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241869853) (lf 999890383721447462) (lf 6241869853) (lf 6241869853)) (lf 3342663) (lf 8412580074508629049372))) (node (node (node (lf 13221568645) (lf 1026915280154820652) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 7969669054559328321544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 892973) (lf 126453166161944)) (node (node (lf 10403094675) (lf 125351037239350) (lf 10403094675) (lf 10403094675)) (node (lf 6644392003) (lf 76972793528332) (lf 6644392003) (lf 6644392003)) (lf 2039929) (lf 139646432886795)) (node (node (lf 121506572181645) (lf 1130500272620437512) (lf 121506572181645) (lf 121506572181645)) (node (lf 102762974726248130400632852) (lf 999900282681540634) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3277079) (lf 14227767320)) (node (node (lf 1035923583015338118) (lf 1130496975964553252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523604059) (lf 999910180299456586) (lf 8523604059) (lf 8523604059)) (lf 3359067) (lf 954857684640038952))) (node (node (node (lf 1630343) (lf 12483035194) (lf 1630343) (lf 1630343)) (node (lf 16644571321) (lf 738665112659066888) (lf 16644571321) (lf 16644571321)) (lf 1958065) (lf 6442778635)) (node (node (lf 116558702747794) (lf 8486529200181396406336) (lf 116558702747794) (lf 116558702747794)) (node (lf 15369543813) (lf 765693303332274196) (lf 15369543813) (lf 15369543813)) (lf 1007725) (lf 116557561544788)) (node (node (lf 1302679) (lf 999876090942701580) (lf 1302679) (lf 1302679)) (node (lf 1777753) (lf 6494001601647080685604) (lf 1777753) (lf 1777753)) (lf 3260711) (lf 119853210615832)) (node (node (lf 90068884532267570048622602) (lf 1130534359494672422) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 15369789635) (lf 3506533) (lf 16643981352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409111592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 1130514570432561222) (lf 130303739125901) (lf 130303739125901)) (lf 61029808136231) (lf 3506553)) (node (node (lf 3020136461) (lf 139652204838996) (lf 3020136461) (lf 3020136461)) (node (lf 12684992669) (lf 7453376393276635529224) (lf 12684992669) (lf 12684992669)) (lf 2023603) (lf 14228185172)) (node (node (lf 1269787) (lf 9371981937213971415130) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 972859988789952534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3219847) (lf 136348502524010)) (node (node (lf 11476983971) (lf 1130522263792844822) (lf 11476983971) (lf 11476983971)) (node (lf 121510733373595) (lf 882806693175001126) (lf 121510733373595) (lf 121510733373595)) (lf 3506491) (lf 7084324429206577840156))) (node (node (node (lf 7158066364012550996100) (lf 125355869110316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 6124985639985762959368) (lf 11879702695) (lf 11879702695)) (lf 1621361843598311524) (lf 3506559)) (node (node (lf 1433759) (lf 15435907174) (lf 1433759) (lf 1433759)) (node (lf 21475369008) (lf 7305577262904345001996) (lf 21475369008) (lf 21475369008)) (lf 991351) (lf 16643981323)) (node (node (lf 8043618172539877081226) (lf 1144040757645885542) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1728595) (lf 8191246163922941165590) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 6442778648)) (node (node (lf 30239321546787) (lf 137999715434528) (lf 30239321546787) (lf 30239321546787)) (node (lf 761941) (lf 972878685991010346) (lf 761941) (lf 761941)) (lf 3457357) (lf 954848889352650780))) (node (node (node (lf 11074183301) (lf 1144008871808679980) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 7305604282303086018568) (lf 12953460909) (lf 12953460909)) (lf 1957999) (lf 954848892238331932)) (node (node (lf 12013756563) (lf 1144039658134208566) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 765688909446594572) (lf 13624729795) (lf 13624729795)) (lf 1693419988130267224) (lf 981886982677020730)) (node (node (lf 990895282651873420) (lf 1130525561388253192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 119311307415701) (lf 972874282441244704) (lf 119311307415701) (lf 119311307415701)) (lf 3195163) (lf 15435874328)) (node (node (lf 26940786663433) (lf 1130514568150859812) (lf 26940786663433) (lf 26940786663433)) (node (lf 14967062686) (lf 122058139566174) (lf 14967062686) (lf 14967062686)) (lf 3490139) (lf 1035922479140667432))) (node (node (node (lf 9740061023700435124228) (lf 136351925076026) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1531963) (lf 7305658325498614562824) (lf 1531963) (lf 1531963)) (lf 1007735) (lf 9329000488)) (node (node (lf 84022336846697872777953286) (lf 1035944469373648980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736546106338197510) (lf 999880487445200916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2056381) (lf 119856096346202)) (node (node (lf 53328528777241) (lf 1130493676355878932) (lf 53328528777241) (lf 53328528777241)) (node (lf 8120967257) (lf 747687705076613156) (lf 8120967257) (lf 8120967257)) (lf 3195179) (lf 126450683084824)) (node (node (lf 783720904639398026) (lf 1130514568553513002) (lf 783720904639398026) (lf 783720904639398026)) (lf 1876069) (lf 3359083) (lf 1026922976333217832)))) (node (node (node (node (lf 1335429) (lf 136347495694376) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 1130525565817438282) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135805726941351) (lf 3375485)) (node (node (lf 94567463469188) (lf 14630600794) (lf 94567463469188) (lf 94567463469188)) (node (lf 17114341563) (lf 8191327221019652587528) (lf 17114341563) (lf 17114341563)) (lf 1859795) (lf 14630469643)) (node (node (lf 87421711769747) (lf 125351439925344) (lf 87421711769747) (lf 87421711769747)) (node (lf 119860392116362) (lf 6272640665065582018582) (lf 119860392116362) (lf 119860392116362)) (lf 3285391) (lf 1144050654123114616)) (node (node (lf 8338730055520019054755) (lf 137999044313114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224371956933029675162) (lf 999900283486847014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440961) (lf 116558702215196))) (node (node (node (lf 4630585349) (lf 139649520484396) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 675614713043927048) (lf 16040452267) (lf 16040452267)) (lf 109412288176133265261412394) (lf 9060024344)) (node (node (lf 3288473613) (lf 17046683754) (lf 3288473613) (lf 3288473613)) (node (lf 12953526449) (lf 666609717644263436) (lf 12953526449) (lf 12953526449)) (lf 8523800631) (lf 17046790270)) (node (node (lf 51129505521691) (lf 1130480481410842632) (lf 51129505521691) (lf 51129505521691)) (node (lf 14698586323) (lf 972859989864153110) (lf 14698586323) (lf 14698586323)) (lf 3244303) (lf 11543085080)) (node (node (lf 88859811084653856798556166) (lf 16845832224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832853149) (lf 101166881767472) (lf 14832853149) (lf 14832853149)) (lf 3424597) (lf 1035913683048071196))) (node (node (node (lf 1105927) (lf 786486) (lf 1105927) (lf 1105927)) (node (lf 12550824099) (lf 972852292208558088) (lf 12550824099) (lf 12550824099)) (lf 69826438324271) (lf 94560953106439)) (node (node (lf 46730922074131) (lf 1026922976333529146) (lf 46730922074131) (lf 46730922074131)) (node (lf 15235375299) (lf 909804097522712588) (lf 15235375299) (lf 15235375299)) (lf 2056315) (lf 1116994971498381370)) (node (node (lf 2214846491) (lf 137998104789004) (lf 2214846491) (lf 2214846491)) (node (lf 9002984002601856041108) (lf 12348882976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490077) (lf 116553870131224)) (node (node (lf 57727649128485) (lf 1130496976098770982) (lf 57727649128485) (lf 57727649128485)) (node (lf 1585320401457348696) (lf 972886378143219782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408225) (lf 442408))) (node (node (node (lf 1138699) (lf 12885688384) (lf 1138699) (lf 1138699)) (node (lf 1414197357163397146) (lf 747672311913824264) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 1007715) (lf 981879286095626284)) (node (node (lf 10604437638) (lf 1026937270387376212) (lf 10604437638) (lf 10604437638)) (node (lf 14564253893) (lf 828753600833699860) (lf 14564253893) (lf 14564253893)) (lf 1810621) (lf 1144034160575987723)) (node (node (lf 87045020344130017658339344) (lf 1130525562193559572) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 53332287332377) (lf 7305703376888051138596) (lf 53332287332377) (lf 53332287332377)) (lf 3522861) (lf 136347495776280)) (node (node (lf 1417261) (lf 1130512369932877872) (lf 1417261) (lf 1417261)) (lf 107598678076771388835266596) (lf 3309935) (lf 1144016568389681192))))) (node (node (node (node (node (lf 286725) (lf 1026937269984591912) (lf 286725) (lf 286725)) (node (lf 11068532859376786292772) (lf 138001998348358) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1099004218327990436) (lf 3424627)) (node (node (lf 1155211) (lf 139650862661696) (lf 1155211) (lf 1155211)) (node (lf 12550758555) (lf 7305703361494888349704) (lf 12550758555) (lf 12550758555)) (lf 111830139851395718072385586) (lf 1138742)) (node (node (lf 48930482233367) (lf 1026940568519573594) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613961) (lf 909808495569223700) (lf 1613961) (lf 1613961)) (lf 1720444884832141422) (lf 139646433230859)) (node (node (lf 2885984291) (lf 1130494776001740822) (lf 2885984291) (lf 2885984291)) (node (lf 1794139) (lf 8191327236412815376420) (lf 1794139) (lf 1794139)) (lf 3359031) (lf 864776894657396764))) (node (node (node (lf 1597575) (lf 139646433312808) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 5460866824533992112136) (lf 3288719403) (lf 3288719403)) (lf 1108012517094375590) (lf 3506557)) (node (node (lf 647199) (lf 868448) (lf 647199) (lf 647199)) (node (lf 105565599940766) (lf 666609712812425228) (lf 105565599940766) (lf 105565599940766)) (lf 958565) (lf 15301640203)) (node (node (lf 120409073885339) (lf 139646433312864) (lf 120409073885339) (lf 120409073885339)) (node (lf 1495254456089477132) (lf 747680008495218710) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 3547567) (lf 1035913683047514136)) (node (node (lf 125905692565637) (lf 138001058578458) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510321755) (lf 8191327237512327004198) (lf 6510321755) (lf 6510321755)) (lf 3162439) (lf 10469851164))) (node (node (node (lf 9463472261) (lf 981879283881033772) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 828744803935240200) (lf 35737416605737) (lf 35737416605737)) (lf 7315742765) (lf 1138712)) (node (node (lf 1812111379) (lf 116555346772022) (lf 1812111379) (lf 1812111379)) (node (lf 6644342851) (lf 765688905285763084) (lf 6644342851) (lf 6644342851)) (lf 16712130791) (lf 126453166161974)) (node (node (lf 121506572230805) (lf 1130493675550572552) (lf 121506572230805) (lf 121506572230805)) (node (lf 1744981) (lf 828753601236353050) (lf 1744981) (lf 1744981)) (lf 3227925) (lf 442392)) (node (node (lf 1035923583015338118) (lf 16845176864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69825498701915) (lf 108864000032838) (lf 69825498701915) (lf 69825498701915)) (lf 3408215) (lf 1144000075715657756))) (node (node (node (lf 1122439) (lf 17046683702) (lf 1122439) (lf 1122439)) (node (lf 1396180759362191382) (lf 828752500516749320) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 16040911023) (lf 1138728)) (node (node (lf 117108525670547) (lf 954868681233039424) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369543875) (lf 6272586620770541846548) (lf 15369543875) (lf 15369543875)) (lf 2089211) (lf 116557561462868)) (node (node (lf 10671579287) (lf 101164466003980) (lf 10671579287) (lf 10671579287)) (node (lf 5973270551) (lf 999917870841004064) (lf 5973270551) (lf 5973270551)) (lf 3162407) (lf 1035944469373550616)) (node (node (lf 58827831894059) (lf 1130514568285077542) (lf 58827831894059) (lf 58827831894059)) (node (lf 7181475939) (lf 1071978764487688286) (lf 7181475939) (lf 7181475939)) (lf 3391845) (lf 786472)))) (node (node (node (node (lf 286739) (lf 1026940568519524392) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 138003206307928) (lf 130304007577771) (lf 130304007577771)) (lf 61029942616135) (lf 3408249)) (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 999900281473581064) (lf 12685107357) (lf 12685107357)) (lf 2056439) (lf 12886007872)) (node (node (lf 48929945329673) (lf 9371972930014716657754) (lf 48929945329673) (lf 48929945329673)) (node (lf 6107553867) (lf 1071938082557460500) (lf 6107553867) (lf 6107553867)) (lf 17114718431) (lf 1117018061242564708)) (node (node (lf 11476967587) (lf 138001058545686) (lf 11476967587) (lf 11476967587)) (node (lf 104576584825608357357895706) (lf 7305703377987562766374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359035) (lf 1116978477548240924))) (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 7305541231908302716936) (lf 7449468971) (lf 7449468971)) (lf 57731273498665) (lf 3408255)) (node (node (lf 1433739) (lf 15301689444) (lf 1433739) (lf 1433739)) (node (lf 139650863055006) (lf 6493920523659648335884) (lf 139650863055006) (lf 139650863055006)) (lf 2007253) (lf 868363)) (node (node (lf 6862900449933387776138) (lf 9371981942711529554020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6375989319) (lf 101165136936982) (lf 6375989319) (lf 6375989319)) (lf 3227913) (lf 94560953106456)) (node (node (lf 1026915284114751620) (lf 1130525562596212762) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510321749) (lf 8781650069469870669862) (lf 6510321749) (lf 6510321749)) (lf 3195211) (lf 8486367050803601473564))) (node (node (node (lf 10000375941) (lf 9150611975841031946284) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681310224) (lf 8191029983444245594120) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1941733) (lf 10470088732)) (node (node (lf 14161191059) (lf 126450683084854) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 738667311682322444) (lf 13624713411) (lf 13624713411)) (lf 13872496543863466164312) (lf 954865381221548043)) (node (node (lf 846763051944411276) (lf 138001058430984) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 102762974726248130400518164) (lf 101166210138144) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293463) (lf 14630469656)) (node (node (lf 26940786663461) (lf 1130500274499485732) (lf 26940786663461) (lf 26940786663461)) (node (lf 69825364451359) (lf 999917876880851032) (lf 69825364451359) (lf 69825364451359)) (lf 3391835) (lf 981879282806915112))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (node (lf 2031801) (lf 6272640657369000624136) (lf 2031801) (lf 2031801)) (lf 1941681) (lf 125353654517800)) (node (node (lf 116558232961156) (lf 981901273442500692) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 101165002129428) (lf 125908377182341) (lf 125908377182341)) (lf 1711434936395595868) (lf 1117009265149542484)) (node (node (lf 14966579351) (lf 1130525561656688652) (lf 14966579351) (lf 14966579351)) (node (lf 6510288981) (lf 828753601907441700) (lf 6510288981) (lf 6510288981)) (lf 3309863) (lf 1117012562409111576)) (node (node (lf 102816082665643) (lf 1130500274902138922) (lf 102816082665643) (lf 102816082665643)) (lf 15369789603) (lf 3424615) (lf 17046683688)))) (node (node (node (node (lf 1106053) (lf 1144034160575987752) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1130525565549002822) (lf 97318390243469) (lf 97318390243469)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 80999653353768227677749252) (lf 14630518874) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 864795044787617948) (lf 7969885227341442498568) (lf 864795044787617948) (lf 864795044787617948)) (lf 2056419) (lf 14227767307)) (node (node (lf 50031738724379) (lf 1144034160576118874) (lf 50031738724379) (lf 50031738724379)) (node (lf 119860392116362) (lf 999881586956828694) (lf 119860392116362) (lf 119860392116362)) (lf 3227907) (lf 136348770959466)) (node (node (lf 12013854883) (lf 1130525562327777302) (lf 12013854883) (lf 12013854883)) (node (lf 122610245066907) (lf 891813892429758502) (lf 122610245066907) (lf 122610245066907)) (lf 3522875) (lf 8043555121041219354652))) (node (node (node (lf 872488965) (lf 126455380754476) (lf 872488965) (lf 872488965)) (node (lf 1450159) (lf 828743704423596040) (lf 1450159) (lf 1450159)) (lf 61030076604459) (lf 3539327)) (node (node (lf 95668115947654) (lf 136354877866086) (lf 95668115947654) (lf 95668115947654)) (node (lf 21475368992) (lf 7453151215494289850380) (lf 21475368992) (lf 21475368992)) (lf 8121147447) (lf 16644137080)) (node (node (lf 1286173) (lf 9372063008604333998182) (lf 1286173) (lf 1286173)) (node (lf 696403) (lf 7969903249436533407766) (lf 696403) (lf 696403)) (lf 3244301) (lf 125351036780568)) (node (node (lf 30239724216359) (lf 137999849668640) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241820701) (lf 101166479114282) (lf 6241820701) (lf 6241820701)) (lf 3490125) (lf 954848890023739420))) (node (node (node (lf 13221666949) (lf 12885426230) (lf 13221666949) (lf 13221666949)) (node (lf 105564995961004) (lf 747672307484590088) (lf 105564995961004) (lf 105564995961004)) (lf 69826438324327) (lf 981870490002604060)) (node (node (lf 14161240211) (lf 1117019159478976566) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 792710507210866700) (lf 14161600707) (lf 14161600707)) (lf 136905708437720) (lf 102263910301754)) (node (node (lf 8117414155484147122316) (lf 137997836943368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 121510330671253) (lf 107764488110112) (lf 121510330671253) (lf 121510330671253)) (lf 3244315) (lf 868376)) (node (node (lf 57727649128487) (lf 1130525563267301412) (lf 57727649128487) (lf 57727649128487)) (node (lf 139652943790238) (lf 1071978769453793374) (lf 139652943790238) (lf 139652943790238)) (lf 3539291) (lf 94565113888808))) (node (node (node (lf 9740061028098481635332) (lf 139650460008506) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439015923739) (lf 7453232278088559411208) (lf 32439015923739) (lf 32439015923739)) (lf 974947) (lf 136348770959400)) (node (node (lf 86871553228934) (lf 116555346870356) (lf 86871553228934) (lf 86871553228934)) (node (lf 15503777987) (lf 81370840039444) (lf 15503777987) (lf 15503777987)) (lf 2007277) (lf 1026940568519524363)) (node (node (lf 53330676293661) (lf 1130494775867523092) (lf 53330676293661) (lf 53330676293661)) (node (lf 6510288921) (lf 828755800930730020) (lf 6510288921) (lf 6510288921)) (lf 3244331) (lf 136347495694360)) (node (node (lf 837765199746654346) (lf 1130525563669954602) (lf 837765199746654346) (lf 837765199746654346)) (lf 57731139018789) (lf 3391851) (lf 1035930175722176552)))) (node (node (node (node (lf 1597573) (lf 139646433230888) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 1130534361910591562) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 131407143297191) (lf 3391869)) (node (node (lf 94568470126730) (lf 136354072559706) (lf 94568470126730) (lf 94568470126730)) (node (lf 17114341551) (lf 972852293282758664) (lf 17114341551) (lf 17114341551)) (lf 1859763) (lf 14630871130)) (node (node (lf 102815008792731) (lf 1117018059967332448) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730061) (lf 6494001593950499291158) (lf 5033730061) (lf 5033730061)) (lf 3318163) (lf 85764591550488)) (node (node (lf 1351717) (lf 1130493676758532122) (lf 1351717) (lf 1351717)) (node (lf 9224371956933029609626) (lf 101166210678822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506497) (lf 119857237147676))) (node (node (node (lf 1409392645) (lf 864785692898099244) (lf 1409392645) (lf 1409392645)) (node (lf 1433767) (lf 6051207670890045292552) (lf 1433767) (lf 1433767)) (lf 109412288167125515646877738) (lf 2684551179)) (node (node (lf 2214731785) (lf 139654620758136) (lf 2214731785) (lf 2214731785)) (node (lf 106115490054320) (lf 8781316788803793485836) (lf 106115490054320) (lf 106115490054320)) (lf 974951) (lf 102263909990454)) (node (node (lf 15944730714125) (lf 1130484879457419272) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295916739) (lf 999881587628425238) (lf 14295916739) (lf 14295916739)) (lf 3260687) (lf 837764092583575576)) (node (node (lf 88859811120682653817520134) (lf 138001997414432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832803997) (lf 972874283515314224) (lf 14832803997) (lf 14832803997)) (lf 3473749) (lf 1116978477548699676))) (node (node (node (lf 73735) (lf 15301640246) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 999873890375434248) (lf 12550824083) (lf 12550824083)) (lf 13503516619794991923246) (lf 94560953106443)) (node (node (lf 46731190542357) (lf 8486529196882861523002) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 675621310113693716) (lf 1613893) (lf 1613893)) (lf 1040507) (lf 1144016568389681163)) (node (node (lf 2214846487) (lf 1130493675819008012) (lf 2214846487) (lf 2214846487)) (node (lf 9003002017000365523092) (lf 107759119400992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785) (lf 1035933474257109016)) (node (node (lf 57727112224777) (lf 1130500274633703462) (lf 57727112224777) (lf 57727112224777)) (node (lf 12986944728738600517664) (lf 999907975907491910) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440993) (lf 12482723880))) (node (node (node (lf 106507) (lf 125357211287616) (lf 106507) (lf 106507)) (node (lf 11585104749883086422042) (lf 8781397851398063046664) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1007699) (lf 94564442800139)) (node (node (lf 18143619768341) (lf 9150611997831264501844) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277897) (lf 8191102047635353419796) (lf 13356277897) (lf 13356277897)) (lf 1126034063100707004) (lf 1144034161448697946)) (node (node (lf 87046200935750735069642768) (lf 1130534358286712852) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66526426865689) (lf 7969786163542802956324) (lf 66526426865689) (lf 66526426865689)) (lf 3178801) (lf 139646433312792)) (node (node (lf 26941055131685) (lf 1130514568956166192) (lf 26941055131685) (lf 26941055131685)) (lf 125909316706469) (lf 3342703) (lf 105559559241768))))))
set_option maxRecDepth 524288 in
private def p20045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb421b884703d615d428a853b0156030c4ce83891389318e0178c6f006613a40b8816d063a262c4c289811326265c0ff84370712211a0f3c4f509e208fc04381e70436007404ec087013927b627584e703ca1ff422b87f68a3b08bc04189ff13aa270c50e81ff01860ccc62f41e789d627b2020c4f509e213ac0f38041010e14740d8823f18da086c4f6c19503f5256627584e7057a0aa20d8c51d13b601044f681b103a225620d8c1b118c62814636c4eb09ce31b24acc95918e3011c6044c6d98da0aa2631c51d13da010404381e703fa13d427884eb048a086c11d81fb005e31bc4d9808118c6284c06189c898c713ac11d8041010e07ec0128c53016e05c45124a138452018c27584e718ad147602081e703fa13ac2738213042e01444fd8a050106089c28e80b102b605c40b68a25133627246298061018631444f68a1318af317c50cc2b30551284e0ea8a188a3b010428e813712ff01443e5c0870135154e3e585668a3b27242a980b30a3a25fc4ac451d8082079c10989fb0aa608fc4f680b3042e281411384eb09ce0aa4159851c92ff31c402049718c32159a2a9c04103ce085c502821313f6014463d8c0912b1010602080ad142501064b881e718ee272405d823700fe13d4278804113f608842a98a13016205c40b68169144a266c4d9813b18ae041407f897e98af01846298c6318ae02ac11681c513d9284e0f38c77046e13ac2738a1292ff25fc4ac80551811154e0f38c77046e13ac2738553142731b4156455392e2079c4e4802f18de26cc09d804113f613d42788221031a27b41168063006602ec631807f09d205c40b6831d144a266c50f8c5301920e2450945338c361552020c97103ce31dc4e480bb18c608dc03f81fd09d613a4273820b03f6276c0178033008231bc4d9813b012e14cc289855318fa0ab40b8816d063a28944cd8a1f01920e2408d4c7d83ce31b463bc4f509e213ac10f8223011608ec62cc18f03f5169e30c85a69427046c05585550c3614ea0f3c1e71425315e0648c7683cf31ac4fd84eb09ce079c010802300ce02c40598bf912b20ab44d982bd1392315c63d8a0483cf31640f38a05057a095a0f3cc6b13f6079c0ff89db040225c4028808718b22724638895918f604dc04c4c7b80be030c6318227010631d40b8816d02d228944cd89b318a6041463cc0c9015631de29c853b0a2614542af855502fe0f1408d4c7589d631ce27382b098e3014403d4c6f82d22fe262cc1e718d627ec27584e7015e02d4112823f046e27b450281ff0402276c4b88051013204dc15482b31392286428ec51d021604144bf899b0b07032c07b451d83aa030c631817d0ac614742c1824e943301ec4ac47db81ea01c42a487cb8c3214aa33ec61b0a89079e33e84eb09ce079c158467d8f9619f20f3c1e70fb608fc11b89ed140a073c0d589da8cfb13a433e817102da05a4512899b18b2287c60c8369143131b615e8a1298d713ac632c08b18c9319e28f856e8f9713a4056817102d228944d9838918d5079e27584e703ce0aa232ec04700f517de31786210bed079e50982b30fae13ac3e5866118ce27ec0f3865d0cbe13a43e781b1057a272450280c318be0c4c635c31b143d31a62b780ab0a3e1502630c4eb09d23182633c4eb18cb08ec0fb41b198c627220d5c1ab003a06c2631c15b09d613a40ae815f1366266c0448c608fb731343ed4c6181a204d262fc24918bb02ac2bf8c5b8c3214e262cc9b31392315c27a84f309d20e243cb815502a6013c04e4c57826e04e409d897f12e23156027809898a713a4197832b1432306450f4c4d89d6139c05880b305611f6e27887db046e11c23edc4eb09ce0aa41588171144a31344ac87db14260af450281d503b627b462789da8fb713a427387db079a1f3a626cc4d00f53146035823f189f06340e24c4d89e2125c245804b009a1022625cbf7099d312600f8033035114a631585290c3b18742774bf989d613a42c6c08902690aae2588bf885530aac05a82a88a4f149c2c64199832e066425144d789560e0c26b4c47895e13fa622c4b11869310e1ef85258bc21494620c59f056d30fe0c98034987b12f42844c3b82f60ada2c3c62d0b0d30e62dd86210bb930de0bb82b6986b137c28444d3894a134a619c0f304c9181e30384868b7b184c2de4c318baa178c2ca4c2f8b72173631685cc985b12ac26b45238a46162c13245c58c5a1712615c253016d30a6261837701e60daa613c29309fd30961ee8c238c22184c2ef4c21895a100c27c8358983f12f41314c1d8322063c6084c1b9822022c0c7823b03e908460c7821103e5306604682d50639305e075802f035900060038001045206f460ac24b1827159c30c857e851313ac1468288982313ac1444c0f89de17a43098622832706440c984a2981b13141e94c0b80da135c26382f89813019c03d44db8956136a18bc08d059e0c5a603c4ef056a187c310859a980b12dc1c084d298070eac2718311088a0e2c27785cd180318b430e4bff894a13441fd8bfd8c1e179e31085e697f7138c1d5831107212fe6268850717ef18345fac62d0c552fce25284b506f2134a06bc0d702612fc624e8493084e108412081c497df129425b84d297db0cfc1a0803497d7139412d8278839b065411c81cc97d30e9c27183c506760e2a267c4a5099d) (ReplayFast.packedGroup 6 0x32860c781a8993f139c27582a88f9b022c3e64c6f8f9e0ae262ac4eb0116082c0fc4c4d899a09ba29bc05f0172025c03989cb0a6d03d606480f4939b0e9c19d83c5071925d61e289208e8701ac3a1495d810607a239fc4a50e7d255e0178c6e9297091c15c47cd89d61f322c8c6210b21152e02f80bf02be05f407a854b0ac124fe0ec89b0927b267c439c21704ad14f604382170a791f3e308859c8f9b065411c81fa8f7313443c1c4ef0c1e188430f40fb81621e5a065c069019603ea3a1c235189d197e32f84eb10e5197e32f88628e7f12c4268472f8f72277a2e7c6210b9d197e32f84dd0e7e30f4397862e8e7f13a41e6889c8e5f18842c885448cbf139c45e465d88aa11c2308c6130c2116ee31085ba8c5710b4470450989760f2428445ad885a2ffa28ec1670a39151612d827a891718b43158c44879f151430d852c8627268c21b89ac823304641e789ae838b089c11489dc817b01844a5810500f1026604c82450f721f2424582430b5a327c6358c8b09d2139c2758c4d05520ac41598171038a261c4ee80bd13d20184113824d065e0cac32e41c5838a00740c68c090626255c0ed89d88b5b139c275816d0561122e12287b90486139c275816905610c4e0ee81e11292251c0c681a8836702b462a4099813227cc12284f509e6122c24c8c090036011c024804b009a257463780f702aa0d7c06183130b5a073c0d945ad92ea03fc4c241b398d606cc3c187cd01be25e2189c72f039e13ac39f84e90e86012c2d6899f022e1c8204cc9f318d613d42798ca30132006c63780f7062606cc0ea8973128a2504028805502aa24f449f814101fe1c8204cc0990cbe03de034816d01ed197e63589f319460c4c65081b28627252c4dc898903aa041439741b3848608a403184e708d6103460a8c92813327cc1218ca3195608a40d9806318d613a4273802f005200c432f817108d60c742068caf02d2026464581a912e6273427487cf0fae31741898c8c995f00a401884e9063a00bc11481b300c6047464581a912e61f3c3eb8c5d062632ba32fc031005200bc4f98243194632ac11481b300c631ac27484e709d60ab415981a912e61f3c3eb865f18be0c4c235831d081a32be64689f4995727cc12184e709d6056c1584ca99386057c4c94ca183aa075c4ab4c9f994226040ae898298f7056c4dc815d02be268c28e898898db10ac60c8c8c93e7091464f45738c3215ca4dac4e913ea30644f9451380c608ac05585390a2615fc4da4a13811608ec27581f703fa284a4dac4eb09ce32a24b9c1cf03aa251a4aec4f509e6006c023804b009231bc63b895d02aa26d44b9899d027e08140e7878293cb05b407e49cb8c1614ba07ec06901f925de03181d518f51ee602081e709d6139c4e5806902da0ac4057823b13ba03dc28e89a1136e13d427984e909ce00c4065831d12ee054c4f38139086e1ee41c483d713d1272e0f389e5017a261c4e5815f136d2796275807d0102020c4d089dd02d231b205ec0c11292019c05e49cb9956079c4c380610082258411580ab0a72144c2af89cb13ba26dc4f2810501fe25244bb8cad809230224f2c4eb09d2139c15482b303020f4c4f48369078a0f244f28917183210dc4f349cb89d6022c11d81fb003a00940c789cb03b601ec4a44cab83ce261c030804112c208ac2758cab13ba022c11d81f703f607f401789b718de030c0af89a101023172655c1e7130e01840208961045613ac2738083136e030c0af80ab0a72144c2bf8ca985520acc127496189d20cb4198865d93ce30644f240bd818202f44a4865d12c1163e316858e994f13a4652c08d0635328e06180c1128932860af81631339327e278847098f700e403845358c3614d262ecc5d0495300627489a1135a105460c89aa8c07121c2778c010c05315e29485088a7b014404c4519810a1464031816d18f627dc27584e702ca315c0b68c7b13ee0e240b2808500c61454055851981820c0c4a5451583fa021403184eb09ce14ec29e85150a3215542b581bd001e0ac408d80af026e025404f89628ad315a430d85748b0b16142b54c9d80c6324a646c9e712a2324c0608c148b5b13d427980470092055a290c5ad015614842a1451f8ace15bc289851f0a5616ac6464c9b8a7a02aa2d4c0ab0a7214f428985190a5616a4646cc8d00e9326630585a8992f15bc2ec85aa992b060c0fd4c93831206f2648c087191f13a418d4c7b89d2139c1ed4c6d97f208ec01781fa98c708ec0fd4c6189d20cb4198895f93fe30644fe451d81123182002c071000a03d20f3c04103ce14723cbc04900f5147663b8c6b047e01ac27a84f309d613a427382a90562071415980ad02b605c40b4801d0066060c0c68155063a318c28e89bb134a25944e789ef140227fc09d838904061e5a28ec061139a147463681ff0402257a28ec06113aa31ec28e49cd89ea13cc0aa84e912c627344d189b913ea27dc102813b07121e5a631c16d015a31ac631898883cf08fc0358c4f03cd152e305854a8b0b182c29e424d81561504126851f0b09323600482f49917020404189a29913063402881a8990f115c41b4c859346058c4c44c7980c231e2641c061007602fc0828c8180e2316e0558c5b0a55079e0f38c7f847e31f603581c48ab317ec2ac4c7b83b607fc636807b12a131b6117808309d2)) (q (ReplayFast.packedGroup 6 0x15d42748137022e03d40f68a1681eb045c09b8169000a1f3464580990596026c0ad805f059a05b40e18041045e02ac29d861b0aea13a41c480f51832270c4c98139027625ec4b5853d036607f40f440f5871203d204dc4e908da161450b8c4f013507b64e28c19027204ec50e897d12de10dc0d981fd03d90b364da838913ed05f60828a1902f90b2e0b8816d013225644c78369142107a60b480050f9a322c0f481ed030e276c4eb843713a50b0600287cd02d209de32f83131365093e21b8314838711b404c41bb92b226f20dbc9591421026600280b5013205b40b881e71316280409e836913f904f627389d4817b078405e40f5994e285205ec05f0b51026605e8005016a139c235841f013205c44df89c502da0da44c140bd83ce001204dcc19143902662788471013605a400287cd1916056c02f809903fa02f411381ff040204f40b880f512de1524648852b143a186462781b58a7202aa09ec005027a05bc3ed89d6827b04144ad8c89130902f6002809b0f9a02f204cc00501361f3404c80bd82e227da04cc4f1000a13d43e68099043e324404d822702e2001405a84e708d6107c0b487cd1916056c02f80f5142e28741948c5c8137001405a80ad09d2139c18d800501ea05a43e68c8b02b6017c64f82b30136089c2bf409b800a327c159816d0f9a056c0378989020a026c05e40f5800a1f6c2a7400582da0012008cc8b134606240c0400582e200140b4815b016a02b402f84eb1302261c4cb808101ea32d4008898903f600cc0c7898503a204f44cd8231036a060406080b9196e262a0dac0b1081a105417c8990827b00140b4898102e2265c05684eb016a00444c481fb130e063c4c281d1196a03d4040815b00be139c235840d036a0604114813c830331a40de4011800a05c44cb8cb5130e03d40b489810102056c05a805f09ce08b4008899b08d610340c081bd0ade17642a080ab036b030409ec46d131500460028987045a05c44cb8cb501ea05a44c080811276056c02f84e909ba139c2758c8f13260e2421b891711b6140c13b8983017e02ac29d861b0aaa15d42d781eb062a113400882cb059a180c09e811a830307644cc40f5816a02b42758183031207ec4c44079845202d4273846b081a06f4609824e800b00140b889c5037601e407a8c9f030208a411689bb13720954635418182d22674040815b016a02b402f84e709d626f415e89bb018206044e4846b081a093c2c0860b0ad606f46498530830326ec199851281eb07644e340c98c4218142434079936e00160dd800500f225644f1407982e206ec00289e9020a02fc0ad805f13be27ac0f08079013714bc305856103860602002c171020a02fc0b4815b015a017c274800501ea026c2b085630c1617ec28b852f0a7e152c03881d5036e06d44d28a0101020324055801506560b04658454b817e056c02f80030a9607540db8a0101560cac65389fe8a97041405f854980be01e2124c1d91405026e0ad80bf020a060427380f502e213a404d81d514020f14629409b82b602fc082817d026e0604124817102d202b42a4813b038625bc4eb8051013515260e189ae849313ac07a8105017e05a40ad80b5015a0744439852f0c1615842c0818102fa15244d28229049207f40ff81f71345152609b8171027204ec0e18a0112de25f4114824903fa06ca0e1c4e909ce0f141e4881681eb05c44ac8a1106d20d945038301141d00160b4815b127a03d44d289a7057a001207ac15b127a041405f805f0102032407a854b0a92153409b813b0c3217ec002852b0a7e15b443981c3057a15e2439c05f03a200ec038457992d214f44e841bf939616020ddc4e709d62862002c105017e05a40ad893d0af22694002899f18aa268c116893f0375001608280bf02d2056c05a805f09ce07440c281bb000a08c42ec89b30ade06fa2bcc15b127a21cc08280bf00be020407a85490a9a18642fd852b0a7e15b42bc8965038600dc0e88070927b041405f81d5045206ea2bcc05f020a056c07a854d0bf615b42a486190a5602fc05a84e70af227640dd80710462001c01d893d037f06fc206846a93b307440ec89f8927b27ec62a89da8af3017c082815b01ea15342fd8579010202fc05a8189045a095c0fe81eb02e23162439c105017e056c05a805f127a020407a85490a9a18642fd852b0a7e15b465581d503a207640e1887313b1070e0ad80b509ce273c0c4822d0156070c630840d08d62812655c105017e056c05a805f09ce06ec0388229045a08c4003803b139e06fc655840d08d627ea49ec105017e05a40ad80b5127a06ec114822d134a32ac4d1493d82d202d40ea81d1127a2692647c0ad191d3256041807f010a258c64889f498a70f243b84c4f816a139c194832d142e28944eac41f08d50c6e1958333065e314c235841f063628524e9c4e913aa30641b489d28fb702d40588c4e8a9f076c0f089d88a6332544dc41bb80be00142ec856f0376003c00387da800b017c298854f000916161998c52838316140e049f993b231544fc457f815614e430c857f049d32de655895a996b13a4195832f132630644c84c59845a062404184e70a7e15b405581c3081a11642358c531449273e27589cf13de022c62c4c55831e3152659c06902de03e2658c31d13fd32be0c7821e9957021c275820d03ed) (q (ReplayFast.packedGroup 6 0x1546309858a8a9f184c2f444878c42121a2a6c60b0ac9151e3058546836b18640da454b8b4616822a1c5a30b2d15062d1857c8a7f168c2a8453d8bc6178229dc5e30ba914e62f185c08a63178c2db452f8bc6157228dc6010bf1146630085f08a2f18042da45158c0217aa289c62d0be914462cc85fe8a1317642fe44f58c361692277c62909dd136631384ee890f187c277445b8c4a13ba22cc62309dd102e3048486802b146c00a440989c62732203c4df0a11101626384d68423022c10840a1810e0282201c4ad08090c660468318839301ac0e441c780d6071a0e5c06b039507ee04581fa83e7022c0f941f5811607d20fbc08b03ed07e604581f88747139c288435b895e0d6a1cec4e907390e7e274839e874313a41d0439b89d20e6a04fc087013d03e603480f886c312b4201435f895a102a1aec4ad080d0d662568408863b12bc1b0431b895e0d7218ac4af06b10c4e257835e85f312ac26c40d78112035a098c089026104be044812e8267022409942f389d20e8a165c4c71859073603581cc800b00144aa42c1800a254a13bc00512a1093e002894c849300144a441e9800a251a0f3c005128906ee0028940836300144a1417d80d2160a0a8c2910435053e0a884fd029d04d609a813b02722ada09acacb027e2bc207ac06d05f102a601882f0813700144a7407b80c2018c4c34041847a11aa008c04b18110026012801d00f5001627384eb000a02ac00284e909d60024046817d0152001427384eb00220c4c4d14011837602a44d289a103aa13a40048c19061a197c24b848f01ea01042158c0113da1f546488c768013001427484eb0022022409a802f18c6004428e80f500820024054865f18f610dc6544011800a139c2758313000a139c275809a801300240d88011000a139c27580aa8363001416581e880230024046800509d213ac008817d826a00c418e4011801206ec2748c190152017c24b848f134226ac4d281d5045205f4020842b0662105400886711425002600284e709d60024055c23f05610026004800509ce13ac0558225056102ae00284e909d606c40448135005e318c05581bb0152197c02f806f09ce13ac0f3804104920cc4196896108b2116c4da81d50ffa079464641e789d213ac0d88089000a04d401181c3848602da055c1c3047602ac041808513e902ae054865f037606c40e1823b04860924020805f015614e430c852b03ce10dc12789e6836306ec05489a5135a26840d8832d063506c60ea80a9135a021400284e709d6284c04dc09b036105f62748c190152001402f8099062a00c41678bf9135226944d589a1134600f406081d500ea14ac30c856702fa324a124c9ff13de10dc50241e9817e03044dd41e789d213ac0448005026a033428e89ef12f226244ee810112ed06c6054827682fb104c4d841198b4e14aa054c0a9017e03044dd80a9017e144a054c119000a06ec0d880a901ea01040f38249066225840f4817d03aa13d2124cc61140906c60dd8119049203d402081e703620bcc16084f580be01bc2748497091e139c27587f3102e204c22b81e5086e31b440842f3837603d40f381b10082092408c8081022a001402f84e9092e123c27381e913ba075440b881308ae204421582f3136a146464280ab0a2a3172124c1bb0232001427480f5140a079c4ef84f50a2e07a44f784370492204a0f4c23b03d113d60f389df140a13d42748497091e13c427582f3082a10ac48888d91022074429781e3086e07944ff88451922087a297c9ef0476273a28bc4e912bd0b060ea872e83630b040d84513800a139c11b84eb055a0af44de41bb800a139c11b81ba838307040554503811608cc05b44dd80be02ac29c86190a5601d40038180863703d40204119823213a4273800507b50b2e11b82ca862b13a4166c08d06390b06115823113bd07b60358235016d06de11e81e88233329c1608119017e271208cc0f50582289450e832d059a27dc21b811913d206dc0f3411981ea0b045128081022a139c27581ed14020754413851302321fe20f6c00509ce13ac11b81ed05590c4e11d82b08597023427482ca8583329c16042cb827a0c72160c38901ea16140b28081143e070c11f823705960b02166c23b03850b2e05f89c28583279c4ff824f83aa144a0f6c2bd142102f6060832f082602f20f4c4eb011607ec012808b016d070e0028c74837713ac158413d804e02da07ac00509ce13ac04dc24305610266275808b047a07ec01984e9063900160028009818202fc0dd89ba800b00140b480b509d20b2c00489ab183204f4160400982e200143e6800903860104117809912b227c2004c1c3000a0264165809b12b205b402081ed03d226f42748c1902d200143e68c8b02b6017c055853b0c3616bc29c86190a5603d44c781050012093c505400980be002403941ed8596281a0f4c0050f9a27c20d9c543015503d60b880f482fb26d419689fa81eb0b2c04c8169000a1f34645815b00be139c27582cd013605b40e18041045e02ac29c86190abe03d40d9899702fa27120d9c0f5000a1f3416582cd02d205b40e18041045e026404d8c8b02b613a41c481e91832270c0d9899283d30b2c0b480050f9a322c0ad89bf132206ce0828c7881eb05a400287cd19160264165809b02b6017c16681c3008208bc055853b0c36) (ReplayFast.packedGroup 6 0x45a2a9c55300e9045e08b864b0dba129435f867b133e1b5c4d2865b0c1e121c27086da8cb70ebc1d386d113261b52325c117130e0be405784c7098a192c60686d90dc2196c36d846b08ae2f5a355c3b701be0d3208bc6ab022e1ada360c4c505f11a1e26382f88cb7196c37a83c90dfd196e1e283cd0e11195e0158c7c8c9702b40468089092613141ec82f28c7716641ef4117822e1a920abc0ef02ad045e33c8997022e1a1c3258993094a139436086570c760e9c602860f090e111c32d46c193261294272869f074e1b04243860f180a191a360c3bf05261104623464b8d0e129404680890d820e941d783a70c961b94602839f074218341e183350b8a30a2360c4e50d860dec36046c38dce111c37646c1894a13945f7860f1302121a104c2e10695045e33c84a509ca0ecc10489a912fa1b0430e89930b9a1b0c08b8408935319e425b83b3094a13944c0870d890e183c1ba84d284130ecc33c84a509ca261c1bd8209135212dc269860f090e111c225870c93530dec1d984a512fa1b26243860f0ceb12d4269420986f60ecc25284e50cea26a404584a509ca25f436484ef03ca15045db84310d8e113c1f58403033e025410449a997de183c4c184868ceb0ecc1bd84a509ca19d4243860f17de19a233ac4470ce9269e0438019011600ac0d6822093130a44043808b04aa26224d2c37517dd267e22386da85571294155499d87ce0fea4c3c6ab04dd04fe0458987133a04ec09f8aec933b261c043808b155a04e45634997815e02b463946e7894a192c36086e70f063012355c6ab052617d24c5c31107151aae057802b18fa262c4cb86530d0e191c4c9868d0cce1a7c08b80f301122c440dc84050d55264e04680890776264a4cbc9971337194c32380df0d31265e4cb86529333130c61949978052006407589970d490d3619b83730699265e057802b18fa006460486670c8e05d45758a3303b22bda2fac0870052006404485f5029d264e19e83a09323006401581a8931702b401480f89313114410f4987810e022c0448ac3168605045734985803200ac0d649838cf2260622386b08a4f12dc29345238a4618c2293c26509a6149c30b497d888e1b224bdc3c7071912162428458922324441a5496f846a25ba4bcc4a3033630424bbc5cf0bba0f7a4b7c18d038d25ae04e82950f9506d6042832b036925a625c850683e708cc105818f03e5122e245860c92cb2ff426843fd87ce0ff24b0c349016e0224608495f894a11ee3c18bee84cf2ae40848aa284c3098423d826692bb0154077495b846e095a2ccc53d09b10f3e02285988693022c11d80b681cb0d2403983cf01c92566228809c81ab03542c64955830e080c4ae49538662103c17a495182ce034407c494f82d20a1c11d82a6929b0a1c0fc494997de2fdc61a494787ca0fea4a2c33706de0d32078c53d0c6903b6078801b01d9250e16f834a92830cf418a493f889e13fa49ec4ab052a114427f493b985a124420149118a72136246dc517064923661d383de90e70eec19e835a908b110c30448178b76179c1fc84810695204e19e8312887b1874289843c887f116c28d843e90230ef43f945b18a2616c23fec5dd07b91fce093839c8fb70bac610438f878e0e3a242c5bd069909fe242827e8f2f12c4269472f84760ab2338c17b07c1197e1f783ed006918661d986188c5b094405b4629851a13fa303c3a90c0d189e23480b68c4b1f3c15b462386e2186a310c783099d187e25384e10c39182604280830c11186e3c184d28c33020403f81770289184e20485d10c171844269460987ce10fa303c3390721181603185ab1932319c64d800b0379180e00d81a88c03014c3e5411985ea046403a45ff8282025a2fec03d0182078403a4397807a0bd408c807281af0e5c06b45fb80a602722fcc3bf09fd0b66638814e85af0b6416b84a28aa7154c0de45f581de0efc0aa45f1805e03aa2f7c52704c917ae027809c88df11bc27f45e9845e326a2f1c171054d178602787ca842f014410b429b853602da2ecc2370bab05c405b4217842e02722e4c171038517060b68069038516de114841108bd16d64e580728b5f0acc13445a9806606b20a5c14b09fd16960a687ca8b4712ac27f45a18452104460a81bc8b330d240724597983a06a210ec21d054d162e1dc82d28aef09d4153421d84860e8a023c0470f95086610e84fb043115362878243055d0b4e277854b056d0b4616982d10945068e0d1854d0aed161626c853d07b9160e190853109b115fe33e80e28afb325c17a418180c6060203cc06300f1070603181c08af3137c62b40bd845202f228fc0650a3d15d60af8c828a6f01fc29b42ab89be0aaa2b7c4ab181515b602a8c168ad701b405b454589ca15122b3c0550351159626f8c3c80eb017c03a407180be01c203bc05f00ed01ce02f8072887b138421e443f89c210fa21dc4e1087510e62708438871f138c1c7438b89c60e2a1fec4a707f907ae04181ea8237020408d42f580ca0bd204bc07f012d06f603181bc869f12a41a7434d89520d32268c4a509a1141626f850484f3139413c439189c60e421c6c4e3071909fe272827e84fb139413e427b89ca09ea26ac4a509a90d2e254834a8a0f137c28343f9894e0fe21fdc4a707f5158e03487968abf184c303455d8c2617ba2aac6130b91)))) (q (q (ReplayFast.packedGroup 6 0xe4e0f1848d051a0c3432e8b3f0db20e4c14e83e3120a1eda1f1c3e311760f8c45387a711062c2e585886287c707c40f781e305aa0c341f14b3f967e1972482caf5120a223a59fc48115d6082c376840291cf05dc47384d2928700c418c448187d60d8421fc2cf063110f659f831887c711142548905087a0f8c22a8b1687c7138425484d90a7210fc24088b7114a0dec4a183e295cf0d14096839c8cbb2b9c14e8ae703c60c344d6865c95d70104238465d95d612a432e8c0b85c211242c1465d89520954457865d181d2b9e0f1828d061a304c1c98ae68dbb0b8436e4ae78db22bac60586f58952307457388b505c2112436e439389d612ac26285a305060e4c37a4c1d915e22b4482c4451209247e1b7891e9827078c246830d15d612a44d68c13114e22bc3d38883117a05dc1b783c9089218ea609c4a9151621fc451836f1825305e25884490c35305621987849827111454587a3114622cc0bb83c90c75303e222843c85ab0b5418c4c0b91622b9c45d496988ae25a2246c3bd024e1232602c4550dcd300627083e708860fee60783fa8dcf13841f384430dcd2fe60468bed062a0d6c16780e7006918a6275862887c7129421f83e306c12fde25d83cd0af103c607883dc8a4f03cc2934a5f811a00d40758a5e97cb0a442d14be1819a03aa5efc4a5094e22c238cc3c90e312f5e25a870c964b02d459247fd8b9e1ff25d7c031003e03ba5d6cc6f09a52e9608a8606971f10cc4134507897a141a5b8c2dd05992dae618860696a314e42f64b43847a2c9259fc2dd059e0d82592c1fb00660b32578c4df15e12c461f58b10962f31f42124b11898e1082482c3e9087d23de5fa84068913122427f48e798460f82245c48b09a512361ce848d09d218a23dbc8f70f6e239c4828c37096a0dd4305859c961705dc1bd86258c4a2fba57ac4a50952224a578c4870c1e1cfa21fc4e1087d2bb62588bfe95d722344488ae7894e2a2a572c17b0e452b2e11e8470958f0c042124a8b89c2110c1f3843e943f137c50bc4b10c351e0e3c184d4940f12c425b8866940722c422188ba936710cc3f0443d89c210f24d6c4df09c222f24d5c37b06fa1d624a4c4bd12911b7621686dc8cb710c432d45a183ae16824d1c443140d17fe0438a02807f00fc2ff438f874e0e3a29bc0370a6d26861de8a1e8c3f0eec30f43fd88860ff2055c16d015515360b8854c928b0ebc4a24099810213a404289ad183226ac04189a30f9a268404c89b3092e123c50b42118476084206bc16b01ad169602785a494fb293c04e4a5f859e0c4a3f9cca5063200cc16d87f303f1293e00f8318944b105408c4a1f824e0e7a50ec4fb09f22866093839d0942304250bc41508561aa2357c4df08b51a8e26f84e30df9187e0938a008c13063463e45138a260ec43514513889e1a9c22086af0c12144c30f4a15892630b24a3c42f0342112c4a34a13846a072a508c02f003606b2507c18d0391282e24f84268a3f030408cc1190a3d0f5e0b8850f07ad281e17083fc940b270c5464a0380ce070a500c33d07390b4625182d107e70fcc01a49ff8962312c28249fd85620abc4fcc28b182127364e681d513f123e61b9837706f223e21fcc44907f11b7625983e50dba13424bec41512f927ee1d48339069527ae2828bf709a516660c289ea850316641f04211850208421acc1a906b127e60e88b7c93ef113c35f49f583ca2faa4f8c189030127be116895493db08b464e49eb839e267a4f4c3e708860fea4dcc3eb080510a64dc8a7c884b10a4248842493cf12b449f49af899226ba4efc28f055927761d783de8233004c0038118936b0a3c4da49db889e0d8227ac4f50a5927661488255057d275e22984fe93ab0cdc1a549d386ce2c621cbc2c3072d27365b881db171d27160e781d1151106fe0df824a8b9727144e685cb1859273605889cc938b172c4e280691676273c4e8cb67020a01ac5d3863d03b22f924e2c5cb13a2273c034806b164a2c5c08889c50c7927461b385cb139e042431e806b00da2e940ec8bde939f01b40348067153a293c1b38a98939b13141ec49c9951a041c52349c781fe291a4e1c9c3020a042c57049c395de040458949bf820a2d6a2e5c6450b9602c41c183d9138602c41ec8023002e03bc0348067137e293c07f8a3a937f01a44df810b15c927160ec8b3e938701a40338a5f162e26fe0118017020204140778af4937b076458549bb93762eb45d2840f175d26ee4dd8bdf08222f824ddc413082a2f9a31bc54b0c6d26e60e78a8a936b0ef40938152934b269461445cb86da0e0c2e545ef96a2297c0ec8b6a8b9726d4350829d0c8a1a0c34a868901e6096c2618337185217bc2e549b5936a1a3c34a86a1075e310a4dbc3bd09fd26d6350868f02f619124d8c45306bd26be036806b08ca10a24d4c3eb084d26962e285da933f08a40c0451f8a3e06f24cbc49d094206724c0c3bd02b125f611881bc8e130efc18a4199833231f237fc2dd094515ee0f5857b0a22117a37ac4a30ddb0b7418c46e788b6146c21c46e58a36174a370c7530f46037c44646dd8c1e179c1fc46db898a30b236cc4650daf13241d1430b81ea0c2a36ac3e707f11b4625884ce8d8713ec27c81550bd717ac0a946bf87d60d8233dc2e705da00d2054c01b0151028602980a08cb706e45cf464b9312) (ReplayFast.packedGroup 6 0xf241e288a095970dd41bc87509517225c5fd88a694fb0a3c0a94783894a1e0a52fc28f143a00d409186d4943b097412f803494330f146014855888a113442a47fd878a1ff45f449b381e214124b2c445089a214a4aac3bf127f0a3c25684eb127d250e226884692230c4422d48f7889e168a478c11517f5153e1b0854f06bd1c3625b870c8327064c0d448e789be138c48b488789c60c8a15cc4870b360ae2417c3af074e23c2168c4eb006a0974168481782ea18ea2e8c5d10aaa30a23f9c5550ba1182e22484d889ef182c27b462988a218a221ec44f08791e9e11a8470804f009c652479f885a188237ac3ab112d1b9e21987ea885711441b043f98daa1254215823f07f11b56608823b03e90eb636a87a1075a225a36ac3a707661e7a30dc4a50c3518862528620812306843f340278122187c19e83bb15ce0c640198027003e297a32ec3b907621efa2fbc3b90f1117b61d883b90f81160e1d883b90f4114c61dc87a28a2b0eec19e850980b2015418944f7878e18c462242dd889e0b7225cc3c708b5123622189650da9116e2c185f7069d110628485aa87fb0db429f43f998fa10aa104c60f0b7608221f1c44906b30b8429f434f88ae12e42824323867214fa190c2e1102d0b6e0d08bfe8347037c3ad4091812232920abc2dd059902460d1844109ee13e4228844f0122055c16d832311221e7436c84e1111a223c42c88930772145213ac3691575055e0d1845102ae024441789ad0f3a0ee404a844f111a129c220830d091902460d1844f08a20c3404886d9064609d41fc87a684eb068c048827506410c8e27c87f314390c8627c84f705b61b64227845108820c3419084e1064623dc458432389c223dc3d18a1d076a078c37a432187fa20ea16dc4eb098a0c6437682db073a0a1425142758346024418683b709c21b642278451088209d429883b709520f8c4434275876e1b64254844f08a2110413a883b098a0e8c22a86e684eb114422786d908820ff2048c1a308a20c340ab80910f4e113c22883b7135a0d62110c65d0bd9024627081a308a2055c2278441061a024447b87a3012a0ed422d8517064502460d1845102ae113c220830d106a20f44738793076a0b8425e8221012220ec165836d0e7a037c1a785bf0a2e0c82048c1a308a20c3413a8441089e1e4c048883484431144227883507ce20f422082210872146c3198833120b0f24282415789f2055a048c3b50121116e25483b508b523de1da853091cf114441545ad87ca12cc2d646e78dce221a3dbc37b11491b761ba88f2850305ec14046d1879215e22e1c3c907b9153e24f8c1a8a7f12a4488411381e6170c29f8112846705dc0b987508443321c41e41a38442153c36881a304661e722d9c4c5074508ce11082330da2068c36c830d105e2244446888f10b2111c1dc84e1094e145436e88928a2b1304253842d0f71068e11081a30952153c18687a70f460ed428a454f877a1fcc3db41a38466088436c830d03460fe61db8839072a22bc45a82e1012a0f9419285b30a9e16f41fc842d11761b6c1b689d483471b6418683e3088a0edc25486d90346221e27088ad11620fa422d84c50a360e8c22a84388dbb131460283a287c7111427083b709520ff41f184d887fb20d436e8836846708cc3db888707fa0ed43ce488787720ff611987b707fa1e741fe889104421b441fe8221061a1114270882f111a0254253848c87fb08cc3db822107fa1e4c36887a7135a0c343d1853185c2111425484d908b22a2c298854f064a080c4d147b7877a0a3c50c43fd84420ff43db46ff85b61bfa3dbc30d135a1b441ac47b588b6146c2c14515888614521fec22107fa1b4618c82dd8066007c16e458387d2115c21c451585c213842c143fd84421114270830d07fa11140d1c4e10952136429882e1064102462548a8b05c20f9c27084a909b2116437385310a9e08bc19289a307f20254048818712aa10cc0d143fd89520c341fe448d89b214c419143fd89b220d41f1c531012a0c8a0abc943149e29f40ab4395889211344264233844208ca0abc28f024e055a119c319006607d41198aca86b312a441c88af089a0b8404a84d90a620c9216ec2dd059e0d62110c48d04420e4e1da83b907621ed2110c28d09d612341c983e30b460e54608849f04ba0c6400f82cf0f9608841b081ac87c70f8c448848d07c61e7424683e3051a0e4c28a84e110f22bd422284ef1116152c61b43e3851a0e4c24686d107c60a9409ec08d027a0c621f1c3e3114e0f8c27084a9115222ac25884450c450f8e246839307c61e9c246828d0a2a220c58588ba87c70a341c9848d0a2a0f8c1fe46d184a20c6410f801f0f95145612a8481843625fc10f43fd8f520dec3d584b109a623dc30643e387c60ff44428887088a12c41bd84e10952186a1fec4a907fa138445f84450c3a2fd42408865116e115c28343fd86f605dc27084a9088a0a021f1c393061a0ff4453828d09c212a4451844307c50ff61fe88bb06f612a44d688af182e22f21fec393061a1b4414684e1095222c450183e389b2116c17085310a2a0c941f183fc8da312341bd87b70f461eac1f382e1182a1b423dbc37b0f6e221c43f83e705c226cc36847b786f60c343db84b111cd1ede27084a9181622ca368c3f917fa1b4232ec539069d0f8e0cf808f0441)) (q (ReplayFast.packedGroup 6 0x173c42943f986b2128437f83f3096a2b2c1d88359051e12840938811077a0e841f9844309c2097424f84a705aa143c1fc879f10c10fce22d84a706b2096427083e707e6128430988650986227c1e2833b0192171c614875887e7082422184e1094e116c2e18885113e187c1e183b1167e18ec3ac43f187e20fca1acc50d15960d62286c50d0e1a229a463c433103d1c361ac850d106612d438643598a1a0d6227bc4b109ed0b6e1f3844305b51c662dd80928a1b143422d8b3e8a1b143438c84a7118e20e422583a709c630d2245c4b10915231e2e7850c910f20ac1e2833b17de18342e28c290e79214e5fd88868a1b082438c845b0a1a20c45fd83b1110d1c6638c85c388b6129c2e188ba8e33082422d889f0a1b049c14784af067a187c37f850d0e31055e1ba815685b710cc16d484d89421bfa110c2e10442268a311c44b0886214a104c8c70412213401f88f31092247422384e1094a0ed4311484d918e082401f888d075e23c442684e1094a0e5431148f1918e00fc104888d06f60ebc45788db894a1384223847b10bd231e104803f1123116c45848878896129c585847b10b5210e23286d90bb211c240dc42d0866206a386c4430fce0244219888684130824445835906e2229c22184e1094e21741da847a86b3116c4544209807e0e54386884306f60ebc1ac886317de0cdc10448438e1a116c1d789ab11760d6619b84e106b11c3622d889310860ec438648438896110c421470d894e1c32443c4cf17fa267243ccb511345184e14e86fe88b7184c22d803f1145184e22d88a70c26116c43c829d1156225c253833b079a300a43cc45b094e110c30986351156225c37a8bf68c6b09a43604613877a049c255828f0c260cf430f83a10dfe0f0c2628a7d0b961c64074825d07062fe2309c3bd024e0f9c27084a708b6222c31a861310ba1d4440884c301e60cdc1b98259078603242e3836a8ed3097c36a45978e6203cc3ee445b8ed200fc2cb83b1072a116c47383d3113222cc1e48879115e0c440138a1a8b2f00fc22d8769110e0e544738597074e129c43c4597874e129c473861d0b9a165c45e4887807e116c3b488e711420ec4253839510f3121c3178406905f0e9c1bb897717d11fce1f3843a8ed3116c31a86fe8e3313ac4bc86d48dff2044372c17107b118d619e88c6882f06e420b4613851e303c36a45f38dfe0b322e8c6e50871165e1888be888b717442cb86db0706116c44445d18b2e00fc1a383af0db60db422d889d072a138444c82e11809116e1478127077a231c22d83a10daa097c6094597807e0e5427183a70b2e1b6c1c185d111fa1da425385c50c39174644685cf894e170e19d8a188b2f0e9c1ca86db06da170c2cb88ae8b870ce42548a188b2f0b844434395888a0e52204c33b078a174420442d785ae03d22a7c4a71801116e00e802f08b510d646d85d2833309040cc428186c201640d4403f851e00fc1de84eb11ee24fa0abc4b50c2500fe01f829d007e24fc36d836d183a2c2c227895511de0a3c0ab88a7112e165c4454157983a2c2c4aa88ef02ae224444184350ead055e49f803f089e055c585895511de0a0444488790622310c3a6817b13810a0636d836d183a2c2c254854f10f60a043a7454f8db62c2c19c84a906da3074227828f110e187416f85cd11e2153a2cbc3110952221c30e82df0b9a2e942a7457f88aa0f0c2d940d381a603da21ac4a906fa0a021a7c9a507b9051e3f98be8807f00fc2668c16818b129450f403f807e229c01f8c17113a2554417828f0e3222f444886b112f60dbc08a85cf012500fe01f8897007e250c4aa88ef11ce222445084a906de02ee24380938bba170a01fc03f12aa23bc147888b09520ce4545403f982e255414783d315ce024c19c803f10ce1d6c18880ba81270f4c42c874d194a165c18880f312a22ce201fcae7088a0e9c14784eb194a23dc2cb8149022a051c4a88c1b0a7618d41a783f5026e0c4401f8be315b62d8c5828b39086a024c07f80c50afe17ca1c6c5cd071918ee0bd863a98270c6400f845b81de054a05dc5d117d100fe1e3845b099a0fd414784eb194a23dc2cb8be30292051c21a8adb160a2d8c2f980bb0a6a00fa463c127077a0a3c6094769918e1da461ec33b078a30a238cc7190b95303e00e802f181d304e25083450daa007460745979826113c2a7840300b2165a386c89110b21384386493f927e305a619c4df09c224e249fc3bd127d305e4aa88ef15ea3074619889f12aa305c4444c3392aa30cc44988a915ea0ce450c88ba9867255457a8c33161625544778c431879218623d88609887307418884d90a762fa261ecc1d16162554477889106f630d623d886298672554477888b183a305e585862295171a843528c1d1616136429d8a8b022a25ee2278c170a9e097412f867a86bb0fac1ae45cf8b9e25ea311c4b50c4530c622789b891df0ed44774559889e0d7a00ac5590029309661284d2984711342228842983b11142268838983725ec3038311117923be1d883ab11dd305e6098c1b0805239e27088e6928711144a1497b867225ea425c445089a212a60ac4b709662312609c49f07de1b52607c0ef14f9302e12382b4980b0cdc29f4a5f8d4a1a8452f4bfb86ea227a293c8a910ba149c3a84b3f959622a41bb87589617138c270889c95cf) (q (ReplayFast.packedGroup 6 0x22c04486ef093e27f2377c0af005631f4213466f88da2912320c0ad07b1181623280af00562c5a2bbca2b14c608145404569811a022c0448a951506295432085690e1e1c5c21b87051536143c30286fb132615dc3774669815e02b4045808913f915de38e898a8ad3131c17c84c7081a02bc045802b011231f4213849f0ad227e44c34569815e00ac63e8a75003223ac0458a8303a615dc2b489ec8aef022c5418087145e02bc056857713dd1906485866f085e02b401480f90cd2292407986408cdf02bc00c802b11f619ba38ec02d00320bc418889930df51c1638e80ad0e0a0f64496498b85c22a4a496c3c91531248e54d841114e9242e33980af003200ac47dc1c714ea074c475c1ad14d123660458a83011a2a5454d84370e2e2c4438848b588a2168a438c4e1088a0ee4243483787620eac48547bd8766121a3d9c29d0c951ebe3f388a3034220ca3bcc4af11151d9e47a83810ecd1436233847088f7143423d8778882f130420b46b3889e1acc23845338a66284c238476389ca301a2fcc4af052a17e2396c45308051c9e227884288531c9c2148a6c8e4f1c9c0ea81d117011c9e5ba81db17251bb641b887103ca22d235cc4f909f6055227fc4af09d20eec27f46b38bb216ca163c3bf058d1a8602b83148d370cec4c5439d89521d32067c0cd019e0e7234ac3bf06251a3e1988a24847b08f40fd4263898206e413146898d062e145de81cf173d1a0e34181dd03a62e32341cb7b03ae2dba33ac189066215f2331c1a11161198642f81a11055195e02581928c9f195c05b4645939204440828b2a8c7318e40888105165118e65228107151118ce14981548c0b2a641c48a948bab00bc07b4037806e01ca2e5c08301022b0a2cfc7bd0e4e05ec3d742398ea20f243ad4195832a08e463e4049809203ba009c91b11f60dec496400d8c0a0bd40068013030116762ce88eb0ec605d43d9459d8b3a1f040b987788b3b05ec0bb872c88bf110422f415188a20542299c2410395147e06081bf00e914661e288d88797127437683a0802f13a400b42c797da0c5213dc5190c6509e61b889c10f2d09961c48b46831710542088bc681cb08a428f40e18116021c10c866081bb00e40638139017e046c29980728193019c2ea40b3811608e405b40b18072039202ec3bb1401005e1de85a2802b005434186750d4201a4322837701e62cac36d826e802b1a0c26186750d4202cc058805d06da167c2e583cb078a191407986390d36005c1c1869509520ebc19b859d054e1a2413284e504b6162406485910b7625144ea80e101be0374163827b04f2046c0c580148b3b1a8414e868f136a05ec2ce864e8b3f191434180f30b3d099614e868904b609922cfc06b00d2019c1378663148e2c840ec8b2e8b3b0ddc2ce859f0c2214f45f986b30706248c34a46758d42273c1b689d10cea18345fa84070d71005e0118017070603ba4e8c6a10d661ae41e485ca8a4712ec2918406939f1ae435080b107b229742e589cf0d660dd403489d1167518de31b82b68c9f30dc3274a5d87921a8251cc3b1090d26fe59689bf151d287e19881850af9286e314803e943304145b04a17877e309a4f5c2eb13b5098e12d8262938f114412a8470938703cc59349c18c1e26962dd89d4933b113c4c6c2eb0d7d0fce22183f28fe7110c3f945ff82e217fa0d2c453034921de26f887692830eec4a0497d820616d22bec4150afa25f222cc3ab08b125ee150829f016d25e60448087029d25de05680af055d1bd61d886f485d30fb417483608a6714cc296441d883a128a4aac4450b1b0ec41ac4341867a0d042c641a587de0694201428187de0a02103c1e5040d25264e18a5b138e28da1d3c3a70ff921de272887692871134243493f8112022c6084923875e0f8216ec2dd063121862528860921b079413c4281889e100a0c7c18f03f1064624f8191050123f60b4858c8c0700bc30148f780b20d82478c8bb15e628e40828ae291b7095411148bb915e29340858b14915f03fc0808a5c913b09bc4ec489184aa086c443c23b03f5218660e8a1e83d710dc0f54853879a0f24486484d951a2eec0ea8b9a9073090c2354827876222aa092c3bd068a0494408c31907411e7e090839c8ee32eec5c181ff17691db61e489488d93129436447158482071a386c4b113d51bfe21888268c3f0c14309c26909b5173e5ed8413174d170e5488bbd03aa2e7a293c3bf17da00d4073835a8a1b0f241e6876c88f70f143b8445b80ae03ba225c29b171a076454244398372307a1d4c81d0372248a14dc1d703c229ca14cc2990535082619c83a904110fce1f38438871b03cc595425984d20be2104c38d0c3900fe104803f114600fc1048259115d0d662528bd684b30964104803f106a0dd41d888da84b300fc448820984120d6425083bf04b20db41ad80e9062a0fcc12e82e514bd09661ac845b07e6096429343f386b2097c12e84a108b60fcc10483bf08960db41ad831501d20dd438b871505ca00d2225c3f3094e116c45d8839089611ec45e89ad0a1a22741d38a168a1b0d64426847b87e60d6441c844b08b622ec431825f0942129c2868b0b113a0e9c23d450d9176218c408829d07a203e41d8847b0eae09b4079898c87f330ac15f43f387f20fcc2e183b10a19170e4188375110d14361fc83f308b6) (ReplayFast.packedGroup 6 0xa40f58333081a02941818a2708c2000c2b54461846e08ec5578aad00ea0754006441d805e31fa052c0a50606289a052c9e5154610740fc80a4883b00a40018abd03c2076455781ed1555029620e80a50a9110764f28aa306022ae455e83651576106c55781e10839107e3a8836f06ea1daa20ec52b12e2008c0148003016e107411f8aaa883b0ccc2068023000627b41a48aac8837008c01485d8866700c407a423184862afa0dec003037a2af207ec00301f907ae0f58225005e31f2116c41b083907ae5558023000608b2088c2af0a021182031c15f154d009605f811100e5002611781ea8007000c513830906062ae455a836306ce2aec0b78aa280072af400180bf154d000e00180251569000e0048aab03b2107c0ad830105f62acc01e8003157e018c114833280c715c40048aab00c6056c64080810b01000e0ec82310005107e0b88abb04eb0cbc195841f156900960b6817104ea2a8a004c009016a1372004caa300122afc012857c801315ec004458182d22a922bdc0b518fa00740c68c090af6289a2bec0b518f915ee55481df157915c655c8111154d118e1808ab483f304145534009816a31f40ca818d155a2aa4041822f03f20024513433388da2aba0dec06d004202dc1a48225047e08dc5568aab155e062419981bd0ae214442db8437083f0b5455b41f982e22a9c2318aba804b00ac012857b083e07e455a457b806603d455a83690aa72aec125c171049513762ea8c7c8667008420881c3157d0a0e15e854c845b08a41168aaf0a062ab2125c50f07b108462098abc83f72ab45548aaf043207fc0ee87d283f3172413a40c9845e15ea006c08313e1002e03a8abd04620cc420a818300ce0914006815b001615f4164834901922ada0c1c1d7157903265578aad157a0cc40648abb154e030c0b0821081930324553815d154a05961cc8ca48193104c0eb8083066207e403ac0c3154d002e20881d7004208a40c1800b000e0624556823b03ea07ec0fe828704962a942c089cb00ea289c0648abb066605940fc40c984760322108c41103ae07e4041808100162ab455285a1050e08ec0fe81f683f308a403181810b3231740c18189155207f45568211129a07e414186d48007104426e80030016154a0e9cabd03a60044554437f86fe0e0447945d196b2296c0848b128b870424087811115bd15de1de879e8aeb0b0c4a9456989560954139850b8a16283425584af0709137611881d909b9142e25584af0a160dbc1ba88928a1712ac3bc83711151118e19985748897112c5c28b9f03a22a42225c44b03b2074c533444b96de077c539428982d20a22220c44b0b85068e0d187aa885306440d543b3876610a40bd81750f0d10a63ff81730f110ece39a873302ee1c7a15dc4290766118c15d84290766118c53243b3885207740ef81d314e10aee0eb8a6084db0064015850a827f0bec1b04135894a301a010c087011204d40a782bb00421334046808b0d3e11042fa8679051e0a4c34686b103ca0c441398bb2826b0ecc010813513260aec329899b027e09b434989890cf215a434681e50d6115a6323802113261a641bf829d0d7a260c062426d8576191c26682b302e609b4577413580520064075869f0ca61ac4188813487670ecc043808913260aec0a783b9076a195209ac08d010e022409a8569168a05045624569811a021c044813515d1142e0d48c3087670eac34f42bb932600a400c80ee8043008435b402d862211142e8838a8043008401680f500420c0416540af892a127c210402185761adc057802104d102be05680af00421b0415740218c96008405680af0c9e0064045802b01120a744fe849505f20af41d981a90cce118e0ec81e103be2db21d9c0870032022c01582190cb206b215cc3b309ca05dc15c4441852a17d215dc441057602bc05680210c9e26a426386b68577118c220850b015e0064045802b0112095c227864b057630440d4849f0805142e231856901160224285864b053a0a2415e86c7092a0be4389450b888215a405786b704b21314285846b0d8e2362231c5690882193432c8463053a15da32cc0870116114c3374577803200ac0d485770c6a1a02326c0af015a192c15344638c9a110405780ad010e022415788390d8e0a2c46c84630ce617d40eb8659145a294c09d8a588c9b1104057802b18fa02bc056808b011226a432684c913f915de043808b0aee1bec51481ff14591bee100820314c91bbe22784708d8f02bc235802b038e248c20984628cdf0a3410f4669815e02b408b82a68c9b1254505460595520fdc5594441888215a600c8c08888318142b480ad00520064015844108c6104c363864d01f219cc0d680f303a628fa231c0af08d602bc01581c7011a29dc0458462888302bc01581c7011a022c334844114ee118e3778a7f081e1c42220c501015a0234014808b08261b1c07c864d01e6290c5258a51045a0ca4164843708c611044a946698cd2104c36380ad011a00a404580f90c9a03cc5218a4b06520b2417a85ab18ce27b40eb866e8cd300a405680af0056071c33480f9148119a6057802b038e0da42878a7a8a1702bc01581c7015a00a433484c50e2603e4209840f148229fc1b4850b14f519a624a86688ddf29bc21b8a7e8c0b02bc056808b01121814377849513f91bbe30280af015a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4403542bf85260afa0e8cb87153a07445d345718776204a2b5c1d1163d039619480e4894311140f9445989c6116224dc1db14f1066624f8495093612842138199015d096e12d885c863b0efc18e45558922124c1c187da8aa70fbc0c684028a930dd41b888408a4b05c436b82a88a232b9c28888968a4701fc0428ac482772d6c56c813b169906d60da8b648a432fb4189441f91f2107a1a2c345068600d228cc3b10bed0306096834501b1000611480c10002147a0dfc0c103c206fc2fe4511879a22aa287c3cd1241140e281878f085a1e2a281c42f08661f0a27ac371112911ce2298473034a19ea26ec495093e108a25ec623109e111c4984485896610c426841ff8c0207fa23ec10714610ab612182ac88e711cc1b041a383462252239c65f034e0d7a231c7590f52037c449446189521f8a210c17b02ea1eb220ec12f0741106e429891884cf112413341ed82f607b20d9c3bf036503760ae80dc882b12ec4824207888e081a05cc3ab0d3500de05c803682a309540a843dd88a20f72160c07f0b9502ae24b848f08420c0c21184e709d613a405583d3000a0c04160836503751026228889084430ed411043f1935e210a081c103115d0f7614888da87b7015461f43d781d603b402b8940876f05a41a4439b81d2039c1f841cd839a1b620f6c2b70f9e07b217ac3bd14350b8e3ab82f5114e0ec4171888302f614941f0435d88a217e2171c35d05c622f21ccc1c712de0fbc201438d88e21d0c1bec2fb08490b8e43184bd114e0d7445e83c905c50d7635886ad12f50cce0798320865f114412a81d311b509062638b11135226e4120860885eb229c1bb875685c722f43ab832f05c6229c1bb88bd135a0f742ee85df0aaa0bd44318c1d185211cc243432f914e1d5c441817b1106229c31b84068643096c29142f5938e11544d942e38762229a158c17b06fa2772141c4a70af109d612d899884cf0ed419040fd895203f2118c4a515e1086625689d684230de41c64209983a186a0ffc22304320a3411e41cb847e072a0fdcb4f1642041453941f9896e07ce25287b883db0e043cb411980ca04620f5c36f00d5074e0d581ad08a232ba093c24302e2143c0e981eb0a1e05c412183db024e0ac20f5c1550c66277a0e9c3bd07ad037608580dc825f04bc099816b0735073611f85e283871e9444780df0ea901de0ef83f700ee13d417140b1818e02c20e0c449088a24ca034c29100d106f60668130836b2b3418f8b5e83670eec0de81b503660704188838312521e041e28175105d07061c18918837b06d41c18938836b06cc1dd81b5124e245c3bf8175037a177c3088bf2837b0db428c41b591560eec473895483671f1c1dd87bb06221f041d2836d0ff906262ce8b5883071d6c43388ab081222820c0c8531251058e1bd8620823315d4198852082231144361410988fa2ffa080c1730b1503f61db80df090903e606f87a081931edc3b3400b80162b5c56781ff15a9030e1e48908817b281405e8ae1021e291a05ec109020628da059cb411542040458640a78c8a1742052c2eb063612744ed40758922124c3ed4071877e0d6c182869480db233421987f080d70cdc17083b5069501a622884fe80c7231c490406189c612a4104400d81860292005c00b1762080c5c0400b840a08045bc400782d2053a001c00b000e2ad40368003157a00840e1400b957e001c55a800d0016289c0318061155607540de400d800e2ad4036806300c22aac0058a2703aa01d400180fd001a099c1a48aad00d22afc17d8ab3007a01c42958abd12e210444f6406984ea154a006c463000f00340018069014e001a034c061155608440058a2700c6075411480750231001e07c806300c22aac114800b144e075403a8007081a01a455f8119065e154a034c00b144e018c0308aab0452075403a868e800f2a8c0318061155608a40058a2703aa01d402f8069157e105419886a90302001c0e0406980c60184555800b144e2af420986a9017a154a030c0611579018e55780631579019e21b80c880c7002c513806300d62aac0ec80691546002c51381f90c79018e0108003046e02da005cabd0042019c00180b7001608c2026c04d1811002e55e800b081e0c0c55a400b86062ad4198830715660b0c17a85ab18ce018c55580670006002c5578503155a074c4f6406380c607345568abd1426283c5578219155207740ff87d480c70c0c22a842518a211541818425060e019c001835d0166018a052c22b1935018e55e83070c0a008400181ed03f50186001806b004208fc05b402382c206d2006c031014a2ad40118aa5001a0cbc1948333157500360b18abb001a01d420d8aae801b27945518063083a2aac0528ab5001a08dc11d8243155e2ab455f8083031210540c1899e801b0e644f28aa3083a2aac55880a5156a058c55d806103d6000c0d98511042200340c18aaf05060af40888abe801b10745558023154a2794551806103d600bc0068181155a0614143894d129e2aa40f981fd0566317c557439982c62aec0118aa500620214199cab707320b320b1c9e5154602941b48ab48047000c0b18029004602da0b1c231083a2aac4f28aa302c6029455a81eb082a0cc419984dd155e002c2308a2689bb08dc199c0230052000c05b4007800e03cc64040a593ca2a8c031841d1556) (ReplayFast.packedGroup 6 0x1c5403143e38862082427284e10ff101c630d8479096e12cc0388c1486ff1394270862b0e1d01c61f188d280c701c4062847f06fe2154413803f10ee000403186c888ff113c01083bf13d60bac177849d0d5a172a1bfc00106ea000434d886081870f3406140c5800219ea038c07108fe125c1b680c5000217b41bf447f818a000433740c580e20004062836d08fe125e4f582eb014a0fbc2b3855888ff137c1ca8358818b11fc03882eb0ab227ac1f78001096a125c1d280c4892f113c0d4c2ef035111fe0008519096a03120e6c45705c501c603881cc8847233c1bd88c4839b00040e6839306fd1086096876886ff19cc42a84b50d921c1437f86b0839b000425a8393018b03143868431039a1c1422687d6839b11143c6407180020dd2036c37f0841018e350837b0d31017624b809b060e276a000c6370002017401f871508ca132401081cd00e2108a02ecacb0c6e00fc000899d072a21dc364847f00ba0ec4031405d80da12dc269860f0b22183402e8beb106e0794389447f88fe10cc3ef406d876201b2000c34300010ed622784ad184d0d0e1d883b5111504d61d883b51181048605b8121068615da000c4f50c6e00fc2068021026a172423281cd0a4a0a9c6328425046e19145638303099a09ac0d5884d17362a345dd8771000104d627a8637007e21dc282868d0d260dc409a85488a0b18dc01f850513ee0b7c50384d30c1e21844d288948a0b21dc1ca86c889eb1c5432a89f7089e0bb46188637007e14340d4855306fa11542f588770d3e13d4252868d0c3a2fd450385110a091a7e38a8637007e281c34f4715804216e2389c76d0e2519561ca8637007e1952389c7d10866212214fc29f016d18de01083fd133a17244fb82df0726281c17186370f5609e43ce46378c4e1c121fec519072a0ff431b8433106918de3e483fd8e2a0ff4171863709c204d6123813487fb1c5c38984b707f91c5638a871708660de43a9471786f21cc238ac7130e2a257c27284e10e220a743fc4715896e10cc30d84e509c2188414e88e08e271f74219885e8e23137c2708b8f0c411c3e27284e111c51c36226844510a10fce2dd84a5090e0fcc27089008e0b129426988710c1d1bee0cf85588dcf09bc4ec82a88dbb154c0d4447f876223721f9c3f308fe0d2a363cc4d13b11b0e010857a8d830ec443e4351895a0ffc1a84219852a086235cc0cd0d711af6028805502b11ace39984310ebd128e1d98431094514a61d8852908291ac626f84e1126918f627c836086e30dc431e46738f2210c43e243db848602da177c01b05de19cc17484ad00420d8424e849709220f6a0ffc1a503fe0d7a356c0e70d290f861d983e10e691a6e1d883b50d351a864928431103d071e0e387150f4d0dd61b883750d351a7e43b82088d3723d421888048d33240c218880c8d270dd41b888e48d1b212c1bd8c228b3f111417144a38b3e05cc0bb877486a30d4425142ad82d20ab2339c02106be100c17785ca8323127c0c84669951a2c0c0858b588a0703b45818b59038610c41d941918322100a216c44506221ed2210c77306f61d92172c2e50a4d0d161a282f28573129428c82b9084210c4476876311bd10863fa876310010ae626684a5085a10cc40d85030fee0ae440143818702146421043818cd210b4219881b07021ce2334c68d070219a2210c4d30c2a14f4339868d0cd210841f0467390361a4c1f040138ce6004a33cc679079219a233cc3c91035004e009881b0d323092009c4cd0cd230941bd867900251a66216843310360dec40446738ce60ec43344693899a10b4219850302ee200a347c4df06b119e621888068cdf19bc33c43598d1e19a429883588d1f163440d46698cd22062346c73708621dea33dc67b115a10c43f4467b885a1b9a287c50f120d19e64118431125d19ce1d8881a8a3314c421985188cdf10b421988248cd310c448d465f9036228a2f5c293077a04842f540c9819210c4216837f0e6d17ae2f58632883b0cf41dd841d019a0e82286c0210b02143405b4655899a107c32a465985262602197c291065d195643b80c506b2018a329c4af09d20cf4251439b929211ea038c49d073601c2327c4b50c8a1c340318827184919362dd81ea8c8b0dc431e84330db918f61ba88048c7313ec23846378fc210cc43f462d8d420d6a1edc3db0625189e1b883790e9918960b880b68c47039c00a462189be1384499460984de2f42302c4f908e101765fa858f0aca0f0c2a2811500b917f61ea821c8bef12bc50b45e386ba00fa2efc60d0b0e09d21ebc17b0c49033e06783d68bb30b2450f45d58cd216e22e8c63916a9054e4a8815281fb0cdc07e4521896a07ca00ac0150a410d1600a834487b700541ed4473802a11ca1cdc01507350ede00a83b68b97005432f45c9802a1c9a2dfc0150d650b1e00a82c68b7300544bd45b7802a189a14cc0150531149e00a852687f300541fc45ab802a2872168c01505a10d2600a83488b4300544b0459d802a18b22ccc0150b91162e00a85d88b03005461540b7802a02da01ac015006915fe00a8bec8afb00545f8457b88a20fc21a1c39f06860c621fec57b0c350fce29f84790c350e2e1fe82ca86730c441d582e106721b6c1b689fb0b7e16e428d85cd07e615fc1c5428f851e26da2bdc4e105c503ae12f80ea8af3)) (q (ReplayFast.packedGroup 6 0x15c092413b933a0e12092c4cd04e2283c32d8880802b018c2668271024a05340a9813b002a00fc2668271031e00044ce8bb7141e196c3764153899a09c40a9801481cf03a407385ca82a703940314015800200520a6c00109c211143608782802b133400a413b8e620f5c3f3412580c60a542fa812100021334138801482430efc072847305d606940d38622823f2f4408ec3050ab103160dc888080c712dc00084a5099e183c031812100c603144468001096e133c30685c50b0e1d4c08e833701e60dac1e180271342226461e88a2818b018c00084b7099e18342c3805b0239018e000812500c61334138805716b9018e03184b70002110c27084cd070a047c3a880c50e99047e26682710422047c4a880cb05b1018e0008125096e133c30785e713d2185c2a5860d0b0e164409d803f0f5e018c13a817b105a252c3ef413b888613843c183bf099a09c414a806702760ec43a8413b81e6263c1ae412989c21e0a092c87f000212dc27084430d8207ca090c8710f45047e10880cb0cd1015e1198056823b1d4c13a886e821f139c1ae4109853a175206cc4eb051d029e23a80a6819300c409240778102148a01dc03b00ed03161d78162817b0a4420440b1807225f2057c2350731029e276810880e3043c058402d875600b2033c0cb02a5018e39e89f50e91015e57287a08087015c1784033800207ca00ac38517a1004e15282a30b410006009800108a2005401984e70bf100ce0198013002a11fc03887110351005600084cd113a00cc009800108a207f4266802104d60054299806300ce11cc4f582eb01ca006c248897f1812010c236858b0745010e22083b30085019e038837f06b1018e0008015054a02ba00ac0150551010e5a98ac914b62d3c5ab804300c500560338033002600042288021051a005406484ff08e6239c062401580020a34266826b00ce25fc019801308a20084240804103e207bc30280b7014e11cc4f582eb05de04a41e58b71181200541e980cb017a14444df40a78066029a033c0330026019c12280e500e20ae400980e50002114414684ff01b10396175855881b3239c01980c580e20d62033c03300021144033863903fe029e038868f0cdd019e01984b50002114411186010ab20e02031c2290a3d016e27585e28067000436184cd00661b9a023c32d00cd00ce009800109d61b1c2f18001051a1b0c0098451099a0084135804704a211b42ce806309fe00cc17b830105f60c0c16a817109ba0a241f0820d03e2112c02d857f006a0c6c09480cb014e02f202dc05b01960ecc053847b16b5011e1468451131a1b0c0108481032a07bc0f880b7008e28440d6804b00aa145422080c4808f008405b84510902065436182230d0618042f087cb008e15c400d80c582e20ecc07b839b16b502f623d813b179a1c94188872880e311242228821086224aa02ec3c90a1d00ce0ca8c7d032e0a22009c001099a227405e80010042004c239803106321334135803300e20dd4266826b00ba000414a89e708da06940e4802108e6114441c80af023a0a9411e821f029a03144ed813f060e0c145e18441173619a42098738818b127424f816d01b101c60008013034a008423980310632133413580330392006c062837500e2082c60480f5070a2f0c5e58a8d17a62e6c5da82c903b219d2064c25f07c101c62ac830705f60c142258bc317962f4c5cd85d9170500ce02e81a5095a114420683eb13ee30c409f8307060a06642be803308da08b4220837117862f2c5468bbb01ca2e6a019c4510719004e00084cd113a000405e8295004200cc064811f0ad2167400984e7054a11bc1de8070823f00cc06480bd000200840628839015e11a41528071077a0f4409040c5800202ae2288470802712d43378679002500ce00080bd052a008436180330ad2167423680ab08de0ef432280c50e8613741f082a8818b329400086c3099a09ac1548063023e0c0417d830307a62f2c5468b8316962f045e781df07120fdc407403380021b0c05e80210066115423380c5077a04841e1864e818b000405e803308aa000436185110c9d00ce3228451052a133413580c50d860aa40088605052a07f4010818903a606b4109803304ba06341788289158e02dc5dd8a8d178208940df4189852a1af2062c1fd0436065456384250d060bec1818371018901c61bf88ef05c61114038412b888a2472060c12b068902f605e87150002008422883f1099a0dd413583850a0502f600084cd00420d4c239829b003609c460480ed0726097c4f280c1099a0e1420f8189017a11ec245439380020d4c14d82a886a70d4c26682710c8a0e145ac83b308660e4a1f0c59d04160a221c9c0ed0dc22c0a1a9c6c700010a6e010847300360694228829104aa271c3e5821f053208f2062cbd317762f04546822b037d02be22880210b3a16dc2384063815e10940ca8288800303140008063007e11fc1bf83950353163432f406380020314266806307fa113c4f582eb092e14cc1f7855906da09c40d484b5074a0d4c184860309a603dc30a89490a7a1acc1f084a305362eb2062c001018a1a6c1ba84b5007e0f8c23c40c580c600041c9809f06ea000425a84d30c1e031426682dd04d613d4218870d0c360fcc504831f12cd13d610484e112ce1e3404a87d688f31c3c386861a80c7) (q (ReplayFast.packedGroup 6 0x90c5d0800d18322e5a006c15d01020194198800c80e300ec57e80bf00e22e5418b838701b902c60ae803b15fa031c59081bb14e602fc05880710aae2e5408d8387062d06ee590836702a30c0c5cb403d807a00920a5c30714e500ee5cf814b15a206ec09b821f172a00ec0378205172e0b0c0fd8b9b061229cc01b85370a5607f42d38953174211b40a88b8c840b0c04102414b8376013c4ac85a513c2278c0a5424b972e01bc05f8397049606620fdc36d007607ea10fc03b060a08165cd81fb89b6107a0ddc03b01d9044608885a282fb2e5c1b18b9a807705f40fd8b99172a00ec04ec31f15a100ee0be803b1282081402785e1021e027201dc17d172a07ec5cc82c5068e01bc184838314e62e7c01d8b6f173201bc4f080010efa0c7c1888ad103761dba0fdc31903f62e6c1848a7300de0d1c0be8b95173e0c045cb82c300762dbc02a82850b51081603783d308f62e720fdc17d06da2504652417d85f60c1c1aa8b9f000201bc26d817d08da110439d417d973e136c2128199000222da037c06f169d05b617d8b9682a308041028b8b02a22dba037c06f14e605b459080ff195a2bf20b6c06f14e605b457e810d06122e6a0b6c06f0ac629ca037c06f03f605b4037817c83cf03745a3417d83f6042c0be8afc835306a40f341ef83de087a0e7c1cf032903c61e480f108290bde1b9836f0ea10bce02b82d2805b0cec01642f1803a17c2177c0830bd1049e2cc8087024d0b961c383d285b71fb4331883a85b327ac1c241f183e200fa167c00104610afe0008aec84eb27ac20f41a38346000c13a883c850b276c1f68318848b019404283291935014e1df8053063907de01f81f683e7029c00a41e39226232c0dc8814831f000425881f282a300fc0c7408f88920b844d1819f138e05441ee845503c6023c3f985b1064d065e1d58196837701444b5897f12b206b206ac28501a9017602e81ba83b703dc00d8c08839f0afc0ed82cf039e09141b38a40859f29a41b38a3e83b727340ed81d513a5040e47885c3059e040c0868a3c859f170c23e8a32857f0afc1b38b1b0ad62912098ca15063502d605a81310da90afe1228b7c817b0bac05e8360805b0f1401642b98c06172a155c2eb06850a8619e84e9095e14540c9429b905210bc49b41a18fca068441840bb89be02ea12fc2e5058d07d62478488814f13340fa825504be029a0fac3f50356045a053c001014e0ee4224828f033e07d2053c0010f3612dc224828f033e029c148c58303e507e611881f8851f045c00a428989ca06fa0a9c3bb02a5018e1dd80628503155426b419789c210b2060c0ad0181033e1dd80cf10e504960ac80cd11f9045e0928117029b262415085b7138d045e0928001029a0a8401f81170526133413783f8829b1b1c0a682810fbe1f7425b873106f2065a0a6c4b5029a0b8c25284d105b6183c438879285030a74092414d824a0a740208531106a217c437844d02990496363812484bf09bc15f41f5814e07d40f9412580020104252812504be0a22092c041051e049441e8a0705010496020828f09620a04020828f089212c426f812510650a3e45984b109be0a3c226812511450a3e42483b1072a08c2144c7ef09be1cfc3078a390fcd0a0616d82e284eb02543d54271852606b20efc5cb0ca5039e22b82aa817b127407386948083039461880150502077c0a880bd0082271a0efc00118620d0c60e82e309c2077a133c4e1094102f614e80bc84bf112422687d284bb07645c840e181160084043800b0576038211ec465047909164e68a75039e2a1a11ec6d702e20f5211ac4870b12098a0efc78303be07ca119c45104a208ec240422d923e23fa114c1b91385084626184bf11ad08360dc80f3163907fe1b8881d06de202a029c05302b105ce0bd817283eb11dc0df41df896612dc211405380a607fa0b9c1730f3106f60ef81f502f61efa0cdc20d03361b5405a81bc841b304410681bc83eb1d840ef87b0816b02d40fa820c81fb0dcc07e420d82d230420e9c1d30e5507fe04e8158835b13a44db40c3818606b20fcc1f911a907b618c82f283bf05d40b988e883a71ddc0bb8760837f129c1fd41bb92ea243a0d8c3d303022f3a061c0c3078a24520d6c0c3124906060c083c5083506a60ae815f036214740dd4199833210442098bc883332e5c2078ba0832f177c267410596d22a7c0828b3c832b06544e28a6b03aa2dfa0cacb9109362dca0c6cb6f15a2080c5c5418997ce2ee421b8be282c72f245d0841317b1054e19e8063059e0e820a6c4e503f104ee13187e6826b0fa422b8416825311444d34125876207ca031c33d102100561718125002a1d1a02dc4e103e5005602d86270029016e031812500b612dc00a836d00021294268861105d625043a78c1d08b1018e092805b002a00041ca8753096e1344308836d094a123416f845912821d3a02dc05b024a12dc00084a509a2018c307412586f20052090c4450461016e00a862700b6043c154401585c600543a38121002a000442b84d50c2e152c3ee8c0b1055048600a81210002135430784a510e21e6a090c445002a049400082950bea048409a8128824b0054000812510be1354307826710b1049600a814d021e21740f68866823f05d441f406390e21c8a00ac0150002018c266827116ba0ecc5e8811f0276) (ReplayFast.packedGroup 6 0x144460182e280af21f40168057012100e631a80388123222c07680f915ed00e645484a5096600e41a184d10c1e0b8c2708445090d00e6012810f0f4222a425287e7090a183c43882e2804b00e4454809f114a024425380251145024604f88a5007222a4048840511150246048886d04b62174171809f114a20cc01c88a909c20cdc261802511460f9c2af85931219024604f88a50122228c4fb82df007222a422783eb012e1a9461884eb05960db4263883305c6111c27084ab0c0610a462482d106a20cd41a1853f1115024601f809f114a0b8c419803911520b2c1b68091080a222c01680f90441027e3f382e3013e228c3d780d1085e153c071886c813f00e445482e31066111c27082810686222c2548487013e18bc4b488aa813f00e445484c501b200fc41987a1012a00e445484d7005a222c07680f9013e000a06cc03911521a942df8455098a0b8c1f48833088e138443681e50876146c25f84d711160cdc12d840a81a320cc3f389470bca161c131885c807320cc171844709c2000401c80dd114a12cc14840399066113406e88a501a200e41d280d909ce037445284b31066000426886170a960ed443e8c0b0fcd00e606e88a5096600e417140d981b222ac06e88a5094a005405388a3095a113c13882e3032e225a068c0d1114502f622780bc81bb03740f988a281bb1a942e480dd13ed038e01f858281bb20cc15582e3088e0b3c45540d990660b8c22388ab09be160c0c740d18f5e16b2063c28d04a207ba05fc2cb089e0162058c1471879014e22a80f0808b0a4c029402d808a02c43a981f30eb21b6c1c1802c816302c405f8647008a17243aa875909661d441d8826705c502fe05887590c8e01142e4875508621cc2058c28100590116022875b01621d640f98753133a08e456587550002031a058c281017e1d4a016c02d008b024c3ad402d85c613843a88647088a02c43a985c90b7e1d5422a83e9008a00b43a740458c8e113c255804501a216e43a5404584e2036402240d186860e7417940b185c6111425583430e9a0e74270833901621d3c3a5804505ea0bca049c3430e9a1d4417b833701261d4c17087190695024e22780930b76275416f86bf0eaa0b8c22b80f0818f07344ff40bf8976140411c87510762112414140b18c8e16e2051c2990029027622b813504f6141a01dc03b06c1025e47b840280e7111c1674071852e279a037c02f0841003e135800e80cb19843ee400f8012003c45b405f8952216202dc1b9001101163a580450e9101661f5836105fa0902022c751073a1d341a184e50c3a121c5fa860f008a101c3ad86db00b20b4a022c9ab008901660bd839d0e9a015c1b6834309ca1364277861d0a7215045fa84070eb6139c02c89d50e9e0b7c1de82e10ea6086439e82e30e62091c37d820680b30f142c240458eb22fbc3a3403d893a0ffc189403b8922096201cc00100b500962638024806f00042904025985a113c61889f707d60bb417e86dd084d008e1f881ca801f062c0b1400d850e221a004cb4f001205840068b9900762bf40378023172a0114012800f06120c045398b97017e01cc4e58244801f2e6c0068b99010a008c5ca800906560584012800f14e60c0c09c4025801200945398303061205f2012c0a3044a008c5ca800d17320024195806f006e00945cb403786022e6c5cf836500422c8401b80b6804b0e5c1b48b21004a2e342368199173d00de0068b9902ce099408d4025844e08ac5c58ba101161702011c025168e022401b8167029600345cc800900762bf4037805f007202fc039852b0046089405b403780122c841b4816c804b00240068b9900762bf41c480dd029500260068b9900120ca45cb802505f62e52012cb9d001a2e64004832d174200ec57e802514e60c7c1878ad101ba021c5a3816b07b500960068b9900120ca40a8400f80be02fc62d803c801301645cd8b9d001a2e640b88349171600245ca800f14e6017c05f803d13960c7c56880870b322e84177815d02be2d1c59080d11965003e0048b95173a00345cc800f174217fc04e400f80122e740b88349171608bc0068b99086e2e545cf81510aea103c22f4009829602fc01d8afd00722e740b8834900b22e6c012852d0a6a00245688141012e063401b8b9e801314b433e852b0ae600ec57e803902e20d245c5800d173201bc04385fb0c0216640fe81371742002400780e280b32e74182800d17320c045cb8329172a0c24539824b173d00365a7800d060201c2006c059149e10fc5ca806515a21f2c09b8b4f00762bf45cd813d168e031c03783cf0a8e00340b780b0827b059402cc059173904e61b18b9680cb01645ce806502ca2d1a032cb4f00b22e7401d8afd02822e6c058816f001a151c032411b80762bf40b381e7169d01665cd836305aa2e5a01bc14b00de00dc29b852b0b4e01645c6846d174210fc5cc816d0592254a02cc1fd00b208046508b8a80e301c41848a7280e301c45cb811b0a56169c1828b95173e15d45d0824302d204f208dc0bf00762bf401c806f00e501c601d8afd00de0c245398039017e01c42da856080e30c2453980bf00762bf45a3815d02720db4186806f02fe0e9c06e406580762bf409c80c700de2e6c03883cf14e60c1c5ca400d827a003411b8b8c801b00ec57e80c702ba155c08d8387027a)))) (q (q (ReplayFast.packedGroup 6 0x1c2a030c07100c101d62288081010a020c06c8b49042624ec18289b080e30d0c040808500fe01c4379888b0c0e0b8421a4071894e021403f80710dc60b8419285170d5d01c6040808500fe0e3c2e985170a360c9442282e10dd5018604087010dee1ba41e3806080cb1a8c1a18081010a1bf437884a90c0e173430e84450e35017635d829508a2005c351800d01320d741a1806500ba176c03886e30952187422286f880e31a440408085071e175c2a183c7010609f436782b10c910196040808501061bcc436888b16d609f202ec0810106163c02e827d0da501762c785cd01020214041838f072209fc36f400d829224f404c8957001a325202cc05900ba1a74016808501621a1202ec6b5005a12ac02e83470686144c13880570ca2020403f817501be050c2ad85bd1289017602e828b0d2e144c27f405d80ba015c345808100fe1944342802d0b0615140ba85950a5e051202ec2930956144c0d6405980ae1c0a025c3bd09d224f2022c67700b61b2a021c949005900c62318aee805f06f40e9401f89ce0f04038401d859601d402c803118e2012c1ee8043005a00bc0ed801f195a019400e84f909f6011421781590385011600e84fb09f200c403a8043005a00bc638804b07ba076c656806502b21b8200ec03100ea016436d8c09003a0724021802d005e31c402583dd03b632b4032801f09560c0c022842f0dc209c41e9805d0b9d01160188043005a00bc638807500960f740ed8cad00ca1b6c25581c304e20f4c061804480eb00c4227807480b300b4017803103b601640798b3c80eb004449d40598062012c016802f006231c400f83dd0cc22e22026cbdd1746076454b4031805a007c018844f127630b407c89e5020601d412a81050ba2075c0f080588063010c01880a908b6035a018c03100860c2c5d7811a806303dc018830a80870b2c06780cb009a1c2418e80e9052617d416381cb132e07c406780cb009a1c2418e80e9052617d416381cb132e12642fb833f077e019c00f804318ca083c07a81ce809b013400f80cf185a131c08780cb077e0a4c616848f095611ba067c0cb077e0a4c0678a15062a10040fa8c2c819f032c0d58c2d091e0d72065c0cb0022032c0678c2d091e034c1408a1101af03dc08d40d385e215b41ab856708022f92067c0cb185a04c42498491184215b2065c02d01f61b6c06b80cf01960c6c06980fe8197032c06b80cf0db603fe012851106ee2cec079879b02ea2d9a07dc6db01ae033c00f830701f603fc01680250a220ddc0e840ff8596284a07dc0fb185a131c0e540fb860e007c0ca80f9820e015a06bc0d7077603e206bca1501ae0c540a980f9981a30b206bc0d70c5a2f841ad404f81da26ec0e18a3b137a2bfa024c0f3064221ba022cb09167603fc5b3404398e203ec1a08154803f00b401789e5003e00b43ee80f3162a05d402b401f8f0a00b400f802f86ee015a00fc01f0502007c1658293005a1f743f580f3039630b424889e5167a00bc5918ae308262ebc2b78b32805f2cf458a80db1176042c63880f90c7a056200fc59713ca265408f801f06ba03a4022401f823e00bc2cb802d003e27941658c2d092204ac02a8049009e010a095c10318e20134560865916620c7c1668b36823f00bc4f2802d023e04ac22d804d020504ae2cb89e5132a0b2c0e582930bea0d740d58c2d092a124412f803f18ca067208fc02f13ca047c50a8708823f00b40778c09020500be16582930bea00bc00d80310a4e02a4604830a80cb06ac5718af901e6019208dc1030059012e02581aa821f072c15d4043975e0c2c021845b0d72100a03ac1ab0c0601d44ae410d8396016a083c3770059012e638804b065d0406224812a81fb0ec401240f9949a2c8c17f8413166503c6217822881cf039c390874102ee1d12073c173023e1e52071c45101bb0944234847081b313ac49e83bd1949024e049838308c20d0c3f0802d02f60b8c270844505a5024e140834306da024c3f786670b71024e14083c90fba024c3f18337069d035625a821081a305a406a40b9893e066a04fc4df0a5102461058aea811f0ea44684025804a00e402b889c80b3072c52b8a79021a041c51a80cb1481015e012803908a2217401689e501e6015c45282cb080a0164171836d0686222c4518579011d015e42e87e7004a00e412a8451081a06e42998b27163e10bc0ee81e111462c6452081a7181100e617184e1004a114401c88a50d4a15ec04888a30886027c165840506da222c0168057052a005c44b8511017230bc035409f8d4a009401c88a50af622ac17180911146110c1f388a9057e067c147409189c2111401c88a5004a11444c6888b13ee0aac16f86a50af622ac13c8337071622a202bc0fd0f4100e601c8057012222a202bc635013e0f0c01c8057012222a401286a50fce10bc451847304b214440188493025a07b204fc03900ae02444548025051a13ac42e88ab0982159431786310b7615442ae87e7085e06e421c88a304c2120c22885a3050209641d2888b0922276c16f89d505c60d9c22b8418812310c43f340579156217443680570a0e18c42a8813a80af0734455403980ae00e445488ab01ce0b8a02bc0391156137c43e8025005a015c14084d71146123c253844906ba04043d04057804a114444584a9066e015c14a8017112e) (ReplayFast.packedGroup 6 0x31c400284f10526095410d87cd0566093c0f4824912e6061465189f300f206da002c00509e613a42758c710035001604d84f309d213ac0fe82930566006c15e8c5100ce06a4109824f00f607144f98ca3024e0014652806b065609da01dc0df0d560dcc089403989be205a013c0270526114427b81ad0047013444c80230a02010c01c801d06da0e0c02b8511005a222425d885b01e60cdc1b5864d0b8d00e643d80390076010a01cc85b0fca00e44508051009e0b8a028c89b008616bc343404f885e0272026c00d0087010c00a889e8087227c0538899113e01a445080010e7e183c02284df094a010c42388371285010e022889f00d2228441886f500e500ee0068898804f009c285403180da08b2013c4ab04dd006e14981250c65005e32585b880230eec19e8c4900c5003600b80070dca2794018801d00ba003401880bf003a005c003811d06020a04301895d0036004422785330102094c235804f004a0f240d1400d8062006c00b801d017e001c08e89910b02056c62483010502180c4ae8011089e14cc040834306da094c256827103ee00fc18c814f11ce11ac08a803b004a144401682e3030630742f78027031226ec059807502f2223c22e800d064500ee018805d003900c6227861f0075009e54c8a191669006e00d801d0c25006e00b8007089e11c418289f71071005e00b849105f2011413440178856011430f400f808a003c1548045002e1b6402c8045001e09ac00a8017034a30c439688b70392127424883ed00120aa410e80f502d207b4018401782e20f64229800f02e2037402282a6801f003c009845307a61904239801b01921f2c0638624801f114c007840318a2003c2298097004e004c14681a5008a005c02180c104660aba021c017001e27ac0264017801e10ac00b8051004e26840214051898e0b2c17e8426808701140098977014609ac13a82d90361005e007842b05ce114c04b840300260a34022801712ee11cc2d581230122304200bc00f08560b9c4f58453012e009c009828d034a011407a8601018e0abc05680c10b56010c00b400f893e0fac24884eb095a0b5c0074017907224fc05181c9002d003e1f58013051a127c41c893f092201142298471015e028c12c800e80270a34028849f0025014622980dd034a31f4215805108ca0df2028c45301ba069463e80450c6a014202ec09300490166507805184d60054028401f803e1f82028c009116e01643f6404d895a0f043144045829a114c4ec89c710720fac09f824104dd010e14684eb078222d2017c63504d5007e0628856800f001c00f84c5060a30b200fc061000e011417d80d5010601fc0218343003e07fc3f680011442082200fc01f000222dc20f804d081e104c5d58a7908da019200fc41f0c11001e22783610922010c0178085095a0d7c24e807d1322180c2e58051000e007c151805c800f00fc00385fc810b113c1af89910b7100be08482dd008a00ba041c44f060e0d8424884e7095a0d7c1b0849d0cad01fe2278553008a071a030c0430709011613685c8805f18d42278533002a09ac45b8045002a010c227895b08e215342db8169073e0ef4017404380fe03944f5849d00c2042427384ad0c0601f432b827301ee010a040c2170bf60d7a030c1090c6900c6030803080c7018c18c8603025d01f602a807c80ff12444f5407d89ce064a03bc1ab051d0036006811880d70034126405b82e21b6201cc50100472284038805b0046114444f889905c6068426284d71112009443c81ea80472284038805b113e00e414e89e50c960fc40118899005a216c3f280f1113500e626284d7068630b41b6887b113200b4444803900d630e4338405b80d208f422785330c6a22dc40a826b00b6232a03ac86b1136216c41882e30fca07941064071802a01a60a6810880cb01940ea81e11751019612e8bbe80c3078c1e2808e80b306e4432403197aa104c5e2402f84e603b4017803080971ea404a883a802f06044dd88b6801b003400b82b30029005e025800d0d22029c36284b7002e0192025c017001a01f4034806100b2005c006804b001a020437e81570e0d01a602c800d010219ac0ab866c80cb000426840598cca1a440068059096e029c08b8065000201c2032c00d0d22045c00b81ab00d2000437484cf06f61c0202cc05900c901c6042807f095a113c138897f087a2b72032c0170d22003403e80a70d9a1b14030c5c9090a1aa202cc00d002e012e000873e802f1a4400b807d0531005e345860f0b220204041827c801b1ad400680590ca21a4402b861902ee14bc620400d8d6a0164006803f0d22003404080830d1609f42c8859b056a0adc00b82470cfe05ec32140178cda30ec31f400d801a005c03b807f010a020c1db8ad2802f005c025800d095601fc041806512c60b040308071098a03442f94071855a0b02030c061002e16cc154406580c2005c0258b430b661cbc00b804b164901860b8804b07a9005e00b804b1949005e006807f010a020c569828700ed00360068099002e0ef449e4017801a026404080850106005c03085f9042a32945a4406186861a5c34e8081010a138c30384a70a76182a00bc6a7002e00340d28081010a020c65288871691005e00b807d01c6017615280b6802f003404c829508a20d7400b805d00ca01d403084450892)) (q (ReplayFast.packedGroup 5 0x1bc0198021032202f400380190ab2276c0218603093a00f4013831b0366008c032801b006500661758032800f00cc01080bd05e2159c07240018006019c44e806905c601bc0008bdf000e01bc217806b08ae027c02a4017806a005c00c4031802a00140184033804a000c026834315ea167c20f80ba806300c400cc319003100c60668319025d006e1718025003612e2017c08d003100ae1e683c5009d004e00984df00060132009c00b008200c401281770b3e1ef42cd801280530e1c1664023870e04ca00cc3a10045005e0968022802b0eec011401392960052007c89d00c9002e0018072800f00041f2806d01fa06fa001c0070016000c0e5400b854a0a8c05b800f0016018426283091859003e009828d0251002e14e8257003200ac07081af001a0182003c007098a0be400b8268800f002c00780068017000c037800117be1124005806d0052005402b805909ca08d2005c0010892000c03783e5004a005402c83b1085e0a22001c0030f66016c14f400388ca000c37780ab001500a6273834306ba018a005c029005600640d78021011a021c04580890006119427386050c72002c02882cb02220c1407381b48053000c02d81ab005e1a1c03680b7054608fc11d868916ee0b8c01981e50089000e36c858b08ca01dc26484d7001a103404580190052021c0468021130a03bc4bc899b15f62c1c5878b010006080c0c3804680ef01842c586d880370c341888023083a006a03acbdf00e101ce0078bdf05c600042218071809a009425d83b10da1000600088b080970004025406f800222da036c00105b501ae000829a80d3000425e4067800230ca032c00112c9018e000865c80c3000435b405d8002221202cc00110e9015e000886480ab000440e405180021a02027c0011251013600088be808b00043fd4041800220ea019c0010fb100c600087a8802b00043f640118002280a002c33d0045000600a8005008a001400080410022264405e4011800a0004020807105d60054019864b0022008c1d689db006200dc01e80a5159613dc0d9403785d6276c02a82b8806700cc002800100820bac00a8071099a0a2c01b806f132615c428a84cb01d6077a01bc01505160014000804105d6113c4ed81910172009a019c005133a00060028015008a0b8c2708343000204840388855068600da018c877096a212c01940278c0612441f7803d054213f405a400580e200140f988b2800b0b8c2228005000207cc2988230800b01dc03884cd03e600540028031002a00141a181f30c4200040fc81c1004e0402021c57100450016002835c8037054c2b84005800a13c414982550446) (q (ReplayFast.packedGroup 4 0x94007800106860024006810d111d0036007800106da017c00b875d09be003431d40098026000c012800f00020d0c01682b10bba16ec1a680db1291000e01283c900060042003c0070011000e00a8003021a22e200bc00311910056001886680270c24007400983960022003c007003d00061c18000801b000400684491185004600187ee801f136c000400b84d2001e000802d004a001c001800d1166002c42f8011007e0122003c00105c611140168025000e0d0c00e836d094e003c00188950792004401c879d10b200fc1998868802300040128007068600741b68053138d003e1718001003a0db41708337088a138400383430a7d002e0168025000e22343d181750076217a003c00107060072002c6870003002c000805d001e004c0198015000a004400389eb01ca0fbc1f6803d0a12005c0184013801e00cc00a8005002202f40034011811200ba007c065000e00cc0078021017a004c001800700560b94026804b002225b405089f68023000c015806f12220b8a007c003006601341e68061000e02f41728a230025001e008800300e90006001800117be003c0384001800226740194001913a000401980070032264401b4019800203940194007800200cc001800705d600cc22782e900860b8c014802b05ca0c445f14007889e) (ReplayFast.packedGroup 1 0xb13ca00140038003004a003c000834300121f74007836d005a05ec1ef85db17ea159400840098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20045 : (runProg 6 (evenMask 217) (s20045,get4 s20045 0) p20045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h76 h80 h84 h90 h91 h95 h100 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s20045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5121 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1079,Z6524,Z1079,Z1079⟩,Z2605,Z3830⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5347 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 Z1475 95),Z6818,(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R u57 Z2945 57),Z4248⟩,⟨⟨Z548,(R Z5779 u117 117),Z548,Z548⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7116 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3211,(R Z4651 u112 112)⟩,⟨⟨Z783,Z6172,Z783,Z783⟩,⟨Z2261,(R Z7520 u116 116),Z2261,Z2261⟩,Z3547,(R Z4903 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5179 u84 84) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R Z6695 u116 116),Z1127,Z1127⟩,(R Z2660 u116 116),Z3875⟩,⟨⟨(R Z298 u102 102),(R (R Z5396 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u95 Z1589 95),Z6882,(R u95 Z1589 95),(R u95 Z1589 95)⟩,(R u121 Z2963 121),(R (R (R Z4286 u26 26) u90 90) u112 112)⟩,⟨⟨Z629,(R Z5842 u112 112),Z629,Z629⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z7217 u28 28),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,Z3328,(R Z4734 u76 76)⟩,⟨⟨Z877,Z6244,Z877,Z877⟩,⟨Z2346,(R Z7596 u28 28),Z2346,Z2346⟩,Z3619,(R (R (R Z4945 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5270 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),Z6751,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2772,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u7 Z340 7),(R (R Z5466 u91 91) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,Z6913,Z1659,Z1659⟩,(R u57 Z3033 57),(R Z4332 u91 91)⟩,⟨⟨Z663,Z5964,Z663,Z663⟩,⟨(R u121 Z2119 121),Z7291,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388,(R Z4771 u76 76)⟩,⟨⟨Z942,(R Z6325 u80 80),Z942,Z942⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7744 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3713,(R Z5041 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1362 u28 28) u31 31),Z6793,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R Z2850 u56 56),(R Z4124 u84 84)⟩,⟨⟨Z455,(R Z5573 u117 117),Z455,Z455⟩,⟨(R u38 Z1729 38),(R Z7043 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 (R u57 Z3129 57) 62),Z4420⟩,⟨⟨(R u7 Z714 7),Z6052,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2188,(R Z7471 u80 80),Z2188,Z2188⟩,Z3471,(R Z4836 u76 76)⟩,⟨⟨Z989,(R Z6410 u28 28),Z989,Z989⟩,⟨(R (R Z2480 u40 40) u64 64),Z7831,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3762,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5152 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1101 u30 30),(R Z6547 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2611,Z3839⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5374 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1498,Z6835,Z1498,Z1498⟩,(R u121 Z2949 121),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨Z555,(R Z5818 u112 112),Z555,Z555⟩,⟨(R u104 (R u100 Z1862 100) 104),Z7167,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R (R Z3234 u31 31) u64 64),(R Z4672 u112 112)⟩,⟨⟨(R u1 Z823 1),Z6188,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2310,(R Z7562 u116 116),Z2310,Z2310⟩,Z3574,(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5192 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),Z6717,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2664 u116 116),Z3879⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5401 u26 26) u90 90) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 (R Z1601 u91 91) 95),Z6887,(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z637,(R Z5852 u112 112),Z637,Z637⟩,⟨(R u7 Z1990 7),Z7244,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6264,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z7628 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3645,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5292 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1203,Z6757,Z1203,Z1203⟩,(R u62 (R u38 Z2789 38) 62),(R Z3995 u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5472 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R (R Z6936 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3055 121),(R (R Z4356 u91 91) u117 117)⟩,⟨⟨Z687,Z5980,Z687,Z687⟩,⟨Z2151,Z7337,Z2151,Z2151⟩,Z3422,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z6348 u80 80),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u43 Z2407 43),(R Z7753 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3719,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5330 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6799,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u120 Z2860 120),(R (R Z4132 u84 84) u91 91)⟩,⟨⟨Z484,(R Z5636 u112 112),Z484,Z484⟩,⟨Z1746,Z7062,Z1746,Z1746⟩,(R u126 (R u121 Z3156 121) 126),Z4567⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z6064 u28 28),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u43 Z2207 43),(R (R Z7484 u80 80) u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3500,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1044,Z6440,Z1044,Z1044⟩,(R u57 Z2518 57),Z3778,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5167 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,(R Z6560 u28 28),Z1107,Z1107⟩,Z2620,Z3860⟩,⟨⟨(R u38 Z265 38),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u126 Z1541 126),(R (R Z6846 u28 28) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2955 121),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z564,(R Z5828 u117 117),Z564,Z564⟩,⟨(R u38 Z1879 38),Z7175,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R Z3258 u128 128),(R Z4696 u117 117)⟩,⟨⟨(R u65 Z845 65),Z6208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2320,Z7584,Z2320,Z2320⟩,Z3591,(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5200 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z6731,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2675,Z3883⟩,⟨⟨(R u71 Z327 71),(R (R Z5406 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z6891 u28 28),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,(R u57 Z3019 57),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z647,(R Z5858 u117 117),Z647,Z647⟩,⟨(R u7 Z1996 7),Z7268,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6288 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7641 u116 116),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3671,Z4989⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5303 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1212 120),Z6763,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z5492 u91 91) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),(R Z6961 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3093 u28 28) u64 64),Z4384⟩,⟨⟨(R Z700 u80 80),Z6008,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z2164,(R Z7420 u80 80),Z2164,Z2164⟩,Z3439,(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112)⟩,⟨⟨Z973,(R Z6364 u28 28),Z973,Z973⟩,⟨Z2443,(R (R Z7764 u28 28) u116 116),Z2443,Z2443⟩,Z3737,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z5335 u26 26) u90 90),Z162,Z162⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6807,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4171 u84 84)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5764 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1763 u102 102),(R Z7076 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 Z3197 126),Z4587⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z6100,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u43 Z2245 43),Z7494,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3506,(R Z4882 u76 76)⟩,⟨⟨Z1054,(R Z6456 u28 28),Z1054,Z1054⟩,(R u121 Z2547 121),Z3789,(R (R (R Z5095 u84 84) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5172 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,Z6652,Z1123,Z1123⟩,Z2639,Z3866⟩,⟨⟨(R Z294 u72 72),(R (R Z5391 u26 26) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u95 Z1581 95),Z6866,(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R u121 Z2959 121),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z615,Z5837,Z615,Z615⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z7202,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,Z3322,(R Z4718 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z6228 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2336,(R Z7591 u28 28),Z2336,Z2336⟩,Z3613,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),Z6744,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2740,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨(R u7 Z335 7),(R (R Z5411 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6897,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3029 57),(R (R Z4310 u26 26) u90 90)⟩,⟨⟨Z653,(R Z5871 u117 117),Z653,Z653⟩,⟨(R u57 Z2089 57),Z7280,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z926,(R Z6304 u80 80),Z926,Z926⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7685 u116 116),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3707,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z6782 u80 80),Z1235,Z1235⟩,Z2837,Z4104⟩,⟨⟨Z436,Z5561,Z436,Z436⟩,⟨(R u65 Z1701 65),(R Z6998 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z3119 u116 116) u128 128),Z4404⟩,⟨⟨(R Z704 u80 80),Z6028,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z2183,(R (R Z7449 u28 28) u80 80),Z2183,Z2183⟩,Z3446,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z980,(R Z6396 u116 116),Z980,Z980⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R Z7768 u28 28) u116 116),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3756,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5342 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6814,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,(R u57 Z2940 57),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5772 u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7091,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u126 Z3207 126),(R Z4635 u117 117)⟩,⟨⟨Z776,Z6124,Z776,Z776⟩,⟨(R u43 Z2252 43),(R Z7510 u116 116),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3522,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R Z1074 u117 117),(R Z6488 u116 116),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2581,Z3806,(R (R Z5111 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5122 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R Z6528 u116 116),Z1082,Z1082⟩,(R Z2607 u116 116),Z3833⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 Z1484 95),Z6822,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u57 Z2946 57),(R (R (R Z4254 u26 26) u90 90) u91 91)⟩,⟨⟨Z550,Z5782,Z550,Z550⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7133 u28 28),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3228,(R Z4667 u112 112)⟩,⟨⟨Z811,(R Z6176 u80 80),Z811,Z811⟩,⟨(R u100 Z2282 100),(R Z7527 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3548,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5182 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z6701 u116 116),Z1128,Z1128⟩,(R Z2661 u116 116),Z3876⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5397 u26 26) u90 90) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 Z1594 95),Z6884,(R u95 Z1594 95),(R u95 Z1594 95)⟩,(R u121 Z2964 121),(R (R (R Z4287 u26 26) u90 90) u112 112)⟩,⟨⟨Z631,(R Z5845 u112 112),Z631,Z631⟩,⟨(R (R u38 Z1948 38) u40 40),Z7223,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,Z3333,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z885 u26 26),Z6248,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2347,Z7614,Z2347,Z2347⟩,Z3620,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5273 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6752,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u62 Z2777 62),(R Z3983 u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z5467 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1663 1),Z6920,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 (R u43 Z3034 43) 57),(R Z4340 u91 91)⟩,⟨⟨Z674,Z5968,Z674,Z674⟩,⟨(R u121 Z2126 121),(R Z7295 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390,(R Z4776 u76 76)⟩,⟨⟨Z943,(R Z6328 u80 80),Z943,Z943⟩,⟨Z2401,(R Z7750 u28 28),Z2401,Z2401⟩,Z3715,Z5049⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5323 u26 26) u90 90) u91 91) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6794,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2851,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z461 u26 26),(R Z5577 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1736 u36 36),Z7049,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u62 (R u57 Z3130 57) 62),Z4559⟩,⟨⟨(R u7 Z716 7),Z6056,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 Z2194 43),(R Z7476 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3472,(R Z4837 u76 76)⟩,⟨⟨Z1023,(R Z6412 u28 28),Z1023,Z1023⟩,⟨Z2507,(R Z7840 u116 116),Z2507,Z2507⟩,Z3763,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5155 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R Z6548 u28 28),Z1103,Z1103⟩,(R Z2612 u116 116),Z3854⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5375 u26 26) u90 90) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1530 126),(R Z6837 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2950 121),(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z557,(R (R Z5819 u112 112) u117 117),Z557,Z557⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7170 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z3254,(R Z4679 u117 117)⟩,⟨⟨(R u1 Z830 1),Z6192,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2316,(R Z7568 u28 28),Z2316,Z2316⟩,Z3575,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z6719,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2665,Z3880⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5402 u26 26) u90 90) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R Z1602 u91 91) 95),Z6888,(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z641,(R Z5853 u117 117),Z641,Z641⟩,⟨(R u7 Z1992 7),(R Z7253 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,(R Z4749 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6268,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7629,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3649,(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5294 u112 112) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1205 u56 56),Z6758,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u62 Z2790 62),(R Z4012 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5486 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1677 1),(R Z6940 u80 80),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z3069 u91 91) u107 107),(R Z4364 u91 91)⟩,⟨⟨Z695,Z5984,Z695,Z695⟩,⟨Z2157,(R Z7358 u28 28),Z2157,Z2157⟩,Z3425,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6352,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u43 Z2408 43),(R Z7755 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3724,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5332 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6802,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R (R Z2877 u103 103) u117 117),(R Z4159 u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5637 u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1752 100),(R Z7069 u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4575 u117 117)⟩,⟨⟨(R u71 Z746 71),Z6080,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u43 Z2212 43),(R (R Z7486 u80 80) u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3501,(R Z4866 u76 76)⟩,⟨⟨Z1046,(R Z6444 u116 116),Z1046,Z1046⟩,(R u121 Z2535 121),Z3780,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5168 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z6568 u28 28),Z1108,Z1108⟩,Z2623,Z3861⟩,⟨⟨(R u38 Z266 38),(R (R Z5380 u26 26) u90 90),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u126 Z1542 126),Z6856,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2956 121),(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R Z569 u28 28),Z5830,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1885,(R (R Z7192 u28 28) u80 80),Z1885,Z1885⟩,Z3318,Z4704⟩,⟨⟨(R u65 Z847 65),Z6212,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2326,(R Z7586 u116 116),Z2326,Z2326⟩,Z3593,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5201 u26 26) u90 90) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z6733 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2681,Z3884⟩,⟨⟨(R u71 Z328 71),(R (R Z5407 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1606,Z6893,Z1606,Z1606⟩,(R u57 Z3020 57),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z650,(R Z5859 u117 117),Z650,Z650⟩,⟨(R u7 Z1997 7),Z7274,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z917,Z6292,Z917,Z917⟩,⟨(R u62 Z2364 62),(R Z7646 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3674,Z4990⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5308 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1217 120),Z6768,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u126 Z2816 126),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z5494 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1695 65),Z6976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3094 u28 28) u64 64),Z4391⟩,⟨⟨(R Z701 u80 80),Z6016,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z2175,(R (R Z7434 u28 28) u80 80),Z2175,Z2175⟩,Z3441,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z974,Z6376,Z974,Z974⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7765 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3738,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6808 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 Z2936 57),(R Z4172 u84 84)⟩,⟨⟨(R u43 Z503 43),(R Z5768 u112 112),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1765,(R Z7078 u80 80),Z1765,Z1765⟩,(R u126 Z3198 126),(R Z4623 u112 112)⟩,⟨⟨Z770,(R Z6112 u80 80),Z770,Z770⟩,⟨(R u43 Z2246 43),Z7497,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3517,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨Z1070,Z6468,Z1070,Z1070⟩,(R u121 Z2548 121),Z3794,(R Z5107 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5173 u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,Z6661,Z1124,Z1124⟩,Z2652,Z3868⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5392 u26 26) u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u95 Z1582 95),Z6868,(R u95 Z1582 95),(R u95 Z1582 95)⟩,(R u121 Z2960 121),(R (R Z4282 u26 26) u90 90)⟩,⟨⟨Z621,(R Z5838 u112 112),Z621,Z621⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z7204,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,Z3323,(R Z4719 u117 117)⟩,⟨⟨(R u65 Z856 65),Z6232,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2342,(R Z7593 u28 28),Z2342,Z2342⟩,Z3615,(R (R (R Z4937 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5206 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6745,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,Z2741,(R Z3976 u76 76)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1634 95),Z6898,(R u95 Z1634 95),(R u95 Z1634 95)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z654,Z5886,Z654,Z654⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7287,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3384,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z938,(R Z6308 u80 80),Z938,Z938⟩,⟨(R u126 Z2380 126),(R Z7693 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708,Z5035⟩⟩,⟨⟨⟨Z87,(R (R (R Z5319 u26 26) u90 90) u91 91),Z87,Z87⟩,⟨(R u57 Z1248 57),(R (R Z6783 u28 28) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2839,(R Z4108 u117 117)⟩,⟨⟨Z440,(R Z5562 u117 117),Z440,Z440⟩,⟨(R u65 Z1703 65),Z7024,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3123 u116 116) u128 128),(R Z4408 u117 117)⟩,⟨⟨Z705,Z6036,Z705,Z705⟩,⟨Z2185,(R (R Z7450 u28 28) u80 80),Z2185,Z2185⟩,Z3454,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨Z982,Z6400,Z982,Z982⟩,⟨(R (R Z2453 u103 103) u107 107),Z7827,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3758,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5344 u26 26) u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6815,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u57 Z2941 57),Z4200⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5774,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7093 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u126 Z3208 126),Z4644⟩,⟨⟨Z777,Z6148,Z777,Z777⟩,⟨Z2254,(R Z7512 u28 28),Z2254,Z2254⟩,Z3525,(R Z4889 u76 76)⟩,⟨⟨(R Z1075 u117 117),Z6492,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2582,Z3823,(R Z5113 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5150 u84 84) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6532,Z1088,Z1088⟩,(R Z2608 u116 116),Z3835⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5350 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 Z1485 95),(R Z6829 u28 28),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u57 Z2947 57),(R (R (R Z4255 u26 26) u90 90) u91 91)⟩,⟨⟨Z551,(R Z5784 u117 117),Z551,Z551⟩,⟨(R u104 (R u100 Z1855 100) 104),Z7160,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R Z3232 u64 64),(R Z4668 u112 112)⟩,⟨⟨(R u1 Z814 1),Z6180,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z7529 u28 28) u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3550,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5186 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z6708,Z1129,Z1129⟩,(R Z2662 u116 116),Z3877⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5398 u26 26) u90 90) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 Z1595 95),Z6885,(R u95 Z1595 95),(R u95 Z1595 95)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4288 u26 26) u90 90) u112 112)⟩,⟨⟨Z632,(R Z5846 u112 112),Z632,Z632⟩,⟨(R u38 Z1949 38),Z7224,(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z3337,(R Z4743 u76 76)⟩,⟨⟨Z897,Z6252,Z897,Z897⟩,⟨Z2348,Z7615,Z2348,Z2348⟩,Z3633,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5287,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z6753,Z1182,Z1182⟩,(R u62 (R u38 Z2780 38) 62),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z5468 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z6926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z3045 121),(R Z4347 u91 91)⟩,⟨⟨(R Z676 u30 30),(R Z5972 u80 80),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u121 Z2128 121),(R Z7301 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z6340 u80 80),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u43 Z2402 43),(R Z7751 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3716,Z5050⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5325 u26 26) u90 90) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6795,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u120 Z2856 120),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z462,(R Z5610 u112 112),Z462,Z462⟩,⟨(R u100 Z1740 100),Z7050,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 (R u57 Z3131 57) 62),Z4560⟩,⟨⟨(R u7 Z720 7),Z6060,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u43 Z2196 43),(R (R Z7477 u80 80) u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3491,(R Z4862 u76 76)⟩,⟨⟨Z1032,Z6424,Z1032,Z1032⟩,⟨(R u57 Z2509 57),(R Z7849 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5156 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R Z6554 u28 28),Z1105,Z1105⟩,Z2613,Z3858⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5376 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1535 126),(R Z6844 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2952 121),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z559,(R Z5821 u112 112),Z559,Z559⟩,⟨Z1871,Z7171,Z1871,Z1871⟩,(R u95 Z3256 95),(R Z4680 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z6195 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2318,(R Z7578 u28 28),Z2318,Z2318⟩,Z3579,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5194 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z6720,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2668,Z3881⟩,⟨⟨(R u71 Z324 71),(R (R Z5403 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 Z1603 95),Z6889,(R u95 Z1603 95),(R u95 Z1603 95)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z644,Z5855,Z644,Z644⟩,⟨(R u7 Z1993 7),(R Z7254 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352,(R Z4750 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6272,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z7630 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3651,Z4985⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5299 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1206 u56 56),Z6760,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 (R u38 Z2792 38) 62),(R Z4032 u76 76)⟩,⟨⟨(R u65 Z418 65),(R (R Z5488 u91 91) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1678 1),(R (R Z6944 u80 80) u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z3071,(R Z4367 u91 91)⟩,⟨⟨Z696,Z5988,Z696,Z696⟩,⟨Z2159,(R Z7359 u28 28),Z2159,Z2159⟩,Z3427,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z969 u91 91),Z6356,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u43 Z2413 43),(R Z7756 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3733,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5333 u26 26) u90 90) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6804 u116 116),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4163 u84 84) u112 112)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5638,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1754 100),(R Z7070 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u62 Z3181 62),(R Z4576 u117 117)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6089,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z2242,Z7490,Z2242,Z2242⟩,Z3503,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z1047,Z6448,Z1047,Z1047⟩,(R u121 Z2541 121),Z3782,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5170 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,Z6632,Z1112,Z1112⟩,Z2632,Z3863⟩,⟨⟨(R u38 Z267 38),(R (R Z5381 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u126 Z1546 126),Z6863,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2957 121),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z599,Z5831,Z599,Z599⟩,⟨Z1897,(R Z7198 u80 80),Z1897,Z1897⟩,Z3320,(R Z4714 u117 117)⟩,⟨⟨(R u65 Z849 65),Z6220,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2330,(R Z7589 u28 28),Z2330,Z2330⟩,Z3595,Z4924⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5202 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),Z6735,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2687 u36 36) u56 56),Z3885⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6894,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z651,(R Z5865 u117 117),Z651,Z651⟩,⟨Z2083,Z7275,Z2083,Z2083⟩,Z3373,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z919,(R Z6296 u80 80),Z919,Z919⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7648 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3675,(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5309 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1223 120),Z6772,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2825,Z4084⟩,⟨⟨(R u65 Z430 65),(R Z5498 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),(R Z6980 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3097 u28 28) u64 64),Z4392⟩,⟨⟨(R Z702 u80 80),Z6020,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z2177,(R Z7440 u80 80),Z2177,Z2177⟩,Z3443,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z976,Z6380,Z976,Z976⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R Z7766 u28 28) u116 116),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3739,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5338 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1447,Z6811,Z1447,Z1447⟩,(R u57 Z2938 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z514,(R Z5769 u112 112),Z514,Z514⟩,⟨(R Z1788 u36 36),(R Z7079 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z3199 126),(R Z4624 u112 112)⟩,⟨⟨Z771,Z6116,Z771,Z771⟩,⟨(R u43 Z2248 43),(R Z7499 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3519,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨(R Z1072 u117 117),Z6472,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2560,Z3801,(R Z5109 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5176 u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,Z6664,Z1125,Z1125⟩,Z2657,Z3873⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u95 Z1583 95),Z6878,(R u95 Z1583 95),(R u95 Z1583 95)⟩,(R u121 Z2961 121),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z626,(R (R Z5839 u112 112) u117 117),Z626,Z626⟩,⟨(R (R Z1923 u103 103) u117 117),Z7215,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3324,Z4732⟩,⟨⟨Z859,(R Z6236 u80 80),Z859,Z859⟩,⟨Z2344,(R Z7594 u28 28),Z2344,Z2344⟩,Z3616,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5207 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R Z6749 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2743,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1637 95),(R Z6899 u116 116),(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R u57 Z3031 57),(R (R Z4312 u26 26) u90 90)⟩,⟨⟨Z656,Z5956,Z656,Z656⟩,⟨(R u121 Z2115 121),(R Z7288 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z940,(R (R Z6312 u28 28) u80 80),Z940,Z940⟩,⟨(R u126 Z2384 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3710,(R Z5037 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5320 u26 26) u90 90) u91 91) u112 112),Z88,Z88⟩,⟨(R u121 Z1279 121),(R Z6789 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2840,(R Z4121 u84 84)⟩,⟨⟨Z444,(R Z5566 u112 112),Z444,Z444⟩,⟨(R u65 Z1704 65),(R Z7025 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3124,Z4416⟩,⟨⟨(R u7 Z707 7),(R Z6044 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2186,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2186,Z2186⟩,Z3456,(R (R Z4803 u76 76) u91 91)⟩,⟨⟨Z983,Z6404,Z983,Z983⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7828 u116 116),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3759,(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5345 u26 26) u90 90) u112 112),Z194,Z194⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z6816 u116 116),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,(R u57 Z2942 57),Z4224⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5775 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1846 100),(R Z7097 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z3209 126),Z4647⟩,⟨⟨Z779,Z6160,Z779,Z779⟩,⟨Z2255,Z7515,Z2255,Z2255⟩,Z3534,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z1076,Z6508,Z1076,Z1076⟩,Z2585,Z3824,(R Z5114 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5151 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u30 30),(R Z6544 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2610 u116 116),Z3837⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5351 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 Z1487 95),Z6832,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u57 Z2948 57),(R (R (R Z4256 u26 26) u90 90) u91 91)⟩,⟨⟨Z553,(R Z5817 u112 112),Z553,Z553⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7161 u116 116),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R (R Z3233 u31 31) u64 64),(R Z4671 u112 112)⟩,⟨⟨(R u1 Z817 1),Z6184,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2295,Z7561,Z2295,Z2295⟩,Z3572,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5189 u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),Z6713,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2663 u116 116),Z3878⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R Z1600 u91 91) 95),(R Z6886 u80 80),(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z635,(R (R Z5849 u112 112) u117 117),Z635,Z635⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z7225 u116 116),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,Z3339,(R Z4746 u76 76)⟩,⟨⟨Z909,(R Z6256 u28 28),Z909,Z909⟩,⟨(R u62 Z2351 62),Z7627,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3642,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5288 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R Z6754 u28 28),Z1193,Z1193⟩,(R u62 Z2781 62),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z392 1),(R (R Z5469 u91 91) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1669 1),(R Z6934 u80 80),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u121 Z3046 121),(R Z4352 u91 91)⟩,⟨⟨Z685,Z5976,Z685,Z685⟩,⟨Z2136,(R Z7322 u28 28),Z2136,Z2136⟩,Z3415,(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91)⟩,⟨⟨(R Z966 u84 84),(R (R Z6344 u80 80) u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2404,(R (R Z7752 u28 28) u116 116),Z2404,Z2404⟩,Z3718,(R Z5053 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5326 u26 26) u90 90) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6796 u28 28),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u120 Z2858 120),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z473,(R Z5613 u117 117),Z473,Z473⟩,⟨(R u100 Z1741 100),Z7056,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4564 u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z6063 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u43 Z2198 43),(R Z7483 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3498,(R Z4863 u76 76)⟩,⟨⟨Z1038,Z6428,Z1038,Z1038⟩,⟨(R u57 Z2512 57),(R Z7852 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776,(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5166 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,(R Z6556 u28 28),Z1106,Z1106⟩,Z2619,Z3859⟩,⟨⟨Z247,(R (R Z5377 u26 26) u90 90),Z247,Z247⟩,⟨(R u126 Z1536 126),(R Z6845 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2954 121),(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z561,Z5827,Z561,Z561⟩,⟨(R u38 Z1873 38),(R Z7172 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u95 Z3257 95),Z4688⟩,⟨⟨(R u65 Z843 65),(R Z6196 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2319,Z7581,Z2319,Z2319⟩,Z3589,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5198 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z6724,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2670,Z3882⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R Z1604 u91 91) 95),Z6890,(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z646,Z5856,Z646,Z646⟩,⟨(R u7 Z1995 7),(R (R Z7255 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R Z915 u90 90),Z6284,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u62 Z2360 62),Z7631,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3663,Z4986⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5301,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1207 u56 56),Z6761,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u65 Z422 65),(R (R Z5489 u91 91) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),(R Z6957 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z3092 u64 64),Z4383⟩,⟨⟨(R Z699 u80 80),(R Z5992 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z2162,(R (R Z7413 u28 28) u80 80),Z2162,Z2162⟩,Z3428,(R (R (R Z4791 u26 26) u76 76) u90 90)⟩,⟨⟨Z971,Z6360,Z971,Z971⟩,⟨Z2417,(R Z7763 u28 28),Z2417,Z2417⟩,Z3735,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5334 u26 26) u90 90),Z141,Z141⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z6806,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R u120 (R u104 Z2920 104) 120),(R Z4168 u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5761 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1758,(R (R Z7072 u28 28) u80 80),Z1758,Z1758⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4584⟩,⟨⟨(R u71 Z749 71),Z6092,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z2243 43),(R Z7491 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3505,(R Z4881 u76 76)⟩,⟨⟨Z1051,Z6452,Z1051,Z1051⟩,(R u121 Z2542 121),Z3787,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5171 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6644,Z1114,Z1114⟩,Z2635,Z3864⟩,⟨⟨Z268,(R (R (R Z5390 u26 26) u90 90) u112 112),Z268,Z268⟩,⟨(R Z1547 u90 90),Z6865,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2958 121),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z609,(R Z5834 u117 117),Z609,Z609⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z7199 u80 80),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3321,(R Z4716 u117 117)⟩,⟨⟨(R u65 Z851 65),Z6224,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2334,(R Z7590 u28 28),Z2334,Z2334⟩,Z3596,Z4929⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5203 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z6738 u28 28),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2735,Z3886⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5410 u26 26) u90 90),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6895,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u57 Z3022 57),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z652,Z5868,Z652,Z652⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7279,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3375,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z922,(R Z6300 u80 80),Z922,Z922⟩,⟨(R u62 Z2367 62),(R (R Z7650 u28 28) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3677,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5314 u26 26) u90 90) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z6780 u80 80),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,Z2836,Z4092⟩,⟨⟨(R u65 Z431 65),(R Z5501 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),(R Z6990 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z3118 u116 116) u128 128),(R Z4396 u112 112)⟩,⟨⟨Z703,(R Z6024 u116 116),Z703,Z703⟩,⟨Z2180,(R (R Z7445 u28 28) u80 80),Z2180,Z2180⟩,Z3445,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z977,Z6392,Z977,Z977⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7767 u28 28),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3741,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5339 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1464,Z6812,Z1464,Z1464⟩,(R u57 Z2939 57),(R Z4184 u84 84)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5770 u112 112) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1794 100),(R (R Z7080 u80 80) u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 Z3204 126),Z4627⟩,⟨⟨Z774,Z6120,Z774,Z774⟩,⟨(R u43 Z2249 43),(R Z7502 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3521,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R Z1073 u117 117),Z6484,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2576,Z3803,(R Z5110 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5177 u84 84) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,Z6672,Z1126,Z1126⟩,Z2658,Z3874⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5395 u26 26) u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u95 Z1588 95),(R Z6879 u116 116),(R u95 Z1588 95),(R u95 Z1588 95)⟩,(R u121 Z2962 121),(R (R Z4284 u26 26) u90 90)⟩,⟨⟨Z628,(R Z5841 u112 112),Z628,Z628⟩,⟨(R u38 Z1931 38),Z7216,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3326,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z864,Z6240,Z864,Z864⟩,⟨Z2345,(R (R Z7595 u28 28) u116 116),Z2345,Z2345⟩,Z3618,(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5240 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6750,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2744,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u7 Z339 7),(R (R Z5417 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6900,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 (R u43 Z3032 43) 57),(R Z4316 u91 91)⟩,⟨⟨Z657,Z5960,Z657,Z657⟩,⟨(R u121 Z2117 121),(R Z7290 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386,(R Z4770 u76 76)⟩,⟨⟨Z941,(R Z6324 u80 80),Z941,Z941⟩,⟨(R u126 Z2393 126),(R Z7728 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712,(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5321 u26 26) u90 90) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6790 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2848 u56 56),(R Z4123 u84 84)⟩,⟨⟨Z453,Z5572,Z453,Z453⟩,⟨Z1712,(R Z7038 u80 80),Z1712,Z1712⟩,(R u62 (R u57 Z3125 57) 62),Z4419⟩,⟨⟨(R u7 Z710 7),Z6048,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2187,(R (R Z7466 u80 80) u116 116),Z2187,Z2187⟩,Z3469,(R Z4833 u76 76)⟩,⟨⟨Z986,Z6408,Z986,Z986⟩,⟨(R Z2477 u64 64),(R Z7830 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3760,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5346 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1472 u30 30),Z6817,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2943 57),(R Z4227 u112 112)⟩,⟨⟨Z547,Z5777,Z547,Z547⟩,⟨(R u100 Z1848 100),Z7104,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R u126 Z3210 126) u128 128),Z4648⟩,⟨⟨Z780,Z6168,Z780,Z780⟩,⟨Z2258,Z7518,Z2258,Z2258⟩,Z3545,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨Z1077,Z6512,Z1077,Z1077⟩,Z2596,Z3825,(R (R Z5120 u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20045 ok20045)
