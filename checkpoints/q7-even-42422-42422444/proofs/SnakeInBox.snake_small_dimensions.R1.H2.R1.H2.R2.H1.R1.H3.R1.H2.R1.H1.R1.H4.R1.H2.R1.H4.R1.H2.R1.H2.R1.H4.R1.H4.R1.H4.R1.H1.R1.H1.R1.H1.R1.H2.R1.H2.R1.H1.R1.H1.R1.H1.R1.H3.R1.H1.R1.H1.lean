import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 828755801064947750) (lf 90117)) (node (lf 1333122667058085924) (lf 14630551642) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12249124496039062568972) (lf 1116992771199893558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960527) (lf 134702523793446) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155211) (lf 14227767307) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 7822320292945868685340) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 981890280339488832) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 1130534363923857512) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 105560230330379) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719620923899950) (lf 1035937872303685672) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15101305051) (lf 1035951068054077536) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 1032232) (lf 12819095707) (lf 12819095707)) (node (lf 1892559) (lf 105561572507700) (lf 1892559) (lf 1892559)) (node (lf 15638257891) (lf 1130493676355878932) (lf 15638257891) (lf 15638257891)) (node (lf 3506485) (lf 8560226080294565445652) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1044936280029069354) (lf 1335435)) (node (lf 95668988559498) (lf 16644030584) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 954873077803057210) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 1130525563669954602) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112711552835717) (lf 1008892084880637963) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 981870489130188828) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 9150566955237920948296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9187586568371679461560) (lf 936823494652723208) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 116558232961156) (lf 1117012562409111563) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 1035951066443415592) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576329145255452750) (lf 137999045009434) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3293455) (lf 855785093665898508) (lf 3293455) (lf 3293455))) (node (node (lf 3422904355) (lf 16643981364) (lf 3422904355) (lf 3422904355)) (node (lf 15638012101) (lf 1117015860944044084) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1130514567211335702) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 1044939579503476798) (lf 9463472261)) (node (lf 130303739076749) (lf 85765799706652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827023) (lf 116556688949306) (lf 1827023) (lf 1827023)) (node (lf 811059) (lf 138004682637422) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 94564711235595) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 1008900880973791272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1035940071327170636) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105533) (lf 999895883427069960) (lf 2105533) (lf 2105533))) (node (node (lf 50031738707987) (lf 8456585227) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 94566456131628) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 1130496974085505032) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277083) (lf 7674539170375017906196) (lf 3277083) (lf 3277083))) (node (node (lf 55528894308389) (lf 15435874362) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906121) (lf 1008906378532044854) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 972862189759823898) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260747) (lf 111063023042592) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 1044957171689521246) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 954848888547131420) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 8265042170506912530496) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 1130534361105285182) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 100064887128118) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 126450682773544) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 116556689129556) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 8560289124092278980616) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 100064014286900) (lf 117111747289283) (lf 117111747289283)) (node (lf 106993846205060452603936802) (lf 137998104789004) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3309863) (lf 8560027921910960783380) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 13422592072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 8265060179407863906358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 138004682096672) (lf 1941613) (lf 1941613)) (node (lf 3211609) (lf 8191102056431446442020) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155655) (lf 3424613) (lf 855785095410728998) (lf 155655)) (node (lf 25841543503907) (lf 14630764634) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082829) (lf 100064014712886) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833871) (lf 1130514568285077542) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 819211) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 900805695837372444) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1008911878103760960) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 666607513789169672) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 954875276826345483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144030826654) (lf 1008918473160097832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 126450951569508) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 828747003226963980) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 11543543852) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 112156897542196) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1130507970007253012) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 828753600967917590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3441009) (lf 118759605272664) (lf 1597603)) (node (lf 1351104630041640972) (lf 1008892084880736284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 109959619084346) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 12349472891) (lf 974965) (lf 974965))) (node (node (lf 7527046280383705464964) (lf 3489988619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091763) (lf 9150593952646429409308) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 109959619313736) (lf 1827033) (lf 1827033)) (node (lf 1007707) (lf 828752500516749320) (lf 1007707) (lf 1007707))) (node (node (lf 1252030384766599174) (lf 1035951068926492768) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 141300197695665) (lf 126450683117608) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321423) (lf 138001460928574) (lf 15101321423) (lf 15101321423)) (node (lf 3227925) (lf 972878683977744396) (lf 3227925) (lf 3227925))) (node (node (lf 12013838499) (lf 116560447045686) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 8456536116) (lf 14027399305) (lf 14027399305)) (node (lf 66527500754985) (lf 1130531059885998102) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 747687700647411744) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 999906881764573252) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 85768618278940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223439) (lf 123152013983802) (lf 6510223439) (lf 6510223439)) (node (lf 2056437) (lf 138002266783818) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 3892740107) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 94566456066088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297288) (lf 1035940071595622476) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1941725) (lf 936849886690279432) (lf 1941725) (lf 1941725))) (node (node (lf 10404369013426299748362) (lf 10469408796) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1859779) (lf 918828888695078956) (lf 1859779) (lf 1859779)) (node (lf 123709890961617) (lf 1130507969201946632) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473693) (lf 855765297221861396) (lf 3473693) (lf 3473693))) (node (node (lf 94569074278532) (lf 109964048269376) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174317131) (lf 1116992771199549494) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093896) (lf 137999849668640) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490125) (lf 127555697704992) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152083120300038) (lf 10470121500) (lf 7969930296323065118788) (lf 9740205152083120300038)) (node (lf 16040452267) (lf 85769020981276) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 918839884214009920) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 1130522267282505802) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 116553870163979) (lf 14027202705) (lf 14027202705)) (node (lf 12953559197) (lf 918839882200645672) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844703002698) (lf 1008926170412744794) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 6051198665889813790732) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 12214255656) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 123151745237044) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930430972003) (lf 134701986709516) (lf 59930430972003) (lf 59930430972003)) (node (lf 3162411) (lf 101166882127892) (lf 3162411) (lf 3162411))) (node (node (lf 100617059360931) (lf 123158993305676) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 8043735279319965663286) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 138000521789476) (lf 7315742765) (lf 7315742765)) (node (lf 3391835) (lf 1071953479344177188) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 972878685722574886) (lf 548883)) (node (lf 90067113590792198824411146) (lf 136354475212896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 954868679756480570) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 134701986955306) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000833945388945089052676) (lf 16643981323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100067571941522) (lf 918820094346887196) (lf 100067571941522) (lf 100067571941522)) (node (lf 12544308436063486509076) (lf 1035933475868033088) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988130267224) (lf 7674512142180183867400) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10182836931262867980292) (lf 112157300195339) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864796144030826654) (lf 116554944118824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 8456585316) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 765688905285763084) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 12885426228) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259970569) (lf 1117009263874179124) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130488178931875862) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 765696601867157530) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1044939578966605886) (lf 1409359877)) (node (lf 1351139264859242508) (lf 85770363011100) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 7449862223) (lf 1035940071326974010) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 138001864065092) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 112155286634507) (lf 647185) (lf 647185)) (node (lf 105015777091735) (lf 85770363502620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827027) (lf 1117002666804592712) (lf 1827027) (lf 1827027)) (node (lf 208915397509228) (lf 828753600028393480) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1252030384766599174) (lf 9329000548) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1153027620231119024) (lf 126450951569448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926708908190) (lf 1130480481410842632) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 7969930265536739541004) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 12214845494) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 136347495776308) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258153) (lf 1130494776270176282) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 1044925280483049504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 1044946176573243466) (lf 13221666949)) (node (lf 3154468903) (lf 819740897981153308) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 7114358842) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 134705745166440) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 9328951348) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 136347495333928) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 1008922871475208276) (lf 15101272265) (lf 15101272265)) (node (lf 69826975227999) (lf 1071957875511640072) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8043492070650799079562) (lf 109961632350236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 1035922479409578028) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942040) (lf 1130525561388253192) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211553) (lf 999880487445200916) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 12885721152) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8265006136212335362102) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 104461456883744) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342673) (lf 972891874627551264) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13422895236) (lf 11543863340) (lf 8560262142076933308496) (lf 13422895236)) (node (lf 8781505959783715651750) (lf 7527136358968959959068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 8486457142587358347328) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 1130525566220091472) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 7114014727) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 105559827677224) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825607806998102042) (lf 1035947768177016922) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 828743704692031500) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 13690830888) (lf 121506572181645) (lf 121506572181645)) (node (lf 954873085387358340) (lf 8456192052) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076773038304280612) (lf 1130514566540247052) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309867) (lf 855785094202769428) (lf 3309867) (lf 3309867))) (node (node (lf 126455515504802) (lf 119860995244116) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928551710789) (lf 8265123229802647207990) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 1130517866685792292) (lf 7315693645) (lf 7315693645)) (node (lf 3539291) (lf 1044936279626416164) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 8560226090190170095654) (lf 1204357)) (node (lf 783720904639398026) (lf 16643981412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132676) (lf 1035933474257109050) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 1130511270018580522) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 85765799510027) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716796102272647188) (lf 9150539909450900865052) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510330671253) (lf 9150503904843137646664) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904835801273) (lf 738665108095631368) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 117108525670533) (lf 119856096378970) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028256) (lf 119853881704488) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 1117019159881777254) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 972854491231813644) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 15033172020) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 119855223881780) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1130496975025029142) (lf 1908841) (lf 1908841)) (node (lf 3162431) (lf 972862187813208090) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 1044949474571255888) (lf 2483134469)) (node (lf 103915728511141) (lf 774704904525938716) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 1008922871206674490) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 138003608895582) (lf 1007715) (lf 1007715))) (node (node (lf 9961593105863934033926) (lf 136348770959400) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 100617327796375) (lf 1116978477548781596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060246) (lf 981896877409255500) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056381) (lf 101166882029576) (lf 2056381) (lf 2056381))) (node (node (lf 100066162565266) (lf 9329164388) (lf 100066162565266) (lf 100066162565266)) (node (lf 5570650179) (lf 8456585256) (lf 5570650179) (lf 5570650179)) (node (lf 53332689952801) (lf 1130488177992351752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 693635708623208468) (lf 3326231) (lf 3326231))) (node (node (lf 29139809902627) (lf 14227767354) (lf 29139809902627) (lf 29139809902627)) (node (lf 128106595131529) (lf 900819985864540214) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 1130507970409906202) (lf 8121032777) (lf 8121032777)) (node (lf 3408201) (lf 12349472800) (lf 3408201) (lf 3408201)))) (node (node (node (lf 319495) (lf 3383707) (lf 1071971072872398928) (lf 319495)) (node (lf 7449468967) (lf 819740901202378780) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 126452293746746) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 100059450884103) (lf 2214731785) (lf 2214731785)) (node (lf 34638576115739) (lf 105557411708968) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 116555346903124) (lf 136904298930389) (lf 136904298930389)) (node (lf 14093884496544902529086) (lf 8560172030501967134728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 900819985864507444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 666609718919331852) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 7010501419716539875348) (lf 3162407) (lf 3162407))) (node (node (lf 56628003282983) (lf 12885934144) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 9150449851752004452406) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 138002668584992) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473749) (lf 1044957166320730144) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106507) (lf 475147) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 864776897073512476) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 8265123235300205346880) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130534362850115672) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 136348770959418) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 918844280247222312) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675210) (lf 123152416669792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7674512144379207122956) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 819240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1695945) (lf 1008911876090232884) (lf 1695945) (lf 1695945)) (node (lf 1892455) (lf 1130485979774369812) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 1071957876316946452) (lf 3375413) (lf 3375413))) (node (node (lf 22542605918217) (lf 14227947604) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 981884782781349942) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906472108) (lf 1130496976098770982) (lf 15906472108) (lf 15906472108)) (node (lf 3318163) (lf 8191291207615796346916) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 101166882275366) (lf 155653)) (node (lf 1333122667058085896) (lf 126458467762266) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12249124497688531337228) (lf 100064014663734) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449960495) (lf 101166210834470) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 8265042150715703230492) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1008911876358930496) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 5460866824533992112136) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 105561572507659) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070832541742) (lf 1117002666804314152) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 14832853205) (lf 1117015860944126048) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 7969669056758351577100) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 11543150636) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258818) (lf 109957874253876) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108608643239) (lf 1130494775867523092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522869) (lf 7969687076654419230742) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3342703) (lf 104465954111550) (lf 1597579)) (node (lf 1417261) (lf 864776894657396764) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 981894675969933370) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317522370664) (lf 1103509463463952426) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112711552966797) (lf 85769020735499) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 1008892085149630492) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834291348) (lf 981894678385999944) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 972852292208558088) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 119855223881739) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197744825) (lf 123152416636968) (lf 141300197744825) (lf 141300197744825)) (node (lf 1576329145188302926) (lf 137999716098084) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3326223) (lf 882806691430170636) (lf 3326223) (lf 3326223))) (node (node (lf 6644129827) (lf 1032244) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 123153758814260) (lf 13490495625) (lf 13490495625)) (node (lf 8121032807) (lf 1130517865746268182) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 1044936278955327514) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 909834889216999492) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 918820090991247388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1958095) (lf 1008926169741606970) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 104465953628222) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 94567328940076) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 94564711235624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 112157300392012) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007277) (lf 1044931879700856840) (lf 2007277) (lf 2007277))) (node (node (lf 10404224881745549475850) (lf 136347898544139) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235326147) (lf 819749696892747820) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 134701986676744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326235) (lf 7969687075554907602964) (lf 3326235) (lf 3326235))) (node (node (lf 55528894341157) (lf 868410) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443753096) (lf 100062269489206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355080093896) (lf 1130525562596212762) (lf 136355080093896) (lf 136355080093896)) (node (lf 3293515) (lf 114361557975072) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 1071984267011932264) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 981870486714007580) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 900825485301841984) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056518695862450) (lf 1130514570298343492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 105557411708939) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957843482) (lf 7114014760) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909905947) (lf 1117009264277127252) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 5534689831825006821388) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305635348) (lf 10470015004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747322053) (lf 105557411708980) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 1130493675819008012) (lf 15504007363) (lf 15504007363)) (node (lf 3408169) (lf 792724803814735892) (lf 3408169) (lf 3408169))) (node (node (lf 88859811120682653817520134) (lf 136352864600136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 927853687049044106) (lf 918834386253217846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893035) (lf 1130494776941264932) (lf 893035) (lf 893035)) (node (lf 3277145) (lf 101166882258980) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 882806693175001126) (lf 155659)) (node (lf 58827026571307) (lf 15033204832) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 1116992771602710582) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 1130517866820010022) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 24740152582149) (lf 1138788) (lf 24740152582149) (lf 24740152582149)) (node (lf 3959840803) (lf 8265060165114212745244) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486623812) (lf 105560230625344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 792714907404632072) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 981896878281670732) (lf 1220629) (lf 1220629)) (node (lf 105565935550638) (lf 112156897542184) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305037) (lf 1117019159478976612) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552459926) (lf 136350985551916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120437257) (lf 112158642372660) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130514567077117972) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 855785094336987158) (lf 3522871) (lf 3522871)))) (node (node (node (lf 873787397950750852) (lf 3457393) (lf 122058140155998) (lf 873787397950750852)) (node (lf 1351139264859291684) (lf 85768618180636) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 7449747535) (lf 981896874993221690) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 16845832368) (lf 958563) (lf 958563))) (node (node (lf 7527046286980976582794) (lf 9328558120) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957927) (lf 1008892086894460956) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054487) (lf 1035937872572366920) (lf 14967054487) (lf 14967054487)) (node (lf 1007675) (lf 7674584199774221926408) (lf 1007675) (lf 1007675))) (node (node (lf 152833659912198) (lf 123152416636939) (lf 152833659912198) (lf 152833659912198)) (node (lf 869299194305118384) (lf 7114358824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 138002266234954) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 1044936278015803404) (lf 3277077) (lf 3277077))) (node (node (lf 15235063971) (lf 12214632502) (lf 15235063971) (lf 15235063971)) (node (lf 15638143177) (lf 126450951569460) (lf 15638143177) (lf 15638143177)) (node (lf 57731273269289) (lf 1130534358420930582) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522881) (lf 96768029392928) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 1044942878038360132) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1035913683047710748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1035951066443415610) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 138002669437008) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 105557411659787) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 123151745187880) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 9150621000632472748108) (lf 15101272277) (lf 15101272277)) (node (lf 1941693) (lf 972878683709308936) (lf 1941693) (lf 1941693))) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1008900881242652716) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 1130511267736879112) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490077) (lf 909808493555613716) (lf 3490077) (lf 3490077))) (node (node (lf 11074289796) (lf 116561118134336) (lf 11074289796) (lf 11074289796)) (node (lf 50032947060803) (lf 100064014319670) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093896) (lf 138000118136864) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178833) (lf 936856480001851424) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9664798852) (lf 327691) (lf 8560226106682844512324) (lf 9664798852)) (node (lf 12819226791) (lf 1116978477548388380) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 8043735284817523802176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958517) (lf 1130525565817438282) (lf 958517) (lf 958517))) (node (node (lf 936845489248239752) (lf 119856096297018) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12684992669) (lf 954868679756480552) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002650) (lf 1008926171754922074) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 6124985642184786214924) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 475176) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284611965122) (lf 6711361588) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731139018789) (lf 138000521592844) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195179) (lf 882802293920530452) (lf 3195179) (lf 3195179))) (node (node (lf 127005875298467) (lf 13691027532) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8265096208204882935862) (lf 44535388921925) (lf 44535388921925)) (node (lf 893029) (lf 138001058660388) (lf 893029) (lf 893029)) (node (lf 3440987) (lf 882806693040783396) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 999900283486847014) (lf 548899)) (node (lf 90068884478223274941366282) (lf 15033417824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 981890277923356730) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902830) (lf 138000521838634) (lf 16040902830) (lf 16040902830))) (node (node (lf 81000834017446539126980612) (lf 1032203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461703204) (lf 8043735265026314502172) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510599237829) (lf 1116998268758081600) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956185305) (lf 8781316786604770230280) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981046450943836164) (lf 116555346771979) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015575691422) (lf 116555346772008) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 136347898544228) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 101164465258508) (lf 3260685) (lf 3260685))) (node (node (lf 1297071879269613584) (lf 13422362676) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 57730333810761) (lf 116556688949300) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 137998775877654) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 101165404782618) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 936856486444400708) (lf 2483101701)) (node (lf 97318390292645) (lf 774704901707366428) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 112157300195386) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 138002266718282) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 9328951336) (lf 385035) (lf 385035)) (node (lf 101717107859607) (lf 1035913683316555804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 109959619362888) (lf 1728663) (lf 1728663)) (node (lf 2105595) (lf 7674593206973476683784) (lf 2105595) (lf 2105595))) (node (node (lf 100615985488019) (lf 136347495727115) (lf 100615985488019) (lf 100615985488019)) (node (lf 1153027620096901296) (lf 1117019159478976552) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843297) (lf 666607519896076296) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 8560226075896518934540) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 12885426234) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035269) (lf 8456585268) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 1130496975293464602) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 96768163627040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 972891881070067792) (lf 13221798021)) (node (lf 4228243499) (lf 7527091322972686172188) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 136347495727162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 7113965579) (lf 1140957193) (lf 1140957193)) (node (lf 16644513974) (lf 8456142888) (lf 16644513974) (lf 16644513974)) (node (lf 16711950553) (lf 8486511196778003169364) (lf 16711950553) (lf 16711950553)) (node (lf 69826975227967) (lf 7674701293364533772296) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 981871590655615114) (lf 112160655638556) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042054213) (lf 1035922480751755308) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 1130531058946473992) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244321) (lf 1044916484389994516) (lf 3244321) (lf 3244321))) (node (node (lf 30239321546787) (lf 126456722931776) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 864791190724673590) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 138001460477984) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375445) (lf 1044949469739221024) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13422952585) (lf 425991) (lf 8560289163674697580624) (lf 13422952585)) (node (lf 106114751783085) (lf 7822284264148849655836) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 954868681233039424) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 1130534362313244752) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 7114014731) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1035933474257109032) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350171) (lf 1035947769519194202) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293443) (lf 7010429357724455305228) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 14227767336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954875284410613892) (lf 900825483422728244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678058756990325784612) (lf 1130517865075179532) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440941) (lf 882806691967041556) (lf 3440941) (lf 3440941))) (node (node (lf 126456052375714) (lf 123159530176596) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 8486484158687564480566) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1130525563267301412) (lf 7315693613) (lf 7315693613)) (node (lf 3162463) (lf 7674728330355460833316) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 8560289140584953397286) (lf 1335429)) (node (lf 783720904639398026) (lf 1032292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 105560230330426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407076245678) (lf 1130514568553513002) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 864776894657298443) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460461588500) (lf 954848891365916700) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834406084) (lf 918844283602698312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360920) (lf 747672307484590088) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85771907383428) (lf 1035947770391609434) (lf 85771907383428) (lf 85771907383428)) (node (lf 21475368992) (lf 1117012562409111592) (lf 21475368992) (lf 21475368992)) (node (lf 69825364451407) (lf 136347898544234) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 8560027917512914272268) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 819252) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485861384) (lf 123152013983796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274597) (lf 138000521674774) (lf 7047274597) (lf 7047274597)) (node (lf 3244351) (lf 828753601236353050) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 882809992917844030) (lf 4630618117)) (node (lf 97318390243469) (lf 774704904928591900) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 116554944118842) (lf 1695947) (lf 1695947)) (node (lf 1007699) (lf 134705745100904) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 8456044555) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 85770363551772) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1008918473428697164) (lf 1777753) (lf 1777753)) (node (lf 2105589) (lf 882802293115224072) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 126453166194790) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 136347898544168) (lf 6644392003) (lf 6644392003)) (node (lf 53332287299617) (lf 137997836353544) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162395) (lf 6272586620770541846548) (lf 3162395) (lf 3162395))) (node (node (lf 29140078338083) (lf 14630469690) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107668971721) (lf 918834384642457654) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032745) (lf 1130511268944838682) (lf 8121032745) (lf 8121032745)) (node (lf 3162443) (lf 118759067680800) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 3408255) (lf 999917876880851032) (lf 1122313)) (node (lf 7449600047) (lf 9150404801462079504412) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 8456585274) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056371) (lf 1130522266477199422) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 100064886734902) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 109955995090984) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 116556689080404) (lf 136903762026697) (lf 136903762026697)) (node (lf 14093884496544902398014) (lf 7969930263337716285448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236565) (lf 10469802012) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 981884780365135924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 1130484879725854732) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 7231862348601457147924) (lf 3211559) (lf 3211559))) (node (node (lf 56628540153895) (lf 112163608428616) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 864791192469504054) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 138003608223776) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490133) (lf 792724804888477732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 1138746) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 8486367050803601473564) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 981890278594658368) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 1130531064717836382) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 8456192011) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705583) (lf 954873077803057192) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 1117015860944076896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 7969660049559096819724) (lf 3482023) (lf 3482023))) (node (node (lf 8117414155484147122316) (lf 15435874344) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843529) (lf 105559827677236) (lf 15503843529) (lf 15503843529)) (node (lf 61029942616103) (lf 1130488178797658132) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 7674755343157132083220) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 8486511180285328752694) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 134701986922534) (lf 1957999) (lf 1957999)) (node (lf 3342687) (lf 8560226089090658467876) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 999895885440335910) (lf 286725)) (node (lf 1333122667058069512) (lf 14630600794) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 114912724082885) (lf 1035927976967716918) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 138001058676774) (lf 8523735143) (lf 8523735143))) (node (node (lf 1400971) (lf 14630469643) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 900805694092541980) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8486511185782886891584) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7674476113383164837896) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 954873077803057159) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 109959619084328) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 123153758896224) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 6125012663782550487052) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 11543199788) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1117002666804314164) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 134701986775060) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 972859988789952534) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3375473) (lf 111063023878218) (lf 1335443)) (node (lf 24741897609229) (lf 900805692213231644) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1008916274136809530) (lf 1695823) (lf 1695823)) (node (lf 202317522337872) (lf 1130531061228175402) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 6346382602072256233604) (lf 85770362912779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 8486511165991677591580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777875) (lf 9150593976835685220424) (lf 1777875) (lf 1777875)) (node (lf 1040507) (lf 1044909887320227848) (lf 1040507) (lf 1040507))) (node (node (lf 116558702747780) (lf 119856096591962) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197744817) (lf 1117015860944044072) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 138000118751274) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 909828289194442764) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 12214288438) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 7114358836) (lf 14564335817) (lf 14564335817)) (node (lf 7047274569) (lf 1130525562327777302) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 7969903251635556663322) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 936856486981271620) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 954848888547082268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 119853881704506) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 104465953677374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433739) (lf 94565113888779) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 1035922479140667432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346960968) (lf 1117004865827799116) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2007261) (lf 855785093397463048) (lf 2007261) (lf 2007261))) (node (node (lf 10404368996933625331722) (lf 10469310492) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1663171) (lf 981879282807029804) (lf 1663171) (lf 1663171)) (node (lf 123710025212113) (lf 138000521560072) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375389) (lf 765693303332274196) (lf 3375389) (lf 3375389))) (node (node (lf 94569074278532) (lf 16643981370) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1035927976698921014) (lf 1663051) (lf 1663051)) (node (lf 16644907238) (lf 1130534358689366042) (lf 16644907238) (lf 16644907238)) (node (lf 3342667) (lf 118759604551712) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605864921497911300) (lf 85771235328007) (lf 7674728344649111994430) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 1008892084880883740) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 9150485886046581620800) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991349) (lf 1130534361507938372) (lf 991349) (lf 991349))) (node (node (lf 11879456905) (lf 112155286781963) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 8456192040) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 1008926170010091610) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 5682263784414951669772) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1279039888305635340) (lf 11543085096) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112713432342661) (lf 109955995090996) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 1130494775330652172) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 828753600833699860) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952419553286) (lf 13422805064) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300426) (lf 8486421108292781178934) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742821) (lf 1130496975964553252) (lf 7315742821) (lf 7315742821)) (node (lf 3342681) (lf 972874287541846052) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 909828290939273254) (lf 286731)) (node (lf 58827831877675) (lf 126458870415456) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 900825483422728250) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291535) (lf 1130525563401519142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 15435874315) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 918820093004709916) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 1116998268758032448) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583272) (lf 828743704423596040) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801187861) (lf 112159514984524) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935550622) (lf 1117004865827602472) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304989) (lf 126452293746788) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 7674539165976971395084) (lf 3178765) (lf 3178765))) (node (node (lf 35736342732817) (lf 12214255668) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745221) (lf 1008922871206674484) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911075) (lf 1130525562193559572) (lf 16040911075) (lf 16040911075)) (node (lf 3359035) (lf 1044936278686892054) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3482023) (lf 127555698294888) (lf 1089541)) (node (lf 1351139264859291660) (lf 85769020833820) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6375989323) (lf 1008918473160097850) (lf 6375989323) (lf 6375989323)) (node (lf 958547) (lf 138001461411902) (lf 958547) (lf 958547))) (node (node (lf 7527046286980775231620) (lf 3892641803) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 85769021325340) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 9150620998433449492552) (lf 2023641) (lf 2023641)) (node (lf 2056411) (lf 8191093033839028895752) (lf 2056411) (lf 2056411))) (node (node (lf 1252030384766599174) (lf 123153758814219) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1153027620231151800) (lf 136347495727144) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070927) (lf 138003608412254) (lf 14967070927) (lf 14967070927)) (node (lf 3326229) (lf 7674728317161321299980) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 12214681654) (lf 11476983971) (lf 11476983971)) (node (lf 14564270217) (lf 1117019159478976564) (lf 14564270217) (lf 14564270217)) (node (lf 8121032805) (lf 137999044313114) (lf 8121032805) (lf 8121032805)) (node (lf 3547567) (lf 101166075904032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1071964475802632260) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1116978477548339228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1117015860944044090) (lf 5436448841) (lf 5436448841)) (node (lf 2007219) (lf 118759604838488) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 116553870114827) (lf 1695919) (lf 1695919)) (node (lf 12886417590) (lf 6711312424) (lf 12886417590) (lf 12886417590)) (node (lf 14564368585) (lf 1035940072937799756) (lf 14564368585) (lf 14564368585)) (node (lf 1810621) (lf 999900281473581064) (lf 1810621) (lf 1810621))) (node (node (lf 120407060603027) (lf 10469457948) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 94565114347564) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 1130514566271811592) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 936830091722489876) (lf 3522845) (lf 3522845))) (node (node (lf 94569074278532) (lf 119859653066816) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829040083011) (lf 7822284278442500816950) (lf 58829040083011) (lf 58829040083011)) (node (lf 16644907208) (lf 16845766688) (lf 16644907208) (lf 16644907208)) (node (lf 3211601) (lf 972885277557686304) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960827576452) (lf 1138728) (lf 8560262135479863541828) (lf 109960827576452)) (node (lf 16040452263) (lf 85770363158556) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 8265096213702441074752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040053) (lf 1130531063375659082) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 6711361547) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 981890277923356712) (lf 1564735) (lf 1564735)) (node (lf 12765696389844702937114) (lf 119853881786458) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 12885426216) (lf 103914386186389) (lf 103914386186389)) (node (lf 7822338331541218279556) (lf 126450682773556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162274341) (lf 138001058463756) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244331) (lf 936845489449074708) (lf 3244331) (lf 3244331))) (node (node (lf 127005875364007) (lf 13691076684) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 9150539923744552026166) (lf 59928820162635) (lf 59928820162635)) (node (lf 893005) (lf 1130507971080994852) (lf 893005) (lf 893005)) (node (lf 3473755) (lf 936849888569327652) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 1044936279760633894) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 15435874404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 1008911876090232890) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 138001058709546) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86321394720901) (lf 1138814) (lf 86321394720901) (lf 86321394720901)) (node (lf 1387172460461703188) (lf 8265096193911231774748) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510599237781) (lf 105561572851776) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956185273) (lf 828744803935240200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645083369476) (lf 116556688949259) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 116556688949288) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 1117019159479009382) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293453) (lf 855760899175350284) (lf 3293453) (lf 3293453))) (node (node (lf 1297089471455658000) (lf 14227767348) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933703852041) (lf 119853881704500) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 855768595756744730) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 972885283463430212) (lf 4630585349)) (node (lf 97318390292621) (lf 7822194192156302082076) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 1117004865827602490) (lf 1712335) (lf 1712335)) (node (lf 974931) (lf 134704134488144) (lf 974931) (lf 974931))) (node (node (lf 385031) (lf 126453166161960) (lf 385031) (lf 385031)) (node (lf 135802102669479) (lf 9150620974244193681436) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 1117002667207360584) (lf 2023647) (lf 2023647)) (node (lf 2056429) (lf 8191102041038283653128) (lf 2056429) (lf 2056429))) (node (node (lf 12282159251) (lf 136348770959460) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 126452293746728) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1130484879457419272) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 8781623033578455236620) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 13422362682) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 136347898544180) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 138000521707546) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 101166210138144) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 3539325) (lf 999913478834339920) (lf 73735)) (node (lf 7449468971) (lf 8043600157037493141532) (lf 7449468971) (lf 7449468971)) (node (lf 114912858317001) (lf 8456536122) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 1130511271360757822) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 136347495333899) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 100059450884136) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 9150593983432754987092) (lf 16711885001) (lf 16711885001)) (node (lf 69826438225983) (lf 7674728314962298044424) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981870491076804746) (lf 116558702215196) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042086981) (lf 100059450884148) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909264) (lf 1130534357481406472) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277089) (lf 792723704303091732) (lf 3277089) (lf 3277089))) (node (node (lf 56627600613411) (lf 12885770304) (lf 56627600613411) (lf 56627600613411)) (node (lf 99739700883462732043010058) (lf 8486367065097252634678) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 138001863180320) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391829) (lf 1044953867785797664) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960827576452) (lf 1138740) (lf 8781695128555888640080) (lf 109960827576452)) (node (lf 106114751766673) (lf 8043645193033766928412) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1130525566756962392) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 9329000506) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211759) (lf 105560230330408) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 119855224012890) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 14630469672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284611965060) (lf 918839882200645684) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 107598678076771388835266596) (lf 1130525561656688652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 936849887495585812) (lf 3457325) (lf 3457325))) (node (node (lf 126456052433063) (lf 14227898452) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551710733) (lf 981884781439172662) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 1103509463061299236) (lf 7315497005) (lf 7315497005)) (node (lf 3211615) (lf 8560199067492894195748) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 101166882308138) (lf 1597573)) (node (lf 95669055742090) (lf 16643981418) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707800064226900869260) (lf 1116998268757737530) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 1130517867088445482) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049477) (lf 918820090991050763) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 981870487788011548) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 954873078876897352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854497302812360888) (lf 96766150311944) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 119853881704459) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421881) (lf 119855223881768) (lf 106115691421881) (lf 106115691421881)) (node (lf 1576312652513886286) (lf 137998105485324) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 15435874356) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 1035951066443415604) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 138001058545686) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277119) (lf 101166882177050) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 936853188446388286) (lf 4630683653)) (node (lf 103915728511117) (lf 774704906270769180) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1035944469373550650) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 138004279984232) (lf 1007667) (lf 1007667))) (node (node (lf 1302673) (lf 94561892663307) (lf 1302673) (lf 1302673)) (node (lf 135801968320663) (lf 1116978477951549468) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 8486511192379956658252) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 936845488643768328) (lf 2105581) (lf 2105581))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 50029725442067) (lf 50029725442067)) (node (lf 1614019) (lf 1008900880973856812) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 1130493675550572552) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195163) (lf 828747003763834900) (lf 3195163) (lf 3195163))) (node (node (lf 29140078370853) (lf 15033172026) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 954863182198292534) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047028777) (lf 1130514567479771162) (lf 7047028777) (lf 7047028777)) (node (lf 3195211) (lf 104465953177632) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134925950981) (lf 3441023) (lf 1044953873154637912) (lf 40134925950981)) (node (lf 11879702699) (lf 819740902544556060) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 136347898544186) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 918834388870463542) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 116553870164008) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930377) (lf 1035944469642133588) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544365527102) (lf 8560226073697495678984) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115943860034904068) (lf 1008906378532012084) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 1130485979237498892) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7674584206371291693076) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 116561655005256) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 8265042165009354391606) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261412394) (lf 134705744511008) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539285) (lf 828753601907441700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 352267) (lf 12885426183) (lf 352267) (lf 352267)) (node (lf 105564995960976) (lf 9150449837458353291292) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728707) (lf 8486484164185122619456) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 1130534363252768862) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 9329164346) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893935570990) (lf 1008916274136809512) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9224371956933029609626) (lf 123153758847072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651824268) (lf 868392) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1892553) (lf 1035933474257109044) (lf 1892553) (lf 1892553)) (node (lf 13208400242012188368994) (lf 81372115107860) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424565) (lf 7969903248337021779988) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241161) (lf 14228111444) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 1008906380545622070) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960551) (lf 138000521805862) (lf 7449960551) (lf 7449960551)) (node (lf 3408225) (lf 8560289139485441769508) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 1044931881714122790) (lf 548869)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1035927978309894198) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324327) (lf 1130507971215212582) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1663115) (lf 15033171979) (lf 1663115) (lf 1663115)) (node (lf 3557187619) (lf 9150485866255372320796) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 9150593972437638709312) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 7969624018563054534664) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 1008916274136809483) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 954875276826345512) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853149) (lf 1117015861346893920) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 6272586616372495335436) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 109959619084340) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 101165002874900) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408183) (lf 8560027923010472411158) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3408241) (lf 114361558761552) (lf 1597587)) (node (lf 59926403964965) (lf 954848888546983964) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 109957874253882) (lf 5436465227) (lf 5436465227)) (node (lf 202317388120144) (lf 1130534359763107882) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 7526974222789667537028) (lf 94560953106443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 1008892085552283676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352151) (lf 1117002666804543560) (lf 14564352151) (lf 14564352151)) (node (lf 1007723) (lf 792723703497785352) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 123154631262304) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 123153758814248) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 16845766773) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 936849886958714892) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 136347495727156) (lf 15638077641) (lf 15638077641)) (node (lf 7047274537) (lf 1103509462121775126) (lf 7047274537) (lf 7047274537)) (node (lf 3440961) (lf 8560226083593100328986) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 972885284000301124) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 981870486713958428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 119855223881786) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 94566456066059) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 94565113888808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486494280) (lf 112158642569292) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 2007229) (lf 882806691161735176) (lf 2007229) (lf 2007229))) (node (node (lf 10404369013426366930954) (lf 94568469331996) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1728707) (lf 94564711350316) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 138001058430984) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440925) (lf 101165002129428) (lf 3440925) (lf 3440925))) (node (node (lf 11544076450) (lf 1032250) (lf 11544076450) (lf 11544076450)) (node (lf 50033081294923) (lf 100062672142390) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638249672) (lf 137999715434528) (lf 15638249672) (lf 15638249672)) (node (lf 3457357) (lf 122058139484192) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152082650513412) (lf 10469212171) (lf 7969930293024530235454) (lf 9740205152082650513412)) (node (lf 12819226795) (lf 85768618328092) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 918839883811356736) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958565) (lf 1130517869235929162) (lf 958565) (lf 958565))) (node (node (lf 14026940553) (lf 112159514787898) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 900825483422728232) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 8486511200076538052698) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 666609712812425228) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 426024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 116553870164020) (lf 117111478853765) (lf 117111478853765)) (node (lf 126459072495778) (lf 1130496974353940492) (lf 126459072495778) (lf 126459072495778)) (node (lf 3522857) (lf 7010510426915794632724) (lf 3522857) (lf 3522857))) (node (node (lf 88859811120685952352403462) (lf 116561923440716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 9150503894947532996662) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742797) (lf 134701986906148) (lf 7315742797) (lf 7315742797)) (node (lf 3359067) (lf 1044931881579905060) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 936849888703545382) (lf 286739)) (node (lf 58827831894059) (lf 15033253984) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 918839882200645690) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361574202983892762670) (lf 1130534359494672422) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 80999653353768227677749252) (lf 868363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 9150503880653881835548) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 105561572802624) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583256) (lf 7010429355525432049672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801122309) (lf 1035940073810214988) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935485086) (lf 1008922871206674472) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832804045) (lf 136347495776356) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 7969687071156861091852) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777233) (lf 475188) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166948361) (lf 1035944469373550644) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 1130534358286712852) (lf 15504007335) (lf 15504007335)) (node (lf 3391803) (lf 8560226081394077073430) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3539313) (lf 130854233178222) (lf 872488965)) (node (lf 11068532857727317475340) (lf 1116978477548240924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 112156897542202) (lf 7449731147) (lf 7449731147)) (node (lf 958515) (lf 134703329181764) (lf 958515) (lf 958515))) (node (node (lf 385041) (lf 105557411561483) (lf 385041) (lf 385041)) (node (lf 105015777091751) (lf 1116978477548732444) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 1035937873914544200) (lf 1777815) (lf 1777815)) (node (lf 1007725) (lf 792724803009429512) (lf 1007725) (lf 1007725))) (node (node (lf 152835740327942) (lf 7114358795) (lf 152835740327942) (lf 152835740327942)) (node (lf 1153027620231151792) (lf 8456536104) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967070879) (lf 134705744666728) (lf 14967070879) (lf 14967070879)) (node (lf 3162391) (lf 7969903243938975268876) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 136351656640566) (lf 12013854883) (lf 12013854883)) (node (lf 15638012041) (lf 126452293746740) (lf 15638012041) (lf 15638012041)) (node (lf 7047258185) (lf 1130493676758532122) (lf 7047258185) (lf 7047258185)) (node (lf 3178821) (lf 936838887815544864) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 936859785516154954) (lf 11074183301)) (node (lf 1433647) (lf 85770363109404) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 123153758814266) (lf 6510223437) (lf 6510223437)) (node (lf 2056439) (lf 138003608961118) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354318986) (lf 6711312395) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136352328261814) (lf 126450682724392) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 981901275455766612) (lf 16711885013) (lf 16711885013)) (node (lf 9445858999802391134396) (lf 1044936277747367944) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 711654513434574986) (lf 105563585773596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412161093) (lf 94566456524844) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 1130517864806744072) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178785) (lf 972858889278324756) (lf 3178785) (lf 3178785))) (node (node (lf 11544076420) (lf 123158187999296) (lf 11544076420) (lf 11544076420)) (node (lf 58829979623499) (lf 8043645207327418089526) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 16845832224) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244369) (lf 972888576092618784) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960827576452) (lf 11543085067) (lf 8560226109981379395658) (lf 109960827576452)) (node (lf 16040583343) (lf 7379562406379015110684) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 954868680830386240) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 1130534361910591562) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 9328951354) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 1008911876090232872) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388194831515674) (lf 119855223963738) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 792714907673067532) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 13422362664) (lf 103914386137229) (lf 103914386137229)) (node (lf 918844288368394372) (lf 136347495383092) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 1130507969470382092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260715) (lf 972874286468104212) (lf 3260715) (lf 3260715))) (node (node (lf 100067236438178) (lf 13691240524) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535388921869) (lf 954863185017077814) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 1130514568150859812) (lf 892973) (lf 892973)) (node (lf 3490139) (lf 972878685588357156) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1071957877524906022) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 868452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 105559827677242) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040706222) (lf 1130507971483648042) (lf 16040706222) (lf 16040706222))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716796102272647188) (lf 954848889621086236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311307415701) (lf 1116998269160849472) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303956054201) (lf 7969687068957837836296) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670547) (lf 119853479051275) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475369022) (lf 119853479051304) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 126452293779558) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 936825693675978764) (lf 3326221) (lf 3326221))) (node (node (lf 1297089473536073744) (lf 14630469684) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 57729796874249) (lf 1117012562409111604) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 1130494776001740822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 936833390257373210) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 972891880533196880) (lf 1409392645)) (node (lf 95119232770189) (lf 8043555121041219354652) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 112158642372666) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 138002669371472) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 9329000488) (lf 647215) (lf 647215)) (node (lf 105015642841255) (lf 1035913684658733084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 954875279644983372) (lf 1826967) (lf 1826967)) (node (lf 2056413) (lf 828755799051681800) (lf 2056413) (lf 2056413))) (node (node (lf 12282224791) (lf 8456536075) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 136347495776296) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1130485978969063432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 7969669061156398088212) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 13690830906) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 864791188308705334) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139051561) (lf 138001058578458) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342661) (lf 1044926379994693664) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3359103) (lf 1044949475108126800) (lf 188423)) (node (lf 4228243495) (lf 8264961085922410414108) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 126450951569466) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 8456142859) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 1008906378532012072) (lf 16644571321) (lf 16644571321)) (node (lf 123709622493385) (lf 1008922873220038740) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902529118) (lf 7969876220142187741192) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981871590588432522) (lf 119857237147676) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 864791188308672564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430691536) (lf 1103463281961631756) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3326241) (lf 828752501322055700) (lf 3326241) (lf 3326241))) (node (node (lf 30239724216359) (lf 136352327729216) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 864791191127326774) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 138002265882656) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424597) (lf 1071975465952673824) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 12214951990) (lf 8560289168072744091736) (lf 1138699)) (node (lf 864788446912544912) (lf 8265006121918684200988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 954868682575216704) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1103509466550960216) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 136347495383051) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 105561572507688) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1117012562812010586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 7453151215494289850380) (lf 3416479) (lf 3416479))) (node (node (lf 990895282651873428) (lf 15033172008) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646787) (lf 954868679756480564) (lf 1646787) (lf 1646787)) (node (lf 107598678076773038304034852) (lf 1130534357749841932) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 999900282278887444) (lf 3522861) (lf 3522861))) (node (node (lf 1035927981531652258) (lf 126458065109076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162629) (lf 9150566945342316298294) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 1130534359360454692) (lf 15906480301) (lf 15906480301)) (node (lf 3277151) (lf 7969930278730879074340) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 972878685991010346) (lf 1204363)) (node (lf 94569476931722) (lf 1032298) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898132620) (lf 105561572507706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 1130522265135022122) (lf 7449944145) (lf 7449944145))) (node (node (lf 112710479093893) (lf 981870490002604060) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680295) (lf 9150566931048665137180) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 981894677043822664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 101164196823048) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558702747794) (lf 119856096428122) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691421873) (lf 123152013983784) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913288357932669026382) (lf 137998776573974) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260687) (lf 101166882062348) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 868404) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 123152416636980) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1130507970141470742) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309887) (lf 972874286870757402) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 972881985465417790) (lf 4630814725)) (node (lf 130304007577741) (lf 819740897712701468) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1117009263874179130) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 134706147754094) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 954857684640038952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 972874285662797832) (lf 2105565) (lf 2105565))) (node (node (lf 50031738724379) (lf 126453166358630) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 1035922479140732972) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 1130494775062216712) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244315) (lf 7010456383720266088468) (lf 3244315) (lf 3244315))) (node (node (lf 55528357437477) (lf 819258) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035209) (lf 981884780365168694) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1130517866014703642) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 107764488110112) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 1071975470918910040) (lf 40134926016521)) (node (lf 11879702695) (lf 918820090991296540) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 7822320312737077985344) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 1130531062570352702) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 123151745237032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867454554312) (lf 1035944470984310868) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 8560262102494514708488) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 10469851164) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 1116992771199516724) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 7969732111551181389844) (lf 3260711) (lf 3260711))) (node (node (lf 88858040197222780681601030) (lf 123158724870216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 900819989488533558) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288167125515646877738) (lf 127551604064288) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3178841) (lf 7674593222366639472676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 614411) (lf 12886040640) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 864776898818342940) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 9150566950839874437184) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 1103512766159634536) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 105562445217856) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719620923932718) (lf 109957874253864) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 9224362949183415074970) (lf 1035951066711900256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 8559955859918876213260) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 1892547) (lf 1116998268757737524) (lf 1892547) (lf 1892547)) (node (lf 108203214782563847118798886) (lf 137998641659924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 7969930269934786052116) (lf 3473717) (lf 3473717))) (node (node (lf 57727112224777) (lf 123159932829786) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386380) (lf 1035927976699265078) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735147) (lf 101166210785318) (lf 8523735147) (lf 8523735147)) (node (lf 3490145) (lf 8781695104366632828964) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e8c580b8a34320dc399518b8e6620dc38e47c1a3161f02377c0b90e3a1bbc3998130a33f17646d0519d80f601f46d95151908a1cba3e0c7c104d645440f7519b80ae45c28ccc057006603648c8c061227f02e489f87009ca709ac15781ee8f831ae435a826b0102465c12286eb0d5a006c0149191017a032c0c480a9014a0f9c1f481591c2600948b3807d1ca636d471c8e3301e610c427285d907b21f040a24741903e1d028c8c26b062645461578e2a9ca709ac7298313055e0aec6ce4e53830a366a375c6b90d6a454437580812322453c1358e53048a465e0d682209ca7453c8ab8e52a32b0e741b75193833a01f420884091cca39bc01f83370029460618a8192a2af0c84157830aa29f46446fb86eb2302383c8ab81f9229d455e8c88df71c1e066c02c86eb010246048a88e4104c208d4713807d04a2464c8ab8313053a077c3ae88370e3a033c21280b8a2af454437582351c4e094403e8059031239f489c80b90e3a1bbc3ae9143053a455a8c9c6eb1bc2460406c914ea2af455c18551918dd6454411d8e40a2bb0c5414e830a8eb345743ac518f84d60b128c5c04b034a072a373c6e70e5e04aa8bfc8450eb11bae37580c3231d1bae6bb91512312378406a826100f21ae435b918b1c4e45fc8c78189030a060473e8dab1b8a05e40ae80f300ae44e48b680b904a2383c0f7829d02521cbc39886e70dd61d3c39e8195028a050c28c820f1575463e8a8918904c2463a8bfd151231209848bf918fa2ae0c3a8bfcd7722a2378401291671b8a05748c58e270d721ad412581a51c1e094402c802901aa01e435680cb031206141f38e7d1b5639bc89c80f309ca45fa8c6c8470e79462e6bb91512312378406a826100f2088c3568233044237dc01280290072459c6e2815d011e1c34373873b23160c3c0658189030a0f9c73e8dab1cde03cc2728144a31745448ab91898d721ad48c3c249049a02141339182a30b09348c1c1a7044146068a880bd017e0c3c13a8e40a2ff051405c873d22fb211c38d5151a2a2394a3e0c741103e1f028bdc74f032945b6079805722d9449635c86b3224945e618780cf062a10940c980b9227e1d3a8bbc6ad22eb020c0a9513da27a05740408d76a2e70c4c1308332a2a345447208321061e02f413b517181e645be05c916d8e3a45ae3778733025545a606f806aa2cf060488f516581ee04e28b1c735103e1d7a8b0c12900c2457e397915d908a1c028adc75122b3211c39351578642394a0e7c085039d455620483e4a17b021c85e46f58dea1d828a9c4e5226d45461308e40a29f35548a6c04100d5452e42d8815909a20528a4c2b10271451e3b080b90dea1c828a0c6ad2281073e133821c838f071c00d81ce876f0edc0385145810645028a1c19f03bd450607f8156a27f211438c513d82b2056c0ae8d8f1aee44ee02480a4a2731ab42169137a1ba39ba89ad12d1bed44ce05e9131817e0c4a897c26b225b06940f7512b84d644a60d281f0a24f217c415c6230df71bec4155125817e0394199830ea247011c84c512181be01ba37fc8570dfe212642486b0a23f1ab488ec08302ad421e3399086861b0e0c22084b886170c34064830aa237032c187478b8cde0d8c287849a8dfb1bf43c546f785c21e343c786ff0dee1de441c878705261a340fd82a4a1f743ec3c651198cde133c34f5117835e06c433150e985d243a288ac66d09b6170434d51138132108a888c13f02c5443e339877ca1e343c43c6510d9076442e426877aa1ff1ac42a090ff10954426340866d0dc20b2c34f5107a18200aa882c6ff0f45440e02581c8a20319ec36d478586320a9c3d188590f0943fe42687fc8efb1a9436d46f98efa0c6437c87a6a1fb215c87dc8590ef143e614a90c38d62430c3be50f78cca1a3a3ebc83f0fad43d602781c8a1e71fbc40087948fcf21643f350f190b220e2877c74721db20fc3be50eb804a009c2b350e98a2602640bc446d85d21b3a10cc2670431118e23180c108d9439e25b84b102114396072806aa1c70f0403850e181f6046a86fc345214d4376043843b068a0f9a665c0f702353306660859b0b5a332a660ccc50b46330261acc2f0b5a30d286dc11b004a072a86cc67f0d411e664228798a1af0b9c36750d58d060e0a869c81f0e69434621d90cf870643362c085890cc5432e063802aa19317ac863c6670aee43163588809218720fc42750c1835206ac33150bf8d0610ec1c150bd887a0f9a85dc67f0d3542e622280cea16f194432e84b8a16b19f435047f3908a1fca859c0f7023942c62858422a15f10dc23550ad8b9a171c33e869f0d66198a855c0e500dd42a61318618a14f021c21d83e08a8f151c2a286cea14b10dc23580bd0a61428e6a684e51aa1428625c8683213d425e043833f212d427e21a839d213b0cf41c1509b886a0ea41c1509981ce0ed40365097880a10cc1f050958d620c5c425884d0f49424e28982eb0d9d424642c8848a11f19943468571211b20ec403c84d100d08ae115908b8d621dd44168850a11317dc28586ce89e31aa428d84f1085e1b5a230c6a9079e13ba22cc45908c2033a843c68d0db2421641c908390b2215a840c6650cee1a3a83fc47708f200aa301c6010c0602e216fc6ab05120bbc16f507d835a09940fb507b8bda0ff2345c6650d1541e62268451197d) (ReplayFast.packedGroup 6 0x211440f87010ede018c2df8d0f10762134425877b0f1e1ac414982e105ca089c0dc82fb042548d602a80d9032604a441ed1a10ea51e3634786db0532267c44789c3143e45046c980d91b360a648a08d9301061ab40a981590dee0c544be865b0c9e0c845cf82c9245a365412f82fb037206f48cb81931b3249843aa46db8d1e0a648a086f70d72196c32786b306660b0c0c08b9f0cb6193c14c91410dee0b0c13082c512fa459c01281f10c920bb435186b3143e270c4cf828505c21e3442c88390db628742c5869c8db719ac68781ff1bd51a3e92e89d5062e1ab450289c3143e0a648a086b70d461acc3d287a70f56213441f87ad0f1e20f443182e10c5e18dc36d8517246a146450e8a0f0d1e12ec2a851fb809e072a690c0bd04f90a666da91fb1af6489469c925f1812497c8fd8d210dee25f432d864f05320b0c1658a1f138628744cf8285052a1e0c3d6884324ad0a6692f926b04be270c50f91fb1a421bdc4be865b0c9e0b046d882cb03f207f450e899f1a1e0a148868298a4d747ec6bd80f712fa1ae435b926b1b6207e46d7804f023605e4936c0e124a549ae37b82b31b6d49a638088450e5e04ba92fd25f04c20c3c0c281891b8636dc91a82d6a4cf1dc43fc8714a4cb36bc931c0e1047609da930c81f0ede084a8e3c08101c208ec8e35255a4621e9a8fdc99f24aa47ec3518a1f1386275417991d8a4ab47ec4be899f1b6e0b5c92a8d3903f236d46d8915724bf36e492eca1f13860bcc4ea525582161adc324865924aa27e424e84a109b6496e0238070a4ab1ae435b817b236e45a28fdc99f23f634e435189c324b636bc8ec82ed24a9496e4be81c1142d49660d682650441495635c86b324aa439419751fb8dee36dc165810b1a4225f450f89c3111e267c50e91fb109a20ec92bc5bb1a1d47ee14280551a421bdc14e897d0d461dec3c7829305c20b940dc81bd03f20bec1098db10eda0acc41b8d910e6647ea92ac10b0d721adc324865900a6012c250817b133e27e64fc810d12bd1bce3b880150ff21bca929c23b04f5494612f81eea49f1a34926c6b110762134425524b832649268b58752a48f1dfc3b2c82d0ec9491600c8041248705f40aa52418c9e196425c46f793861bdc4d682f9143d48fe05e91a6a47b1ae435b86b3065e154c908c263242148ee30b8daaa46f097c89646f78dee270a5cac6b90d6e032405e8b9504ed48ce190830a8def1bdc4d64d0f8ce61a325d8c0250032072a5d2d16b0ed92e7e04186ad02ae054c35c86b7004a006407c81c5172b08ec0be47e9909a1fa237bd2370cf60a244be86a30dee2e5433582e10f1a1e443cb8859107e1eb43bc878910c60a4c15381c1024e343c35191010a2e1ab4327865919da14649198cf8972b48dc37b8bb1172a1a8c91d8786972b0a2433d86a3054e049c5ca91012476216a5cac6ad172a193c32c85170a3248cc5cf46f78cf625f435186650dee2e94346883b247721343c79214a4730e9c2334ba58b6a2e9237bc66505121bda91bc289176619ac4be86a305c21e3442c877917660a4c0e08d10a46b145c356864f0cb2287c5028519141e48ce26984b8a46320fc41e522f8e4202e2916cdb92282367a915d1411b6d1f5642687d4a45319ac913c2850529489607291a6a447088470b4bd7862a2f5c9118c5a992b2f5c60d4c09864236da5ebcbd705de0be464a4bd798120bcc5eb5105862e44143c6522385ee2f1a910c2850525487e72b842f1cc1486e041921aa43b0604189521b843e087401280c9223d45060bf9140a42f020c3569216a433020c356802f006235bc6c4921781f205ac0aa521585120be4170521384de484621c861690af216442b910e8e4f1c9c4238702a41f36cc2ec8dbca24b02f489250a3a14634e2906c44f079e399a905c4450c2d482621c80cea40f10b48ed520581be46fa901c26f0c2d480607c9166a27702f4061913aa3ff47fc9008d5b02b6357a900c16102ba35ea8ffcd7f1b5a057c6b051d98cd647628a4c185229147f60658616a3b30a148ec51fb825203cc0778d7a8c1b016438f875f017218340f351f9842602e48be876a8ed321143b450e3808a438a8fbc6ad21ba399c07391f5875201ca8f9c3a923e3010489051ef8d5a47b686e8e1aa3d743746eb51e9805e02428f3c8370eb947960948d98a3c71d4c8f0c8370e0946be35690dd1a9901de03b807b00fa36c46fc8181235d477e02b812aa3bb1ab421791dba1ba3822377c0570ddd475607680f323a9476614990fb05c1475e42c878ca3ab459c6d851d381960c4a8e8c6ad21b9473e604860518094736423870ea1231914358909110611bfe37f86daa397199437f910ea39312dc73851c7809602928e2c8470ed546c602c91b0a387057405c809123831c64422870ca37f020402080a4a37b17fc55b51bb98b217fc62b51b980da46de35c86b70082010c0bd4b538bfe2d4a8aac43322a946d638e80b8a367066411051b1833e07828aac0810d5a45528d7d11f04ce46b60128220a3571ab421791a9a1ba38ca8a0c0832281462686e8dbc9c57018400181289b0301ac02180451b011f063e091891c55469e021806aa34b021c21980cea31346240e7826b0d721adc35682af062607bc06180cb0312060401481a502f20f9c6e68db51ad637a47098e391c6605742728225146d)) (q (ReplayFast.packedGroup 6 0x3248e88e090bb24abe30b8e0ea55b00bc0188d65242e360a955c055006a0e4403152078d5a481a934c0cb019249a4954c4310c2e44e2950c25b1c4d4a6e2ec929aa4d30a740649269254244b4953c6ad21ba37ba950d269244e0a748d981810196032406186ad03de07d401483e71bae395c70d807d04a646640ff858b1cd949a6913829d236604ec07a8181019201fc93485d91c2e372c12d92891bca4a4e8cc81ff03ea162c7125289819244b2934c29d24d24a249498593226b0a740649134a527032c06481f70c3606946fb528980fe489c8d98181019603240dc8e611bc2389c1299198a4d303240f781f5034a164c6fb858b03fe3a028d9c3cd027603d48a08d97244e36648e88da10bb236ac6b1c0cb019206e25cac0bd01921b541808609862a09f22c3c0cb0192161c30d43cd827603d40c181812282032c06480c300aa1ab432d864f03a20b2494486091b26367c6d280d904ae4a3c6b19293172a02e46ae87190e361c740178845108e20dc38686e90eba46cc0fc8d95043e36640cf83cd03ce05542bc81590c36023c6d5820d0daa2f2a8d9c0c90186450c0ef91b31b31358e8a08d9b0c13358c304916181b23732304cd63251204ec07a81830196032402a916103f237a4304881f25294586944926904ae35fa715c0c90186450c0ef91b31b9535fe02a87090ff21d840ef800f000a45826b1d2890306032406180551ac649a412b8d7f25421c243fc87612286077c8d98e208e13015438487371c5535fe6b1926904ae4a24064805501b2034c6b0921724e235fc6e580ef22864a968b18128a543358c93482572512032c06480552542207c38f875f03be079400685790172186c951c43122714a869449294a4d34a240c080552432374c06c926900c1358e06480bd1ac609f294ec6ad17f20bcc5df52958e6a4a0602a812e9ac707e492992890306032c06480c300aa0c5494a8257253a4a846f28df324e208846b181990c2e01e49408df70daa0c02950c183043e388410f80cb017a032413d86170476389c6b384310daa01e405c83010e3e207c3ce529f9b96087c6e35253817a032406c80d31b8e494c6b0529d84ae4a2409d80f50306032c06480550c12207c39a87550f3a0c049458ddb0daa4a6e30b8de0a517030c02a86ad25154a56944813b01ea060c0c080cb0192030c02a86ad1ba637b406c821f1c2e182440f87350eaa4a2e094819301da4a2a944c13b01ea060406580c90d5a4a54150928903f238b46f6821f1c2e185c73092998bb2437472b5297817a032413e5295830245048c09141172a357401781831b4a4a3c0c08d9f04ae364c06c805501924a4c05c871b108e1ba438c88450e9e1c04386813b01ea02f406186ad00c2074c1e6815502b2064c0478315044609da1e6d1411b26032c06186ad004e03b407c83e7002a35e46d083cd02c202425cad1410306369494781811b3e095c6c980d900aa032494980b90e3221143a78701242e35e4018806103f236545ca91c6a52701f403c8d99252349c46ae528f8d5a10b4946d0dd1b414a260c080c90186015435682a12432374c06c80610e021c0c42288470e321cbc3879289016609447168e17243649c411082231ade0094047928b82b20552944c18100aa4a246c480ef02554a260c08dd301b2060c72e8055242e35bc03c80b9085a474472b51819c5a0a846cd4b9582b245046ca8d9323022e52943c0bd01921ae435a824b1b8e460413b460984a2067c03e871f0ebe02e40f385790c12186c89c8e7ca50b098490e528381e601f416d82a1028627e48c1d1a10e7d45f600a80b922fa1ba23b8c7f90ee137a66f48e13010a460a940c79b0f3e20dc3fc875d0e42079c05c8579086242a489c421f834e087a93fc0cd08d549f61f38e328f6720dc3d9527b834e092293cc25d1bf149de07b9148a4eb093c07092711bf2094c7039273864209f2938c081046a0872937c42523ba383c935c2630c2d49868e080b8a4bf012c11b925d834e071292bc84724871c6c05c523d81b23722916ce1305b638b2913c08524b1465e92a831a843f0214119821e9ca706947294d0f80aa034c0478063173f478438849f981e604a24f6c2db0421223e0c0883584c20c3a402c07d04211e363328d0e82a7020c35c86b70d5a097c13b80bd01c2054c36dd11f01f205f2347c0830d721adc3568019009e012c921456185e60c5a113c25d044106e62c9861a81eb0a640dc81830302032c37b868f0db60b2c18a91410d5a287c502899f143a089c07a922d1b4a146436a8a0f247a36aa07ac0d9143e19cc4e182850cd60a64041897d0d5a1a8c3c680ed0022003c07a80ef02aa489c0ac878303261eb43a98843106a20dc6878645100a16d42d485608f1b03643568a05111e270c50f80550532020c37b829d0d6e192432c81290e5e1cd4422881f0e9e1c7c91a819702b214640aa8e5d004e03e417d83e71b1a02e4735816113f20f1c2138d75094227b42088e70844f1ab45028a1f1ba6376c28c86d5141e48f46f041b98dee1a3c36d82cb062a015414c914101060a744be86ad0cb6193c3518153223e056407680f9143e270c447899f143a1e3491a8d7f02521cd4113881f015e1dbc6e68321173e0b246e3825f037206f48cb82131b951e3e42d877b909a1e3a113c031050a19ac02a872f0e6a) (q (ReplayFast.packedGroup 6 0xf3406c82f500aa378c38088450e5e36d4373c0f302550f360f1829d0312036417a8055246636dc72780f3079a37ac3738de2879b0bd46db807b01b2015410f8e1522da094405c842d23a239220f1c2f5079a36d46db832103c50f3606c805500f603cc4fc92350e5e1cd40ac815d108a207c0f187010e3e1d7c6f183cd064235b26f1c05503f200cc0304d6d9ada471c6f54ba585e2036417a8055174a378c6dc8e2d01e627e491a872f02b2057442291e91ade1c0403191c7006637b26f1cde3174a036412b8d7f03f2049c32d864f05920bc417a80cb01921ab48d980f51b6a36bc10f86171b8a492686e920ea367036412b8d7f03f2032c06480550d721ab4359807b01e627e491a87350e66207c41b81e30e3e1e6c19780b905fa185c16d813f0d1e39ee3008bf49bc72e9417a82f1019201546d88e0713f246cc3998d65106e1e6c9598df904a6360e16d82fc974b049c17a865b0c9e0b2417880c900aa39ec6d88e0700f603cc8d98d65249205640ad8d832276088c9598df904a60b6c93291c71bc606745d28210a4cb0bd46d88e071bf20b6c35c86b3065e325460f924b0bfe383a925c0cb0192185a924d1b31aca0bd46d880c900aa45ac16d92b31bf146ce17a8db100f60bc406c80c9018601540ae819322d61d5416d881f1bf21c4c10e8223005e023a8b5c0f300f645aa73dc2f501b201541508db901e639ec0ac924a9cf70a84093924885e3049c18a82f1053a0c2c8d982a11cf649268f49249005e00cc6b78ded238e4602924c2f51b7248f607980d92447015403186e78dce1c0290cc0c9018606640cf9222a3d3049c17a818b070a48f472c91e91caa0e3c90c523d872a48628f4c2f51b7203cc03d80d9019602f402a812b0e5e2114386874f247a0654299846507d210448f48d6ea47b02f4061815b02ba36246b7804923db10440534e7b85ea0a7418582a11b7203cc06c805502b239ec92481949cf71ae435b82f502f20a7418582a11b7203cc093818b00aa04ac39788450e0239ec8f692198952396a8f6c3850a66032c05e853b1cb20e3c23284111ca939ee35c86b705ea05e40ac829d06160a846dc81270316145c06c805500c600cc73d9180a3670c54178829d0616381c17782f7138d45ae0a1916b0e7d0bc618a80d905ea02f4064805505e2078c6d8807b13f21cbc39a8845103e1c3438f91ed017248646f180331bfa381413b9275044646cc6b2521985ea36c403d831501b202f40648dfd238e09dc6b28223242f00bc8d951eda4de37f20f1c2f5017a03240f1827d1b69078e0f180d900aa01ec4fc872f0e6a211440f87010e3e1d7c94b8d6b079a00bc0fc8060a3b715e430d51b382ba023a347ce27043e37da0f1c0d9017a032402a868f00f627e43978735108a207c380871f0ebe078c0fc827d079b032c0648de9033e094405c81e7235615e430d8e4085e30c5417a86b90d6e05e4178868f00f61ae435b82f502f2015434789f90e5e21143808735103e1d7c0f181f90e6620dc39f80f302b203241e681450286139473d8de91c72081c0c4922c9cf7032493892631be637940c492831bd9078e06c80cb019201546bf806104a2096400280331bd2078c93885790c36389a347c0d905ea03243478d7f04a236d49388db28d1f0bd406481f91cf50f3602a83cd103e1cd409743cd81b21c1c1e6868e9cf749946da43cd8d721adc17a81790d5a437401980c907991a3e35c86b705ea05e4064805500c207e48e883cd9bde498c71942f185ea056406c812700aa1ab46d8807b01e627e439a8733103e20dc38f873f028605148ed807b0cb6193c2728e0d03120b247038bd705e20f4405c42f58196032406186ad079a46cc17a868f247a4ab49588df9243608841118025005205541f381591c1201fc6fe929524e2207c6b28713011d1a3e06580c9244e39ec8f692a90d1d47b6356807d00fe47b2347d227030201543478e171b96036490b92270196032412d81b91c4d1a3e94382f52366060402a868f00064864094825323451a3e94382f52366060406480c300aa1ab43478155004a03b40948735103e1c7c05c825304aa07c42c98e60a50f034c943468f8d1e45840c0868f2516015490bd21701714a2e1298e2c8d1f060406580c900aa1a3c943921701724a2612982550372398290bc2f52366015490b871ca50f04ec07a80cb0192036406d8dd91ac2455494d8dd68d1f0564913813b01ea015404480d32512088c105822501721c64422874f250e069434781c4a513034c17a91b300aa023c3889217906e1ccc0974e7ba44e0bd48d98183030202f406480c300aa1ab472e8ddb1c42036403e82531cf602e438c871d108a20dc386874f0e664a2c094831501da000c0778e3902aa363413b8159242e088c0478d749cf7060c356926885eb46cc1e6818303021ab414e82f51c1a39746ed92271c4201f412992891be639ec8cc9269a4d24ad686e8e6aa4d3032c064842f037239f273dc2f503060a741e68e0d251237cc9138e21027603d406580c901861ab40ff81ef1cf600a42c383e71cfa1c3e2ec8e6a85eb0f340c080cb0192030c02a86ad24d248f47038dc9240e4ab49588df9243608841118025005205541f381591c1201fc17a88470e1e023c6b292b3a4e237f217ac71b0ea202e417a8192a5630f3409d80f50196) (ReplayFast.packedGroup 6 0x9ea929c31504ed492603b922705ea48ee07a9217a41e37121edc5d907b5481e17a8077244e36cc02a9206a42701dc9138dcb05ea36cc02a86b90d6e359c0bc815d23da3884903c1871b3227e48b582ef032547b635686d509ca2a828f5c2532541476e08e91fea3ab0a740f751b3a3c21f3a693c077019603246938e2d03721f02693c0cb0192349c8d586171c81349e03b92271c26094c17a8db505b6349c8ce80cb0192015435686a301721c6c423873d0ed61ef486e8e33228e06e472085d918b6311410b821507ae1b4c273916d834606848a9c5f52121451e12982db0022004c0a483d3042d44e62c581f09af739740c38d9e992b1c6405c40778196032430b80768ec3161471e42f185b6310a03bc077030a0bc4301c60304b2096c70346039c1e095c73042f18c0601dc0c282f105ea032406180550ec2383c6e28de11cc239f489c807b01721c644228701192a389c11081a71bc637da64ac2f51b8a01ec02a913901721c6c423876b0e7a02f435682db033e0844111913d22a6051a3b0c60300ee061417882f50d5a1d847068e5d1b86325471082db1af636a621792b49af73254710819f05ea370c03d80550d5a02e438d88470ed6085c68fc5d92569325617a8dc300f6032c06480c300aa1ab411080290332069c1f38df31cd607e4019842f1af51d8630180771a3e1d846d48c951bfa03248b6914703f237a28b6c0c9033637a28a3c43100aa01ec05c871f103e1fdc38e88370eba1acc35c8185065e1c540ef829d228e10c472b84e50c0a148a8a3c6d522da451c0f1516d8d5a32048a3c4e51c6536a617a8db48ec3347c17a87611b69347e218860305ea1ab468f80f51b62492417a80cb0192030c02a822124e2087c01481991abe36bc03c802f03f235ee05c8bcf8e2a1c642bc88450e022f3a68fc4310c0601dc0c2805500f602e438f881f0fee1d8464a8d7b1ba6347c6eb4d7b8862180c02a807b01721d8464a871f103e1fdc38c88450e1a01dc0c280c9018635ec36a852309ca386c10e92710446485c6b84d7b80f603240618e17043a49c411192171add347e36a84e50a45325606580c901861ab41e283e7005208848f747618862180c02a807b01721c7c40f879d0e36211c3de876b00ee061435690dd00f610c435686a30546381c90c8d291cae139417ec5d9188a084c67a83d907b60b7436882fc85471ab435186d505b6311c1818c5b09ca138c2eb85d11c1234ac14fc2a3053e42421e6c6ad079a374a390c5d91889180e03b818505e20bd406486ad01b2034c06d8dad1ba6376c6f08dcd1ac2376493891551b960f366eb82db0bb21394622407785e201dc17a80c9018601546c88d971b4a01ec1e6928f0c0636641108029034e36540fc924b1b560964390871501a64a446cd47218196193c32c85790af636a41c183ab09711c568a381e08c0701dc06580c9247601dc6cb825105e2369494783cd05ea364403d8d1f00aa1ab435191d11b4213942ec8cf5188a1b4416e8d9301b202e438d88470ed61ef410983d907b60bf62fa833906764242178c077030e365c1788d9b24960bd46c881891b3e07e46ca821f1b320b6c1e6807b04ae364c06c805505fa36ac35682170ed6211c86e871b1b4210bc05c42fd8d5a36ac2ec928c85e301dc0c38d970312367c6c9865b0c9e0b241788bd703c60f3417a8d9100f6095c06c805505fa1d843fc872101720f448e88da085fb095c0ef82ef05ee2b92178c077030e365c1e682f51b2201ec0c48d9f04ae364c06c80cb0192015435682fd03c215e430d8d9b1b5643746d0842f01721c6438d8845108e1c343b582f11b320b6c2ec8216879b03240618199033e08846cc42fd80aa01dc0c381891b3e0bd46c88d9301b201ec32d864f0592032c06486b90d661d843fc872105fa0cbc64a860324750bf60c380771b26036417a8d9100f6365c0c48d9f04ae01543b087f90e4202e43ae88370f361db438a80cb01920bc46cc819f05b60bfc10b860b24750bc617a81871b2201ec6c980d90192030c10e92710446485c6ae40778cb6193c093807705e20f346bd82ed05920bf25d2c6ad085e47aa17ec25705420bf45d282f51b590bf617a8dad03f20a8412b80cb0192015403d8dcd24a64a7c0cf82db17960bf43cd879d106e207c3ae860d03ce476c6f04d7b80ee35ec6e94e2b8bb2385a6bdc077017a03246e792731b9935b60c48dd2979f0e0c1c28064906721344198644974b015407992a51c550f3618a807707991c161118210879b02f4064827d1b990bc603b8dc883c71ab494e82ef05ee311a0e9c6ad179e320417c8c1280ef0bc45d281d303c601dc14e92331c0901de0f182f1174a074c0c48e0d240e475403b82f51b62036406580c900aa27e491a873502ba207c6b2871f24e202e46fc8255255d078e5d282f11bfa074e0c480d905ea032c06180550d5a078c1e68d6d0ea61d5441b881f0dda1c14399871f1af601840eb81d31b6a38e403d80f301720054216833524f935ee02a8003025535b61e681e30312036402a8197032605646b6872f0e6a211440f87010e3e35ec030802d005e00d471c8539017a030c6b58e3123da38da6bdc18901b20bd402a81d71b6a38e403d8539017238dc8d592131c8135b606c819302b235b417a80550dce36bc09580ed01de35ec027811a9adb)))) (q (q (ReplayFast.packedGroup 6 0x39bc951807b00ee01540608d8d1c36095405c871f103e1e746e392871bab0c3c72483211c65371e2728e6f04aa0b6c36a82ff062a09f471942a384aa0a8a6c6c0c70eda139473792a300f601dc02a9259044238240128199034e09646f780b903f21c7441b875d03be0a7409c83131a3e0a8472b476d8eda1bcc1318e389b130c847274d27857627e468f41b980aa49641108e0d034e095c0dc8df28edb1bcc27286ad21ba098c7194141828202e2379c4430c2d0f3635c86b5010a087411080cf034e0f32376c5790886186a1e6c0e304990bd61348616837302e40fc803302831c748f0806480ef032406582f50282034c06d80771abe36fc8aa8617249101de0a080d900ee37340dc91571b9d06e60a080d901a6358406d8dd922aa375c03b92271b96492c6f085d90d5a374c0dc82db066e31146ea83cb082230ca0dcc14101b2034c6b080db1bb245546eb8077244e372c9258de10bb2373405782f5233a374c1e682db1bb6061c6c980f30372371c0d2823b220506e602a8033033a1bcc10b414180ee032c06486ad028243740dc9248879336ac73080f305b605220a0c14105ea01dc913919d0196032402a86ad1a4e06240c38ba524960f2486e86ed0eda1cf4423871b1bee02e23b6c145028e03cc16d8d9e8ddb0324065807703122e9417a9227233a01546f2876d01710f269258d27030e06240a082f500ee489c8ce80550d5a05646c48d8d21ba44ec90f80f305b6311c62281490c161cfc6f09137106e057421383c90dda1ccc6bb89f91ce630ac8c991349b1b05646c4924b0192032c03b8d2703122e940c3814105ea489c8ce80bd00aa1ab405c87190e36211442387010e7a1dac3de913d21ba3634079814905b6374c72b91e907b645b600380629b1b367c6d0914707b5362692580c9019601dc6938189174a061c9138de51b19349e03b92271b12492c06480cb174a1bac12a8d2722ae38526c4d24b00ee349c934814105ea489c8ce8055017236248ab81850dd60bd403b9227233a015405c871b108e1ef40a086ad22da43748cf801101e60f6c6d0519f85ea49d403b516d80ee489c70a4d898e36211c3de876b0e7a467406580bd0d5a36240a38145002245b416d8e6121ba0f6c72b516d8e3e207c3fb871b108e1ef470b91ef1b96388471383d50daa0fa428f85330a7214dc70e8e1f074a11926c4c0bd01861ab40ac916b227a45b46e990dd02b6057472b8d891ade176402483d907d2029a8b6c6ad05b6311c62290dd0e1f1b54387513d9bc2398489e82db044605240078210a2d71ab470b8e211c4e457636a8a088e471c8c05c4d2d85b61a8c2ec84e509ce451c62d8215042e0f5c69686d322d9347e6d284e51b411c1673e84e5226d050603b80cb01921ab468f8189030e1c145d281411af643740dc8df7a43e0b6c6fb913b9b5610bc6d04df780aa45aa6bdd227037237925d2d289244e385c0dc91ea82831c1468f818705ea01dc913919d0196032402a86ad01721c6c423873d0ed643740dc876d0282050c00780f3042e467c6d541419a3e1c143b6871d106e1ccc0c4851702820b6c6bd476d8e3a20dc3998719108a1d3c0c48077244e385c9038dca8e0b347c0c3870524961db45d28de08edb01dc9138de5016e04f409f81591a4e0bd48ce80bd00aa056c0ae8df7085e47446d08d8b1ae2471c89d8def04460674108876d106e1ccc9374df782ba02dc09e813f226e44f46bb842707a20f1c111823b1ce630cc10a8df723261db441b86ec9bcb47bc2178e268e0b347c0c48077244e494c3828d79a3d649f2382cd1f0312061c929813f02b20bd403b9227233a02f406180550d5a02e438d871d108e20dc39e876b0f7a1ccc6c690dd0e0a37846b68dd7228e17641eb821507d2023411180ab1ac11c1609e813f02b2061c69382f500ee489c8ce815b02ba49bc6bc8d5d238e1c126c6c2f500ee489c8ce805501721c7441b87330e3221143a78d270192385c8f78dcb1b32389c90991c713f2379414e92929a3f0bd403b9227233a015494192691a3e062c92986eb04aa02e438c871d108a20dc3a787331b1a49cc6d2915d1bb549ce03b922725060bd468f818b24a61bac12a9269233a1ab427290dd233636826c6c2f500ee489c8ce926900aa4a0c68f818b24a61bac12a80b90e36211c3b586ad02b204fc6c6813f02b20bd403b9227233a349c93480552506347c0c592530dd6095405c871b108e1dac35684e521ba375c0ad815d1b1635c48e392732275494e6b180769a3f01dc934922725060bd48ce80550d5a061494382db04a602e4945871b108e1cf43b5924b0286003c10882170446494c68f8e7ca4a70bd403b9227233a015405c871f103e1e7469380bd0192139489b86d524a60bfa934c0cb01921ab430b92a324d14a2e0ac8077244e4a0c0c2928704a60b6c17a919d00aa1ab405c871b108e1dac925928b1cfa36366ed90dd02b605747358d8d1aea176489d822304294a2e94382db09ca44dc36a89c6a26f1ab489b52878d5a397486e84e51cad4a0e8f784e51c4149f670b82551cc135ee9378d7aa2bb064c8ae89f8a4eb489c8ce805501721c7441b873324de3672291c6d50a4549ce11182f500ee489c8ce8211042a06746fb85d9254d3656111827a8e0b36646ae8d9522760674382526f80aa04aa932c0bd0192) (ReplayFast.packedGroup 6 0x148c0dc8e6b07b638828b6c719108a1c0402a916ca51733ac2ff8ce8a2e337e46968d6485e3111c35986b70aa604f43568e7d1bc21a3c29c82f0834735bc6968e16827b01dc09e81a322e2034406c80d301b6374c6e68d6104c202046ec9269886e033a8b8c13d22e249a4945826b24161f02945d269034638b2934d1710d5a04f403b92690a6204ec35c86b7251603a48cf808110f605e409f8868a2e304f49479171186612dc8d5929aa53b1d3c0cb529b80f6015405c871d106e1ccc6cd929581e649ba8b8d171027a01dc32d864f04c20c3c1898321096e0b128b8d28f0bf6068c35691712527437490f528fa4d2068c6939203251d4a469018d26a51f068c934926b1c594a36298928b8d6e1acc92451718c0645c2944c6ad0a621adc32d864f0d66098418783130aae0c8425582c4a2e304f40d1807b00aa12dc8b88d9ea4fb03848cf52758d5a49ce04383e6a4d3110409e51bba376181462d52079bae48d46d04c3384b237f2618c6b70d6a02241f7841f186630dc3038c30834704f403b865b0c9e0bb40d180d101b2034c6e68de505b635840408441233e47446eb8dc9096e49ac1648d931bc2472615085d9178d467e12f80ce9bcb372c6968d609ae735cc6968e1c815b1cf43b587bd0159068e35690dd0345306e2158bd7a32644da1e3c38b08a50a8e04386ad07ce0cfc1f286b504be363406780e12161068e6f282db027a01ec03b805503460a8c25b8da101e604ac39a8733103e20dc3b7873f02860f1c6eb815d1ae238cc040825f23d10f1e6d0842504a60bb432d864f1c120b240cf82a1042e2f2c3058e6f24d638ca151c13d1bca068c3568077084a14c416d842f084e0f1c1e88c3311ea0a8c8c98e7308be033c12f8e4085471094176865b0c9e2f5c93582a31c1e12dc15082c9178d2f5e17686b90cb6193c35984b705922f5c1978c1a8dcf478c0cb41a39bca094c09e807b00aa02e438d871d108e20dc39e876b0f7a1ccc0d180ad096e1b9c6d041a39bca094c03d805501721c7441b8733027a110488191930345440e02a86e70545348e12f8616834704f42208de504a601ec02a80b90e3a20dc39982db24e2067c10a82a3034617d62fa86109a3b47246d145f580aa15e438a81fd0ec1068e13181a2854712dc6d5421580f60a8a0d1c44105da01dc32d864f0c2e12dc8f482c91b560a8446d41a18182033413d40ad85b6094c03d86a309ce451c2ec83d7042e23d410a8c5b07d217d4007819d0346068411186d30286056404690911a3a348c02580ac9bcb1ab486e813d00ee36248cf9103085e379404292071c65440e8cf825b027a01ec02a80b90e3a20dc3999103244e484e25b86e71b31440e8cf813d2206484c09e825b00f6015405c871d106e1ccc934927180aa12dc3738d96a4d3096c02a80b90e3a20dc39982ed24a712dc02a9181025e366a924c4a90aad484e042813d00ee481e12e91e98d6e1ab435984410a62033c25480e90aad440e12d807b1bf212dc881519f827a3624176865b0c9e389c737808524b2383c8cf83d1096e0b246d58bd701e60a846f08bc7027e48d28cfce27010a496470782ed0c0601ec25b82a31b551a3e38e88370eba389c04292591c1e0bb4301807700aa1a3c12e81f9033608840ef8025053a0a8409c8daaa32709b430b4d89888a362417a8e12a27b0a846bf513584ae37f2881c2a31b313626222926a854703cc15086ee827b1ab486e82a3027a03646ed4d2d84ba49c209ec2a31cd604f472e82a31c721db603b82611b120c3a09ec76d054639f4217807b00aa096c05c871b108e1cf43b587bd027a489c6968e20827b1db41518e7d085e01ec02a825b01721c6c423876b1c1a04f471085d905b6067c10b413d85461db473e842f00f6015412d80b91c72021438d88470dd21c64422870d054601ec02a825d24e208741108d750446066401785e9011e0f2c09e80149b1b021c6c64e61867e03842114d8d886603a406742a38d5a43741514d2b8bfe18148dd813f1565349e3758e608bd300bc04942ff957617f455b42a389ca0a8c17f913489c714cc29042ff8eda139473786d505fe386c16d89c6853f139470486d505b6316c2eb85d11a56138c351871f103e1e7414f830285ff0a8c272910285470a8c3b684e51cde138c951807b00ee01546c68e1b04aa0bfc89e8e5706260a746ea80b90e361c7438f8847106e207c3b587330f3a349c2f4513d9c360b6c36a88fd019e03a471942ff8eda13947378d8d1c360954951807b00aa0bfc05c8dd581b2375a17fc76d09ca363470d80771baa1c7c40f879d1cde095416d86d505fe0c547198dc7818209f26c6c76d09ca39bc951807b1b8e36345e74dc781a638cc9388d7085471db427292a300f6015473380db1b8e093c05c871f103e1e748818e1b054644d672b82611c650a8e27282a304be38ca151c4e5054639ba881c25d1c65371e2728e6701b61db473784e3254601ec03b80551b8e2f3c70d825501721c6c38e871f108e20dc40f876b0e661e742f48df71cae0c4c14e8d269bef39bc16d86d51be7399c35b86b30aa6375c29c8c4e8bd301dc2f48dd59baa395a2f4ce09033e0954695807b0d460b6c36a8211042e0c0c2f485d7053d2f3e02a808524b2088470480290332069c12c8def017207e40198bce9b8f139473380db0eda)) (q (ReplayFast.packedGroup 6 0x1dc02a86b90d6e1ab419d830f06260c5414e82bb0da2185c375890b04aa02e438e88370e66147c0748d8d019e020448f81790bb2227c6eb815d1ae1242e03b8e1d1b96366407480f3019e48d4040815d1acd1b4603d80550da2242c12a80b90e3a20dc39984350a3f01544fc8da286770bc4055825f244e04f403d807700aa34a430b8ba501721c7441b8733107a147c19d8d78907b396469380e91b1a20f4067433b8d5a0cea6bcc6ad1c4e385c70e86d501d224940674d298882110c368890b0e1e0ce4691c6ad05b61b54623490b888610d473946d1886a387219dc2db188e23ac36a80cf01d239ca178c2f1015601dc12f831305760a748ab82ed0676489c3688d9e85e30cec055825f027a01ec03b80550d5a2e9405c871d106e1ccc17891930a3e349c72e90dd23d220f66d48e568a3f097c913813d00ee1ab419c851f0e430b6c47591e88a3f015490943398d5a388473e90dd05b61c8473542f180f6015419d80ab04be2e9405c871b108e1ef4913813d0d5a1a8c41e82f11a52385c69390dd0672395a178c71f103e1fdc28b80ab244e04f435682f10daa311c28f82db0a72372a41ec33b1a4602aa39ec3ef12150cee055825f244e01dc19d831322ae0a7415d84430dd61b4603d80551c2a095405c871d106e1ccc4fc8d9c87db20f40cb433b8156489c2218d79027a01ec02a86ad0d4602e438d88470f7a1cf46948e171a4e43742208e571cba0ce62ec929b188a33d41ec833906760b7436883ed21211cf60559227088635e403d805501721c7c40f87f7027a1ab494785230e7a0b6c3b6cc450bfe311a39ec4411c4102ae055813d0eda1cf493586eb04c201dc18783210d5a392c86e80e91c92033c042891f0bb2385239ec76d015601dc223928904c20bb439e8d9f8c2e349a3b6c76d0156098403b830f064210d4725476d8156110c37580c704c201dc8f4873d99ce111c35b86b30aa61cf43b64ce780ee098418783211b9d1cf609e86ad0a724a2a17ecdc9088e1adc35686b30aa6383429c8ceb19d2181c67341b984a2450a055c6ad015606e4212926b252506e60dc80ab1cb201ec02a82fd1cba10dc935860301721c7425b88371b3e1ccc94a42fd837202ac72c80e91a52381c09e807b00ee015435686a30e7a49ac3018d2701721c6c423876b0f7a437472b8da9019e097470b819f05f936a635680851c56247a39ec1b901561c3e21a8e58815704f403b86ad0cb6193c05584250e1e14c4935853321ba12dc164913b03c61cf48ee82a11cf51cf6881872f1bc2211494e470f8d5a1c3c9518da91cf91c3e212926a815701ec02a80ab088249ac30180b90e3a20dc39992710156110403d805500ee04f4935860301721c64422874f0d5a14c4299865b0c9e085425b82c91b26078c0cb40ab837204f403b86ad1be249ac0558e0d1c16383c36a80e9188e249406782db24f102ae03d8055037237c4935860301721c7c40f87f7027a1ab486e80ab0e7a0b6c622870f188d1cf603b868f1ce238840748da48d1f04f4291414782ba47b2055c07b00aa02e438d88470f7a1dac39e813d0d5a39cc347913701d20b6c0cf914707aa23ac0a3821107d202340ac8223015635da6f8c1b9027a01ec02a86ad0886180c05c8719108a1c0421a8e711c1639cc36a8c4705b6387410f8de31be10f2642387bc837306e422380770d6e1ab435983c91c3349242984da5810a09740674cb9810e0f921e4c4410373111c09e807b00aa1ab40dc8bcf0792381c86e8e5724d6180c69380b90e321c6c38e8845108e20dc380873d0f7a1ccc94d80111caa0e5472d84af0256367a5e7c6ad0852109c95a43c9837204f403d805524d6180c05c871f103e1fdc1e48e0d1c1e1b5428f85391b910f2635690dd00f6015405c871b108e1ef409e8bcf072a386465c82db188e369403d813d0e36211c39e83c9095e39e265cc71f103e1fdc38d88470f7a04f403d8cb90d1d38661c2807b00aa02e438e88370eba1c6c423873d027a1ab419a801100260e0c0a4857903ce0be45044bcf8d5a437438d88470f7a04f403d916d179e0b6c62382f11b4b0f6c73a4bcf8d5a437438f881f0fee1c6c42387bd027a01ec3478da50daa147c65185351c3209745e7844f07a938668f78e1f07aa0e7c1f58e18a53f0384067515380aa02e438c88450e0201940028714837304f403d80550d5a1a8c06380cd084a06e472e8d2921ba110c72b86031a4e02e438c871b108a211c386873d0ed61ef494d80070022004c19c833b02924a7c70b82dd0bb233d410983d90da2454a94fcd2d043a35bc11183ef01254a6e1ed83d51c2e0fbc6968d6e9cab1ab486e8e57027a01ec02a86b70d6a0cd40038011066e01940a28e5503fa07e40ac8e5f1bda0e8402991c7083e0dba73ac6d51cd532e622386b70d5a1ad46d286d50a3e112c1ea8cb923de34b420f4da59cd638841ea8d2d07de35d20dcc055027a110c212807b0c0602e4947871f103e1fdc94d81b9072a109410a85231b4a12bc73a528f8e36211c3b5873d00f644dc3479147251d4a6e2128e0d0a46383a0dcd16d03714a3e38d88470f7a1cf421280c1018e04f403d91370d1e0f5416d83e907d60fbc0a38e651aee056402680a683731ab486e871f103e1fdc38d88470f7a04f40dc868f05b60de461141b9884a0334063813d00f6) (q (ReplayFast.packedGroup 6 0x193c096824f061e0c4c18a829d027a020c8a0917702ae0b140ac802501da0c8411082a3121504f60558077049e0c3c02f8c091b6904b609680ab00be03d409e86010dd504f60968425240602aa096c05f01ea04f4055812d0e32099c137833a8e331ab4041807702ae03b4012917702b245040558055061e0c4c1108315053a242c03e80b90e321c7442288370e9e1ccc0c981291b2504b6096813d8156017c03b865b0c9e09841878313064248ac16240ab815604f471643e780aa02e41ecc0550e3a20dc39991d5025104f635690dd027a0f6491380ab00be0cec07a43d981560f6409e8603015604b4347807f0d5a020c03b815701da45848a0805501721c7441b873300aa366c3908dfc87cb1db46d5433b9c66384c2ec8e40827b110c8c980ab088604b4041914100ee458435681570c2e09a4076913500aa04f46fc8d971c1201f40958735103e1c7c19d80b8827b110c30880ab025a45048b0913502790cee32d864f059202ac02f80f50d721acc1e8833a827b02ac8c08d9b0ec207f46bf412d80be36d2055c05f01ea1ab4387812d1a4e4a6409680ab04ba385a096c70f00ee1adc35686b5027a04b4913825f03a620f43e08447010e0f941f38e61233d04b635690dd0e1e180c09e805f01ea01dc02a86ad124a020c8a0917702ae074c0ac802701da03e412e891f105e27e42ec8e091b42362c0cf84a9054200c4734812d0e5e1cd4422881f0e4a1d7c08981e7091215e42bd8e6307060e8473649f993f2386a417c0551b56363c7138e0f054200c40cf84a9105e39e43978735108a207c392875f0226079c8a184890af207f4732838307423a0248fc25d0d5a020c03b815701da450402f80f500aa247c4fc91ef1c1236840cf82a102521cd440f875f0bfa079a4fcc6ad010601dc0ab80ed2282017c07a805500fe10bc2ec8df91b320a840948735103e1c7c05c80d91b95247e356808300ee055c076914100aa389c73e882f00fa4a8c39a881f0e3e247c05c492580be03d402a8dc51b6236f43e0807f085e087c6968daf1abe066c0fc80d30bfa1c5248fc0d91bc1074e35c86b70d5a074a3e0c05f247504f638787c1027a489c8f580cd0e1e489c41e91410d5a031c03b8157004a03b48bb8159084a494414e891f1b1a078c6d18e1d00fa1bba48fc0c1019a017c07a827d062a242c48f85d9240d247e6d592351bc1242e6cc92351b9520f602f80f500ee36fc6e28d8d241d04f602f87c1019a031c38780770d5a180c41e914102ae0094076822121ba04f421a81e2907b10d46df47c1819a031c38780770d5a20f491391eb0f82055c01280f903e2437491391eb00be036c21280f500aa162c485807d01721c644228701123e176430f8e6c923f036c02a8d8f1d0200c41cb80629217389c30f8e24907b1c3c30180db019a031c03b86ad0f8245040ab802501da088486e813d884a017c07a8055027a01f405c871d106e1ccc41785d91c121c846d0482f80aa36ac3908e0e827b109406680c700aa04f46fc8d9900fe0a8405c918b23c91f0606d8425019a031c02f80f500aa1ab46e290dd241e36f410f8d2d043a01fc6d78d5f044602e401983ef2382024a3b6c5d91b311c8615081288e1f098c37943cd8d6e1ab435a80830102021c6af841f0e7a36f2178c2571bf1074e041917702ae03e40e980ce83c7036406d8dd883a703840be40ab80be01dc3568db91c2e020c055413d80be01dc3568dbd1c3602ae8d6815680bf02ac06c8dcd00be02ac06c8ce680bf02ac06c8dcd027a02ac0f181d301b601dc02f825f0e1e20f202fc3cd027a02ac06980db03c60bc435681d31ade349c70391551cae176458c83cd03c6349c09e80ab01a6036c1788d6f22aa395c2ec86ad00be07f464f83a71cbd182e41787ad0f560c6a0e9c1d3079b02ac06c8dcd0156034c06c8de485e31ab471b8e591ce635cc16d8c450bb2437473341e383c610e493580ab00ee036c1e681d31c59078e05580db01a638dc72c8d7303a70b6c09e86ad137502ae05582f10d1e182c17880ab0d1e0bc42129193015638b4178813d0d72196c32786b307b210b471c84b7065e0b240f181d28da31ab495a468fa35639021e6ce371c2609a41e6433b83c60cbc0e942f587d2119a178c2f1015604f403b86ad1c6e0cec17a8e4107b210d43478e130bb22812347c2670799182e17682f1015638dc2fd843925210bc609e86ad0cb6193c17884250856109c5e791371836480c86e84b71cae38246c482c91b4217d616d82a1177d0f6635691a885e302ac17a833b0f82453c178807b00aa37f405c807700aa1c6c38e8847106e1ef43ae83d91c2602141338221062637a40cc829d03f2077a1ecc6ad21ba38cc09e807b0bb20f6c1ec8b19066e07f42268e311c7a0e8464f433b81560bd409e807b00aa38b4720833b04b6021492c80b91bfa1c7441b873324a638e403d805504b602e438f881f0fee1a3a17ac2f50886480a28fc44323250bd6055807b1c5a110c17a91931c2637f489a819f0be90cee356922d0eda3902178c6031866453a151c2511bf902ae09e80770d5a02ac913825f05e2109419d8d7b0c2e4a8c28f8d27085e0a8c07480cf124a182c48f451fa54604f403b86ad0e420ce2151c6ad1ce2399c151853086771094215842717ad0bc617880ab04be489c09e807b0276) (ReplayFast.packedGroup 6 0x2f416c833907520f3432d864f05920b6435c86b702f2083c16d83d30bb229a41ecd23f23fd0f4e7078de11aee36ac150815d14a1083e35686a31c4e34946fc8d671b32372c150815d14aa294452c820f14b90ce616c80bd0cae193c36880410baa165c38c82db07b2195c32785970d6a1adc7078dab1d020a845e283d3083216941d18bb8828f17d42cb909a815b1cac04580bd0192030c0c380ad0e1e0ea48dc8339003601041108146867302f403741478d5a051c16d87050672348c53186f31bc11c1627287051bb635d42ec815d14d1051e7138d671b96051c710470f80be1ae435b8d552146354469d8d231a8234b40bc81471a6102b604581870e56180c06480c30e5e04dc0e9807b0e1e0b6c1788e7d0672376c738842f0bb202b406e88470e3623c405c42f189ca348c178472f8d661adc2a9805f0d5a35548518d511a9e34ec36a853919d51cae925808a8e3338746e58df91b32109c06e82148da31ae435b86b5083e05e438c82db07a61c841508e0b1b921b446b247219b26368c3688d5c8e3338746e58df91ace36641f7815d0542294a387c6b30d6e154c3568e1d1b964a0c710853917e233ac17c8c428da735d46ed8e710da305741f78a5e8b9f1acc35b855300be1ab48518d511a9e34ec29c8c4287a71ab45e38bbf079e2eea16cc05f1a820b6c16c408b8116017c1e98d3883a7074c110408b8116017c1e98d4882af021412e81430441022e03d81570116021412e821d044634b410f84e707a6173a19dc33b0bfa473a2fac0e5003617561d7806e8b9f017c0988d4c89cf03a41f2c435019d0f4e045808504ba088400d80e5019e0de4037413180be35542178d3f00b204c219dc6ad17e630141e78be4853f03a493441d381ca050a0abc08b0886097430b4143803601aa098c05f1a7e353c69e8d3104ae00e41f780d7025b4984049408ba33a017c35c86b70d5a1acc35a815703a6180414f808b1a92395c69380e50bb2050c09585310952155c1d4806f0086011402091b723fe092c6f68d6f044a28ea095c05f1a921ab494386d1075201bc0218041236e47fc54e408b8cb6193c164812d05b6022c7048da11cde01640cf80f305422f2c5e38607254a079a045c2db0cb6193c164812d0d5a0b64072808b028604ac62283e50bb20a84707412b85b60b64072808b0d5a04c429884a90676383c6cb91dd015a015c07988470e6204aa19dc0e50d6e1acc02c82a11b5644ec05688470e3602e42ab8d930752035403780411ab9050e220833a8263139468f82a11c19022e16d86ad11b2236c5df8bc707a20f942ec83d301e6383c0cf821502621cd4399881f106e1bc43b7873f002a08440a1802d0116088c0ac80a51aed0b6602f8d3f1a6e47246aa429f83a6180432d864f02ae0b24096805f1a82385c70d8df91b32389c07282a1085e0a7c10a82d90752372c06a8d67079b010403742d98d5a1104946429f8d5a388494186d517f1083e16c84e70da617542e7909083a7196c32781570592017c35b86b504c6484410782991b7236f469c8db11b2236fc07282a10886033c04081d30799083e90881570d6e1ab4359820f0886386490882630cb6193c16486b70d5a1ad414f80e5019e020420f85f51cae4a1c72c873d1add17d635682db11b623ac47a88e71a3e0f3c1508e08853f196c32782c900be1ab469f8d371a92428c2fa420fa422098c32d864f0592017c35b86ad0d6a350470b8e1b1bf2366407282a10886033c04088e111be074e20f83cf11b9055e0ab870f0c0212dc10780e5025a1ab414f8e571ba64a1c69385d90da20ea48dc81d3153a05746b746d19cba374c35b86ad0d66154c72c853919d10a7e25b8601233a0b6c38c87211c12375c368805925461b546918df3053e0ea405c81d301aa35c2390c2db096e049c356842f0bb223c462284e5015a376c423871b0172035406e8d751a3a0ea40e9471985b612dc07286ad1bc21c1417883a92372074c53186f382ba35da178ce7d0d6e1acc2a982f11ce5180690b829887b317648dd433b886a0cec72b8df71cd50cee35986b70aa61094096833b1cba383473e8ddb1ce20ce402c80dd24ae02b219dc6ad09ca34a41788dd31a4e14e42ec8ce885e31ab416d8d23188614e46f0420f80be1ab46a48d4d1aaa0b6c2ec8c45096e428a105ce5901ba374a0f1c05f1a7603746a741579c361c3c0ab8db283a701048554157896e3884272916a80eb011c03a413d808245a2096c12d04a60944703412d85e2385a07ac4e51c9d02ae131827c80ef207c395405fa3a202ac02f80f500ee1ab4096922704d60c3c1898315053a0aec0e981e31baa04f4041917702ae45840ac80ed2422242c2ec86ea83a702ac096807704d60c4c15d82af061e489c35c86b306760ccc35683d9010601dc0ab80ed22ee0564055920106260a74187831500be03d435c86b70d66074c485817d04aa083c10586eb1376261490884450146154c4db920d13790f6637987c0867702ac096807704d60c4c157830f0d721acc19d83330d5a020c03b815701da00948bb8159015609ac18982bb053a0c3c18a922700aa074c48580c1084a01f48bc80b907b2364a19dc0ab025a01dc1358313055e017c6db412d8156196c327812d027a45048b082a3911e4a1419082c4827b036402f8dac825b02ac03b86ad0cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x98407280cf084a01fc27283cf1c1a38846ba805904a203548e1802d00d5147e1e983d1802609841908d21061d0f3602f8d3b05321ae435b86ad02f234c40ae8a9c8673017c69c8d3b214634f469880f30072057406a808f028a1c34045c8450e75004e009808b015a0f441e686b90d6e01ac8b480bd06710f4607c923f223d078e07781288027022c00983d08347092c046c0e104f9004e046808b0276004c37b92510036009488f80bd00d60234913805f1a9a350428f85d91aa9004e00980e501160f3403541538346388205cc02706e5004e046825f244e022c02f8d4d1a82147c6aa80130172354436a85d9143d02e60418183053d004e02f92271a8217642178253228234dc02b807f04be353c0f180b90e36211c3b587bd0b9e054c1118213002606741eb8d3d07de498c69845cf8e3e207c3ce825300be0a74041831506021b546a8818323d10f4e02f8d46811b022c04683d180be0f446a4408d8116450432d864f059202341e8d0e5079b010c04186b90d6e1ab4922433982fa45da178c0cb24d5023609d86f72282020c02f86ad1a7e353469d8d3700b2095c03f82a1011a355421785d91a82486c10f8d2d04ba08841118d3d1a62009406a8039025a447c1e7818317f21b546a8408d80fe016402f82632422353c0f1842701721c7441b875d011a079c0cc819f04423502046c2630dd9022e0459227011a147c300412b80520dca046c08d1c5a0234719808d011602b409580e705e20b6c19c814685e3489c709412b8116023405692270256384c16d833905e201ac35b86ad0d6602f406085310aae134403842f19c260bc471c43398d6e1ab435a8043008246dc02391ff0842298c53483cf14bd04ae28f808a811b0234045805f06723522046c08d00be353419c808a811b022c046833900be355402f92271a820b6c2ec91bb0b16354c57185b118a10236046808b04be482a046c08b244e017c0468d491cae385c072851f1a4e1764095433b81721c7c40f87f70a3902360459227011a39ac70d82db079a39bc36a808b244e386c6eb805f1a9a1ae435b86b506760bfc6b88179049637bc0ae822514790f3602f8d4d01ca39ac6eb86b70d6648442a98e670a7201ac0218041236e47fc532408d8116023419c870e867703948a6408d8116489c908808d06731ae417f80e504be489c35a827b229a092a17fc04521c9023602f8d4105b6173a045c08d011636d2046c08d011638b216cc2690c350856022806e842317f467941a38bb239f2046c08b1c66022c04681a283a7469c8ff41a3a26a37f46e6868f1c82074c71c81a31ad6035410a84b71b35083e04286b90d6a461410e41d38d5a13948ae408d811638cc045808d04d247f435a86b9010a09a410e8221034e093402f81d3088a033c06f8d4483a71acc35c832f03a5082e22180ce83a7017c35b86ad0d6635146e68e3901be139406784390aa638dc29c8c7918860bcc675408da496022c0468e32828f0ea4037408d811637f4045808d226a051c0d1c05f027a35120a3c6b90d6e1ad412481791c260b6c02c807b00be1ab46a28dcd1ad6039c06a815d146629a45318225079e0f448e180371b0104c638f80b8811b02340458dfc811b022c056913502620232036c4d100d904c602c807b1c260b6c0cf81470e36211c3b58211044604c20a3ce37084e02e406e8dcc8263010406f80810d6e1ad48df80a923720e8c20c408d8d661ae4045832f0d6e1ab432d864f0d6a107c0bc808d088a14c42ab84ab05921b42046c6b90d6a092435b86ad0d66154c70982db0da613945318c2b1886304c5a2808d03223582056c05f1a89022e04580c3019202b46dc8dbd1b6201fc02c8257249618046e2821f1a5a0874110842f1b5e357c111801b007204c409680d51b5904c602f8d3907e60fbc6dd90991b7d02b604580c90186017c32b864f00f602b46a48e0700b2486439586031a4e487c0988e170346087c1108ded005217d42cb8e5f213615ec0fd8e5901ae1c52098c0ad0e56487c69386030116381c90c8e5700be352405e85d90262062c6b6814707520f3402c805f1a9201ec6b780d501721c6c423876b00de084c02282251bd9051e04580ad1c0e395c3958d270bb204c4327818b1ada487c301921900b2017c6a4807b019602f406186b70cae1ad410580b90e36211c3b582130446051c02080a90baa10642cb833d07460e0a0a3ce591cae1ae435b86b51ade107c0bc83ef02ba2a32098c0bd030e04aa056c08b0192030c02f865b0cae193c39580ad1a9a382473781310592368415081471c36088401485f50b2e39b484d861f1ccd051e73782db179617fc5e341318e5602b4737805f1a9a022c06480c3030e39ac36a813105b6074c70d41319cd6017c6a68df3088e47da056c72b0c06022c06480c30d721adc32d86570c9e02b4164820f043e34b41108179005204c40a3807b00be1ab469f8d371aaa34ec69e8d3100b20a84217803902ba035452c91c3079e2952098c08b0192030c10782210052009400d821d04461ae435b8d2d02f2087c103865b0c9e02b4164872b00f6032c32486570d661ad432c8131083e17d42cb8383075a0e8c34d849b05b20cec17f87210542382c618917085ff1ae435b817905f2476c17f42d99ce635dc74083ef1981083e045865b0c9e02b4164872b0c06) (ReplayFast.packedGroup 6 0x143c367429f84c2062414f4a37831209ba519c4cd08e61e2a1e6c185079928160ca809113f347343a849ed86820dc2137c26f217124963948710923f46cc229481f805e034c40f490b87f202421dcc3b900e123d6287849c9043014441048f1892e0dc2473d151048d238601481ca91bf14ec0ca48dda182072a46dc43508c905c607181710826029a46cc32305ad227e19186ce911f475c4244859867a0db242ac02906dd214e1ca806890a31eac8bd484f8912044a426c26f0c31212e8ef91830289211e24b8374908b02f4189483f882a02a241ec18522c9091e07991de8487091c3658242906f17ac387483184de0c3a417c33d07420dc2416c7cb08a5208e07184110151208624b833d06e1207e0479267042520668d091de86871ac43cf831886830d0c1a086628483012c12084170151204e030915f0ded2046137831090170184380915123bd1db63b6871890131d7c869812890031a1c16042c7a34204a215fc2bf0caa0b1a096c07902591c5602c87148dff1a9437f460d84b218323ffc0d523851fee85f84b88ff30d1486841cf80b2073a3fbc07d13d90f1e06d83c687b701fc1ed45238862148a3f7c6a523951f9603c8d0e8fc71a9484347db8cda42ea3e8c66d21b11f2602790da8bd301e42f447c78d5647623e2c6ab24291f0602f90a28f7b1a9488047bb809e0492032c05500c9018602a806080cf0154033406380aa018a034c05500d1177635385dc8bbf1a9c2ef45db8d4e176a276c6a909d913a635484e88ae7199c2b945758cce15d20efc05903bd024e03c8092842701f4109414580f605120a4c07b0291023e03c808e87af01fc1eb41e780b2079a0f0c05903c1079602c81e4825f015c09743d580fe0f52048c07901211ede227907a852f19ac14b42958cd60a5214dc66b053512463348490891f19a4247448d8cd21232149c66b0525085e03e82168d1b199434646d78d4a1b5a277c6a909dd13ae35484ea85cb1aac17242e38d560b8a170c6ab05c11a463328690891719a424546d98d4a1b6236ec6a50db915de33385768adf199c2b745718cce15c2178c66d05e11ec641f88108f1320fc3c447ad907e2022387c84d0e1d1ca641b87288f57211464a47a1908a1eea3cfc7ad0f551e5e3d687968f071eb43c147778f5a1dda3b3c7ad0ecd1d363d6874c8f3b20043ff479b90021fba3bac8010fb51db640087c88e9720043a5476b905a20623b0c82d10251d7641687c68eab20b4405464590b2191239ec7a110451cee3d087fa8e6b1e843f247338f421f42397c7a10f6d1cae3fc88208e43207c3fb471f903e1f8a38ec81f0ea91ba642386e88e37211c3d846b190aa1ac238cc8530d611c3e42586b08e0b214435846f1909e1ac2322c8310c89005637880148dd31ba400a41b980b206e237bc0f30253015c09446f38cd64882376c67d22291bae33f91188433021410c46d38cda42d2368c04f21c10f8604383e08153020405443e3810e0f8a110c0850441086e042821a843b021410e469b8cda1a6a24ec66f093913ee35684fa89fb1ab427e44ff8d5a13fa27cc6ad09f1029e04080a6814b020405244a38cde128a24fc66f093d126e337849a894319bc250469d8cda1a72350c66d0d411a7e336869e82a3020c0a8414f8106053a0aac08302a903d61e280f4844f021411346a380be46ba347c0452155192602f8d4e8c37017c6a6461780be352a301c05f1a79180602f8d3a8b9f017c69b451f80be34d21ecc05f1a710f4602f8d52879b09bc9044339a1820732198c6e50d9d0cae3bf8175905a1dd20b9c1750d9a05ca17ec5f704890bc626a90ba85471b8c1739088853302fc30c42118a6211ec27f41d38ff21e7a0abc25700b2360c0ab9142839f095c16d91430606055e3ae88370f35054e19886c1065503d6009865b0c9e03d48a082a281eb004c130807f0d721adc0a983132266030c0658185031203d410f8d2d039e089c0bc82230036185c37581d3079a055c2e7829882af004c0a9913304c20c4c06580f5039e185c0618227003601fc0c28189043e34b411181d3079a1bac35681570421074e02f83391a6d055e009826102a60c4c0c4923303a503d60a983d101ea055c009923304c20c4c0c286ad17ea0f4c0208189226601bc58c82f10dd60f3467881db24820bf41de8e0a879b195c32785d50b2d055e1e88299002609840a9815681eb0f4414c801304c2054c189818924661ae435b86ad02f20f3407a83d9153903d60098313031203d21e6c05f21460f32178c01304c20bc418943d182a6004c91982610626032c70a85d90c2e453a0abc313031248cc07a41538a3e03940ab815283a703d46db41538a3e193c32d83d1058a04f40a984b703a5173e35685cf237604fc6958aba8b9f33d43028cf083a70a6435c86b702f2039435691a723fe03d454e41538c9e196c1e882c5096e1ae435b81790a3e039435986b502a636b46e186011abe484420f8dbf0aa614e41f781d31515054e009851f04c2173c35c86b702f20394356815309ca074c44f4153818e185c0a945cf8026147c072864f0cb60f44162818504c2033c2e78dcb0bb2110c8a745f58f421f122e7c0130a3e193c32d83d1058a06142e785f4842317fc10845f587a2147c07286b90d6e05e435686b51c2a469c8ff8a63041a28dc17f824a8b9f)) (q (ReplayFast.packedGroup 6 0x1dac2ed47ed8ed61fb286dc99b12b6436608689f4a1af07c401080cea1a320ec403856ea18711cc3438662a17f1b8c86b50bb808601c285cc641052d42d62ae856ea14718d431b8e60a13314342a9508788f6363c27c48618bc61464430863f0c6a176c8a586d690c314642f18861210d42462f581c1052e1dfc3c087550eea15c431f848c8d1719cc345508d8bd612f42d783531ae5121e31f84870ae94226413862688071c143ae8402a10f146427447b78eda1eda83dc2eb0bee028c12440b9803202e272ec2f7063124f63358e5c90531eb441448b9927a169c45c4f958dc20bc249ac8b90b6224d27c8c67d1e8b1b8434e4f3f81a600bc09647598eb201922a0c5170a813cee33284c31a69167e2cf856e9e2b13547194f1188a23962786cdd30a7d3c2e2698e329e0f116c2ab4e81a1061b6273ec775091539ee289841e9cf33d1c79e815d1de139d641d8e73a21648a2738c36308d539be14a8783108643da72bc081002e02140108e569cdb1d543bf488b8b5a222a735c2830529398e17480810106398a6b8c5091ae11f8e33282f90fc5362e6c586b09cbb430c37948b39076442c37948ab915606f40e188b2915739744554e698aba15c2727c0851c9e39a40ae815f1e8939a67278081010a3bb40ad8f109ccf132c2ab4e658b761a32731c50d02f1352633284bf0e321bc43ba8d4890ef21dc1748bf49cbb06fc4684e1f8b6215c244ac4710919220e04380830a06397243bc89510ed21d64348875021a220a44ac86910f6007c00b811b018a030c189889505f2387a730c48d052a397e3c187dc97eb020400f801701062fd40b94e5d88ea13fa72dc27d0485396638286fb0c41395e0e5824a905720ac3824e558e0a1d542b74e4f810202140418f071f22058479d4e49802e00840e54e418d561c3a710c5eb0bc624c270fc0810106388470f8f4902be3c52710ce211f291bf637e88429c7b0a1487c4e3988f613fa5cfc02f00c62e7c2f44e378d921b2c0bc47858cee0a2417787849c6719fc34f4e3182c2056c7864e2d8df61c126a6cd4d0de138ae6bd848a9c4f1b341994e25900e1c3c31c85709c433cfc0b08f0a9c3f056c0ae8ef29c3b057c78c4e1b84ca06b40f84e19a556385e8af8128960f097c8944afb96222c1c1a88afa836b110486741b3836606d43314e159b060bac0534e1381d211a25e3c33d178d383e1f192730a0a3512706c07f085a1eaa705c2572369382629a85209c0f038411a80a89bfb06040a74df98cf21b626fbc25d04f520ce21a8466843708cc10d42dd8d560b744194da38bd6368a42bc857107137ce23884ea9be316b42bb908d0d1937be2ae85749bdb188c6f4c6fb108137962648de18e6a1c2a6edc6df0cfe134c166869e9bb300bc1f780909baf13941ea4dd5809e04826e9c79d0e31213e01e884e9b9f021413380ce9b9b09ac0f74dcb89121312393c38f09121c9c0314dc981de03cc77247278e4e044a6e2c7a50631370e02b916e9b7f014c0e54dbd80a600aa6ddc5630d0a198a6dcc0cd018207c46dbc01b00dd363e21d8d8e9b6b468c09743098302099c18448618f3621843f6876b0bfe176c31986d69b67132c268836c847f08fc13fc0e1015109e613f80bf04f11e9e87687a69b63144c051817c9b5f36b456885b1174d36b62dd85ad159936ae1998da9853e155a6d1c55b0ae136863ce88609b3f1b843674d9d8a12126a092c0f9029d047e0928019023d366e2ff86d89b3317ac4244d978ed617726c9c4750935364626c8d749b1f0d141c14d8b8e9a059a1bac5c70d350dae1b5801d06e9362638286fb0c4d360e07180a89b030a0c3c182929af71dd438c4d798dbe35de29285509aeb140c23a849c9ae71f54403856f0c7e122a6b8c473099612722eec5e30bb935be23a84a09adb0bcc1714d6b8bda34c26b3c68705853596239849e854f0a0c17b82a69ac31c143b585de9abf11cc24e4d5d8f22355687692288bbb17fc2ee4d538ffa14f26a8c61f0dad353e28c84ec9a9b1f5c2464d4b8ce643da6a4d231091a18d487b4d4788ea13e26a2c47b09f5350626585509a7f04340b34d3d8ed61c12172c849050a475c1724d3ba49a1a2a69cc28505c9086e0d3821a9a6301fc03c8d309a6f01fc03e8d289a6b493487b4d31889e0ffa0b2c07b00f206440b24d2ba46243da694c55d0bbd349e23884ee9a4b099c90e4d238a2643a417480cf1a4302040bc4d1f8d961b3420c4d1d8a0a13fa4fcc19313f2023a687c04d014d33ce01b805701aa33ac0f18cf1a2a21c32675c161011d33a6286817c99cf0104053461584c610e430a4cc18a5a11ec27c4c9f82fe03fc0a745558bee10822a7c5550d7e153a64ac17f027131e61508128988b11ec280852509f130ce0a79175020e13e2618c27b019a119a615c3bd00e5306e074827a8b2300cc032458d8b1a16443314c098ace198a1a4c349068f0d1c33147598eb20782602c43507052fd6090851102f12fce239849a907f08fc41f4bf18082471c11d80a90a2605dc174827e97cb066c6f1875903bd2f5e1d6806e979f03a413e4bc787420e0a5dfc4290f552eee012811a864f0c9c3674bb9805e0e2c1fc8ba580c62d165cf8090963308ec0e34a9d830e04e2546c3210611298e8a8917a84ef098c13b4a5984c609ea52ac2552369294e06684649477) (q (ReplayFast.packedGroup 6 0x4aee219846aa57348a414a828317854ade0c88a0aa56b045c01552b3a4e610cc21152b18c6a1df24afc19112bd34ae3c886731a554abe1738d9ea55b19943338ba6a54717ac95152a9804e0074090445d88ba033a8cbc66d0dbe1b3a886c47d005538f68cb90f69a5317946944d61821604ec0bd48a78d561fb63358e3c8c5b48a4886878c8c57229c315862d0bbe1fb427748a7909235843f388a6a54f05fc07f8150a4c343dc41d910b0faa4982952c643091946b68d68690a4f31a9493c52a38b5a492a8e5c70f0de220ec87691cb0d194a862ad859b0bd6395294ecd7b091d4a6e2288dd2a53320544138620a2f719e48bd4cdd8c0a337294ad0ed05354a4e0868962a52311fc331528f821a253a084c13508fe0422946c01d03954a2e13a824c9b3f19b46cf50fb9a7243ec37952898bfa337a42bc85721ed4a1e2f192689ef3014c211436586ca108a7bbcf711ef21b547bb4d3d8d4a34f2942d0ed05294a0e3328669172137e63028df8a4f31c3c41d878c9b6b015c6da5271821a25626b0c6a71ac11a2e352870f10761a2a69ec5dd0bc634f292bc66724ad49ae0c88162a4d311446c4526781f2048a931d2291839495e35385e524ad498624692598c860a52172c6ab05c9495e2ae8d609b1719a40868d8aa4a71a943398d34a497493434852498ce619dc33882c916c1487e8408b6097671a943538bb2a3ff12fc4d04da38b36368a874c50d21d12fc60708bf0822b00f408a443f887e383a868c59d21a115f633c857c9c17016470551b781b20652704c4291c11234e2f588d284df020413748618bfe2182861c66f2185242e06b890aa31303a44194ceb806e33aa5dcc0d717711fde12987f68fcb00bc3f24f0b80a6487a42ec42710b91e260c187889ccf060c2a54e1f806e47fa70ac513236d37be2f28dee8f7b0bdc3de48118312204269bc0e31c29325607f8c94907f038c41f41e380ae078a2eac0e50ba917a606985e89a6301ec356807f231124463568155004e45d406592730302004a325c5830c95231636f8f0a82e301240b848a999720f8c23a833f0941229e31f84ee911313345f9477380f601f469c44d78d921af426b4401888a09a4067422f91521dcc45385e1115208bc03c807f080223144448880918b01fc03c85e1045e0ffc22387731a6224ac36486bd1ccd229e3ae88a691631a94354892291130d5444448a78bc223cc3bbc66b0d561c1226bc4d70a991dce2f0807f00fa1ddc69b87728eef1784353866b1a7908be117866b0bc224bc3538d3d00fe01f43b9c5dd126d08be2f0822f114e17dc4888d370aba205c3d688d3116108be2f0807d00f2070c117877321da1ddc33582930c7a1ac2453c5e1118a34dc2ae88170f5a229c469c1c11c3d22a646988a911ae17fc2f088cf11a634dc2d88815104e188a922c25f03e904562448114a4830dc48df836ea47f06940f9523ba2be018a16cc43f05b148d60c48530a207067c881522d809e048a810d05120c617648104e1d8bc617b42f58cc29967484470e8f98995f03a42a74cad8b5e48b22d2c5af0b4a16e46854cab995632bc2fe8cb2995718142ff8caa960332b42d185bb160132b658185a71959329e9168ca70b762bfa916c5bd0b722cb257cc35506a62be2915c8290c4509be06f826ea24301041df9120a443066c12b81de99cf037c673521f8466497290ec47509f5486e0c18124a393198c1a0914d8aca00aa42ec33707d60f523d8c58522990d6601f83890ad60d623c4c43d2391184e07f91488c23184406686128aff181436c885d0f121ec415286410afd192e328864b0cae197488b825f03e145f603d80f322f948662f8856ea1a319d42ad90d10d19485e289817ca42b143c250448b88e2122a909c10b1ae1374e6e985428a9713dc0a845498a92152c36749f981aa27e2908c16102b63c3a907c31b0a861e743d4520d81de477a905cd7506d9481e2f586b0a407141420f481981de20628ffc16101aa02428fec5111abd47de394873e924b00dc06a8924a3df143c23984a0a3db0a7409743298a3a1cec39c432786520c9a2bec6050af947ae3c1829aa3d31a348868294a3cb1eac6e18701000601828eec6e30aa1476e0cf8714a3b339b42bb51b184a246c25f2c1f917c9474642b878c8c3711cc6ce40f581ea186a8e7c50f17e5472e31b8294a39313dc29847ff80f61ffa8e1c25722794706885829aa37f143c6af492582c224928ddd151025146e633986d6a36f17dc0518422a35f0bcc88751ad907646ae88582929ceb39d434849258122249408951a9806a018c8d1c3590e361c0a8cec5eb1e19464e34082cb1e89462e33f869ca30b122c2f58d7a9b47368c8c1ce6d052546063708e32901320240f3517b8c0a1b5a8bcc2f70f7a45de18b91718f3e218a6d8c2eb1b6145be8858294a2db03bc6e1516b8a0e1b3a8b4ce5f24513f7e7ef81fd1d5545960fc8fe2a11b07e476e4d53a11a354a8b0c06b003607ba8aec10501f605da8abc12102364556288849a876f011c1db514fa1960e0a8a6c4430705451e2c591288533030414c51438816450619f83e0a277445c0f7513788fa0d2c331513581f6446600d811aa22b13dc86f510384a2079a660c16b02490f7628283dd1981212e079815b1095440626884590a9943a6175817919d203e488e50e58e0a) (ReplayFast.packedGroup 6 0x4d416253eda77234d29f5c6611acd23ae16d84e511d54fa606f80a8a7cf197c32882c2a7cb46343814ce985d233a29f1c5170aa1269617989a4a7c30624187447988ea11e488e53dfa14e004a6eac17d02f203e46ea53c1a782325a1a3c687068d4f762928d44a5df11cc977524b8b7e492a9edc28527a54f6635586a718b54f5e31b877ca5231a0c94847a785e61e9a9eac6c102f930860438c20a7a70bcc17053d185ae0b029e7c2ef16c11b6e36786db02f113f610884fc921700ec48553cd83024472900c17902fa020c8b380f9240201440098c21867e00aa260cc21184a130461c4c21897e3082345c6650d154f2e00587aaa793099c11042138bb2084a8b3c029004a1ab488e916701964f1e93a80128df31be414952838cd64a0a9e2c26b03e14f0e2208382a78331741778c0aa1970bcc18c47a7862e1e9c379414d8a0e053282dd03f20b61b5482f414d89060534865939da66613fa865c507273a13ec1f1814d2195052e0a584faa74b1a149dc866297b34e945ec53bf837a43ea610c4c318414ef605f80bd061d4ec69d890549a6b1a1c9484c078cca301c69a53b9851a4ee2411c04d10454eee23d939ca7730a3c0155005886e1192760d00503fa3b02136c26d03e14ede4ee84bf13bd42163399084a76b0b5c1e94bd9983a0be45ec4fefa0223fbc0fc8ecaa767053427f53b1a0b21b5481e53af8d0e11fc1478662a75b144483f802b022e127273dc285235931960518e7a85cb19ac1724c61897e2ef262fcc5f18ca31d425e8c8698bf317c26084bf18c14eae17789c6a2cb400c8b28eb8a7530a441a053a780a204825e6cc1105f22f329d2c2f705e62f229d1cc7f0a32321a9d0c0fb01fa198a9cfd00303fa3ae22aac5130aa94e7628384f8a7370a141418bc0916722cc3c6539981f205e29cbc2f31bf14e4e2269392a72b025c0bc53938bda36229c8c52b0a9d4e3e1a990c4a71b1a0c2cb51d9a3b20a4a9c5c5b317bd177e10383c50bbd0c4605f80bd06214e2616b82c4a70f16bc5c253858aba176a9c1c5170f794e0635286a719c14dfe17b8316957f070c55f537d8a1a155a36cd1710db14dee33e86df09ba4de62e0869a9e0f1b7c26e8f06a6ef216c36c445788be115c06753758a221272929c665258e494c601537385064b1c9b8c4bb26b612729b7c28121f111863538460a61b4c342b8514d8d06198c2b1c56322994db61b084a0a6d7190c275536782164d9a9b4c6672545215e3398856a6cf0d342515365899a357a19cc05306714d8e3f38df2a6c31e8438653399cbe123a740d3390ef120967408824a6bf027c90b535d810e033a680c5ff1a014d6e08590f89593070c5645359827605da848c5b12121354e25e8d52a6af39b44695355899e357a9a9c5c105e12b265648b40a6a318d4275534f889e374a6f7c4cf260637bc6af52a58de243e43eb92a4a69b1354350534b8b62188a5a6c5e31699182e228860aa69317fc2fe8baea18b1a9c8625183837e259a734d1831cd1182e3058626a68f20a43134ced8d521a9c6764d5388a2354a22ec7a70529115622a845ca66b4cd46f95345869a4c0a9a1c1c10506368a9a0c2cd1e294b0633392c0a67f12e42208530a67b05dc0bc80490241421687b90850db14cee33292529bdb17fc6f653398fce13aa99bc02502414cd63f587d7091505ee026817a9a0317f46805333887a0f8a998c6a70e1d4cbe2ff862099eb1a9c67a532d8c7a0a4a995c4bf0982277a788c5ff1e2115fe33d857e98bf31b42618c5ea0ef28444f184bd13f53f568388fd50a7241da994d123083d301e33986770cea301a993c44f0c414c96332924aa1f319ac87c52b3a5661082991c42101c611aa990c11322b60652230c8490fce118298fc33f07c539be3398e6e90c30f3c430531d8b721a4298dc1bd052537b66f6878ca6331444981c47326054c5e086926a99eb1a943548cf4a58f19dc96352e98d524ba298ac70f26271e9418d530f838616b4339930ea6230cfc8534b4d8bde17ac5a65285a50a18c431e8e6ea61f1e348d5d08f107619048d5530d8c6e460a985c04901494c2628c86fe8a7f064429f5307897635d23a3c66b0e8e1d3487686b10c7a0a52982c20724ad2b060e181c115814c0e267849aa60343b485c52ff8d0a159433152858cca4a1297ec6651a694bee2d98ae69a77199469d4bf389762fca97cc5b514614bde2818475093635d419f92f580a20dba942d2c70de218dc94252f3a58e19d455b4def869a042c6f752f1837a2c7a6f7d2e71bdd4bbe34191c8a5db064472e52eb8a0611d48a5c053009e12826c0c66b1b0139f6335870e8abf157c8a58678901b39f440651138a26444a862d0c5216935260868d488cf3181c33c86d6a5d311c47154ac983822b2255fc1c1157d4b9e736829aa5cb1a9433992c6a5c71a141624e2b8cd238aa970c29b052a190c31b848f0ad61a3296fc19113314b7625f92c6a5b70a0c14951eba3d61ac22afc55f0c0e176a96cd14b0bb536066c086b0a5af12fc96ac10d21454b4e0c88342a5a339b414b5261897e428e8519260a59f038c05352cd82763512965c7810f061dd4358863b091d4b262f890d0a4b3496424752c78cd634d26bdcd7b09214b161a292c388760f8a960c6a70aba179495fd0c50ae14396353855d0bca439295ec6830cc5)))) (q (q (ReplayFast.packedGroup 6 0x3a6c0fe81fb1d513a6e7ee81ff1d61269e9cf902c89e7060c2799174934b26944d34e99a526268a209c0e308264012749cfa903fa3a6272ec1ff03f63a6a727c2f305ee2f02498c97712da06444a240c78a62031c067490f820a053a46cc8d9121e24c47534cb381ce4fda64ec56b193924d65f78c4105de31da48dc67f099e1a6a487c8d903fe07ec757490d81ca01d2475c0e500e522e600d802906e1222e179900690eb0644888487188e64af2436c10d21f121a66599448823b222c08e47db8cca4c5227ece5d0f79047608e8934818f1ab406380c3010e020c27e411da126008c00f8017004216643ed914f09aa0bc4359890f023a28cc486411d818a030c2cc80170046008400f87db229e031c26a82f10dc21acc487909311060c3c05d80870c32020c35f8211269a047443a886911d64ccc166886d03e222e4035891b1d823a4c36a8e8e8fb721c400b85990102020c0b9801f11061f6c267812091071afc3608d2090e319f484980c30b3221c444184cf08e61a6c99f86bf199521c6a3c80bb018a09f443848eb810e020c7a48f511e7223ac7a54871802e007c08e887510d200840e58870923707f47b1487181020214121887121ca246a434ce4f10d151e62cc919310ed43961128f54a12716649fc89349fb7199c872493f8bee424a49dc5ef21291176142845c926307f40ff8fda92531aac493c191262922e606280bb0b3209f48c988b89237020477749199dd215ac77a490f818e030c04380830cfe137434d86bf09f9243648789190b36243248cc59b1272249c49888611231243e494893b127e246c430890ea8ef05740ca54759b1e301420f54298052009c1484d1d804e120468e942909f12eae2da8baaa8e7092c07080a6905316bc41446d985e61b64865540785e6501c865547186aa42d24c6c98d129726a4086894aa8df036c71a4b3d956207045184acb95962e6c0df8b3ca5e317ac37e48e180a623841b84ac195824bc45a54a2f838228ba6f8c5eb1be151b63208292a86b50d4031546b8cda1732a34c5eb0aee203c3c1932d2191519e20480e328cb10cc23341cd8be60732a31c2591c7d51868e68e1ea8bf1044687545d8ab63952a2dc0db27f951662958550a18b179486251018a524402a2bc9a1038628629f6c4bf14194d1e9a393ed0b5a25e29f6d3470cda25fa9a3c5b10cda16ec50c50418d0a0b2281ac37d0b9922ce0e088b29f1b40547c682a12081401e35590949f27486c27c41cd8386073242ac01b10a93b0e7c98d5e975707040e64b6d871640d259fd3ed00551bf69a38576854b0be433b85a9054a1bf43c642a583b60a9246ccec3200e07e47f34287850e0a5234bc69711b1083659f8b6d041a2eaa990c0ef264141fe288907ea7d301049f45455a78e0cfc0094ccb88e6357c24d80511995514e6b8850909963e4e028849a9e1319a433589949e0b3c147c98f08a8a303e407e84faa89f14442504f0582c23c22648c16102b63c120f2c25703c92f566488c1905f22f528d1c035066e0fcc8d180d300c909a61348220a6a30b7c17791048daf146484187e726a21b5a315c6a70c5545c628784a29cbb45c472e544d8cd21c3aa25c01d00dd512677d8f4302ba3d3a784cf1302b63c227c9c15f1f252cb6a259449165a166c5994de99bd2189aa25c5bb0b5a168c59454498b62169c68554478066018aa22c1f503e20ad488b544380460dba8fdd0c123f551060798144a87f0ba40bc543d887a13dc8a0543b89c20542a1cc2bf052150de9d0811aa86b1c1c38f84c4a86700bc0315431817a032c233531f88664c7aa17c4bb25f950b60a794278032509aa15c28905c150a60c1814ea84f009c1b753a98052009c9d443ed87da04a238bc72f0e2d30ae0738c2aa84b01140e5542381ce0efc23591f108c610cc21048df81ba237a132c1ad04ca07baa10c0430241507e07481469bf345dc6fc533393b2284c0c88962a61b098c6e390a8a3570cfc99941cd839a18cc98641cda3561a32095c05302560732a0ec05303994fe636f93f8a69b19fc9a6434b8cba13ec27f834b2665506e21e83e0a61f14740a2918d0fe91f8e30285a30fc54a662f7930e905311341a886211052486283fd07f09351d863b0885ea4f3199493c45dba532176aa0cc053184135463fe885b1aa214f226ec6df09ba1a6a879d0f309d5505e2fb8278a82b0cdc01f8014828301540a05413a22e07caa08c58b178d4f9601880f102b603640a293e500c50d661f58358a81f03c40a24ba5871e0fcc5d2540d8a6e46da393c0310e4d502e244835683c7387c67881e2a80f501c3d2521d8a0648723dbc5ed0f6d39be1428e6ea1fb43f4914540985de500aa03c77b280550160868e6aa8070a1417042a585120a92a00c0d90326478c0314de99bd21a329ffc65f0ca20b12136c59304d94fe633f93f88aab028c2aa4f078a163c1a9c2c5e5270942d62f290b484df06241375189874e4622675c0d519d54f7628093dca55b1a949ec4d938a06364a8cec66b25592e5612d8b94883b199c8ce441b883a1b2420d53fd871600d4031519b80f6466a6bdc6691af538963338e24a7f709d413980cea7f3134c34d53f7808601ba9fac10d245143be877922888bb1174865528b812e4a2a690c0831a414fce040808708414fc6041808709fd0c3609a830ca7df) (q (ReplayFast.packedGroup 6 0x3bac02c919100f63b940bf818103151c260fe82590eb1161e1a280c31dd607f406580c91ab6355c6c790d50af2161c77a803507220194380917f23623bb486e847b0d0b06cc1104587819602f41f3414381863bac0fe80cb017a02c40cc8efd085a3bdc0a1838507223bd41f3c40508cd050e05881430e0201a20ccc0c31dd6061c0c48ee323863bca0c5d13d1de5050e8a880b101863bac0c58ef302863bf40c391c31dc5062e0c281811dc637249374143816202dc0618eeb0196145c2168ef7068a44f40bf8e0e826706140c08ec11dc503ce0c2818103163b8a061c0f301863a0ca4683e68187030c0798ee701b205fc77281851de6050c05e80c900c21c043b4813303de09940cc8eed0fee36547774133a91a03ca061c0f30192030c6ad8d57006600d47748ef5034a07c40f78685057204cc6de40f382863b8c2c38f01101603cc3848ee6901734d40a180cb1232202a6b1d48b1de534d60a180cb0192246489c40f39dc6050c0648e831dce03640798efb025e434c383806900c20e640198eff228e3ba22c3c26d017a006c0358ee71dc603cc2c38efa81e73a0c0a180d91b6a3c0413681a51dd200cc030870122a2358c0798d349d8337248ef4db59d0603640a18b950e1236d4000800300661bbc77482551c333bbc70bc21f1dd936d60a1870901b236d4030800b1c2d36d602a814301b21c2440991911dca096c0c08ef287cf02f40649160828736d40a183e69b6b03240f78029003607d405e83e700de52642c983a91dfe52b47804d63a3be06046e441438286162c0f5880ba3ea3bba0a1c0bd0192050c0f843e781923a0c405912903ea3ba4a498ee31de20abc1f3480b90161bda1f3c3e71dcd202e74180c903fe3ba4778912d05660abc77180f31dcd161e74181a51dd200cc6b185871de606140c08ee71dc6372406c880a8b0f3b9c1768e83034a358c774803301b20184383871d1dde36d42c38efd1dfe061c0798ee29b6b14dc0cb8593062a4c326b1cee903fe34d62c38efe972b10c42548efc8e130a7405e80c903de09940d28eed1dd201f412a87091d82050c7414709853a03240f781f50196246407986f78b163bfa1f3c0f31dfe03241f3829d0b1607d21f3c0f31dfe3a0c06c8ef30192356c6ab85871e02096c2c581f11c363bb4a3c807d1dfa10c46da418b8dee3b92079c0f31ac63c02079ceef1d0603640798ee503063bf421894b10192030c02a8d5b1aae062c0ff8ee91de206948968b07053a0ad4155858f0cc6041c6de8ef5255638649e5870083173bf4218818b053a48dc774919904ca01f4776418b9de63bf406c870903a62e52093c23304f503ce093813b0316356c6ab947901e652c40648e8307ce10ac2178ef91dee47541a280c9023a3a0c6ad8d57225a0a7470c8ef500a6427c61093b90b1e34d21f3c0f300f603241f354b181923a0c057825504b63bb47798eef035a06140c08ee31dca087c8eacee9006607fc8ea88129d8306247738ec11df9528e12a8f011dde164ca5154af84b63bbc78080e90872467aa47c2651dd947d612f81f123ea3be477f8593291d47d607291f4a1370ea4a25909aa95b187c77c54ab870a0e441c1833d1de9202602b82a1001a46d437791e7001e079a006c00b001a2022a54cf01017e10ac218842f1df23bf477b837d21ba149485754a780de3a0aa52c19d04a207e40f0548381d23be42149482a94703947418ee701d23be406880bf29463baca5394a503e14a068af9280a94f03440728e8301d23be477394a31dd602fc0f880d101ca3a0c0748ef91dce528c77581af036200a402a80c11ab6355c1c1947b070a3beca23853b0e021c1c8f091510e3a525409781971de60a7418a8310a94b356c6ab842928f23bf2a51c07d04a207e45f2919923860a74214842b1de23bcc77e8f0110230c8440854a182723b8aa4fc4a91df552761308eeea93723ac7775499875e162c6dc8382a92f0394067549580fa094c8da549383f2524677882b31dd536f61a08dbc8c1318240cb539188563c0248cc021034a524400d806f075e3bfc0d883a312323bbc8cf83a91aae356c0d7947b1df23bec773853b27222c7aa48c0e51ddd523e30f8f00a91b0acc778548b855e3bc2a44c3371dea521e1d18074a3b701f48ed5485853a0c2677683091dc94c7e202931e9ea313dc86e47598af61d647a85483896e3bf23acc001001a1d6289ed13d1dc55206a3f8eff03f60bfc774547f875e23aa9dbcd5d28054cae1d087b0a0ef0bac04b817c9e0b41dc9db932b098627ca73ccf051cf151f663782f31875300e6018c8f05de31525e9cbd517a60be460b4bd585ee0bcc5e14bc597aa0bdc1798bc4a8f712b42528662a8f312c425a9116a75726949d589d8934b26944d853c197b24f02630cbd928f20bcc72782f718c151e65e684bf17a32f4417c8c14a89331dc64484bf192d4af606c8192a29f12fc5bc84bf021a29da63acc7514fa04345bf50e59d3227f26b3d3b91acd424e09b902d8d0e12e24a3c987128e04344c1414b8a0e052a803c51308313dee8038f7b07e63be2803c3f907d63bda7f8c01d07052e7e0698b9e824701240914fa980a2048a64dc6d519353d4612c81fd22a53d2e0e089449e93259c4b9810d12893ce616b8d669d8310c48cc4eaf88124b12753ce9b1fe240540fc8ece9d37) (ReplayFast.packedGroup 6 0x3fc77281c91dde0984779825d1dda0b6c12f8eeb033e03342ea80ed004e47148c682170292176427092731ded072605981c91de604d4189473b85623bc230cc7591d0507260e484430392040c0808d5b1aae163430c464b816607f477794971d05186630c81c88c2b49cc1f1850509f5072600f80b3039203440a080cf08ab10d477c41c99e0203fc77286151dd6016403d85d503921c24098872101fe3b94013801f016612dc2578efd1df61b542918e0909c2139477c8ef7180a115486f41c98af23c0407f8ee50c2a3bac02c807b0baa03b40138019004a0884776819f05b6192c3fb82170446176477b87090262476c3a081490392138477490bd037e3bf436a8c548e13040407f843121ce3bf2325c07b0baa03b43b791c50e82490c0a4842f09c2437477b4615a91a18522cac58f0b2a198a30ac02503dd17562ea824f004a07bc2ea86151e02096c6b146158baa093c012860d8b2607c22eaceeb049e0944776802504410cee6c78e830a6a10a40a08eef06763bfc1d08ef527fa1c0438587f30e6614741e384e107d2437a19dc43b0c3e202a151c0550a6a10a40a087ab0f960f1c15183e921be138419d41999ab6355c0d781b128f63bec78081ad1dda095403e842b028200a400d85d5070650441d78ef51d0601540cc45d59e0203041bc94a7072a32aa2c3c42b085e3be46c68ef6887f478402b8141292a3bb4380800b0f56095c77585931c350fb61d99281077705046ad8d5700c60e5c1ca8eff1df6192ca3d43b380ae05040008003006604a477491a1160e164c78083598856096c8da430180b23bb403e913e85b3149488e421388a60fa410990de854705042238ef71ef6109c229421b888602cc1319497002e04742ea8efe8427138428e41b984c648220c5cee7030f0364031414384aa084a099c0e700e5030e059824f292e3bba059c0c31d0602cc1c281b8818702cc1c281431df205040618eeb01960e541c583971df63bd477f8bc7095215e42c284af1dfa3c0477183b304b220248cd8ef303023b92079d3fd1de902ce0a18ef9016610a477e949f01863bac0a18ef9016610a477e81891de6061c77182a11dce060c6e481410a76086c1f640b382863be40a080c31dd635640798ee70166062c7798185030206247718dc91dfa14e40998efb1b86477c12c87390e661cd439d84530992131470485ed289a19cc9bb413382663a0c1d681b88317050c77c814101e602cc77380c31dd6016412b81310e3a062c77181871dfa14e40cb821b817a032418a827d1ddd062e0618eeb02863be40a08257101102ce0a18ef90282030c775807b01663b940bf81811dc62024779413382863be40a080c31dd604cc03d800100163b940bf81811dc63bcc91d8c788267050c77c814101e6030c775818b1dfe07f4099915283173b9c0a18ef90282030c77580cb03163c042c28bc71dea086c12b82511de63bb40c482d91dfa4ff47bd8539123d086e065818b1e0216145e38ef502863be40a080c31dd601640ccd1b523c24ff20c5c1431df205040618eeb00b209648da91e127fa018c77a802d00060cf41d0882f06de46fc6e181988283037477340f38af2050c77c80c31dd603cc7418ee702820ebc1d183ad1dfe3bd477d857b0a763c0415181431df2030c77580590316086c09887ab0e421f2c22983e921be1384297851d1df9086e1a280c31dd6095c7798181031210fa0c5c1431df2030c775805901923bdc7bd833708a61f3c3e587b30f560d641288ee91dda086c7774141819602f4a25838281e715e406580f302820e0c19e83011de903ce0618eeb04ae07740ec8ef30b0e03ca0a0c57901863bac06581411df60c0477a8bc71dfe07f430a800103150c060a18ef901863bac02c803527fa062c38081db22a21eac03d800b1dca04a40bf8ee28283030c77583ab073e3bfc77a81fd0e1200d47808141054701f403f8eed05b23bda0a1c1431d060ea40a181b91d05074e1df80cb017a032413d8bcf08d60a8ca1841b9817a01ca0a1c1b91de606140c08ee31b92050c869926e8287050c77f81b91de6062477e81851dc606046e48ee701b2074c1d98ee500f6030c77580590e0e378c774830102610ece218842d1e020eec77b430181863bac06482510ed1074e1c283b31dea00d491141b982863bfc0618eeb019602f4064825703723b8c0bf81871dca3bf4773807b01b23bbc180860d0e9e074a306c0c31dd6016470687ab1dee10c478083a707770d143d84301862a2f3a0e9c1970a6614dc23583bb1df506e60618eeb054204bc0618eeb0542095c06580c90e6e434c0e986f5037207e47748eef18362f3c11983151dce3bb418080d900fa067c881860d0af2202e8548f008373030c77582a1019248840dc8ee90ed33bb477782331835050e0a1875981b23b9a099c2571de604cc2c3d15f00d106662578ee282871d642c38ef700fe030c77581fd03323bf40a187692556378c0308ef51dd2001484f85790e2a094470c476980fe030c7758059019602f4380870723c245440458e0d0e3a382c1288ef3030a06040798ee71dc63b942358dc909ca14cc0a49351032d18560618eeb03fa0e6430a47598b0e3bdc03f80c31dd607f40a183850c2b01a438091e122a2382c0998ef28b0f030c77581430b0e0e143848f011dde0df430a418b8186))) (q (ReplayFast.packedGroup 6 0x48bc3b887230e7a067c09385d904c2183c10b82f91de5055e0818eed033e09440028e8301fe3be40a08eef00aa0334212843b08863bdc780812780fa48bc3b8815682070014741810303f2073a081c0ff1df20504777818b0166049c6d28103084a10ec2218ee91dee3c040cd807f04b21c52093c0ff1df20504777818b01863bfc0028e8300aa02cc776807d04a246c48f386f503be049c0678425245d049e7768087116a049c77b41df9dda01f40a080051d06015413182611e020d6477941278b0a3c042ec88b68207049c77740ff9dde02cc0618eff086a0ad477581df1b4a3bb40cf83a708d603fc0818f012312062c13e8279282e09841118ef304721d6c3af91c50e42050c3fb8ef71dca3c0486e8f5109c2148c77e423984f200147418d5b294a440c774829d04723bc48cb82ce856b097c2c590d683bf030c77f8435074e355c6ad82a302063c040598da51dda095407f918907d2062c0cf827b04c2077c7798407081e3bdc77a842f0bb20cdc1eb87bf0f86479c3b8872b2206085c17c860e8547119c07f846b0bee42fa139c265246e092a0efcd5b1aae0c9c778418b81863bfc2bc85c7070a077c77580c31dfe09cc0558f0104b20e9c1d08ef91dea0a8c0598da5000a3a0c01a8ef90282077c0c58eea8547110421d8efd1dee01fc151427383be3bac2bc80c31dfe0014741827314b209ec78080cd049e09745e38ef5006a171c0618eff000a3a0c1c283a71df205040c5c42b0602062a139c1df1dd6030c77f80051d0601540598273056a3be40a083bf07423bd401a83ed1dda01f4128819f05463bf422080cf0106021c7728ef7096e109c19b917d1dc50a8e1d08ef507563bec1c2800505463a0a1f6c0b306f236921dfc0c30af2171c77f437b8bfa2ce215ac5791dfe02cc21a84e7074e008c1c141df8af202cc12f837b21ad030e0028e83023a030c2bc82b51dd6077c1bdc25f000a3a0c0cc8454856b030c08e80b30af6082c78040c3823a001474180010166356c6ab83bf07da07f40ff80c31dd63ba4778919f246e069415a8e53055636f477a83911dea3bcc7808441087610d41bd8efd08363dec64d43ed877e3c0408e80051d0602cc2718eeb07da36940678eed0c32098403e91b11de6479c8bf870100d2001474183991df62e5470544e389c604740598381233d138e08e80051d0602cc2718eeb04be139c0cc8ef88bab445c0f844e3877e3c0400280b307da36947768619236245fc38080051d0652ac00280691d050fb608e80b3019a139ca5643bf823a02cc105c2630415030e0028e8303fa07fc7758b071dd100160618004858f011492e40c3877e3bfc0618579058e52b21edc06f1b723fc2163c0e72135073e7778ee9024f0974093415784f6088c0a140c3818610d477c83bf058d030e0618eee81e70694a1240c381860efc77f811d016603948cf94811dd5030e1df8eff023a02cc0618eeb1dde03948cf40c39dde03cc77e81571de61b5421883bf1dfe047406180b301ca369477691b123b61d7c0a087211df20ea4271846a82af0efc77f811d01663bbc130949681e73bbc1df8eff023a030c05980e51b4a525c776826123623bcc3af872102ae0a840798ee282af46c43ad83c901ca0004059815707da073c1ed43ed862a46c43ad91c5033e0bcc402822304f1055e00080b302ae0f6e772911d09c213dc77b842f29120f6a1dfd47f1ddd0ee61df81328437011c1dc41998436110c7808199058f187c77f4199833244e210dc1c90166435a0f7c0b308823bbc12f81c921ad077e059919f039349140748ef903733bc414e82b3055e0aac77183ed1de50526019818a8207040c7774107867a4caa081ceff0872356c6ab80e904c60e9c23380ff1de203a45e783270bee09ea07fc4670a1611aa079c001016604e425b829d1dfa1b5429181cf09c203ca02cc25f00b103ce88e8ee4816303a40dc4059a91607ba000c0591dc600040588eeb1de20a84779829d016652745468eee8163000414e8025001b494477740059e02086c777400180b23b8c2ea80ed0002109421d84351dee3be403f81410ddd000677780051df2009c0588383003e02cc00080e909ce06e4a544005804e02c41c185790baa05040068efd09523beca4d8e8302060e54777873721a603cc37a87071dd6018c00281e6801b050401380b1070615e423f80591dc617540768d5b1aae10a4377807b001a3b9477581050b2902c60588eeb1dde03ce01280b30002097c07f40b1820e3a0c08190d30e0e1cdc37a80f31dde02c4000410787523be4777800104364e42079c3850baa041c0fe8eff074e0e840798ef8820f019400281de8207016477180ed0251000602c8ee300ae175407680270002098c12f825d1e023bac776807d058e46d40a08ef9020e0e9c77f857b0205041e1c18579020704a48b191028003016477185d501da009c00f80b31ab6355c06784e7292e034477c8e8302521bbc869807b00021c1c7728063020a041c1c28397219e3bfa07fc5870c1a3c0202cc1c900b23c041318eee80b3072408181011ab6355c777825d04be3bb477581490eb601642bc91b129023a0c0fe90cd1dfd01660e48eef04be3bac02c80ff1dca01ec2ea81490e12490c0a08ef904c23bcc12e8eed05b6040406680270706439c1d38efd1dfe1b542bd8c588293) (q (ReplayFast.packedGroup 6 0x375a15ac6f10c7215ba07ec0fd22190a863358451053317ac2d78d8885273e4c71c425180924b3a11cc049014d08a611484cf144108a650f850f045227bc28183cf141108a61148239099a279211cc50319ea08e42f1850f198e16cc25d93248473140c67a84bb04a208e450442518bce1424332924b164d08e62818cf50976112c2dc85e70cca08e41ff82510c6a34ea128c5e71ba6057423042398bce19943b642298a0633d455d8229099a2a22114c4cf157a19942878a910bce12ec9258a30842f2f6460541ff8b4a2c020fdc7f9095e50e20d7c1c1035e0a6a0f7cfab1d3a07e47d941e7808a01c20f2c6ab25f9077e2f6927883bb07740ef8e9303ca14e47ef41e59fc207f475641df9cba07fc0fd8eb50a723aca0eec1dd1f623ff429c8ffa83bb07740ef81f91f6e14e480d41df9d4a14e477041dda11a40620ecc3552431075e1b49214839f18e484741c98d7e108a0e2c6730c6e18cc6778b9903732c740e09357052506be7368572835b17ac5d5419f804e007408d41998756162c6c7418ba7da27da0abc45b216105260c1911c82831b8c174832c824f17dc233410381d242ba07fc22906560a4a061c36322e102de0e08b26816717dc6324061934a4eac17b82f913650166174832e8067010c5eb400d8d7e4f52002c0dd177d0006000829d024e3bac07f8ee3001a030c77792371dd2528ca4740019dde049c775800d01fe3b8c06180611de6000477694a31dd2069402c400180c23bcc0938eeb020603fc77180051d06030c0688001016606b40a08ee5102600b40198ee904660712030c0c301d23be40938eeb020603fc77180051d06003405b80d104b60ecc78080610e0210fc8dd41419bfa086488e850720ed049e77880c3001a3bbc12b8ef306420c4407f8ee3000a3a0c06180d1024e3ba46f1870122a247b2093c00d04ae3bcc777832104a205247764103801a001474181031dd6095c12881f91dde3bcc7768ee91de20c840a44103801a02dc06180bb000a3a0c05981411de652bc7778ef90372055a006ceef024e003407f8ee30186034406080bf0176001474180b301d2161c77c8f010852040c77e8eeb1de2204477991c30c963bfc2c290a8824f003407f8ee30186034406080bf01760014741829d024e3bac0cc842b084e3c0477b83451afe192c77f932b1dea4a049fe41278186062c081c0051d0610a42158efd1e02164c0f7400d824e040c775800d0283522c06180bf000a3a0c0fa912f1dd207fc37b400d824e040c775814101fe3b8c06180d1000a3a0c02a9191000600cc3778ee9053a00320a0c0c3000202cc03e807f00f63bb477b8ee5035a37f410c911d09ea41da081ceef0206049c07f8ee3018603440028e831afe3bc414e8321028201f403d8308828303fc77180c301a20014741805523c9040e09380ff1dc6030c06880c1017e02ec0028e8300aa192c0fc8eef1dfe3ba477880e906423be408187ab0e0205040018dc2820701f403d94850205050606180d1018202ec0028e830002356c6ab93fd00c63bd41ca80531df620bc34c8bc7067a0b549dc92ee824f03fc77180c301a203040028e8300aa3bcc77780e91df2050477582a1238607f45f28eff024e3ba20a0ceef02823bcc0abc0051d0648dc7748033018603a477c80d100aa494413281af1dda52548f083ba801b0694006414182823bac0ab81998186062e77c80e91ddd055e00280c3088e03ac00281b91d05050614e80ff1dc63bcc06180d101820014741805523862f940fe8ee91dfe3bbc0748ef9024f040c3d591b50dde1c048f3800f27fa079c77a8579178d040e06180e91df203fc77180d1000a3a0c03e800b1dda04a478590d31dea1c1c9fe40ff82063bac0a08157024e030c77780d1000a3a0c02a80ff03f23ba477882b11de6095c3d5807d1c2d055e06194831ddd0526119827881ff040c7758141053a049c8bf80c31dde03a477c80d1000a3a0c02a80ff10d6478439d8ef303ca0d642bc82991e01050677780c3000a3a0c0a48eeb03921a0c0a0414981863bbc77384b71dfa03a477c8429095e3bec29d80051d060e54657812701a201540a4818b06fa2bf45ee890702ad062e5908bfb111a055e0eb87aa8293030c7778ee701d23be42578efb0a7612dc6578efd024e03440028e8300aa15e419d8ef71c1a07640ee8ad68283030c05f8d5b1aae12cc89d412781863bbc0028e831ab6355c0938eeb03921a0c0a08efb094e445c92881272921050606180051d063bbc0938eeb03921a0c38080e91df2034405d80011ab6355c1ca814927fa3ba477a9237034a0ae46de41278fbe1c040618eef1dce03a477c80d1000a3a0c07f81fd1dfe12bc77d83950a76061c9fe84c5005a3bd4242882e81ff030c77780e91df2034400280ff1d05040e00080b3291a04e207fc4af10a63bea061c0051d063bbc0618eff01fe3be40818eeb04be162c0cc410381fe3be477780b302ae040c21584271e023bdc131935c8207055c0818eed04a201f40028e8301fe3be40a08eef0316015405991b523ce440c14e81271e02098c0558877019d049e777818b02063bb412880ff1df205040028e8300aa01f48da91e722060a740ab80010166049c77b8087019e098477982a12941049e777818b02063bb412880ff1df205040028e8300aa01f48da91e72206) (ReplayFast.packedGroup 6 0x182a36ecba30dba2da252cc66714b22dc44948a4e94b317fc7ed45db97022dcc5bc8b7b08a217fc2ae85da945b243c86748b78b3215ec33592ad145a2964533855d0b0e2b9c45b8aee94cf320c7888c6294b3322c2c38af4945b16642bd866b255a19e44298a2d18a224a467c4a2d8cd616645168c2707fe3122516c5990db9110e2ff844290a7299c55686dd8bfe0bcc22146798cf2214c2ae8a2d14ca1b7414281c114b128b62ae8587144a22de2ff84510bb5214e5168a69154e070414282f310a61be233cc66b0cf222dc0c8858706860bcc57148b78b0e2c8a33cc55d0cf2161c36ecadf05e617fc96c86dc8cf319ac0c883431e1a43fc2c390c505e60e1c56d457b8cd64ab433c857b116d1fee23d87fa916f33f468883ff195115ee2bd8abb14da2cf41428a588af74ab42bd88b71a0a2c9c66b81c11bdd22de335819121fe161c2288b048cf32bdc2c38c8e8afb306463893f514f515ee335810d0e3243e43ba8643050a123461484bd189d157e08687ec883b19fc23d86cd0d8213549a982f10a9a2bcc1e2841d0a2e34746a2441da55a0bc42cc9353146615f42bd8679116e157c5988b2b16262c8c20e8a2c8abf17fc2af8fdb16512bce1ee8d7e916f2ce445b8b348cf319ac956867915e6316c2c38c5498b70a1462d8ab1167a296262dc66b1252161c67e4af3957634144948c5a8cf320ac30285ff19fe315c4948ab28af74ab44cf857b0cf22ea22bdc66715e510762bd819108392bce33c8b71149e24a45d146798bfe110c31182f3104e51345b3457d85e216649a9867917022df42be8b7a8cf328cc95682f10b324d4c33588490d62420c3c186790b0e436c9148c168cf32bcc57b867915e936861218e1b11b136561798df89b1b17ac50c4d7f8d9a1b2c5e383a70831358e36686cb23e2496c615842298e7171c34e460798e2181c639482f88a220ba695cd2b27b52e6e5cd8a4903222dea6adc6c70d7216541644ba7974e2e6c5248b7b175206443c34d59a8fa336a6abccd703222a6a218c43106511e1e3c38d4a9a8f43bc3b84d3b94da310496b8c5c9a6b428c622c94d021a26e23fdc7fb09f115361ef8c450a4a153422d87fa8ddf109c3774d1d993e12e268dc517259934562ca82c499ef0b9c16b4cb3890a11ec8df921517f6102c18580611ee23ef47c58f2101de2492657c5eb0bc6285a655c29307424bda12bc25704a640023fdc47b1a8a327c3fd42a985520c2a64dd0fd235d31e60ad90ca90af0bcc42b4c658302243a62ccb6916f246bc5d14c0394f204346374bfb8956327c6a24bd397a6300a5f2c6cd05d6514415e4bdd96d630ec6248a6725ae314a5acc6650e1e20ec992868d0cee2d742618b5897af197c32a865b0cc206cc91382690b2d2efe1dd84fe972b166c2be42298a2208a219dc035067521c6337887087bf0f7c68e48b38b6a22ca0a6c02502991f0e174928a887303a421c45458dc61f0a209c545082509de07482769643143c9b64b01810249f257fc1ab28392bf6069943295f7056ca074af98a06351a1dec3bd19652b5e2399452952305fc8a24a8da23e03e435c89110d6e020c01393c702fa098494f4a8981c6517a52cc5e51cd128c633492ca829b00640a649a58d7248024afc28d25fd0ca6194920c923f0e7446d4919809e441a483c0d528ed0af608d811f00a2364a0fbc02700520af409c80c906fe07da15ec2b9057a0d221f3c04d067e102c1b7432588660f9a18fc31f064a1b3a478c119022e158a45bcb2f0cce17f42f186a70b3220aa45ac26b03e9223619e919490a7257c4ea484b8cca1c14387875510761a3431986370ade43e41a6810b093d211e3558342905f06449074803899e1b52271c4e3100520966d0853e9027181472c48118a22222204bc09701d5202e2e08f90901317b499341418dc614341748dab0281201608593588fef375412647c38a1a15423dfc5ef0de11e1e92a90ca8ee304340b1476f8ae239b414b476d99ee04fc55e47698bfe181468a47619a3217f468d4439887211aa3afcc77021a29fa3adc5eb14f1052e297814a8eb31594110457d8ab645ec3b0857c8c432094310473d8a1e126a39dc07d23f11cde02888f08e57132c2928c45263e153a391d42906911c863d285608e2f01444234297850a0a5a38ac1c125ce234a161c2c3058a09ac2ea47098bda4d3a37bc55b03b11bd63348d4c8dab11cc6af849b0c97014419e836e8c3319dc307c665249d18366c4870f0a764c4a2d2c1c10bd619a438286f121921d5487684892172234a2c3c1c10a4515ee30286a50cd21c3c72c885b0a6a45ea18cc66b0d4a1c3c3f792e50f4a14dc18c457380760d5c38b80908a4719ac38286b10eaa1e0ca3685708a3b0a1435286cd26e1138e3cf90ca854f19ec17b82830cd61a9438786b10dfe43e43c387a50f2e146415390cb10964f4a253ca33181d11862618d4a83c73d847d88f1b1f0e3fd47fd83ef03c511562d785ad1969110e89386dc887f067c2b390eb2231109614291d8880f17949c743ff8d4e4a1a1f6d10f10b60efe3bd87e926d60b821ddc14f02aa060c27c43b387662c2c57d83b3069e2bfa1d9caf915f50eae4ae89f7021a26721b4c4230a0a49cc20d42c784660b1a1acc42d0a6e147219dc38f065750348f181868623237c8ad884e861303c43934301885a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c9ed4163938e076433282eb020a14bc0a780ed09ee486c28b8c9f0276040c1738caf0d5621248eb816319122e04172940304a6063c25d93331e19063e4818c8914fe199438c874b0e1e1ff46ba8c7728921d7c3b892c71e6e14f47be818f0ddd058e65781d90cca0bac355870f0ffa041490d851702c62e8c527853f097612fc6ba8b9282c71aac0ec866505d6041428b82e7195e058c25d93331e1a284a0b1c6ab195e0bac0ec86651092475c09d940305da0a14082852f121e486c64f847b1aea112c5558163153612fc6ad92f288970bac4368d570fb5076617581052436145c09d810305ce32bc0ec8abd1a0e2ed464b8c5d032219ac3558f0d0e3212ec3a58d750ee2338a0ecc2eb020a486c28b813b02060b9c65781d887bb0bcc35288490dfe475c31b93d283b31a941ee8d75097607ec0ec857b16fd07660ec8ba1149a14fc0c884e283b30bcc352866b03b107ee6268c1d14d62dbc0c881fa87bb1a94941870f0de2212438c885b21da475c3a583dd189a30745358b6f262e30fa1eec19905e64f5c9e9419998ea48a45bf410585d6327c09d810305ce32bc23d84b9020a13340cc82a90af60aa43528b6f08862e42154cabd176a317467186ab0abd066623d82eb193e12e408284cd05ce12ec0818caf26764ccc16b811f21ca3d1a082c3dd08f61b3427c82eb193e0d1421d84b9195e1b1c35c81050b32066415492790976271c2cc8caf08950aa617386c708f61ae486782eb055204ec0818caf0a9a2e845268b7f176a2dbc0c882f30d4a37441a1454d897619ac2a6857b8cd61a9442491d713ae4f6c4e2454d957a341c64b8c5d196a0644355929a88971aac99241058d9a0bac64f908707ba11ec08182e7020a0b5c2a0410588f60bac36684f9258a0f7436386b9210e257c1a293f1121e04149dc8bd7019202f4050844b08f61b3495d84f8812703540494543949a4cec527444b85ce1b34365844a8a831b1c35c8d148897108c13e9419048506661a2843b193e06648678c65057d0f7623d86cd09f24b1417382eb061611ec3668c9f0972040c36583dd073e0e941688423047a018481143dd85d611ec9568c9f097204ec0818caf07ba1664225919d0a8232bc5ac454196be2ed45b784df911e1f12225c2e705d64ab425d8103195e19ac22543dd85d6327c173847b255a12e425d813b020632bc8ce83dd0897112c9298c0118a6344c67d82a71919112e95684bb0896284499d8c4f19122ff4a0490f12101112e42486b10de2475c3cf9231042e4cec34892c72715085e2258bc9042e500a225c44b0f8a502464b444b98ba30749768a6a883b4cec9638bca87bb4ab44cf86cd05d6327c84383dd019211ec25c84bb09f20f1409d82e70206107422585fb270a205c40e92310f2e137c90f8bb489bf352c5af8b6f17b250aa225c2e705d60c2c64f8103195e11ec36386b9059e44ec9c6865f08964cec5af8b8515a216dc7c6444b976a2e1c5d192491e750f7623d86cd09f20f74962441d974e2daa203c5ad270d0f7636386b908f60bac4878663029e0f7417382eb02060b4423d86cd09f20fa40928c9f097232cc26f43dd86fa43aa0ecc88f2805058e17982ef14b9040e17581030cfe11ec9ee852509a63472081c6c10d9a0bac0818407195e0b9c1ee816316c629045b88b6716d21a94a2681912625058e17382eb195e040c1ee86c10d9a101c4a681d9188219ac17586c10d9a101c65786a50d621d341738c1118720644622816302764b1471c41d98d821b3420383dd129a19ac0ec8c0f183e305435286b10e0a10743c186fb181a4d4c178857d0b32181440441d98d821b341ee894d021a19ac33f847b08961c1438c886d0eaa1dd43208643091a12ec34d85990a8230b40ec8c488a8319ac493444b821a1d1c352863d186e313c14a819124d61e04518816902761e741fc854109f50f7636086cd080e0f744a486ab0896150c2a6944d0f4a15ec5c58b87083a2e8a2bdd2df219515363558b93171a0bcc0c890cb06861e943d186290c5e1dec841877d1a364f4a2a1d3530a862e3c6ca8b928a871aac334944d10b624a45ce93971745112e5ba8b7916ee19a43828755083a2dcc9a982f116f62df42cc86f6883b51343fe8669069e112c25e8d7b0a86058420143dd87ba101e23d930326aa246c2678caa87bb0a1433586ab07ba21b420343dd92aa1aac2a641038cfe32bc17582e70d82040c48d869b27f212ec95683dd083a110c2a6c28510da19a449e86b121f21e7c949894f21b6432c0e08930888751343d289491332268c1ef8990883b265433584078fda1ac43cf895521ca272c4f983df8322432a1eec9b9131e19a462292a483f719ac786410385ce0bac657854d09a6133c34c86cd0b3210741ee83df0cfe11ec36386b91ac6171c78481030a2e351427c90cf0b16243c08280c9017a06040fd827d218245942ed4103883a166478484070b8e19fc23d86cd0d8e1ae422185db0af60f1427c84ff177e14bc48780191762198c4f685831a3e040c8b24443942626f41798443141d15ee3058f09080e4ab42bd867910a624a44df460b9326266c4ca8d531331101e4e889c91396101c4ea45db92e625bc4be840712f1153620e86cd0d8e1ae4360847b07be0f743fd852f145a38e41e2854d0a2e166445b899f0bb61b7452c8b831736) (ReplayFast.packedGroup 6 0x110407d90ce82c719ac4aa84710d5215442ab85170e421f543f4870f02c6122c274895107e2116c4a9416392aa1f54245835312b504164a7896127c6215a01cc10305d6134c2658039020a058c0f2828b0ce643dc421818d12990a2e54f81fb153204b453541e5949a29040ccc67321ee210c0c6c79f0ac1058e082803909a6132c08182eb0446058c4cb898f13420bcc09f83ed0a3619cc17988730f0e0a9487b9085031a20ec3bd93d305c60a2c12a85d10e75058e0b181fb021a3114695813f13e1058e0b189fb1cde26e20b1d0a3140e271444a8285027e1f4c8eb93d2820b132c2698105134627f408690a3144104161758a4f09a60bac26581031536255c0828d3514d50416096810503f504b68b48894820b4a4c85140398996134c08182eb05ce00e44a784cb1702041496a8c76820b134c64b403985ce0bac111899113ae253c35292830ce6273443e89cb136604fc238810d091a35343e987dd21061f9c8eb874d0f0613bc2789403222234fc14b82fb07ea00e406a812c82070bac1738caf0206041429281e5042e12ec36086cd02c6276435292830de243b499d8198842f1b34360855083cb04140f284bb0d821b340b193dd02760bac657821705520a948728d2b18890aa610b81e5097632bc153d285054b4cec4d1421785d6040c36086cd020a058c0f284d127ba14941738caf08f60aa410b8687210e0b5c08f8c9f0a82243c0c082bf0b2607ec7bb4217823e0c2c1688bd91ee207ee4fd8961021a26820f2c6c10d9a35dc0824163899635da082c2e705d6040c657847b0d9a041434186870616058c10b81fb0d4a0a9c0f28343054a0ff49b98a5087fb147499d42a58cca0c2c1529279178a16745e943438cca4cec25d849b069a0d0c15282f705e62d521a1ca4b21a229220f2c1fb05ce0bac6578103020a1a1c0b182170cca19c40f2933b16c62d5c25d82f90dfe35d428b8be483cb1a9423d86cd03ca4dcc5db42a783f60b9c1758caf020604143438163042e19c415381fb05ce0bac6578103020a1a1c10b868306850a9e36686a508f607949b98bc083f70b9c1758caf020604143438163042e19c40fd8ba303ca313a0fdc1050d0e0b9c17586cd08f632bc0818163042e4eac15341e58d560a140fd81e486334f3c5b842a78cca0c2c1538a4f054a2e02153c319183e0a9c5ed43198cca0c2c1528a6d14ba0a9e3559372854b4b4c1688e44842f085c55e8d07176a325c62e8c0b032219ac230421794222f64352830b042e0a944eb86a525a60a9a152ca4d25a62dfa10bc2d11c85058e08286870d0619c408182e705d632bc152816325060ff410b841d08860c6220eca7d054f29ac1538a5a86331a9418c84bf180d0c6618c8a72842f1a94366870f10921e948eb841d08861bfc28b8d450276085ca018c07097e3042221c6a517b23184603441d8d4a1c3c3d292d307be2f64630841c87fb1a9494183fd08864b4c5ec8c612675110e5268543097e29121fecb7f267612fc5bb42a585ce0bac6578103020a19c4341868702c60a945d08343973a2da43f18b5c854b041434382e702060bac65786710d06058c352939b054a29944368c38854b0414343939b05ce040c1758caf0ce21a0c0b186a5068621b45548aa514ae0a945144343820a1a1c173810305d632bc338868302c633546698beb054a2c3a0b1c16317462aac6278cd727361aac436416385524a0c0b186ab1a762dc20b1c16314fe2e046a48c7682c7058c52792dd1535058e0c88c07068612fc49a410585ce0bac6578163020a0ff487284c087fb2dc45c986ab088504160b186cd08f6041427d851702060b9c1758caf07fa138c25d9333142619949ec8f0c89c735d408589a30983229c4e344618d560bbc1a143fd8a2e2af46838bb5192e31740c8866b050a1aac78681fb89764d6c6ba4163820a040c1738caf02c60ff44eb81fb08f6271428e89a083f71a94366847b09f6145c08182e705d632bc0fd82f308c218a4335877d1742209452644618d4a284438787fd0a7e25821fec6a502060b9c1758caf25061bc487683fd0333066460e43fd85d632bc08183fd138a0bcc4b092830322211a1fed2830d4a1bc48768cd5174231349fa8aa883b343b40cc41638d4a1b3423d810509f6145c65786650ce6076438783fd05ce058c23081d9097e272a230c16305ce26cc6578461021635d425d933a88c3058c1738991050a1a94225ccaf21f10ff66a8868a83b30b9c4e7816382c61b3423d810509f6145c657898f05e61fba0b1c6cd08f6041427d8517195e1fbc93c82f302c616ec56f416388f61b3408284fb195e4b9493c85170cca040c352870f0e0a1d7441d87ef0ce638e41e2846125ba12ec179847b02c626e4519849b069a30d422783fc82c70bcc4da410585ce0bac657813b020a145c90d81d90cca058c352870f0ffa216c22583dd09c64b9425d92791aea13041be854d097e168c625454d8b4630f2271cc59148214fc25d84bf1aea2d9a225ccaf03b2199417382eb02c61a94082851724361c3c42d84e30896316499d84bb097e35d45bb44e394ee4cec25d84bf1aea29ca225c16303b232bc3528673285e0b9c657810305d6041490d81d902c6145c22586650d4a1c3c42d91b90ce635d497e8c5f097e0df4303444b8d4a3054142886d26764c1c636418fa35e)) (q (ReplayFast.packedGroup 6 0xb9c11e82170552040c94182a5023e0a2a170c5290aa10aa662e8b6f1cd61de42a8908327050a9633b8cf505ee0c6449a8c4714da0a0c2388e6b23d221b43bc86450ad22f4a145c4e9042e0b9c11e830b059e3dc210bc1e500720184175810b1ae20a940c7c2170a2e45e2030c0390d821b3425d855103ca08f417382eb020600e4274806117922f2c67a8517031e0aa4145883a85532f2c3398e6515a90a2e5aa866b0e1e17ac5ea418fa2ee443a030c06105e6085c28b828b031e326c52d8bf7027e138c9ed418f85e60a2c0858d71031d0a2e5ad8a3f05522d7a0c7c2e1021a0a2c5f6815b031d0b862788a5a851704345f4813f280d01865fc8a5d16c20a2c09f828524521de48eb806105c10a2e0858d7105150f76144910b0ef60a54a15810b027e35c41ee44e9847a0b9c6ed44e38f2a1e5c3cd8863256213aa253c52b21250f76667810d17310f2e0f88e1b04be090a11ec23d03ca00e425d810305d61b3436084a709c60f7427485510a2e258c50489fd0796268a274c2eb21c90f7617581030072079411e84a709c60f740fd84e90a2e13c6179818da21e063443144e98072085e25d821687bb08f40f282eb020600e425384bb0d9a1b049f183dc89c71a1c25d847315ae35c4085811b01ee12e428b84e307bb13a43358c9b140e36344b0813f07b913a617989a112920aa44cb44e395ae35c408d828f01ee268c34384bb0c3635c408584730d9a1b04914877923ae258c504813f28060bb42ab8d5b213d129e01c84bb05d61b3436386b909c62b5c6b884a7003e046a271c10305d61b0436680390976154428b823d09c6268c872896314120f2c4fe44e385d6040c36086cd007212ec2a8851727f208f40f282f30b321aac78484e3133617ac84a44e38d56138c4aa895b0b4a2512271cf090d56138c50089750b4a27c2271c285027e0f749e985eb0f22436c6aa44c185e637e42b083ab133a118673987a4847b040c35c86c70d9a0bac01c84bb047a33d49fc887b094e16642308b7115ca31042d28c5488c311844c744a7a7f21a1c2534461847a4fe443d803909761a1c17586cd0d8e1ae423084a788e62b5c6b8861b199612e40cf83a10a524ee4867446192d61a942cc89b90b4a26fa11ec23d11f211842f588ee88c3047493c88fc87db16b465343438bd617b4617423d99ee00e425d86cd0d82516434382eb0d8e1ae411e847315ae35c40cf811b277203dc2a082c2847b0bac0819175023e0d0c79e82eb129a0d0c08f8f4702ba000411e8f6883cb1ae417383ed08c2130427186c10d8e1b341758103007212ec0f28d7102162b5c25382950ef21e0c8eb884309d213ec2788a7c89f70a543c188430ef21f9c3c68a7f190204fc2a8851709d618d48f444e9983e1e3460e44e385020a0c14284e8894f130423083ed05ce1ae427184a705020a0c274d0c3176d129e17386b90d8e1b341758103007212ec1f681e509c630746b8810b08c233d487c8c170b6617c42538c0c89c70b9c1758103007212ec1f68d7102161ae436386cd03ca11842608ad7050a48a43bc91d709c613a4278cc7f192e04fca018bd9275e046a274c3ed1ae2042c173810308c20a1467a90f909d228cc27885b50be22ba2278c5ed18cd13a627485b50b7e318a274d2fb15e1138e0818cf505d60b9c53e90f914f216cc2f88a6f146629c2260c3ed007212ec30d855908c21ae436386cd05ce0bac08181e5069a35c467a810b0982305c64582850bc643e2260c66b021617ac38286b10eaa1e0c2b785ad24c5118617382eb0d721b1c366803909760fb40f28b7f170211842d68b7a88c349e42f58b7a83cb186c6b88ad708e619fc0f293f8888731bc575841d8bd6161a1f6c03909760fb410b43fd827e04346a343ed82060bac1738517139a272c4a789b308e204fc27587eb21da4fd44c843cb827e11c4740922885a304fc23882d0850f0a1c3a942d1a1e650aa154c13f07d9041606293b902090a965b88a6d021a3102145cb6114ba04345f74287a342091a082c687231e359a01cc53302060bac36686c1044600e416886a5054a2b5c6b8861b0236042c07680f701f204146e08f8300ae155c145909722462a2428b8fa51d2e3c3c7cc807f01b200bc9378731234247343a98093032e0fd41ee86b1131e26ec3c183cb050e1ba2082c2a505d600e4082810304460aa21f8c58110e10aa66b88ad7023603ec07b80ed003e186c23986cd0d8e1ae436085510aae14ac84b91231512427c2c6888d07d2115c12783f11f0a3f3c7518f1900ae0aa479f43f180f605747818f2f1e6a3a1c21780d91b850bee4f8810d132d0a96152852b020a00e417d4343988a263a17dc10305d645d408f8869047a3dbc7cf815b1f750b4601c86cd0d8215444d181050072040c17586cd0d82088c29591750aae271c14282d1141204fc17d861b023e43947a142fb99ea425c8918a891f4a3a5c90888691e1e014408d80ed01ee3e0c9378731239a17a41fa90f885a3271c01c810305d614ac8ba81051f3204fc50442a98d8e1ae42178fd70b1a427a082c2eb020a25220f2cccb03c9041601c810305d60b9c36686c70d721b0408242a58d821b3401c8550852f16045e3428b88e642846ce41639d3204b2082c957129a258c4a781050cfe4fe40b18ccb08e64c0c9aa8ad703cb12e40cf83a10236) (q (ReplayFast.packedGroup 6 0x1a6c2cc8217038a1aa401c82a115be107462442a18d821a0c25d869b0b32085c0e286a90cd618342f585e318a1085e0b181c50d521a0c01c82e70d820a845b48b63042e12ec34d859916d6199c2f5860c842f2d8c0c89353042e2d92150c6c126a6264c17382eb0072058c0e2899b0d521b0415082a50552199c2f589288553199c2f5909505e62e8a152c68309761a6c2cc8667054a2de2150c6c1027e1aa41508b7905ba2ddc1a982a926690b76333891b0b320a962f5926885431b0436686b905424d54981891b07e2014487042a18cce1aa44178b8d08e20d4c8c241c582060b9c4e680390206058c4cb89ff12ea064450089bb050a070437c82f31411058e08182eb12ae00e417589590d820bac0c689490d52058c9a98a6b155e17ac517893c82c70bac0c6896105d607144a486a902c6255436082eb0d9a1b1c35c847326aa246c150810b033e0e049b790ce85431b0417586cd0d8e1ae423993552606246c0cf80510b0238849d24163890a0a840b187fd0faa122c44a895106a6436a0b1c163054312f44a84163854214640b18a6c854314f42288950842f114490741c585d62524175818d12c21b0417382eb00722564354868326a60b3434e8599038a28941508a2a838b19ac17581c5150a0ffc55641c58d5210720d6ca230eb6161c53c418d85ba0a940d682850d56063401c810324521de43f391d7042e0b7c17d862d23d218d40e2813f21f234e427785d31a090bee2dc82dc85bf48a43c1884305bd085e152818d035a0b7401c82eb05f6085c3168aaa85f70a940c681ad24521e0c42182dd05bf130c98e42dd854a06b414286ab031a040c17582dd05be0bec1a18951146643e41eec9530be2256a1a1d22922161e943c0874b050a1aac1ef887521f217ac67742fb854a06340d682df24521e043a582dd02060bac1a1887505f50d0e0c682a505ba0bac93081ad050a1aac87c85eb152d0bee930922922161e9454983df199d0b7e16e82a5035a0a14355818d05ce43e493082fb05be018217dc5eb18c50b7e152818d035a0b9c14286ab21f228cc4e885f10bca31a216ec2a5035a063401c810305d60b9c16e8c831546339409f92290ef2475c9ed8cfc85bb17ac15281ad031a229a0d6c2dd08e60a9401c81ad0206310c35482df184a16e417d8c48863319948e542fb8cca4a8c2f584bb10950b7e23984cd14660d0c62485ad10950b761528039035a040c62186a9031a30e416e85eb18910b76332870f0de220ec87687d725c231220d6c2dd031a0a94175803905f60b7c25f868915ba06b45ee42df85d6428c530819105bd0bee16e82a5031a0b9c9308c1085bb0b9c4d982eb129a0a940c6819105ba0b7e18d8e3d0f4a18dc8b742dd8d9a12ec261847309360d344da8a33136e26fc964837d13810b460d98242855314645c042a5847a00e408182e7031a263c4cb8999132204fc935874b0f520f7c4d1423d85d625220f2c4cd023d063e8919422831b07940c7810305d608f40c682fb148d08f60c781e51329063601c818f1332063434482e723fe264411e89a283cb1b34344810b031e4d9423984a1069a19940f2899f1706101c86241e588e61b34250834d133e266c33285b32189066600b9442831f063c0c6803905d60b9c0cc8485229e04346018a230b6a070473d4199831e0b9c0cc89d102161b346af84bb03ca06320ccc2e7031e31bc2f58bab15d5063e0c6810b0cca00e4366818f26ca066408682a512520664085818f0d9a4d942f590d8854b1aac6688b0f0b6a10720ccc10b00720bac36681990976357c1528aab097e2a6a152c10b0d9a12ec6af818d02060bac15284bf09e2146454942a5831a00e41758a2911662a8a0ccc18d00720bac152819915550a961758103031a0a9411e82a90d224be455842a985d6063408182a5047a210c3cf831b05d600e41739332854b0664550423d8a32215a10bc5bf1451063e085868900721b340c784bb1abe3c120c7c2eb031e0634142895b05d625442d98f4b2359063e0c7818d03221e1c50d81e58d564da20c7c18d0072040c17589ff12b204fc6958a12831b040c0c6818f0d5226ea0c7c665254626fa0c6c2eb02161b3425d8d5f007206346228b66831b12fc532810d16d101862f58c6e8073040c175803903ca13a40308217031a063c11e4289a2a2483211ec10b1ae20a2411e8e99153508f667a810b1ae24a0c15282ef07ba08f2152c2ef09761b3436082a9054a293c5cc8b9327c60b42152c67705de12ec29984e30ef60b7ca1582a5148a291c238870f05ba15a452442a58cee04fc0ad86d909fa10c43c24289821635c40fd418d80c2079410b82ef05121b043668039097613a408182eb031a0a9414a87792216475c3d2942b0ac21db2152cbb5172e293409f87c50f2e218c9f187bc831b01840f2821702061b04366803905d60a9418c82ef0976154428b818c89c71b34360885b27c646ba18cc2ef149e2e6409f910528550aa633b82ef0d1a20ec41c85510ef6420c28b942b235e293c09f8b98854b0bbc14482950517442c11ec7a5062d085e03081030d821b3401c84bb047a33d427481e5042e0aa433b828b054a2dc414191e921f20c642dc8c28863328cc62a85f1186d0a962a8851705ee443c8e8885b221616b495c8b6a8517079403086c10d9a0bac01c84bb09d2) (ReplayFast.packedGroup 6 0x16d635286a71a2116ce18380ce8b5716ec4bc447d88fa45322d2c4cb0c35168e2848d408b43149410b459f8a16155a26fc2eb0146144c0bc413f827e137a2cbc6e300b115fe0db857e88ab278c4f085ad08aa16344f044558a3a32a45ef84550bd618622c6c5eb24f1050673181410a89115622a8ca88b07199c72a457f869a37c22bec4732299105e20b93188af715ec2be83ef07d63c8a2bed04307f23c922bdcf27209e0fcc822456fa7520dba29ec2eb0a79068e0d182448ad343046df455f92a204344c9454d86aa276a2a1c1910e1115062d8841c8a7f17dc957453d8bee028c125452b85ce0cca290c5eb05c9147635289e486c30d8439e41cd8b5a073228dce9f1d9a14e476444fd83b6169c2bf44fb9ec63a2c0fc8f5489e3140c6b744ef89c20512275c807221651b446944e98d52161a271c2eb014617dc12644c3892e4e9a0bdc05102f5130633392a0897f28c414a863d0c864a72245c5110945120e90b85130d96108a240cac115950006000815f02ba3d32000c00102b63c5a238c5d9204911767e98f3319e63e021f6c3ed195a329c2d88b0288873f6429d9072886300e412644078a12128a1a3c347167d0d6e244803d06b5100624184810055055e2fb815687ff14046bc43fd88c63fda1fdc04b03950fc635286ab18b90c8e19193bc87bf19ac08691ea87b7197496284f8877f0ebca4c858b00520f6c05f81f0877302142004343817a032c23542fb8cde28ea16fd3c3216d0a6614c8fd30a6a3f5214cc5371fa906fe5648ad3037e07045a0423d808e0dca10bc47b097107660b9817d0a0e4f320e2c279204d06b6074846a831b1da43b04169a48e08120b3c6550cbe165a081c1c10b621092049c5ed109101862d8858680730bac366818d00c208f4049803914d61aac14281031532059c2f58aae82cf2abc33586f10f5a2ad49ad855b08e64d942508a87069a167a081c093031a0bac24281fb031a0bac0498039047a29ac0d6922922161e942b08abc807300e40c680931422063404989c5012606340818a07047a06b409f8191031a0714049c1ad047a018417586cd0d821b2c11182170126076414c816913721b041758061047a06b436682170126076414c82230d96059c0b4c19107fa043423881910d5219fc33582df0f021e0c3a587750d6205a444a848f011212ec25e834d07f61a6c5cf811f136e3a241dc842285bf043414d896b038226fa14cc1ad05d61b043668061042e2534260896283b3040c17589570d821b341758061042e040c4f88093035a040c1758061047a04340c886c10d9a085c08f8f470532076425e8f4f0d323d4c50185ab12e90a666be86c105e216644ba841d140107660868191184611746514093820600e41758061035a08f411189ff0d821b3410b80931896299461c810d15be31242ad871481271aa433f86c101262a5493882990b322a8c20e8a28812727cc09f8471021a0ff49fa87790f021f9c8eb874b0eea349c27593db1a7e123c21683f30076024c29087f30e1906b611e8061031a00e417582e70d9a1b040d68c1514ee321c642821718da04340ec8c8285331a6c25d812c83b3156c0ec8aee835b040c17382eb047a01840c686cd0d8206b463f8a7518fa304c10b8c6b021a31ec576855b03b307042d085eb0edd06b6173818d13ae1b0436682e705d601840d68217139506b635482e705d608f436082df0976076433f869b0b3226cc0d6813f07fa4fd429b93630ef10766242818d0072040c17582e7183a29f409f82991be607643f542df85ce0bac11e89b3251e04b2150ce5f112908f6173899100c200e4150823c842f085c48d42dd9326266425e8994842f4d549818217033e0e849e142a58cce17ac72042a1931e26644ce819106361e8c84193971345085e33f8473099e0a920b1c667218901860c680390206018410b8ba1172e058c28c8bb482c70634030821716de058c0818b97027e0b9c5bf80391742064415083bf1b890aa60c1917485432dbc5bf82f317690a669d18c96842f0b9c0c68061042e30740b1810318fe04fc01c8c87192e0a642f58c8c85330b9c60e86ab0cd60b9438c88490f361b5c6a785d91925085e0b18103031a018450389c5027e00e45088191038b501c510406182c61a0c01c810305d60b9c36686c10d960714354821705320a8425d869b0b320184154810b021a4d5416e8cd1083a2c3a16ec6cd05ce0bac01c8163038a085c14c86c105421b2c08180610552042c9aa810d02cf04fc33581911252501c2f58cda80c31a0c25d869b0b3204fc14286a926a60b7491487790f021f9c3a5911102ce02240308aef083a320a030c4bb0d5214dc87c8df309d613b423783c500c2332c40184b9214a107a16ec10b021a4d5422142a18532085c0b181c505d60b9c36686b90d820a8416e810b021a4d544e542dd825a272c43f93552606246c1f8819f00a203ec89a802a854307140b18299042e00e417582e705420aa6914813f0ef21e048eb874b27b64ccc88842a182c6085c01c86cd021604349aa89f30d9a042c9aa821702c604343609353105e277214cc21702c6071401c82e70d820a8414c89bd26a620bc4da42a5999612e214ccc150d524d4c60684510cd60a6460b42a1842e0714354868305ce1b0425d869b0b320a8460b841d15b10a8636086830976)))) (q (q (ReplayFast.packedGroup 6 0xddc08246358c6a41fa1b8c37110524d7a4f3c513013e3de24edc0a305d6144c6d889db02f10d96289809f06c922363789301111927968b9832c93a7274c03749db81f24e9a4ebc82d12312756692907a93a7039c88949cd8a72120241bc5cd05a63942416c0292519201691488052805184e93b861302ed18662d6882d0b1a18644d8482d8b1a287a3c8c7a1105918ce333883684430884113456d821a0a6c2b692588c6316ac2c642b58cca0ad431986311ca91b1e4f589f5069e27822a6c7090a990c6618c86310c7a47a223ac50308e9149e281879088ef1b8c293436188ee0d8200bc6ad21ba004c22092350d661adc0c484a90aae1ae413093e106421b1c08e865b096e193c18982c5002e507c1e883a7118a162c2e5494d8d6a1adc4a6413f8d5604fa081c5eb02050a6628b82988c8b191416449c982fa03e49e641df8b5627344e481df0bd62eac4c049cd9436272670e9278937b17c473e41df83be268a422c0bf108a0cba0efc6891b5e16346d681df171126ee1908242936b267c0e08b3093670ba445b49ad8d0e04d423f933e858704d416141e983d21a42110c04904412696066911a934307ac164499d8a2204640be49998a220ba4a1f817d022e4472092c12509e10c362398d5f1d86067c1864997821a4ce4a02499581ca0932092c19f024926463558ae4931f1b3412641e99c3607a40d14221913e08e405f822092c31b8c316495d9ece3a3c0fc8f5891f3481447c40c5810a020405d80c51cb5008e01080230acd115e22b859e8d171a2c5e74957889e25c24a9d0c1181109fe025827e92a317bc2f58ac2929f0e842e6494da6521082494c5eb125124d6079893500dd1dbe226876e929311442268a8a84a309442ab493d90aa0d042b340fd805603f407b84b887870f0c1bc84689093210c4244935a77a0b02494c5ef16950bbe1778e4f17a1249e333945c921f32c464c83cf1941223e447896091fb3f347e8838b1d4515364ee854d13c121b6436855091f31b34365842308420d0c07391a491534aec210461ba62246ac30d88a8916722cc2ff8cdc916f1ab48b544878e0a35ec7158755090d0bbe6278c8905de2ff2459d28919c1227ea39824485ef24d45e682f305ee2ef2425d079109522562f685eb1989223e508819113ad18b6356862c911b199c95f46718ce2274a37bc5fd0ded21fe2f785ed0bd62d2243ec685048516e626585a5067a16e23fec6b70d5a1ad400994550ff921d62e6887490f706840d648318b9a20c2412c82510f60e3c1ca903290f73af41c38eba904b209475f487587da0f42439c5570aa203a4436c43708cd21a625492c515f11f763ee8b36905f1604a3d439390d220bc1cc838d07263b5223ed29108fa00aa434c82f10d20e3c1c38edc90d33b641ca906a90b7009c1b8485788a211345844839907225f2429c43508d520be417885307120e2c76f48539db60e44838484b9932113c652484993b6113c4ef484788c61f12421c451089a27a241cc97712e225d4430898090631f1422a482fa0da41a41cb8ed6905301441b8482596da40da40bc0d301b23c4a404cfdd1e3a08948004471a03a11c481747fd884632e23fdc7d7068644c423547ef886a06b23f5c0d9032d1fa60748c308fc74fec12147c58f8a1f8c1cb83891d8d1f8e767838b209518862ff86208fbb2c341e78b1a8fb717f48de47d7819a474a3e9d3c505891f1682b8ec90722411227fc763040911d623a8791067e13fa3decdbb0ac64e9212ec4e30a7a0974342468da7b631e491442b58d1a20ec91888070569123e31f848e8c4f113c2f686268f5b0214040824a8f5347c4758472b8e5616923c8c475273a487233bc791135a1e442d5867713aa1a34421879f26fe287a3c8c5ab0f22178c93c89b08f3b35d450046198d4e179430c47918b561a9c2f186188f1f0c2c723478783824b6a3c2c5e326611df686d8f468ef347c485d817c8ee3385461080b28edf114465d476d81ba4c823b4c95b256e2742357c0d30d5d149e28085268ec30b9c9ca43ff89a60ffa0e7c631039d1d7e371937c829b009c0a6475b8d6e26923a3c47716411cee35c86b5044f0934113824a856b199c15a46af80762e920e7c6af039d1c662f888288bbf01fca0a459d8d5624f21f1c53d0bbe1552149c01d01420144959412585260f8c06581250b391c261a9835113cd186e065861a8133026490b46ff8d7a1b04122427f847609fa37cc3cf0f6d1bde2ff8d0c8ddf0d8c21146758cee19d45ff46dd873e12e22fdc6ab0d4e315a17dc5f705f515f6337857c8a5f11cc28184f909fe17ec297890e8db3038411c46919c361a4236bc04b009e05f2236c50d0dc611b2363c32d1b521542348c1f104be0912345c0bf019a11a218ec31d113d149e2938552861b0c3408d4679826a0b22186c687061919c64ae8191141919760c088308cab1a1c23986068c8b097ca224637a1d64eba31ac35f275918be0d982448c5b140436745a9a7d617522ced21d087a0a4a0a5c47b0295062e0c585a90b3a25e230dc4f1285a4872306d2c500250a4e23a85030525182e23984cd093d181e33786630d6e12722fdc66f0d5a11d433145e981ea02b22edcec30055176609e85d38072092a1fdc24507f609222dccad70b7116fe56b84cb0b730dbc30d45ab8b5a16aa22cc4590aad) (q (ReplayFast.packedGroup 6 0x2ec024816b1f3601ec03780dd01763ac402a803528b650043808707062a1c740ca84490f562a96127827d2005214e05d8852954317341f690148d1305c43448f0520211a26552868920220fdc80580bb215e403c1c38aa11d62516c383871f150a1322552c68901762a949fb8eb0954b404c80883f7201600d41c78fb50a6e37940c34a879092403a1fbca8707ed2a4e9338f9a950f05c442d43f7a74e05c60b8900f07ee40445438a9313be05c480783f7150a4042550c0bb27ed2a4e05d8387072a402c758805100dd2a1e54983f702e22a1a54cc2471f112a1e5198385201e121405d83af07423ac48058d93102200d4a2d90df04721c0c806857b0e362a1a549c3f706fa1f445969014950b14ec7da43f7899a0fda4c9d1a71d610fde0b8900f1326133c1fb499382e2403c24b900b123e121405d93f71d6200d4a2d87010e06454438d8357002212bc8ef8f88923f02ec1c580331d610fde24b900b0976042c1fc83f71e3a47c4758838b13264a144f14171950a118c48f8a93201a0e148058337090a22240b88f1d00760fcc1ab872f0e162bf454ac3a91d612a4e5428a8b817610cc234491f950a02ec48f4a8581762a1421a8e71239d2a1e19b8356950b02ec1d2885294ff4e9c8054a758996047a538c0bb290d27ce75889d7874601ba417ce4913ad01ae05d806a8ae70fe42b946e7817601ca2a5d3e51f350e5e64f8f8881c314ec3738186817702ec41740d1884e403205dcfb514fe3ac401789f32022038405d8a71201e14ec0c387030e0e1c2c8e6871d0e66241c7cd854b201603441f483ef14e9034605d8a71201e034405e8e1f0122114c7b28427072d152e53f8eb113e6404401780bb030e1c2c3998703239a29c4807853b01c202f41fc890b149a387c2a54791a01a1384213879110b92a0e7cd8a75a87a40324f9c4a901c329c4807901301c2084e29c8fb481c320bc8098a8301c24034538900f085202ec06889f30e021c2c3f987330425298e0ae8f9a93e702ec57e40e194e2403c21480bb13e61f3c8f0900301c2039453a8f1c93e702ec538900f01a2114c1f7882f9e3a03848014589895e404205dca71201e02ec80883951505152e7b283978a96403205dca71201e02ec80a8397150502ee53880c10176161453f89f2817729c480780d1018238047029017085612a48098a8520162f1c19e8297105e16242578f8900ae29fc758900301c23c747da80790a720c4c7b2849700a24e8405d8fa92012056412d89ee86270584531920c817702f405f80bb27720c4a542ca71201e0e2c541ceb114ff03948014a7da4b6402a53dc38f0732402c083901494f312dc7c4454b82b205747cd80f90a9529de254901294eb2bf47584a7389ee2a42538c0e9200527ce758900f07162f1c80549db93e606444aa45258cce36620abc0a30bee142c29289db02ad100620093b30055157e2af89dc90034ee4400420f841e0922536c0130bd2394c1e948059a321a946858a6d1759024e33586ab0bda024c35891d710090a2e6d8810b051648a2334c2f3014615843d2910b0ef648a46b09402897f19a425f48058f062012537c67b05f24c22247c775091d29b62a08b3294271714596906293df0364428445b93de113c50943f5808220fc2a38d3708b647c2104c4f7283506ee38983f5085a01fc06a8ceb026206ec104822a86030cdc1f9830126c202421bbc5110cde0bc433f847306ee4d94359911710264ad2535c01b1775295603e8a5494d313949874a6786fa0fb2532d265065d1f760ef87dc8ffb299400e87fd0d5a299c86e80f494cf00743fe80ac94cb1ab40148dcd10e7437400947fda3e201bc06080e722661ff2280c4d30a01165e43985968fab1444401456d8faa442c2b6944c94c3190446949a18bc616ac6f64861965e2c2c5958b1f10c22c5a329c6610ca62682346c79f0f061e5c3464a5d859a1a0416b46518d4a43946c346458ca2197c32293e694b7036403441c98d7a072252cc599269928fe51f817c94af3fc4038424b8d821af413c92971b4a092a529c053009a089a528cc050725293e2f2866702c64b04382834d036e1dac1f146ef8cd647aa292c45b0ddd1406292850123b9293621383eb078d292e0668dc690b7006442d4a49827a26540394a47817e294a520d1f1147f4e64a10498ba8ae262a51dc6bf1c4d0b0603580f3224a0b02518c5c5165a0f42517cf1518e51fde17587f68db70bac2fb80a30a261b6a000c0011f2e00047188f40868f4ee40158347122204224a4c94915050b0e34393b9058600aa516c135141204140f8445d88ba3e3a515c6ad0a0a14fa504c687141128964ed8e14944744040674109851e042250fc66b1599283e5588a0f175128463028d10941f043466d463f8d4a18fa38cc55d0bfe1c6231fce2b0c7e160a075c09b01d5121e3338486941b267c0e08a0c93231a944c848a99152118a506c99f03862b1a2d4c6810cda16a415f49fb92e20d544b9498393f625940e0898294130a3c9f743ab89820eaa503d137214d1b2e35e86cb066518d626688130c6905ee288811902f6513a409c11906ce513a406c8f506de127a2bac6a51025121e24386390c7620342ba4a0388c6212c0ff85c320e527fe0d9889e93f7070c8c1488d8386199c446442381ce108a4cec09d133927b6960899e93d3) (ReplayFast.packedGroup 6 0xcd480981bb002901ae0018f6502b603c480880e1109e01ac75840f780063d941f484091c3e3c72076c0031eca03c439f814509c24372070c8df201e03b4a0680e081db000c7b280f11f1203b475880d910320c2439f900b028a138484b40ed80063e247b280f12246402c42788e70e4901ae805833f212e10146ba823c80d348347c44043823a02ec30f90030416405a017c0031eca060c7da8f9b02b60652003d45b23662932001c007005e000c2d2811e807710d41d390ce806700d40c3400780a202ec4f98003000e403c1ce88c51541001e0038f1d00d60144001803307d20fbc80680870876308486f803b202e187c80a83a110a900ee22380bb2006098c0678477252d00ce0199011072a2bf438587330e0e1c74069802f000614cc2298429084e404c8068e6702463e6a003c033202200bc05d930b04722a2420583e9201e4034213803b1d62036c1ca80430f9e1f348f083c9288e018c0348fdd000e471c11b83d7134e041c238406b805e000c29980bb01da03dc07c8f891f36015c03d806b1e3a08e4544900f028e477c39c8733008605be03a8eb0808700bc544900f017608e40199011000614cc06d83950085051e205900d084e0e141d183a11d62405406d80430f9e1f2c8f087ab00d2093c344939e80d703dc7c480f91f3603b4001853323be46843a981228067000c53a802f800614cc0ac802f1e3a01247da80332016051c80780dd032a1d4c8f0945b00d63ac20a3c033201600bc78e8fb502de000c0ac85330176380470281471d6200d406c81950ea647840318385071e404421a8467082a15220a3c02f1e3a012405d8146806700bc78e80bb006605b6208832a81a3448c7584033817600cca438eb0806700bc78e8fb5000614cc0ac900f01ba06543ab87330ea647840b7850d0176381402d803314b6511c7ee8241232e010c13f894f134d010e1f4840b01a2114a019c33d201e0e141ca8737202100be00181590a6600cc80580431d623ed41438f9b01f200bc80780ab072a130c80840ab81a62bf40558706805f0a1c7cd816d1f6a010c75880332016000c7008e05005e404424b83b10a92103c1b5402f82b202ec017832b873a20ca017c02f01a6380470283e9081e02442a3871320261c74a0642879f6a010c758802f01a600cc8058089000614340ac8533017604ec48381790ea61d4436091e1239a2bf4048838507d20a1c38b886c850f14342ab84a92131091e8078eb1072a1622021c033201600ee05d805113ad00ce12380030176010c80880330076056429980bb1d622ee48078fb5032a1d4c3a891e1239a4aac048901507d210d491c40438176010c4c98f9b000614cc1c78afd0e0e1c74091c9071f69010e7da803b02b2000c299804307d22812021cfb500760564001853300862812055c71d0329010e1fc83f3201e403421a8159017644548098fb506762a54233400387ee0e1400180ab2016010c224815902460fa42048f1d007605c454a424781aa3ed20b8cafd01a62d12091c0031516010e02182472021010e1438f1d02e2010c09180bb0086469c0558eb1201605647da833b01c1048e07b8122850f0a1c80a80bb02e2010c8d380ab07ee3ac4805900d066e0e1435780d307e605648d4856b1fba013c859428780060e9c1fb4067849e033a021c00307ee0e9c80680ab20160fdc1c29015048e404403380490086013c78e8eb11fba3a9c2b591a2848f000c1d283f680cf000c1fb83a91f124034055900b07ee0e140b88eb1006a0a1c033870122a2091c54940679d62019c57e89a71d4e471c78e42878156402c01a83f7070a05643578f1d02d63ed491e8f9a8157000c1ce83f68007403c4299011150a02ac80583f70746403c7da80ab201601441fb83851d62000c14383c71e390a1e06e80bb04720fa4205900d084e114c3e791e1288e0a1a001ceb1201e3ed400190130156402c429901107ee0e140ac84c91e3a05ac7cd88df0ea646841958a98899303740178afd0e061c1c8e6871d0122376448383e915050cae00180e1896e404a001c17100063e2407b80ab14fd000e0708159201e214c80880ab20160fdc1c287351d6213248a891df1f6a000c19547358156402c1d183f681c303847da44c9870a13242ddc3a12029132606d85350e021f7c03485bb09910f1e0b8926714c62562070d00f01ba10a442990110a6a02ac80583f7070a02ec8d38eb100aa0f1c22983e91a1e3c7403c802f15fa03843808315154a00121e3c0dd0f9e478457e94471e3a0a1e7ee818ba38e400a055c8532022403c05d80ab202614d42148fb5234e3ac4a2d833b0e160564399891f078d02ae0558fb482a333c412340ab94f2403c42990110a7603741fb8385050e247c0558f9b01f2060c733879102a102ae80783f701563ac442990110a760e140b882470e721cd41d7837d0992062c80a4287a01e214c808815911be1d448e6890b1e3a05ac1438f9a8157403c42990110a7603741fb8385017600d4a2d80e10e0e1c2c18a871d0e6606540ac891f078e10ac80b80ab2005214e80780bb1326214c224491f81760fa41fc82391e39214e429900b28b61c1c38e8fb501ba05640ca853914ed214e1cf83f68d1349b475343f79f6a0fdc224c171023d0fde05d868927ee3ac41fb900b02b2214c807844917723c72224c91f02b2))) (q (ReplayFast.packedGroup 6 0x23e0018f6514ee404403a900b0912404c002900d0176023c80b826f146e3c7404183f3124a03c47cd408f80063d9403a900b007a404c0c480bb002210dc6e79001000a403412a9003053e020c0408f9b02e639e478e886507e61ffa03ac01101a2404c0c480bb002210dc6e7900114ee4044002900d00fe000c7b280d900ea29ec80b84b704aa021e8b68f8880eb03640018f650062404c00881870e06473403a8f1d02c2023c111900304c2306a03ad1e101b201540c480bb086e373c8008043810228dc52a90168023002c78e9013017602040c48441019e0984801400b80063d940b08010800b3ed40058f1d00063d940b080110866035400280bb074a12bc0918f890e620c4c8e6853301ee1192005c0750812403c7da8087202614e421480dd07d2002c80580430e021f2ca2d845301af3ac4055c38523e1021e254800480eb00142548fb500ea403c06e800b2016404c29c8087032a05646738eb128b6010c380408780861d3a03ac005074a519a035c4e124e5010e00291510245002e0028111020e3c72002c00300d63c740218041000a402c20583a302890016043806b1e3a010c020800b202600147cd901100063d9405d80a70812102c807900b070e14d424484c500063d9407887e122b203b442740438016404c0358f1d078a010c03a900e8017000c7b280051f3603c40358f1d2022002c204840b201e402c0558eb101b603b439340ab801601ac78e80ab0146000c7b290110816402c244803d0812403c1c3917107d200147cd80f101ae3f7408a884f15021cb41d7872f202a15ac1ae411580063d94076c15b1f69035e005806b1e3a02ac051818a8157071c001806b1e3a002c2059171201602ec7b280051f3603c41f48409201e02ac05281592022213c03b870728b63ac401e838709121cb4397835d1fba15ac80a83af0dcd02ae0018f652022122401e83870082012c7588fdd28b61c0c38d915906ba2afc08a400b80063d94005900b087a00147cd806b1e3a4044055801d00820f8475884e1071e4f947da40ab8016402c0358f1d0176029c043c15900063d9480880051f3603c4427872901d9002e03581111e390016002901309ee060c005815922e9002e06b900f202201ac78e8005202610f427b91432016000c7b28489007a002c7c48fb50a761db2005c00514e6404a002c0d7201e01ac78e901100063d9429a812b1f6a0d1406e81950ea646849068f8902fe0014805840b2585001606e8535032a1d4c394874f010e0f140018f650176213c004800b0156019c002412b80d63c741e280d7201e010c80885350852000c7b2815919ce0fa4205900b070e04ac22987cf234248341cb412b81ae403c06e8fb480873ac406d804281af01ac7578f1c80d740440018f65006e3ed406a816101ae0044809806b1f3613dc84b900b091229cc7c493210a661e22035cfb500063d940b08011202203c40768729109e01ac8058751212e463427740d7878a035c0018f65006e404405d80d502c214dc502801107d20ea4a3240d79d62034c0214075a022000c7b2840921be35d4a33839d074e0ea480590150912400c13f8fdd1d3615ac5884043a02240340018f651d6200c403a900f072a14d403187070e3e02ac0218dcb201502ae21d900c8087404403a900f0a6a3ac41ca842900063d9401880630e161ccc22983e9228213846ba836b1d624044807839500063d9401880630e0245449068f890156010c2dd40ab80063d940bf854b1f6901d68088eb1017610cc03a846900063d9401883e90812101478e900b071e05c40b08fb480eb3ac405d8075073a0c9203ac5332022000c7b2803120160e3c2449434802305440018f6500ea03bc7c4824702a23ac400880031eca01d40788f9b201e00dc0b883e907de403419f8209015501d60018f65006e004406b807502a23ac457e870322b2044c24287e5044605c41f4812b0446022405d90031bee20220a8ca710021051619f920b21bd035e06b801100063d9401b900f202240341f7814514e23ac20a2c39502e1035e80780d7028a3ac40a8900d1bb2057e38891a1024505460838010828b0edc008d00f20162ee47588011070e0512008d00f20162ee475880031eca00440a2c1452021004648587110e52035c244884f002215ca0a2c0d700063d9401b83ad095e3e2409180ef0e6247348ac890b0122044c80583e9090a011c42c412380063d9425780688223044420580bb1a1e000c8fe840b067e01341b941118816013419f8db30222519c5434111809a102c19f84cd06e5041e0018f6500ea12bc7c4920d21a61c1c57e83b71d6102ae8098fb500063d940b08539015501d61c280bb00ea041c0b74075870a02ec809812300ea0442091c385067e02ec09190df09c213d40a28325201d05160018f65088e10a40a28f8904260ca20a2c385000612bc1238d5f008e0db2091c38501760fa4202840b1e3a048c7c48075048d048e0018f65241a1cc48e68e1f1f6904467588107070a000c7b280311f3604441f484050816403c1238f1d01ae3e240af81510121044686f921d06d5041e1c280bb095240441ca900f212e101427b93dd200903867c4801580063d94077805702c2035401b807f017637fc701920d06261cc48698533239a456470f811302220fa41f984852016011c1da836d200a) (q (ReplayFast.packedGroup 6 0x3e2419e84af24810056127800f0012403c29c80dd0176400c00a91a10ea6182200ac003241a3d92003c011001e002c78e8009201e14e4002900d000e1ea2008c009001e403c29c80dd000a403421680031eca0e14008900b007a0cdc1f5800708a63ac43e783ad0f66502c8084011870a003c0058f1d0012403c29c8005201a01fc0018f6501760e8c7588055005e051c0ac8d0e801f00441d28011001e402c002900d00063d9400a8f1d07e6057c70f401580220054002900d001210b403f84af02463e248698057006e04c2020c415024e360a01bc0d90f510046808800f2016001480680031eca002401b8f9b008601fc216801500663ac4008804109c22a42021c005201a01fc007900b001210b400a803315290106007900b001240440018f65091214dc02087df00860e142624043a02200148068009001e402c216833701760d643fa83c907aa10d417a4041800a403400487f306b100de078815b09ca213c8fb8afa802b02bc00780151f1200dc7588041095e3ac4805800900063d94808853709120e3c4ef840713b901060018f65001e402c01e8009070a018c383871f074a404429b8dca806f0ea400a8f890012145c00280031eca00dc0788f9b15224eec64f4037802a3e24801868f1fba02d4057800f2016001480680031eca02ec01b900104ae09540ce9009202e177c1e684390e3a020c04085331922065201bc0151f12400c1278085006e405c12d9009030a139a01bc005201a002421680031eca02c421c817f0a663e6c0ad8a68802b001480680031eca483401b8eb1002a47cc78e4037a1a61c1c8d08753015e093c0018f65001e402c01e80bb00c60e1421a846b0a6601040cb400f80063d9400780671f1248348d08753006e093c0578042806f00240338f8900063d940778037070a0014806842d00fe370c06c9003121a3ac2033c00f22463ac40348f9b010605fc2c48055000a4034004842d00fe02ec29b843500ce27ba034ceb101b2000c7b28055001e00148068009085a01fc2728afb0e82022c098874f049e010e0c98041862a2f3c801403780823e6c041803702fe0344002900d0012000c7b280bb00aa00c406c80630e02383412783e4806f000c7b28f89006e3ac401880d900c60a243804037806e40441d88005201a02ec02380e11e3a1044036846280830024002900d00063d9427293e501a100de007800900063d9429b80d1005f00c40c391e3236d003e0018f6502b205845448f1c8013001480680031eca404c53b8009084e10bc8079017001e00bc7588031030e1c048a884b700d100be8098a77000a40340048427201e0ea4891900b096e00460018f6520221224002900d1f1203bc8f880431e39003e80880bb070a29ec758912320160e3480a944b0f61002653b90110012405c0078a7b1d62004400580ab1e390046004901714ee40440078a7b1d62404c002900d01563c7425b80e0801f002480b8011201229dc8089013000a403403f80031eca02ec0078eb1006203640c380770e061c1c12b91cd0e3a400c1dc8037005e060c78e853b1f3608d4807815b0612208c805400f8012405c008900914ee40448098005201a000c7b280bb1c02381403a808f0082095c80183b9058e060c7ee8f9b01e2056c00781d322464054805856b066e213c1ad872f0e59003e0018f652026002480b80bb0022402403a808f0082095c1dc81831f36056c0788a772022403c0058311001e3c72047d01300ae29e203ad013088a29dc80880031eca380470280dd01aa403c78e9003010202c48908183202a2fc489183f51fba47c48058e130ad6030c24489f48083404c0049017088a29dc8088005201a01fc0018f650176490c3d591cd0e9e00dc78e80810082056c7cd8183019e098c8014041800a403403f9243239a1eac3a780371e3a46d43d9885111be14cc801900f087244841da90150082402a01bc0031eca05840058ceb0326088c801831504ed00260089009000a403403f80031eca096c004900b00ea3c7401b80d50016023c068807780aa01da047c0031eca01d478e80d50022402412d9013000a403403f808f1d6201548da881914f1023e1c2800914f901d6004900b14ee404403a80d701760e540b6900e80eb0044804825b000a403403f80031eca01d475880550062036403bd13f030d01d6004800fa0160e8c8f840098022402412d8a7720220014806807f00063d941a6848900663ac4007805700123e240218f1d015601d41f483eb19ce403c24583a9120901d6002900d066e000c7b2803d06ae1ebc3da87a100ee0f5408984e102b2056c9538f9a80870fcc492400f800a403403f8a7720220044804825b00663ac40018f65001e02ac78e80d507e65184921400f800a403403f8a7720220044804825b00663ac40018f6509120d34809800f01ba03548078f1d2006448480a83a90d1e104c7ee84a319390106002900d066e000c7b28489007a0d6c1ab856b07d209fc7ee400f800a403403f825b00663ac419b80031eca122401e91b524861ca43d991c506ae0fa41f98f1d0082339c9f481590446213c801800f1c0e050c800403380aa0e3c06c913f0065004653b90112026001480680031eca02ec0c48011086e373c8008075201600f42448337011e3ac402a838f01b200cc38191e10e360d5c1f980431e39) (ReplayFast.packedGroup 6 0x38740e08ced04a9040637082e9230219b40818101022a0162080c61322921adc0804115a302442464a81030dc219fc34d8e1d26a61f540ac866d064223ac08a8127020204e454e814b19ea12cc12a8237105e2c640b942558cd616640e089e10ede362211bc46306d6058c42182371f5d040e370867f0b021a6a055c0b501561534081410182024a42127c1c708c6058c421801104933aac7f9838f1fed08de7558ff91fe60cec7fb4095812a08da123c103016908de11b808e848304f451f42378dc219fc34d8599142a17ec20e4095846e15e4370867f06e9010629482e90a1a1d7c8cb8ce908ce025402042379f2a166404782372686286c27e823d85f202d211cc6e10cda24fc5158872846f08dc88489aa846f08dc88489b0846f156c4698807104e17ac11ac6050c4508b67ad8f5f070e3d72109c40f08c5082e55b810d19bd0826260880483b7199c50f41d391b202220dfc1db17c106ee47e8ea1071e3f2a0d7c9db1395065e37980d0832b1a942c3808e8327340467f418b9e5a3cc41c78e84830f19f49bc41858d4a05b62a08088816b271c04786a5011215044df406982da01a49bd89c1137e156c04789c7030a17ac30280892456234a034c9bf016a142c0478163138e1a940c2816d00d2070c2f9888d218e042c1a6835313721364251406980d205b205ac163136e02d44e386a5030a270c2f385ff089a39620c2c185137d05b64df85eb138a05b404741858b620222034c069030903de16583d280d319b428586df0bee00e4034862d0bee022407b81c10c064374536418582c62d342d78983030e0d341a98184830f10944c241858b4a261a0b8c10d02df070414d81af091e1e020b6cbab0111058e04489e1011e14742a041578e12436a09fd165011325e409f89710be202244bf89810b5a49e2044c979011204fc0ab89fb02c5022609f897902ae27ec4b989710be2023c25f81571e92042c4bc813f12e217c43338171097616644c086a513f619fc0b7869b12ee255c20180890019055e0b884bb027e25c44bc8185031605b44bd867d030e16640b781570d35061e09f81870a12140c41c418792f2058c9a2818a830b05c425d8979027e25c42f8808f0a2206144bf85ad06324d9c15a418592f204fc0c3897082e325e40b885af0b3606144b74171831626044bc813f12e2199c352867f032a25b40b8810b032635c49aa89770a22150c4a2419583161b844bc81950b3216bc34d84d512dd06564bc818b0dc204fc4b8866713021a940c9816d12f61bb49c9896e832726044bc813f12e217c44b989fb0c7d062e09f81df12fd05fe9aa86bf0dd505c64bc813f12e205c44bf817f030f061c4b783510b5e058e0b1897c830f25e409f897102da06161be897a82ff25e409f89710be2023c4b989fb097d055e4bb89450dc2055a0b8c979027e25c42f882a6827f04fc4b6808f12f2199c4c086a502e225ac179828b128a1a349034171811e25e44b280110be605c20abc9810d4a25b44bc86670bd64b4c179896a827f26044bc813f12ca00442f98171011d04fe352817f12fe055c4a2808f12f2199c515897512fa17943588783027e25a4884896b2452133c7a4413f92f2199c09f896a82ff25e42d5858d1301055e047897912fa17940ab801102e316744b5415792f225f42ae86a702e225dc0ab896f0b5e293a0b8c97912fa15743538a4f12f225f42f286670b3216ac4bf9193145625a44c0897514de25aa0b7c5990b5e13744b7416d8b3617c433384cf08e626043528575124e113c1a68d9d12ed05a6008859c82c30a84735415f85d626720adc2eb272905461a2843b24ea1fe20a3c045126905163718458828717bc116413197e63c12095c5e30c41049e370850d09a6165a091c8eb00b1045635687fd27bd044e33587bf037a4a52088c5ab0f19041e2398634801300241bd40f7a3e201cc92d842281e305a437940ed837a05a498d40e18bd616c40e092d10aed037638a80d98c72150206bcf750d323dfa068cc4916d2313c352854115bd030e9a4862281770b5c3e940b58cd6023a058d1f1287d02be9d492f4815716744df408f9336259c2d889a3133e17fc04740938c62268a047c99f1766199c01e408b95722a7c1e78a8e810f06fc5978b4f037a2ea2008c983002102161b085da80ef3494124404181c6010203ac04901f205ac08d406d83b6000a034c50b232d00de5c6803719a1019e3528540806f2c3c01b85408087079c524403d8bc620aa01bc6a519ad00be2f581c100c218f46d14015838217ac71284fe802326244cd81bd12f1003e29189ec80170a642218fd4801318142ff8b30800f0f74521859d14bd001600283a105e21b8444184a90fa21b0435f86b30cda12d425884b707460cf48fd80070f160ddc16693b905920bb40c4883511b225c44b5809312cd001e00283a105e2220c359866d096a0df419e9337005643ac9d0400587420bc437088830d821afc35984a90cda12d425884b7073a0e8c1be833d069a4dd40bb81830f124cfc20090c128f20dcc0598279255a23644bd84c112f1000e7da800f00163c74008800300aa1ea2001c009001e403c29c80dd000a4034216807f00063d94003885102b2056c7cd800f201e0374002900d001210b403f80031eca327c0434007801e002c78e8007201601340088003002a))))) (q (q (q (ReplayFast.packedGroup 6 0x129c6b8872b21d2046a000c149051a0a3c0008007867a00aa000c28d051e00040038149007206645fa811b022a4d92003c03908e6143c2fb80851c92089a000c28d051e0524610865f0d0e00e423984cd099e125c249817d0a5e0eec0a280010e8e39249dc4001851a0a3c0a48c210cbe1a1c01c8497092605f429784cd099e11cc1dd8145036e0d34231919d03be212c000800719ea04e20a2ccf5069a089c2fb821303be46740a24149869a0a3c146865f0d0e00e42398ad7014201441b3804d14a6048c36484cf042605f48ce861b03be14bc1dd83f1028b212c0008a8f02732aa404587b6814300e423985f70142075c02782268267340c6838cbf194a1c6467d41278b9a1f12091c03908e63b0c364851114a635943688220822b1b240e587ac8213054c3724105a3e2265403740fd86be182a07dc1df11d6212c2318ffb1dba40640fc8088818f00ac5fa811a8177077c16b888f00063efc7d68e9f1f823c4c0fc83f3161902e6528816281370c7c322401f851e009401c8bb1003e01742d2860b11120df408586c90d6e1a4412690c3027a156404d89310ed21c54047409b83de022200fc28f004e006400f802508e619bc343809b01724c0c26786bf0d6e203407e81b50d3502e600c80710cde02ec16b80fa813704d40138019003e009401c84730cde040404d8347101a133c16b80bb020a1d6204dc025284e17dc1fd405d873e01741be809b0cda02ea04dc13508fe040408486870dba060c04d8d710229026e08083a100ba0d3400f80190212244423f802706fa0094161809b27f20b5a04dc37d01120384047809b048e1da204dcddf1ea60eac86d405d873e048c08081090d0e11fc09a86dd03060df41bc839d07460e8415484f30b4213dc02e8305018e049c01280b9283a17dc04d9202824f0c1401281f114120c840e9405d82020424343847f026a1b741be82a909ee0e841d1839d051e0064012829d059207c470d80bf04be02245d880e100ba368400881e282470404084868708fe04d436e81831ae2133408acd751359040623f8135051e007c0128687020204541be83a10246129c9fc81270dc6047c1b1849904a22ec40a281df060a0b2413683cb13162cb40c68ffe824f04041d0812327f20df405dc135051e009434380bb1e71048e0918101026a1a1c08a83a308fe0df436e8517069a047c3378363024e1da49998b950ce1049e0ef8041146201049d7855907e22cb444a85831431048e08083a306fa047c33786010c6d04560f281019762009c00c801f004a1a1c0388829284e1cdc07e81010207005c0564101803201c433781350d0e143c1868027003e009407e847f051e43342ca82c90312040413081d2820304d4343828f0cde11fc287830d0b2a0b24866801900e203ec0e98321061d03ee23f828f14120f4c2ca40f18bee09341fd809b1b9d03b602082d281c3169c2d88a1481b3184413840ab84ca491412240a78482047a04ac0bf24fd0106044808f012a1b8433e869b0b82010433580a713c2036405588eb24b642ec0998f6f1ed60e1c7b640ab8cd60364370867d0d364424336858101c202ac07889ab050603b450040f18d5a4e8415e40ed8d52112a070c66b01b2047c28f86e10cfa1a6c2c085c1221219b44fa89ab12b639ac3c087750702162c07081c7176203b4237866321820a42076c51f13c2265c246838f070e0d3c25e8e9113d6282c22f82a281c3460488489ab09f60c844ae823d1435036608590db015746fc6b28d751ae20d3467689eb1416280437c8a16814f442404a867d0dc21a6c2e085990082029c05580d90abe263414180ed128e03840ab8353145617ac27489f081c3010404a80d90dc219f434d9109014e02ac2cc898d050607042f591d881b3010404a867d0dc21a6c2e080a70156047c0e080d924b6079c099822d02c5036602080950cfa1b8434d80a70156047c6998540815707042cc80ab0216470427f40ab8bd616646b2834d0aee203c3b38204814f19f4370869b0b821664053851d0839029e02f81c10dc219f434d85c10cda029c23980ab219a042c3e4828101f6038408d834d071e0e2c56b873d07f902ae2f581c106fe16648df85bf1aca21241a686fc814f1b8433e869b221217ac0e08599014e15dc407878305364b6c4a540a786a626a43c3877f0eaa036446940a5838206f45a4405d814a029c01c82fc80834604884808f012a0104055832100ba275426f405da3020ba4336867f0dc21a6c9a985130ef20c8407880ad1b3e017409d82ed00221f1c05a40f18a2611fc8ae80ad219902ae0208239169a016202ec513267a105c71b405982d202d2020c6e10cfe1a6c9a987d506d6040402c8019029a2ec40388041024e040c08a4041803200948c082e917ea19fc33686e10d36160423f84b926a601c43ea836b06424f24056847d27424574020824f0d920fea02cc6e126a6016470e87d5015501668c0805906421b849a987d506d60ba40e089e100ba14342a2850102924cf202ec463104a47c485d81d880b304041748bf50dc24d4c33f869b0cda0164093805d0206052c45b82170a5a4fec2fc405d8dc24d4c09381230faa0dac08a86e10cfe1a6c9a987d502460164093846306d616640ac8315038e09fc1118163108606ec0c589f9016a0174078411588c6058c42182488207) (ReplayFast.packedGroup 6 0x28cc0008687007211cc3378017003e430c021936501fa4dd436481148087005c000801f2186008c0038a330d0e11cc337843f0a22041c0d9804302960d2c1ed8cc10a5a1f8a021c4730cde1a1c00f80170002430c0118007087e041c0d888110a2218dc2668a33140e010c164902d213e0c1c9e683790ebe0842021c66f003e1a1c003800108e6005c8618023087e041c0d981b10a2204dc548876106f24fec067830501b1007e00384cd14660004343803908e61ad435986570d5a1adc3d6860709363b0c98881250026045c3e18307060a288c99f91a70235005e1be8007800a0004239866f000e35c400b8085003e47bc25084f10d921adc3438a0703be00e4021859508c60fb442580fb20de23643ee401f802e001400084730cde496c00f88750b29007e00b8085003e496c00280390002001c6b8868708e619bc023850f0bee075c3d6804907a628248e44049807217dc3d6868710ea0c7433c91c8808f077c23183ed109603ec81c401f810a00140038d7108e6007c36485f70942084c16b83ed1092415a00fc085000a001c6b88473003e513c8f781df111e286416b8fbf1f9215ac7d6401f810a005c00080071ae20014239866f003e1adc2878511092636ec0ef9241111e011c16b8fc513c63f241cc8e9e803f00e43d680170002001434384730cde012412691f1009a01d43598dbb23920dbc271801e80eb4ed4367404988e6001c24e80390cde01248f883e700ea1b3c1e980f5055e004a03ac01700021acc861858f00e901260038039010a005c6b880050cde012419840758d0e12bc03a93fe8093174c32b86ad0e76489c9c6885521ba10e420f4017800a172400380010d0e00e4239866f002e143c2fb88f50e8e01248618567036606c412290c30d0e11cc3378383095e032c164809b10690126003800503fe012200bc007000a07fc00b8049807211cc35a86b707a212840238104802f001c0008687007211cc33790c3127a513c25086c906920452003c66f08e61a1c00080170d6a430c06280050bc217dc2dc86c906924bd4098849b095e21a402484a90216001c8f8823f014243340e940a1a3e217dc2e181ff11b2028458d8b251676146450140c586920312003c4730d0e000400280170bc21ad42fb90c30b721b24337834925ea04c424d84af10d2012401c93ff0592001c2b281b314d60e0c12180cd0182032c4cc827c800f467467a80f1018e045c0ef884b000e04ca024ccf50cde0d2400d81190092159c8ce81df0b2a212c09993ff0592001c078d3c91375005e01c801700360124113401780021a1c239866f0202430c09c8017018b445c2ca8566802f04e400081012186031401c8105002e1a1c9ff82c9028a00048618567070211cc33790cd00721eb4015811701f2169400280f1029227840a681df113e149c658890f26090536239850f0e7a1064254861481e3118c1a187ef01e105262d28005007219bc1c984950d9e0c743724145818a1a1c00082c90202430c9ff8139007219bc2b282df092a1a5c367413980020404343866f0691040601c8105000a21d200bc0390f5a00042398497205a0cf422093c306de040435986ad002e4f1c1228267246a062422b410188e619bc86187bd11e20402062c0390f5a000434384730cde04d40628051020a046c1a0836f005606cc29e812482371ab486e8138818b11cc06286b7095e126a062c145026a1a1c01c84730cde022c287873d17f6031408d408b811608820a2c473095e455209cc3d32292004a091c1b30ba503162878292810b00142e640758d2e0b22002c12326aa133c2398ec3010a1a1c09280050d661a6c03a80a30eb501d61d086d4800b0004239866f0d0e021426781231d864d540928341008247ec06293ad036614f497a80050d7a0e8434d40058072048c337813908e61a1c9aa91fb010a133c7618001024a0d0402080c5275a06cc29e8e1d25ea430c0d881170f7a042c8cb86cf048a174c34a92250d1601d423a800519ea051404787ed01a1051667a8e1d001607740ed88610d62166c3c18ae124522b3a09cc0010d0e19bc042834121864d5426784731d8600e4092811700821bac0638d210d7a06ac0d981b1100209149ff8261026e0c3a092c1010235048e04284cf00021a1c01c84730cde1b2435f86b70a1e144434d90c30682433408ac56712a6022e00d89fe810b133c000868726064c646b286bf0d6e1a6c8618581087d00060428001051e0a3408a808b099a182c4088123023504560428001051e0a3423984cf0246455c6b2408b810a022c01c8bf5051a0a3c2398001289e0464015810b0b4a1444098837f0b9207fc05084631096063430890748143023c73a80b4810b0004147828d0109022e0ef808b051a072c02581e70f9200042d2829d0446058c08a82ad0b9a0fb4231884b08b9022e1478001024a05542d2847303be0284250811b033e012485385cd07da118c4258fd320de3e9c799815d0115028600081250b4a077c0b1828d00721b2411082271aca47c40508115055617341f680fa822b173442340a18d7e1b2400085a5051a196c343803908e619bc1fd8685279209a406480cd148e0cbc114853105ae212c9d840858a1e17dc9f980a123de00ac08d83450aa9001e4478dd280030a3c146814900020204003400182920a3c23980010996)) (q (ReplayFast.packedGroup 6 0x22c437409b809222fc471807b00fa0282045c08b013621e2050c8cb21f606f4457409b85e601ec03e82e30f2605d403c81428117012446388fb00f601f446b93bf11750126024808a80df01bc46b408b9e12022c04d807b00fa24bc4798521133d026e03f807d1a79022e03f807d126e495c4a040858ee6235a041c8e30ee6232a040c2e5119501d603c807d028617bc8454047922234c2022c045008e01762698040808b011403a8943008a221c03a88d5124201ec03f8d4f0fe21e5c02e40758082221403a84cf110101de26a804080eb023c03f807b1a4e1fc43cb877310f101be6ae8772808b011c02086e10cda011447d86a500de01d426788e880eb232403d80791b1608bc4d9889880df17bc2f688bd14562392022c6e10cda01bc11789b3011e01ec03c807d0ee61e4c3ca875d0e9634fc4508d6b05ca17bc022406f808201bc267803680df010403787730f261d746b584cf0ee6475c355807b00fa24241728525145617bc460406f8082133c466406d9b2e1e4a023c04711a901763b988f6808f01ec03e88f705ca17ac4994045913a28ac44b402b860a16ca00fc08f245202d2002c045003e00e40028511008e11cc0bd806d0092000401582d50cee0c2c9e08ec5207e058c50e8a21135e0e641ca806e805711cc00f9155067a11cc01c804702f6045c000801f10ee00ac8aa800509be215200fc49700720014288804708e605ec036805d00920004337801f061644cc3eb82a300e901be33d812a803f125c2658039000a1444023847302f601b4024800100de007c2fb846300eb11541698126803f017402385110ec2125c2658039000a11cc0bd806d022e0124000866f00ea118c00f808100ee0c9c41840819cae158a00fc0050996144424b80470ec201d4024800103be007a03bc001007211cc337868310e20a440d4862e80eb028c4548e1480df125c2658039000a1444023847302f601b402e8049000219bc16a8677278240ec7628163071640f40ad88db086a12b425487230c2a1552036c06f01be05e202ec049008e1444002800108e60174265849700da0b5433b93c10f1d01b602e87610162185c1ec86ad02b212bc25490dd0d46173c3e085552882236c3a186490bea217202ec6ad0c9e43740099133107a4fdc08184b88093001400084730cde133c02080490d66196c185891b02a2004a024d3190a224d5400084730cfe0cf408b8039008e05ec002866f0046220c0638919036614f405740478a2211cc3378083008a046408b816b008e19fc98c875b067a008c01589190d7a048a023c045022e04640418005000211cc337804700921a0c2b1806d21560f4c43882910352097422a856f00ba049a036c039000201140b58047009201b433b830b00ea4f0472340758106011408c81170ac61a0c0b5800108e619bc438829103520b42036c1530d9601da024c045000a42ec024805d000a01b40b1405d8b4a011c022816b022e1444002800100720d0c231805d223e41ec17d8d25021101b600280490b96011c3e2405d81d2118c2fb88a88093011408c80051b1e0cf484f80b306dd011e00082d2808b11cca27833d1b6211cca27800502be0dba011c03905f6200c002c37d0009007e0c6861105a6284a005d27b04990016000801f0c32007c0058005069a0fc4104401f8016133451980011432023c4f586750bda2cb418c860f02161aa43ce400b800a13340008041000f19fc1d082cd0d410016305800510221f22002c8890d7e0004005934100020df444486c91466182c40880070db2174c83e85a5001613346c990df0db2077c00280bb01d2469a005c00714660df430585a5099a010413a85c5234e0f0a003c03911121b244088a330d7e00041be84cd048a093483e8ce7027e001c02082d3027d001e9a082d4800b0b3c402857b161a01b45f3400188e61a1c0008005000e002c51984cd003e0d7c01186570d5a181c853801306fa1ab4343912b008a1b74162844103121f2484f85310ebe0b5a022c0530d0e04d408d82b10581008e003866f0002002c00f868708e615a200fc8890c16204435b90c306fa10fa005c66f08e61a1c000800700160014011801e8087051c1e9402383fe17240f383d0803f20b44a9400b800e00140008687007211cc337800b2186008c021802d15ae014c02792eb008a452c0258d6503ae513c50386c9003e118c2e681630f8a12bc1648321230d007e16b93ff09564a9c73c85cd07da007c825404388e619bc005868711ba001a011c4730d0e002c000866f018a430a00fcecf1e5641848288fa3102e0c0200bd14b0395002e356800706fe0e0486e93c703ce0f4c15785e8800f000434384730cde005c00380210102008c39d8662800f005c003804710220d7c23988130086045c00f80050d0e19bc015800b1c36445c16b86b50bb20f4a005c473000e011c409881106be010c08b802b002e007c2668a33000a000434380390cde017436e909307420de41ce83a3258a01240d982d727a23a9c4268835048a135c596800b20422c8a02ec01f000a000434384b72711012608d8013277a469a023c00700861334239804709363b0c0924047800e010c5198687007211cc33786c90d6e022a021c4cd14660004343803908e619bc9b280fd0c1619549ba86c90d6e0d9c02e87ad0afa045200fc007099a) (q (ReplayFast.packedGroup 6 0x17ac31f4169823e19420b2c18114c9057e33f8a2e82bb0dc41b541158b5e058a07fc08f01a212042ce40178246005a049c09303f503f604984c68093024c02440b181fe03f2013c0250032009c5164093816226840498a16818713c401640b3a3e21b34061822701ca36da049c093016620ec0ae81c102290576059883b0b56073c319410989f200b206cc0d90d6a0ba4084824d027a02b4084c0d905d20424051813d07a60c8430641098d6e1ad4113916702f1036608482ff0d6e1ab435982e9065e04f406c410987a61ab44398321015901a602e80690211056e05180390bee002c12689e717621dc20abc3ff00590556335882a81871b244c7403b8d4e030a004c0090075054600486da829b00242ea414b801221f20a4c0090639051e004846c828b00240fb4143801251e209cc0090b2904de00491fa826b002449f41338012504a098c00912bd04be00483268257002488b4127801206ca091c0092181046e00490ac8233002436741178012198a08ac9910c650446282802c80d3002428686e305ce17dc034893f0146137c4b0829322ce072c11341078d021a72082c5eb020716c4032908882031a641e840158b62005203cc44d02c500b603c86a5011e00b404440cb86a6058a061c5e3018901960e084ea805b15045004009805a030c1d780090cda04541be80c280a700dc938808e80630e1c0b1402d82220404004866d020a15e402980cb1a8638446fd946f236245fc380802d070a32b4083402d801219bc2c880651bce00b40188bb102423612065c009022204143368dfb020640d471d40538202002406581c7034e497c11181cb00a638d46a18d691c5e0fe41c58b9e819704140048117019638ea08bc0091bce04446fd819b1a860404a37866d022e04142bc85cd070a1644380917f03c21614a3141178012350c6f381f91bf504163368b2d02090446004866d0222171408acb2d1c75044608880090b1638ea088c009020238d430f85931c7d04260ef8048820f173471d41058b8a002471d4103801207f46a14101a68e030c00483a71c75030ea3580091c7619b41f6408b86aa121a004c08b001219b481a408b8116002436286bb0cda19bc1be84af096e154478280cb1ced022e045810101860024323864d058a0c84820408b8012162c08081d1053a030c18a866d0cde022c15993471bba369c024808f011204bc05991a110821d4c3b28201040607043f592bd25ae27d2045c66d01163942080c0090cda032c41b837d0011032e3368a6681870024336837d0b9a0fb416b8e50801319b42e2866d165a00243368611031a39fa004c5ab0c2239fc061821f1bea032c07f85fd133e070400440ff8bfa2842065c5ab0c2239fc06580fd8dee3422065c5ab043e37d4103866f0c2239fc45986c50d8602cc41d8807102a26d485a94711a520d3407f83c51a5a1082061c66f0b56184473f88b31a5e388c06580c3133e342468b92990ce61e342f58de916a220ec22389bd0ada3324559853d0afe3852061c6f70ba219bc45985ab016620ec42088070df651c407f810101fa030a080c5d10b56175c059883b100e15c40db90b5069a20541f18b53039a083207fc9a1199903f62b687da819717f450885ab1a5e032a07dc541011d01b618d879f00d903e64108db081eb0bac33440cb8bd6032a078c85712dd037e424902680eb01d478f40cb8cca032a06cc2e9139250fa067c481032e023a065d24d016501f60e1807c818f31dc3528c6f15d615045bb408191a639b404040c5a1f2190c37a40bb8a760c6a059c5ab0f1a02c64c08caf14362eac04740af962a02ae2a08b92808719bc860833921ea127a019c65b008637aa011c0230065028601188508137008c374408b8b560122042c4b325c5020e7ce901d05b6408a040c54103824cb203fd23f015501f62f9852280f71bac2678041059901e66778b99163a150431c863d037101d680e82251fc501be09e82e711d6079c365824c80d3028c674404994322884352808f0a8225fa022c0f90985008e0248023008a044446b807b00fa22ec47d81c121f501260118045022224da022c83b008a17ac3bd8049054a2322024c0230ee62eac4564047823e19bca1b404590761dec467877311d9008e022802310dd01164358047008a023a023c1bd011d0116335807900fa03fc31e807480470114024807b00fe01e40378923114a008c48a8d270fe21d340424023912201a4037892d0dbe0124023802280df01a444388910dbe0114458807b00fe01f4037881b0f36020404185e30c55020e022807f00fa495c48b406f91221b7c022807f00fa01bc2ee808180f601fc48e8d2709da244c28b85a280df01fc03e87e70bba149449740238a12008a034c04910ce0204449404580d223ec0348049114a01a44488045010624b46c8810b00dd020e034807b00f2245404187950e96021669f88d6810701a4042404580d201140b2874523ae0212022c045120501b6333920680d3012403f807d00d20204451806d0105020603d807f00fa02040b287490e8a1dac8eb85dd1ada23ca040c04500f601f447189010bc60202034c0690115020e024804500f601f444c8d6d113501a603f807d0bba20743cb8069008a020a034c07f00fa177440e879700f635b403480d0811722441ff892a8093224402280490136) (ReplayFast.packedGroup 6 0x2b482b84a91b1e01ec060867f27ee1a7476486bf03520424822804501d902b60248e4b0d2620848228001023e024e03b813500b901ee1c18001255101de00781c480eb003c0e3808704f23f92037c001006e023c67e80cb022a02dca34406da4b642ec0614041832e17b403d4013801e004c6ac800f018e336c18b87a50f46420c66c87850c52366a015c11f21b23d1a009c013006e00ac35480af005b0614047402b82ae0122009c00f018e06449c0806c801f003c00089f50112003c000808f00ce27f2007d2ad0092004c047800f1c3a0224015802d141627ac05a87770df601dc313402d811e02240e080408027003c009802d00b3016404740418b3a02d2016c00f011e022400080d90a82436a009c0010bd62d3406c90da801f012400782cb00de17bc2f58075168601242f08041001e1a64009808f09761b840b0802d10fe04440494075809217ac2f685e10082003c34c8013011e12ec957807502c204444f540758092003c165808f008212ec03a8111025a2f0a03ac049001e0b2c5f1406f8092010425d80c5011d003e024800f0dc2057a034c0cb21b500ee065816e801f022403a80490076202c034800f000202b406b81c7176223849168f73036a01bc74640d7801e000408f8f56815b01247c8800f008212ec0008fed0f76035a01dc049101601a404781c10b6a02b407b810f034e2314024808f008212ec01d8cf8821f01247c8800f008212ec000811f01ad03de047800118760a1487c85e319b102b604781c1001e02b2059c8c5009101d6000800f011e02cc50780750c720202059c00f011e1a942a080ad8002436a03ac001001e023c2a08a0e80d3012446280490dc20d0c03489e50ff60b9c43d815280d301242318069081a10441a19193015a03dc29f80b3035a054c007800110b622e40a7821900e902ce024800f08c601a420680ad01ee14fc8c9840508220d0c0668437043a30cc43d8075809216641a6800f008212ec000885b11723ea4a0e8e7900ea28e451a816b147902b6891806980920d0c231800f0dc201a4073846b019a02cc19989e5015a464a059c2e711f102b6024868f01ce11ac21984632242253443d853f0bee02ca034c7ef00d20124370852b038e3e442c5813e80d310d43f78d8f14761b2c087400f815a003c000836b023a01a4056800f0249047602480ad001e0ba437083330fd20124000836b0082134c254805d02390496231800110920174822400f80921b8417480d9065a0ccc13082ed011e068413d92651a46003c09d810b276e02d208ec1c71fd63efc82289cd2091036602486e101b204d206ac6b50d6e0f4c72591f12246039c45440a982c635cc3dc407780ee065a049c0490026464c0008149025e02b404480a9131a065c04990e481530124009812f0002047c95780a8815b01dc02440a9838e00447aa4013809201dc02486b9232602b40098001023e02a2056c0490dc223ac4228072815302a428f40138092464c35b864f1e8a004c3fe86b90ef2035421a80ad278d004e92d86a3078a004c056d2330159043e991846281ab0f4430b81ab0c91026653090908123031c0c88a268107047c7a7407b80f23622028c08f1452150455140478cd61ac43c186f31b021c140ba86ef045608c4087825301aa024418187990e1900b6174802d0231010e13c80830169003e1748098800f0fec0d286fe800b05b404740018092003c0038001000a192a000c00126061afc03d4005899e000433f8007008211cc2878ec3059a01c41e987d1026e171c2c0858b008e001413c813e800f133c020800102f21afc0038888801f133c0208001059a05fa000c00100a21afc0c0850f0092246c2cc800f00850406047898310fe148a007c87f00221aa4007404380a2142402484cf0082144400086b708e61a1c021876904f200447d540518002012426780410282014446888c311fe24e445587a711dd01460a0810100924c0c0928051099e01040008473028e04744788aff04f2184405880111fd1051e0478049099e0104000814704f200440e38fe6828f01249818001028e071c10d80110c05051e239800102020124981812500a205042da810b028e23c42e38a3310fe004437741478d0e05920a0c47300924c0c267810100a205042ac811d028e023a08ec6870b32047434d86b302cb045c19e93b8828f050432081010216012400082950efe1d542ae9303069a2d3450685768283023c080810b0e2a0222080d355009103b60dc904e80bb1534363402ba42600ac02e4093847a40c202ec05d012502a60498f4900820f4c0cb81008057042c01580690dc61434174817702ca33a42a980e30a8a1344269946701da051c20a80a900320622076cce923e221d2015c10b0092134c17486e300560cbc674875f0a1a0ba40bb81830dc60b845468147107e006416c402b99d21d7c07186e30a1a0b84731802b01da05020c4c189021106e682a84e51f4104260be810880c70e1403140fd870a03f20b1c39b02c506d61c5816283670e3c0b141b18b6e058a0d5c38902c506a61c88162834f11440b1419f872a058a0ccc4bd02c5065e2de8162831b138428a418b89c214c20c4c4e1223900b6283802c8303140c016417d88f600b207ac51301e900ce327803282f7178c997412580a204920bcc077268105ce2f5934a82d7)))) (q (q (ReplayFast.packedGroup 6 0x14640fa80cd031602b48154009801604b436086b30d7a02cc0b680f7004a162c1df8e1b0c22009c15d84b7057212cc0a2905b0012053408b8035019a097c14b8039000e03fc055805c804f05b4005858b1c3600ac09686c10d661af4018816504be001c005816d0b16386c013812d0d7a1acc015803102ca010c12f85c7074e27a41b2800b02da162c3088599004a1a9481781010161010e015814f008500c613580d68057002c09686b3016605b4064816b0b1644e40a180a70b8e03fc81480ab2055002e0b6800b075e00ac005809702da166401286a500622854047860502a900c6044802b02da16640ca8024805700ac0449165025a1b0401886bf0166000470e805101463752028c5eb02c23ee2018c00100163c2404b802b02da166401286a5038e45944a8870f104e08d43528acf165201f4562400b805601440188039001605b42cc8001004a1a9478481c722ca25446c4400b807200d409686c10d7e1af40598001004a10d423580e3001610c40e586d7011240a47dc82dd00ce0582018c02b025a1af48f880510062079c2184031838e0004059812d0d7a05b435f818f006a01e48f881c9011e052481480a500623faa028d25b00560004470813e805702cc03b87ef006a04b4042803900020dac1a680ad02da166401286a5144a069c0448051011e00dc0618171256e00aa042c16f010901de03b80011e1205b42cc80250d4a18144158097028e01dc012860520be05b42f580c7016637e417980d10c0a1664049917b015714d41d380348127217c43186fb0f3e02ec3124077811201dc04b8a1480ef023c03380258112009404b8077000205042cc8093175e337c68681c101ba1224a344093943600bc0474077804a01dc01a83a7028101de0128093012e051c82f8e4d015a088c04484470c3e187482e8001025e02cc35e80770006096405585fd03aa02e41d783a1089e3fbc76581b7046608ec80f8f290392207c65b83df171502ae5d785411a19009604980b300de1fbc0124093817e049405780ed0126043c000806f011240a47148199015502fe0b68599017e2ebc0448d0d0bd638a42c340bf82da171c04483a7205200d405980b90a763ee205cc08f005e33f2053ce1b03ea44a407e86ff0125025e0578124811b03c42318034810b039434791f102ed01de3608e1b00ea01dc583800680bb14ec7e34039807200c40cf8ec68073411c0da8eca804b069c01a401b834e2522005c01b0016171a010c1a700a5006e005802901a602e2005c11d027603b400586bd01261ad40ab858b0cc212cc820805c80170084012801b0ac604740058029277207ac01c8085023500e60608029007212cc15893c7026100e600d81eb005200849dc813b2081002e08e858b001602b4091400b8052030400081070962002c2a7811d117205f432c80bf0072029c04b808d06d2212204bc09701d6063408c811101bd002e07480e3001604742c580e90247017409140ff925203fa091c1c7027d002e01c800a820f00a407680c122664f1c093811d024604ac05f810700ba04b2083c6c10222041c056813e823b03b408e86bd0d661b040c1812b024e048c05f8107015a074a0c1c0ed023a04940c184b30646194a0c1c05d0249055e098805c82930ecc078903281a7000445c40ab8156336a053c0d3014e41a483281490332058a053c0d3014e419c0d98ed2814f0524065815681231afc36080a6801f003c0484181801e06ba083c00f0345010e00780428093041c0244033801e00ca0bfc00f134905ee007865c82f3061c0244177801e092a0bac00f14b90236007808c82df003c525416d8fa201220b5c00f252d057e0af804882cb16a40244163801e0bba0b0c00f0ed105768c5804882af003c5e94153801e24c20a4c00f05ed051e007930c82834d34024413b801e4ef209bcf07009104be78a8048825b38cc02441258da60122090c4d50091047634d804882231a54024410f8dbe012207ec681009103de33f804881db19f402440d989b6012206bc00f061d034e007830a818f003c4e840c3801e273a05bc00f13b102be2e08048815b003c13c409f8d320122049c69f009101fe349804880d301242cc84dd0361018e081866b0d4a38b40bd8b1280bb003c166404f80262a5a026c01312a9012e9fc8048808b004c52240358092011401a8fed00ba17040478089038201a201ac049008a01340248001008a135403f905717620e841d790451d9200d409090531eea1224047808900d200bc4fb4035809200d402284d520a6012c0278f271eea034c24480631bc203f203fc04914b2011203bc00f03d201fa034c00f143628548138605261a416202ec05d20ae0384044405d80920114026c5c126990116024804d008a000402e8ec923e238cc35f86c11482003202ec049008a000402690530366411419e8e330d820572026c00f1f860114829808f0166000408f81af1eea06649384045809223140078fc3000201147ba804d035e0174034904480bb00040078089011e23843b481c11fd9013602e8001008a392c026800d01250136022805d0002013442c8db100ed024e03b813506d501760248001008a392c822805d1d9206a482b8693012501768f8848300b901160008049015a415c08f80450cfa1a7435e8821208a06a402e8ec90392027c4e940458092) (q (ReplayFast.packedGroup 5 0x1c004800300160afc2c5800b057e07b49f583d300921afc360888300020dfc6b386d7003a002c07e8011013a052a003c00702420034005800907a6000c003801700921afc3608019003612bc971828f02ce05ec000933c80370adc09c40178012005a00cc4a5000d005e003807f07a6005c09a802a802f02b4008400d812a0d0c06b40098006002400691f1000e0edc61590bb002e00d2006c00b000e0364057800d0091002600381210011003e08f80388013001c00483bd003200e400484470032016c00384bb0cce04542f5801b006e4e046e985eb006e0114081800e8037032c0544009806a000408f81a7011e00dc02980250035000e005800700020484001800923e2438c10a82ff01e601240738a090d7e1b0401a9421147e069c0298f6880130084003812100121fbc75c40098042001c09084a90c22002200ec7ef015a00d451288488007008400384af024200cc00e8043213a000a00ec6b302bd000e005829d00f60e0c00e833500e23b1c74a8e8d007e015c07781290e62026c0cd819d0006386c75b4033801600cc754804314ad008602f80070242008425780432139008602e8007024200d442481b50041017602f80070242002c04a834300a2035c0b24051895e001a010c0070242363c01a84a9000212ec0108513200e04242f0861125d222cc8264021800e0484000811f00423dca004c51b00123b42021c00b019a05fc0b2403982c21df200dc1611e8d002e00381210015005e24188488017005c059800b000e006c056802b01f2385200dc017006a02cc005801102b6212200bc0b3003603b4005844708c61fbc1a180d50a2600442fb80a309c6137c3fb8479002d003609e8091001900c60478029811202dc03380c68037001c09080b30036118c01a8031000622d4922803880370224005801b008607d40f980cd00520e0a021c51307a6001c0218135014617dc03f8ea7105a51d2021c0ad0b8e269a01cc035034e058c811403180f202340d381bf1979006e003801b0782171a00dc13d0016006c006815c8037001c09090ba801700040054019800e03648f890bb00e60edc0388c2b00da02f40608019003a00d4a1d8e79003601ac20d4011838e00447f1402b909200d2004c00900dd002e00580278242001a005c0b30015009606585eb097d002e005805321b63d240d385eb0206023a005c007023e12ec7a3815302c2060406584910fb21d5404c808e801318140c94007825a1af4360800b005600241328025000e05bc5808272804b002c0b680250b16171a012c12d0d66002400580f7012e04cc0be8025016600ac0008f090d4a2d3437890ed019e) (ReplayFast.packedGroup 4 0x3362004c00119bd001e004800701110026004808f0cd602244f5800d14350026004801112b500260008011009e00740cc8001009e023c086800900610076000808f00620044027810d003a0644004c00914150076000808f009e04340058013010500460018001003a002c0098599011e02242cf8447003e17ac008401f8382002c2cc80cb25e100760058599011e02240e0801d000200dc0d38104800f023c00f8067000d007e04781c10016166400ec0cb28d1006e00d808f0af2022450d86050d4a038465781548007000c005401b811e00bc0444017815e002a007c6a50bfe00f2003c001000d002e0478029001e005c047801b001617ac50d80f50169002e00d8017001e023c6d8810b0015006e5a68058802f38740478089002e02dc06386a500c1005e00080891c3a3c24047804b002e286c22d8102802f222c05a400f8002005c047800f021a3c2404480dd1436031c352800902c232bc98a400f8112003c0474019818a18ec31e8e60802f000402640038222000a009c09f00050046003804500c6013a007c95b00ce258a006c6a500810026009800302ea022404780091c3a002e45380b48013023c09b80b5003e0024885872114350026034803a800702cc001400780262a6a001c0010112023c00181690a82003a001c051004e))) (q (ReplayFast.packedGroup 3 0x2c2cc85eb00ca040c3b187a5104e036c100831b02e6096429d842b004605c40504003800604840024003800a0224001808f0036005450a4005811e02240028639010216d2002c011000a0224006800702b2023c018866b0082007c0e380ad001e021c5a78fab0bde011c49d400f8016023c2cc866b001e285a00fc10b1b6227aa008c005001602242cc8007011e00c43358041022600441758021198e007400f85f7014603240b5820e804319ac0078cc301ea3142008cb4f168e11842b0400d811e19ac0058599002200b4007800c8007000c0bc40018002082a00fc00302a100760018134802300044fe400d8002) (q (ReplayFast.packedGroup 1 0x1c6868009000600042f580188007023c0038d0d0012000c02f800b002617ac0448075038200740458ccc800f34340018089011e0704004803100aa) (ReplayFast.packedGroup 0 0x280170036000404486a501f62852000c01b011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36647 : (runProg 6 (evenMask 217) (s36647,get4 s36647 0) p36647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h30 h46 h56 h64 h76 h80 h84 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7568 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R (R Z4877 u12 12) u76 76) u114 114),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z1949 u46 46),(R Z5497 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2828 56),(R Z6410 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4011 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z4992,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5631 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6712,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u15 15),(R Z5133 u84 84),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u126 Z2377 126),(R Z5846 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5351 u90 90) u127 127),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u99 Z2642 99),Z6116,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3569,Z7165,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R Z7650 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,(R Z5522 u93 93),Z1975,Z1975⟩,⟨(R (R u56 Z2899 56) u64 64),Z6484,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z292,Z4095,Z292,Z292⟩,⟨Z1358,(R Z5035 u127 127),Z1358,Z1358⟩,⟨Z2187,Z5685,Z2187,Z2187⟩,⟨Z3121,(R Z6788 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4643,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1637,(R Z5173 u84 84),Z1637,Z1637⟩,⟨(R (R Z2426 u15 15) u43 43),Z5890,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3388,(R Z6992 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1847 99),(R Z5401 u90 90),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2670,Z6212,Z2670,Z2670⟩,⟨Z3613,(R Z7357 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7739 u28 28),(R u65 Z62 65)⟩,⟨Z1121,(R (R Z4938 u90 90) u93 93),Z1121,Z1121⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5550 u93 93) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2946 57),(R Z6532 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4231 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z5066 u84 84),Z1389,Z1389⟩,⟨Z2256,(R Z5738 u114 114),Z2256,Z2256⟩,⟨(R u126 Z3203 126),(R Z6836 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z618,(R (R Z4719 u117 117) u127 127),Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5207 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5984,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3446,Z7063,Z3446,Z3446⟩⟩,⟨⟨Z879,(R (R (R Z4821 u12 12) u76 76) u93 93),Z879,Z879⟩,⟨Z1864,(R Z5424 u93 93),Z1864,Z1864⟩,⟨Z2700,Z6277,Z2700,Z2700⟩,⟨Z3666,(R (R Z7447 u28 28) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z7766 u28 28),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),(R Z4969 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,Z5591,Z2074,Z2074⟩,⟨(R u121 Z2963 121),Z6600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4356 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R (R Z5110 u84 84) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,(R (R Z5785 u117 117) u127 127),Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6881,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,(R (R Z4749 u12 12) u76 76),Z663,Z663⟩,⟨Z1743,(R (R Z5326 u90 90) u127 127),Z1743,Z1743⟩,⟨Z2530,(R Z6044 u80 80),Z2530,Z2530⟩,⟨Z3505,Z7093,Z3505,Z3505⟩⟩,⟨⟨Z940,(R (R (R Z4843 u12 12) u76 76) u114 114),Z940,Z940⟩,⟨Z1919,Z5457,Z1919,Z1919⟩,⟨Z2772,(R Z6348 u80 80),Z2772,Z2772⟩,⟨Z3726,Z7498,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R Z7588 u28 28),(R u1 Z9 1)⟩,⟨Z1024,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1024,Z1024⟩,⟨Z1954,(R (R Z5505 u117 117) u127 127),Z1954,Z1954⟩,⟨Z2837,Z6428,Z2837,Z2837⟩⟩,⟨⟨Z247,(R (R (R Z4027 u12 12) u76 76) u114 114),Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5001 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5637 u127 127),Z2151,Z2151⟩,⟨Z3071,(R Z6733 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z436,Z4515,Z436,Z436⟩,⟨(R Z1600 u93 93),(R Z5141 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2386 126),(R (R Z5853 u114 114) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R Z6922 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,(R (R Z5367 u90 90) u114 114),Z1830,Z1830⟩,⟨(R u99 Z2647 99),Z6136,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3575,(R Z7217 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R (R Z7693 u24 24) u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4914 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2933 57),(R (R Z6495 u24 24) u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z296,(R (R Z4127 u84 84) u90 90),Z296,Z296⟩,⟨Z1368,Z5040,Z1368,Z1368⟩,⟨(R u107 (R u99 Z2220 99) 107),(R (R Z5697 u114 114) u127 127),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4656,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1650,(R (R Z5178 u84 84) u114 114),Z1650,Z1650⟩,⟨(R u107 Z2432 107),Z5918,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3415,(R Z6997 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4803 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1851 99),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2675,Z6228,Z2675,Z2675⟩,⟨Z3618,(R Z7398 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7745 u28 28),(R u65 Z66 65)⟩,⟨Z1126,(R (R Z4946 u90 90) u114 114),Z1126,Z1126⟩,⟨(R u56 Z2038 56),(R (R Z5566 u93 93) u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2950 121),(R Z6548 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4259 u90 90) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R (R Z5072 u84 84) u127 127),Z1393,Z1393⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5743 u117 117),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3207 126),(R Z6843 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5262 u114 114),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2491,Z5996,Z2491,Z2491⟩,⟨Z3455,(R Z7073 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4826 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1874,(R Z5429 u93 93),Z1874,Z1874⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6300 u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3677,(R (R Z7451 u28 28) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3976 u12 12) u76 76),Z7808,(R Z166 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z4975 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R Z5604 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6660,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4383 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1542 126),(R Z5116 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2316 u46 46),(R Z5819 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,Z6887,Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,(R (R Z5333 u90 90) u93 93),Z1756,Z1756⟩,⟨Z2561,(R Z6058 u24 24),Z2561,Z2561⟩,⟨Z3517,(R (R Z7118 u24 24) u28 28),Z3517,Z3517⟩⟩,⟨⟨Z954,(R (R Z4852 u12 12) u76 76),Z954,Z954⟩,⟨Z1924,Z5465,Z1924,Z1924⟩,⟨(R u62 Z2781 62),(R Z6360 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3735,(R Z7521 u24 24),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R Z7593 u28 28),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z4887 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1963,(R Z5511 u93 93),Z1963,Z1963⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6450 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,(R (R Z4043 u12 12) u76 76),Z269,Z269⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5011 u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2162 u46 46),(R Z5646 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6743,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4539 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1604 u127 127),(R (R Z5151 u84 84) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R Z6934 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z774,(R (R (R Z4786 u12 12) u76 76) u90 90),Z774,Z774⟩,⟨Z1834,(R Z5380 u90 90),Z1834,Z1834⟩,⟨(R u99 Z2656 99),Z6172,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3593,(R Z7295 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7703 u24 24),(R u1 Z37 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4920 u84 84) u127 127),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u7 Z1997 7),(R Z5537 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),(R Z6504 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4147 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1373,(R (R Z5046 u114 114) u127 127),Z1373,Z1373⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5703 u117 117),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6808 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z4680 u114 114) u117 117),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R Z1657 u80 80),(R (R Z5183 u84 84) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2451 u127 127),Z5956,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,Z7027,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,(R (R Z5413 u90 90) u117 117),Z1855,Z1855⟩,⟨(R u56 Z2679 56),Z6244,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3633,(R Z7409 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7757 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z4952 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2955 121),(R Z6562 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R (R Z4292 u90 90) u114 114),Z334,Z334⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2273 107),(R Z5768 u114 114),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3228,(R Z6847 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z647,(R (R Z4739 u12 12) u76 76),Z647,Z647⟩,⟨Z1724,(R Z5303 u117 117),Z1724,Z1724⟩,⟨(R Z2503 u80 80),Z6020,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3470,(R Z7079 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z917,(R (R (R Z4832 u12 12) u76 76) u114 114),Z917,Z917⟩,⟨Z1885,Z5436,Z1885,Z1885⟩,⟨Z2723,(R Z6313 u80 80),Z2723,Z2723⟩,⟨Z3696,(R Z7479 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z3984 u12 12) u76 76),Z7844,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1177,Z4980,Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z5612,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6680,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4405 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,(R (R Z5121 u84 84) u114 114),Z1555,Z1555⟩,⟨Z2321,(R Z5828 u117 117),Z2321,Z2321⟩,⟨Z3323,(R Z6891 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z696,(R (R (R Z4757 u12 12) u76 76) u84 84),Z696,Z696⟩,⟨(R Z1762 u114 114),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2582,Z6080,Z2582,Z2582⟩,⟨Z3524,(R Z7128 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4860 u12 12) u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1930,Z5481,Z1930,Z1930⟩,⟨(R u62 Z2789 62),Z6384,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3741,(R Z7529 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z7625,(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1971,(R Z5516 u93 93),Z1971,Z1971⟩,⟨(R (R Z2876 u120 120) u127 127),Z6464,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z288,(R Z4067 u93 93),Z288,Z288⟩,⟨(R Z1313 u30 30),Z5019,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2180,Z5661,Z2180,Z2180⟩,⟨Z3117,(R Z6779 u80 80),Z3117,Z3117⟩⟩,⟨⟨Z484,(R Z4628 u114 114),Z484,Z484⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5168 u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z5868 u127 127),Z2404,Z2404⟩,⟨Z3382,(R Z6942 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z811,(R (R (R Z4792 u12 12) u76 76) u90 90),Z811,Z811⟩,⟨Z1838,(R (R Z5396 u90 90) u127 127),Z1838,Z1838⟩,⟨Z2666,Z6188,Z2666,Z2666⟩,⟨Z3606,(R Z7303 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7725 u24 24),(R u1 Z41 1)⟩,⟨Z1113,(R Z4931 u114 114),Z1113,Z1113⟩,⟨(R u71 Z2013 71),(R Z5544 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),(R Z6524 u24 24),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4184 u84 84),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1381,(R Z5052 u117 117),Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R Z5731 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3199 126),(R (R Z6829 u24 24) u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4692 u114 114) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u1 Z1677 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2463,Z5968,Z2463,Z2463⟩,⟨Z3430,(R Z7053 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z866,(R (R (R Z4816 u12 12) u76 76) u93 93),Z866,Z866⟩,⟨Z1860,(R Z5419 u93 93),Z1860,Z1860⟩,⟨(R u56 Z2683 56),Z6260,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3653,(R (R (R Z7434 u24 24) u28 28) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z7762 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4962 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R (R Z5580 u93 93) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4313 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1459,(R (R Z5102 u84 84) u93 93),Z1459,Z1459⟩,⟨Z2280,(R (R Z5775 u114 114) u117 117),Z2280,Z2280⟩,⟨(R Z3233 u64 64),Z6861,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z652,(R (R Z4744 u12 12) u76 76),Z652,Z652⟩,⟨Z1735,(R Z5315 u90 90),Z1735,Z1735⟩,⟨Z2507,Z6031,Z2507,Z2507⟩,⟨Z3498,Z7086,Z3498,Z3498⟩⟩,⟨⟨Z924,(R (R (R Z4837 u12 12) u76 76) u127 127),Z924,Z924⟩,⟨Z1895,Z5441,Z1895,Z1895⟩,⟨Z2735,(R Z6332 u80 80),Z2735,Z2735⟩,⟨Z3712,(R Z7486 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4985 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5625,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6700,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4416 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z5127 u84 84),Z1566,Z1566⟩,⟨Z2342,(R (R Z5839 u114 114) u117 117),Z2342,Z2342⟩,⟨Z3333,Z6896,Z3333,Z3333⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5345 u90 90),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2613,Z6104,Z2613,Z2613⟩,⟨Z3563,(R Z7136 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z973,(R (R (R Z4864 u12 12) u76 76) u117 117),Z973,Z973⟩,⟨Z1937,(R Z5487 u127 127),Z1937,Z1937⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6404,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,⟨Z3756,Z7558,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R (R Z7578 u24 24) u28 28),(R u1 Z5 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z4878 u12 12) u76 76),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z1950 u46 46),(R (R Z5498 u114 114) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2829 56),(R Z6411 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4012 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),Z4995,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z5632 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6713,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4467 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u15 15),(R Z5136 u84 84),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u126 Z2380 126),(R Z5848 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z6913,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5357 u90 90) u114 114),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2643,Z6120,Z2643,Z2643⟩,⟨Z3570,Z7184,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R (R Z7688 u24 24) u28 28),(R u65 Z30 65)⟩,⟨Z1076,(R Z4908 u84 84),Z1076,Z1076⟩,⟨Z1976,(R Z5524 u93 93),Z1976,Z1976⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z6486,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4107 u117 117),Z293,Z293⟩,⟨Z1359,(R Z5036 u114 114),Z1359,Z1359⟩,⟨Z2188,(R Z5686 u127 127),Z2188,Z2188⟩,⟨Z3124,(R Z6789 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R Z491 u90 90),(R Z4647 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1639,(R (R Z5174 u84 84) u117 117),Z1639,Z1639⟩,⟨(R (R Z2427 u15 15) u43 43),Z5898,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3390,(R Z6993 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1848 99),(R (R Z5402 u90 90) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2671 56),Z6216,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3614,(R Z7360 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7742 u28 28),(R u65 Z63 65)⟩,⟨Z1123,(R Z4941 u90 90),Z1123,Z1123⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5559 u93 93),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2947 57),(R Z6533 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4232 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,(R (R Z5067 u84 84) u114 114),Z1390,Z1390⟩,⟨Z2259,(R (R Z5739 u114 114) u117 117),Z2259,Z2259⟩,⟨(R u126 Z3204 126),(R Z6837 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4731 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1695 65),(R Z5216 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5986 u24 24),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3449,Z7064,Z3449,Z3449⟩⟩,⟨⟨Z882,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z882,Z882⟩,⟨Z1870,(R (R Z5425 u93 93) u114 114),Z1870,Z1870⟩,⟨(R (R Z2713 u114 114) u120 120),Z6284,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3668,(R (R Z7448 u28 28) u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3886,(R Z7768 u28 28),(R Z163 u12 12)⟩,⟨(R u71 Z1165 71),(R Z4971 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),(R Z5592 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2964 121),Z6608,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4371 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1471 u30 30),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2308,(R Z5788 u127 127),Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z6884,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4750 u12 12) u76 76) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1749,(R (R Z5327 u90 90) u93 93),Z1749,Z1749⟩,⟨(R u121 Z2547 121),Z6048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3509,(R Z7096 u24 24),Z3509,Z3509⟩⟩,⟨⟨Z941,(R (R Z4847 u12 12) u76 76),Z941,Z941⟩,⟨(R Z1920 u117 117),(R Z5458 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6352,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3729,(R (R Z7512 u24 24) u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R Z7589 u28 28),(R u1 Z12 1)⟩,⟨Z1027,(R (R (R Z4883 u12 12) u76 76) u114 114),Z1027,Z1027⟩,⟨Z1957,(R Z5508 u127 127),Z1957,Z1957⟩,⟨Z2839,Z6432,Z2839,Z2839⟩⟩,⟨⟨Z259,(R (R (R Z4028 u12 12) u76 76) u114 114),Z259,Z259⟩,⟨(R u57 Z1253 57),Z5005,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2157 u46 46),(R (R Z5639 u114 114) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3092 u64 64),(R Z6737 u24 24),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z440,Z4524,Z440,Z440⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5142 u84 84) u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),(R Z5855 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z6923,Z3359,Z3359⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4782 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1831,(R (R Z5372 u90 90) u127 127),Z1831,Z1831⟩,⟨(R u99 Z2649 99),Z6148,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3579,(R Z7248 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3829,(R (R Z7694 u24 24) u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4915 u84 84) u114 114),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u7 Z1987 7),(R Z5534 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2935 57),(R (R Z6496 u24 24) u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z297,(R (R Z4128 u84 84) u90 90),Z297,Z297⟩,⟨Z1369,(R Z5041 u127 127),Z1369,Z1369⟩,⟨(R u107 Z2222 107),(R Z5698 u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6801,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R Z4659 u117 117),(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨(R Z1653 u80 80),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2434 107),Z5930,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3417,(R Z6999 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1852 99),(R (R Z5408 u90 90) u117 117),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2676,Z6232,Z2676,Z2676⟩,⟨Z3619,(R (R Z7400 u24 24) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7746 u28 28),(R u65 Z67 65)⟩,⟨Z1127,(R Z4947 u90 90),Z1127,Z1127⟩,⟨Z2041,(R Z5567 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2951 121),(R Z6552 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4263 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R (R Z5081 u84 84) u90 90),Z1427,Z1427⟩,⟨(R u107 Z2269 107),Z5745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3208 126),(R Z6844 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z629,(R (R Z4736 u12 12) u76 76),Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z5292 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,Z6000,Z2497,Z2497⟩,⟨Z3456,(R Z7076 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4828 u12 12) u76 76),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1876,(R (R Z5430 u93 93) u127 127),Z1876,Z1876⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6304 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3689,(R Z7463 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7810,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z4977 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z5609,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6664,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4392 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5117 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2318 u46 46),(R Z5822 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩,⟨⟨Z683,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z683,Z683⟩,⟨(R Z1759 u114 114),(R (R (R Z5334 u90 90) u93 93) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2576,(R Z6060 u24 24),Z2576,Z2576⟩,⟨Z3519,(R Z7120 u24 24),Z3519,Z3519⟩⟩,⟨⟨Z958,(R (R (R Z4853 u12 12) u76 76) u114 114),Z958,Z958⟩,⟨Z1925,Z5466,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6364 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3737,(R Z7523 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R Z7594 u28 28),(R u1 Z17 1)⟩,⟨Z1046,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1046,Z1046⟩,⟨Z1965,(R Z5513 u93 93),Z1965,Z1965⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6452 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R (R Z4047 u12 12) u76 76) u127 127),Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),Z5013,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2173,(R Z5648 u117 117),Z2173,Z2173⟩,⟨Z3114,Z6747,Z3114,Z3114⟩⟩,⟨⟨(R Z462 u12 12),(R Z4575 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5153 u84 84) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R (R Z5862 u114 114) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,(R (R Z6936 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R (R Z4787 u12 12) u76 76) u90 90),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1835,(R (R Z5381 u90 90) u127 127),Z1835,Z1835⟩,⟨(R u99 Z2658 99),(R Z6176 u80 80),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3594,(R (R Z7297 u28 28) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7707 u24 24),(R u1 Z38 1)⟩,⟨Z1103,(R Z4923 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R Z6512 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4168 u84 84) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1375,(R Z5047 u117 117),Z1375,Z1375⟩,⟨(R u107 (R u99 Z2230 99) 107),(R (R Z5704 u117 117) u127 127),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3195 126),Z6813,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z531,(R Z4687 u114 114),Z531,Z531⟩,⟨(R Z1658 u80 80),(R Z5185 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2454,Z5959,Z2454,Z2454⟩,⟨Z3425,Z7029,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1856,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1856,Z1856⟩,⟨Z2680,Z6248,Z2680,Z2680⟩,⟨Z3635,(R (R Z7412 u24 24) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7759 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z4955,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R (R Z5575 u93 93) u114 114),Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4299 u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2274 107),Z5769,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3229,Z6851,Z3229,Z3229⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4740 u12 12) u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1726,(R Z5306 u127 127),Z1726,Z1726⟩,⟨(R Z2504 u80 80),Z6024,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3471,(R Z7080 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z919,(R (R Z4833 u12 12) u76 76),Z919,Z919⟩,⟨Z1888,(R Z5437 u114 114),Z1888,Z1888⟩,⟨Z2729,(R Z6316 u80 80),Z2729,Z2729⟩,⟨Z3707,(R Z7481 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z3985 u12 12) u76 76) u90 90),Z7846,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1210,Z4981,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5613 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3019 57),Z6688,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4407 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z5122 u84 84),Z1557,Z1557⟩,⟨Z2325,(R Z5831 u127 127),Z2325,Z2325⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1763 u114 114),(R Z5340 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2584,Z6084,Z2584,Z2584⟩,⟨Z3530,(R Z7129 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4861 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,Z5483,Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6392,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3750,Z7541,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,Z7630,(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1972,(R (R Z5517 u93 93) u117 117),Z1972,Z1972⟩,⟨(R (R Z2877 u117 117) u127 127),Z6472,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,Z4071,Z289,Z289⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5020 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2183,(R Z5662 u127 127),Z2183,Z2183⟩,⟨Z3118,(R Z6780 u80 80),Z3118,Z3118⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4632,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5170 u84 84),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2415,(R (R Z5871 u117 117) u127 127),Z2415,Z2415⟩,⟨Z3384,Z6957,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1844,(R (R Z5397 u90 90) u114 114),Z1844,Z1844⟩,⟨(R u56 Z2667 56),(R Z6192 u24 24),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3609,(R Z7322 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R Z7733 u28 28),(R u1 Z42 1)⟩,⟨Z1114,(R Z4933 u117 117),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5545 u93 93) u114 114),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2943 57),(R Z6526 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4187 u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,(R (R Z5053 u117 117) u127 127),Z1384,Z1384⟩,⟨Z2242,(R Z5732 u114 114),Z2242,Z2242⟩,⟨(R u126 Z3200 126),(R Z6831 u24 24),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,(R Z4696 u117 117),Z599,Z599⟩,⟨(R u1 Z1678 1),(R (R Z5192 u84 84) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2472,(R Z5972 u80 80),Z2472,Z2472⟩,⟨Z3441,Z7056,Z3441,Z3441⟩⟩,⟨⟨Z869,(R (R (R Z4818 u12 12) u76 76) u93 93),Z869,Z869⟩,⟨Z1861,(R Z5420 u93 93),Z1861,Z1861⟩,⟨(R u56 Z2684 56),Z6264,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3661,(R (R Z7440 u24 24) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R Z7763 u28 28),Z141⟩,⟨(R u7 Z1149 7),Z4964,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2960 121),Z6588,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z5103 u84 84) u93 93),Z1461,Z1461⟩,⟨Z2282,(R (R Z5778 u114 114) u127 127),Z2282,Z2282⟩,⟨(R Z3234 u64 64),Z6874,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z653,(R (R (R Z4745 u12 12) u76 76) u114 114),Z653,Z653⟩,⟨Z1736,(R Z5319 u90 90),Z1736,Z1736⟩,⟨(R u57 Z2509 57),Z6032,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z7087,Z3500,Z3500⟩⟩,⟨⟨Z926,(R (R Z4838 u12 12) u76 76),Z926,Z926⟩,⟨Z1897,(R Z5442 u127 127),Z1897,Z1897⟩,⟨Z2740,(R Z6340 u80 80),Z2740,Z2740⟩,⟨Z3713,(R Z7490 u24 24),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4986,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5626 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3031 57),Z6704,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4419 u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1568,(R Z5128 u84 84),Z1568,Z1568⟩,⟨Z2344,(R Z5841 u114 114),Z2344,Z2344⟩,⟨Z3335,Z6897,Z3335,Z3335⟩⟩,⟨⟨Z703,(R (R (R Z4763 u12 12) u76 76) u84 84),Z703,Z703⟩,⟨(R u99 Z1797 99),(R (R Z5346 u90 90) u114 114),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2620,Z6108,Z2620,Z2620⟩,⟨Z3564,Z7158,Z3564,Z3564⟩⟩,⟨⟨Z974,(R (R Z4866 u12 12) u76 76),Z974,Z974⟩,⟨Z1943,Z5489,Z1943,Z1943⟩,⟨Z2825,(R Z6406 u24 24),Z2825,Z2825⟩,⟨Z3757,Z7559,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R Z7585 u24 24),(R u1 Z6 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1951,(R Z5499 u117 117),Z1951,Z1951⟩,⟨(R u56 Z2830 56),(R Z6412 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4019 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z4996 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6726,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4473,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,(R (R Z5137 u84 84) u127 127),Z1584,Z1584⟩,⟨(R u126 Z2382 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,Z6919,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R Z5361 u90 90),Z1818,Z1818⟩,⟨(R u99 Z2645 99),(R Z6126 u24 24),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3572,(R Z7198 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z7691 u24 24) u28 28),(R u65 Z31 65)⟩,⟨Z1082,(R Z4909 u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z5525 u93 93),Z1977,Z1977⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6488,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4119 u127 127),Z294,Z294⟩,⟨(R Z1363 u28 28),Z5037,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5691,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6791 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4648 u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1641,(R Z5176 u84 84),Z1641,Z1641⟩,⟨(R u107 Z2428 107),Z5906,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3412,(R Z6995 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1849 99),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u56 Z2672 56),Z6224,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3615,Z7384,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7743 u28 28),(R u65 Z64 65)⟩,⟨Z1124,(R Z4942 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R Z6535 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4239 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,(R Z5068 u84 84),Z1391,Z1391⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5741 u114 114),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3205 126),(R Z6839 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5227 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2482,(R Z5988 u24 24),Z2482,Z2482⟩,⟨Z3451,(R Z7070 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5426 u93 93),Z1871,Z1871⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6292,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3670,(R (R Z7449 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z164,Z3898,Z7771,Z164⟩,⟨(R u71 Z1167 71),(R Z4972 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,Z5596,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4379 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,(R Z5817 u114 114),Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),Z6885,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1751,(R (R Z5328 u90 90) u93 93),Z1751,Z1751⟩,⟨(R u121 Z2548 121),Z6052,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,(R Z7097 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z942,(R (R (R Z4848 u12 12) u76 76) u127 127),Z942,Z942⟩,⟨(R Z1921 u117 117),Z5459,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2777 62),Z6356,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3732,(R Z7518 u24 24),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z7591 u28 28),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z4884 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1961,(R Z5509 u93 93),Z1961,Z1961⟩,⟨Z2842,Z6440,Z2842,Z2842⟩⟩,⟨⟨Z267,(R (R Z4031 u12 12) u76 76),Z267,Z267⟩,⟨(R u121 Z1276 121),(R Z5008 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),(R Z5641 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6738 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z459,(R Z4532 u114 114),Z459,Z459⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5146 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),(R (R Z5856 u114 114) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨Z772,(R (R (R Z4784 u12 12) u76 76) u90 90),Z772,Z772⟩,⟨Z1832,(R Z5375 u90 90),Z1832,Z1832⟩,⟨(R u99 Z2651 99),Z6160,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3589,(R Z7255 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R Z7695 u24 24) u28 28),Z35⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4917 u84 84) u117 117),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u7 Z1992 7),(R Z5535 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2936 57),(R Z6500 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z298,(R (R Z4135 u84 84) u93 93),Z298,Z298⟩,⟨Z1370,(R (R Z5043 u114 114) u117 117),Z1370,Z1370⟩,⟨(R u107 (R u99 Z2223 99) 107),Z5700,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6803,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4671 u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1655 u80 80),(R (R Z5181 u84 84) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2438 107),Z5942,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3420,Z7011,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1853 99),(R Z5410 u90 90),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u56 Z2677 56),(R Z6236 u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3620,(R (R Z7401 u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨Z1128,(R Z4950 u90 90),Z1128,Z1128⟩,⟨(R u56 Z2042 56),(R Z5570 u93 93),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2953 121),(R Z6555 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4275 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2270 107),(R Z5746 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3209 126),(R Z6845 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z632,(R (R (R Z4737 u12 12) u76 76) u93 93),Z632,Z632⟩,⟨Z1712,(R (R Z5299 u114 114) u117 117),Z1712,Z1712⟩,⟨Z2501,Z6008,Z2501,Z2501⟩,⟨Z3458,(R Z7077 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4830 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1877,Z5433,Z1877,Z1877⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6308 u24 24) u80 80),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3690,(R Z7464 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7813,(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1174 71),(R (R Z4978 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u120 120),Z5610,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6668,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4399 u93 93) u114 114),Z387,Z387⟩,⟨Z1553,(R Z5119 u84 84),Z1553,Z1553⟩,⟨(R Z2319 u46 46),(R (R Z5824 u114 114) u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨Z684,(R (R (R Z4755 u12 12) u76 76) u84 84),Z684,Z684⟩,⟨Z1760,(R (R Z5335 u90 90) u93 93),Z1760,Z1760⟩,⟨Z2579,(R Z6064 u28 28),Z2579,Z2579⟩,⟨Z3521,(R Z7123 u24 24),Z3521,Z3521⟩⟩,⟨⟨Z961,(R (R (R Z4855 u12 12) u76 76) u117 117),Z961,Z961⟩,⟨Z1927,Z5471,Z1927,Z1927⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6368,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3738,(R Z7526 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R Z7595 u28 28),(R u1 Z18 1)⟩,⟨Z1047,(R (R (R Z4889 u12 12) u76 76) u114 114),Z1047,Z1047⟩,⟨Z1966,(R Z5514 u93 93),Z1966,Z1966⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6456 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z284,(R (R (R Z4048 u12 12) u76 76) u127 127),Z284,Z284⟩,⟨(R (R Z1311 u28 28) u30 30),Z5014,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2175,(R (R Z5649 u117 117) u127 127),Z2175,Z2175⟩,⟨Z3115,(R Z6754 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z464 u12 12),(R Z4587 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1606,(R (R Z5156 u84 84) u127 127),Z1606,Z1606⟩,⟨Z2396,(R Z5864 u117 117),Z2396,Z2396⟩,⟨Z3378,(R Z6937 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1836,(R (R Z5393 u90 90) u117 117),Z1836,Z1836⟩,⟨(R u99 Z2659 99),Z6180,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3595,(R Z7298 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,(R Z7708 u24 24),(R u1 Z39 1)⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5540 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2940 57),(R Z6514 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4172 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1376,Z5049,Z1376,Z1376⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5707 u127 127),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u126 Z3197 126),Z6815,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4688 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1659,(R (R Z5186 u84 84) u127 127),Z1659,Z1659⟩,⟨Z2459,Z5960,Z2459,Z2459⟩,⟨Z3427,Z7033,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R (R Z5417 u90 90) u127 127),Z1857,Z1857⟩,⟨Z2681,(R Z6252 u24 24),Z2681,Z2681⟩,⟨Z3637,(R (R Z7413 u28 28) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R Z7760 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z4958,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2057,(R (R (R Z5576 u93 93) u114 114) u127 127),Z2057,Z2057⟩,⟨(R u121 Z2957 121),Z6572,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4307 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5088 u84 84) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2276 107),Z5772,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3231,Z6858,Z3231,Z3231⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4741 u12 12) u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1729,(R (R Z5313 u90 90) u93 93),Z1729,Z1729⟩,⟨(R Z2505 u80 80),Z6028,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3472,(R Z7084 u24 24),Z3472,Z3472⟩⟩,⟨⟨Z921,(R (R (R Z4834 u12 12) u76 76) u117 117),Z921,Z921⟩,⟨Z1893,Z5438,Z1893,Z1893⟩,⟨Z2731,(R Z6320 u80 80),Z2731,Z2731⟩,⟨Z3708,(R Z7484 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7848,(R (R Z193 u76 76) u84 84)⟩,⟨Z1222,Z4983,Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z6692,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4408 u93 93) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1558,(R (R Z5123 u84 84) u117 117),Z1558,Z1558⟩,⟨Z2330,(R (R Z5834 u117 117) u127 127),Z2330,Z2330⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1764 u114 114),(R Z5341 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2585,Z6092,Z2585,Z2585⟩,⟨Z3531,(R Z7132 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z4862 u12 12) u76 76) u114 114),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1934,(R Z5484 u117 117),Z1934,Z1934⟩,⟨(R u62 Z2792 62),Z6394,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3752,Z7555,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R (R Z7633 u24 24) u28 28),(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1973,(R Z5519 u93 93),Z1973,Z1973⟩,⟨(R u56 Z2881 56),Z6476,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,⟨Z1341,(R Z5032 u117 117),Z1341,Z1341⟩,⟨Z2185,(R Z5666 u114 114),Z2185,Z2185⟩,⟨Z3119,(R (R Z6782 u24 24) u80 80),Z3119,Z3119⟩⟩,⟨⟨(R Z488 u76 76),(R Z4635 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1633,(R (R Z5171 u84 84) u127 127),Z1633,Z1633⟩,⟨(R (R Z2423 u15 15) u43 43),Z5878,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1845 99),(R Z5398 u90 90),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2668,(R Z6196 u28 28),Z2668,Z2668⟩,⟨Z3610,(R (R Z7343 u24 24) u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7736 u28 28),(R u1 Z44 1)⟩,⟨Z1116,(R Z4936 u127 127),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5546 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),(R Z6528 u24 24),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4199 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1387,(R Z5056 u127 127),Z1387,Z1387⟩,⟨Z2253,Z5733,Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R Z6834 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5201 u90 90),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5976,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3443,(R Z7058 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z875,(R (R (R Z4819 u12 12) u76 76) u93 93),Z875,Z875⟩,⟨Z1862,(R Z5421 u93 93),Z1862,Z1862⟩,⟨(R u56 Z2685 56),Z6272,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3663,(R (R Z7444 u28 28) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z157,Z3883,(R Z7764 u28 28),Z157⟩,⟨(R u71 Z1158 71),(R Z4965 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R (R Z5586 u93 93) u127 127),Z2069,Z2069⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4328,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R (R Z5105 u84 84) u93 93),Z1464,Z1464⟩,⟨Z2285,(R Z5779 u117 117),Z2285,Z2285⟩,⟨(R Z3235 u64 64),Z6876,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z654,(R (R Z4746 u12 12) u76 76),Z654,Z654⟩,⟨Z1738,(R Z5320 u90 90),Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z6036,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7090,Z3501,Z3501⟩⟩,⟨⟨Z935,(R (R Z4839 u12 12) u76 76),Z935,Z935⟩,⟨Z1899,Z5447,Z1899,Z1899⟩,⟨Z2743,(R Z6342 u80 80),Z2743,Z2743⟩,⟨Z3715,(R Z7491 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3997 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4989,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5627,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6708,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4420 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1574 u15 15),(R Z5131 u84 84),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2345,(R (R Z5842 u114 114) u127 127),Z2345,Z2345⟩,⟨Z3339,Z6898,Z3339,Z3339⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5347 u90 90),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R Z2634 u35 35),(R Z6111 u80 80),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3566,Z7159,Z3566,Z3566⟩⟩,⟨⟨Z980,(R (R (R Z4867 u12 12) u76 76) u127 127),Z980,Z980⟩,⟨(R Z1945 u46 46),(R Z5493 u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2826 56),(R Z6408 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3759,Z7564,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7586 u24 24),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z4881 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1953,(R Z5502 u127 127),Z1953,Z1953⟩,⟨Z2836,Z6416,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4023 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1244 57),Z5000,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,Z5636,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6727,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,(R Z5138 u84 84),Z1585,Z1585⟩,⟨(R u126 Z2384 126),(R Z5852 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,Z6920,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4774 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R (R Z5362 u90 90) u127 127),Z1829,Z1829⟩,⟨Z2646,(R Z6131 u28 28),Z2646,Z2646⟩,⟨Z3574,Z7213,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7692 u24 24) u28 28),(R u65 Z32 65)⟩,⟨Z1083,(R Z4911 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1981 7),(R (R Z5526 u93 93) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z6492,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4123 u84 84),Z295,Z295⟩,⟨(R Z1364 u28 28),(R Z5038 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2219 107),(R Z5696 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6795 u24 24),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,(R Z4652 u114 114),Z493,Z493⟩,⟨Z1643,(R (R Z5177 u84 84) u127 127),Z1643,Z1643⟩,⟨Z2431,(R Z5910 u24 24),Z2431,Z2431⟩,⟨Z3413,(R Z6996 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4800 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1850 99),(R (R Z5406 u90 90) u114 114),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2673 56),Z6226,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3616,Z7390,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7744 u28 28),(R u65 Z65 65)⟩,⟨Z1125,(R Z4944 u90 90),Z1125,Z1125⟩,⟨Z2030,(R (R Z5565 u93 93) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4251 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R (R Z5069 u84 84) u117 117),Z1392,Z1392⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R Z5742 u114 114) u127 127),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u126 Z3206 126),(R Z6840 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4734 u12 12) u76 76),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5229 u93 93) u114 114),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2488,(R Z5992 u28 28),Z2488,Z2488⟩,⟨Z3454,(R (R Z7072 u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1873,(R (R Z5427 u93 93) u117 117),Z1873,Z1873⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6296 u80 80),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3675,(R (R Z7450 u28 28) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z3975 u12 12) u76 76),Z7787,(R Z165 u12 12)⟩,⟨(R u71 Z1169 71),(R (R Z4973 u93 93) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u120 120),(R Z5602 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6656,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4380 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R Z5115 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,Z5818,Z2313,Z2313⟩,⟨Z3318,(R Z6886 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,(R (R Z5330 u90 90) u93 93),Z1753,Z1753⟩,⟨(R (R Z2556 u114 114) u117 117),Z6056,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3515,Z7098,Z3515,Z3515⟩⟩,⟨⟨Z943,(R (R Z4849 u12 12) u76 76),Z943,Z943⟩,⟨(R Z1923 u117 117),Z5462,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2780 62),(R Z6358 u24 24),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3733,(R Z7520 u24 24),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7592 u28 28),(R u1 Z15 1)⟩,⟨Z1038,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1038,Z1038⟩,⟨Z1962,(R Z5510 u93 93),Z1962,Z1962⟩,⟨Z2851,Z6448,Z2851,Z2851⟩⟩,⟨⟨Z268,(R (R (R Z4035 u12 12) u76 76) u117 117),Z268,Z268⟩,⟨(R u121 Z1277 121),Z5010,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2161 u46 46),(R (R Z5642 u114 114) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6739,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z460,Z4536,Z460,Z460⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5150 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5858 u114 114) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩,⟨⟨Z773,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z773,Z773⟩,⟨Z1833,(R Z5377 u90 90),Z1833,Z1833⟩,⟨(R u99 Z2655 99),Z6168,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3591,Z7285,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R (R Z7696 u24 24) u28 28),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R Z4919 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R (R Z5536 u93 93) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2937 57),(R Z6502 u24 24),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4139 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1372,(R Z5045 u114 114),Z1372,Z1372⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5701 u127 127),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u62 Z3181 62),(R Z6807 u24 24),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R Z4679 u114 114) u117 117),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨(R Z1656 u80 80),(R (R (R Z5182 u84 84) u114 114) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2440 107),Z5947,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3422,Z7023,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4811 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1854 99),(R (R Z5411 u90 90) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2678 56),Z6240,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3632,(R Z7406 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7754 u28 28),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z4951 u90 90) u127 127),Z1129,Z1129⟩,⟨(R u56 Z2044 56),(R (R Z5571 u93 93) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2954 121),(R Z6560 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4291 u90 90) u114 114),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2271 107),(R Z5767 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3210 126),(R Z6846 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4738 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1723,(R (R Z5302 u114 114) u127 127),Z1723,Z1723⟩,⟨(R Z2502 u80 80),Z6012,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3469,(R Z7078 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4831 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1879,Z5435,Z1879,Z1879⟩,⟨Z2722,(R (R Z6312 u28 28) u80 80),Z2722,Z2722⟩,⟨Z3691,(R Z7475 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z3983 u12 12) u76 76),Z7835,(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1175 71),Z4979,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5611 u114 114),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6672,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4400 u93 93) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z5120 u84 84),Z1554,Z1554⟩,⟨(R Z2320 u46 46),(R (R Z5827 u114 114) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,(R Z6890 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z695,(R (R (R Z4756 u12 12) u76 76) u84 84),Z695,Z695⟩,⟨(R Z1761 u114 114),(R (R Z5338 u90 90) u93 93),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2581,Z6068,Z2581,Z2581⟩,⟨Z3522,(R Z7124 u24 24),Z3522,Z3522⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4858 u12 12) u76 76) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1928,(R Z5472 u127 127),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6380,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3739,(R Z7527 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R Z7596 u28 28),(R u65 Z20 65)⟩,⟨Z1049,(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),Z1049,Z1049⟩,⟨Z1969,(R (R Z5515 u93 93) u114 114),Z1969,Z1969⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6460,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z287,Z4055,Z287,Z287⟩,⟨(R Z1312 u28 28),(R Z5015 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2177,(R Z5652 u127 127),Z2177,Z2177⟩,⟨Z3116,Z6775,Z3116,Z3116⟩⟩,⟨⟨Z473,(R Z4627 u114 114),Z473,Z473⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5166 u84 84) u114 114),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z5865 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3380,(R Z6941 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1837,(R Z5395 u90 90),Z1837,Z1837⟩,⟨Z2661,Z6184,Z2661,Z2661⟩,⟨Z3596,(R Z7302 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7723 u24 24),(R u1 Z40 1)⟩,⟨Z1108,Z4929,Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R (R Z5541 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z6516 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1378,(R Z5050 u127 127),Z1378,Z1378⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5716 u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u126 Z3198 126),(R Z6819 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4691 u114 114) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1666 1),(R (R Z5188 u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z5964,Z2461,Z2461⟩,⟨Z3428,Z7049,Z3428,Z3428⟩⟩,⟨⟨Z864,(R (R (R Z4815 u12 12) u76 76) u93 93),Z864,Z864⟩,⟨Z1859,(R Z5418 u93 93),Z1859,Z1859⟩,⟨Z2682,(R Z6256 u28 28),Z2682,Z2682⟩,⟨Z3641,(R Z7421 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R Z7761 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z4959,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R (R Z5577 u93 93) u117 117),Z2058,Z2058⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u90 90) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5095 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2279,(R Z5773 u127 127),Z2279,Z2279⟩,⟨(R Z3232 u64 64),Z6859,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4743 u12 12) u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,(R Z5314 u90 90),Z1734,Z1734⟩,⟨(R Z2506 u80 80),Z6030,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3475,(R Z7085 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z922,(R (R Z4836 u12 12) u76 76),Z922,Z922⟩,⟨Z1894,(R Z5439 u117 117),Z1894,Z1894⟩,⟨Z2732,(R Z6328 u80 80),Z2732,Z2732⟩,⟨Z3710,(R Z7485 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3992 u12 12) u76 76),Z7849,Z194⟩,⟨(R Z1229 u84 84),Z4984,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5616 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6694,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4415 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R (R Z5126 u84 84) u127 127),Z1560,Z1560⟩,⟨Z2336,(R Z5837 u127 127),Z2336,Z2336⟩,⟨Z3331,Z6895,Z3331,Z3331⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5342 u90 90),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2586,Z6100,Z2586,Z2586⟩,⟨Z3534,(R Z7134 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z4863 u12 12) u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1936,Z5486,Z1936,Z1936⟩,⟨(R u126 Z2818 126),Z6400,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3754,Z7557,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7648 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1974,(R (R Z5520 u93 93) u127 127),Z1974,Z1974⟩,⟨(R u56 Z2884 56),Z6480,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z291,Z4092,Z291,Z291⟩,⟨Z1352,Z5034,Z1352,Z1352⟩,⟨Z2186,(R Z5683 u117 117),Z2186,Z2186⟩,⟨Z3120,(R (R Z6783 u28 28) u80 80),Z3120,Z3120⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4636 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1634,(R (R Z5172 u84 84) u114 114),Z1634,Z1634⟩,⟨(R Z2425 u15 15),Z5886,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3386,(R (R Z6982 u24 24) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1846 99),(R (R Z5399 u90 90) u117 117),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2669,Z6200,Z2669,Z2669⟩,⟨Z3611,(R Z7349 u24 24),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7737 u28 28),(R u1 Z45 1)⟩,⟨Z1118,(R Z4937 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z5549 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6530 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,(R Z5063 u84 84),Z1388,Z1388⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨(R u126 Z3202 126),(R Z6835 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z609,(R Z4708 u127 127),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5203 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5980,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩,⟨⟨Z877,(R (R (R (R Z4820 u12 12) u76 76) u93 93) u114 114),Z877,Z877⟩,⟨Z1863,(R Z5423 u93 93),Z1863,Z1863⟩,⟨Z2686,Z6276,Z2686,Z2686⟩,⟨Z3665,(R (R Z7445 u28 28) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z160,Z3884,(R Z7765 u28 28),Z160⟩,⟨(R u71 Z1161 71),(R Z4968 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5588,Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z6596,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),(R (R Z5108 u84 84) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2294 u76 76),(R Z5782 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3302 126),Z6879,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,(R (R (R Z4747 u12 12) u76 76) u117 117),Z657,Z657⟩,⟨Z1740,(R Z5325 u90 90),Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7091,Z3503,Z3503⟩⟩,⟨⟨Z938,(R (R Z4842 u12 12) u76 76),Z938,Z938⟩,⟨Z1902,(R Z5453 u127 127),Z1902,Z1902⟩,⟨Z2744,(R Z6343 u80 80),Z2744,Z2744⟩,⟨Z3725,Z7496,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4000 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4990 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5630,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6710,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4448 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1577 u15 15),(R (R Z5132 u84 84) u114 114),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2346,(R Z5843 u117 117),Z2346,Z2346⟩,⟨Z3341,Z6899,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5350 u90 90),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2635,(R Z6112 u80 80),Z2635,Z2635⟩,⟨Z3568,Z7163,Z3568,Z3568⟩⟩,⟨⟨Z986,(R (R Z4876 u12 12) u76 76),Z986,Z986⟩,⟨(R Z1948 u46 46),(R Z5494 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2827 56),(R Z6409 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3762,Z7566,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36647 ok36647)
