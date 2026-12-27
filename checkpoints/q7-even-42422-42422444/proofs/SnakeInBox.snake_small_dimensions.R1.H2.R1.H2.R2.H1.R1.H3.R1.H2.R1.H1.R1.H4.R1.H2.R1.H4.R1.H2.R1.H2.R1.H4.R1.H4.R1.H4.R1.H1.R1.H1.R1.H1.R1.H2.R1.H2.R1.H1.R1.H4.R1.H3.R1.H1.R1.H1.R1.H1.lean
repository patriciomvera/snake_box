import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 101166882258980) (lf 57349)) (node (lf 10625756967207516225564) (lf 1035947767908483083) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13893181639) (lf 1035927976698970166) (lf 13893181639) (lf 13893181639)) (node (lf 57731139018789) (lf 96766418649100) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13490004101) (lf 3424615) (lf 7453367404769078444074) (lf 13490004101)) (node (lf 1400875) (lf 1035913683047809052) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1035951066443415616) (lf 59928551661581) (lf 59928551661581)) (node (lf 129757540335786) (lf 7674737324360576057356) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 936857586895552582) (lf 5435957257)) (node (lf 11879678096) (lf 119852807749672) (lf 11879678096) (lf 11879678096)) (node (lf 8265082710607389065360) (lf 1103469879971020826) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 999913472794427412) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 100064618643510) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 1116987273641754668) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 936845489851727898) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204357) (lf 3342663) (lf 7674728330355460833316) (lf 1204357)) (node (lf 11476967587) (lf 85765396955164) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 1116992771199893558) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 114361961414736) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 8486484144393913319452) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 9150620998433449492552) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 104463939616788) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 136347495235595) (lf 7674755369545411149892) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 981901273039798312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728659) (lf 134702523793446) (lf 1728659) (lf 1728659)) (node (lf 2105589) (lf 828753600967917590) (lf 2105589) (lf 2105589))) (node (node (lf 8043618171440365453450) (lf 1116994970222805003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644359235) (lf 102261292744756) (lf 6644359235) (lf 6644359235)) (node (lf 14832803997) (lf 828753600028393480) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 8560226083593100328986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 882806693175001126) (lf 1409359877)) (node (lf 55528894308389) (lf 9150359765465805717532) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035269) (lf 8043735281518988918842) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870067985174806694) (lf 8781370831999322030092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 999913478297469008) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 94564711235624) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1035944469373681748) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 101166210138132) (lf 974931) (lf 974931))) (node (node (lf 10182981059645083369476) (lf 102263909990452) (lf 1044946171204403274) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 900814488306352172) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005335) (lf 134705745166440) (lf 14967005335) (lf 14967005335)) (node (lf 17249009888) (lf 8191237156723686408214) (lf 17249009888) (lf 17249009888))) (node (node (lf 121506840682637) (lf 9328951360) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412161093) (lf 1008918473160097844) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 936849886690279432) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 1071953479075741728) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3211615) (lf 8560199068592405823526) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 8043600157037493141532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 954875276826345536) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 999895883695505420) (lf 7047028777) (lf 7047028777))) (node (node (lf 1695889) (lf 819740903416971292) (lf 936857586492899398) (lf 1695889)) (node (lf 11879702699) (lf 918834384642424872) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 1103472078054785036) (lf 44535523156041) (lf 44535523156041)) (node (lf 1108019663920054450) (lf 107764890763284) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458903) (lf 136348770959412) (lf 12416458903) (lf 12416458903)) (node (lf 105016045559963) (lf 8265042159511796252716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549291054346960968) (lf 693629111150739464) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3211529) (lf 792723704705744922) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 1035940071326973963) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 126450683117620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890896033) (lf 8560181037701221892104) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 7674737335355692335136) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3506497) (lf 909823892758544420) (lf 548869)) (node (lf 10805813393) (lf 123152013983755) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 891789696731086860) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 106507) (lf 3408241) (lf 1044928579018358826) (lf 106507)) (node (lf 10994520702000933650442) (lf 900805694092541980) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124497688531337228) (lf 8265060189303468556360) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893005) (lf 936825694213242892) (lf 893005) (lf 893005))) (node (node (lf 10805715085) (lf 4295294987) (lf 999910180702109770) (lf 10805715085)) (node (lf 3557187619) (lf 136347495432232) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229187940496) (lf 936833392740794394) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023607) (lf 127550328864788) (lf 2023607) (lf 2023607))) (node (node (lf 87421711769747) (lf 1116992772206690358) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015575691422) (lf 918834384642424884) (lf 105015575691422) (lf 105015575691422)) (node (lf 999920078253867162) (lf 7231817306008113594376) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 909828290133966874) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3342667) (lf 936838888352776228) (lf 1204359)) (node (lf 12013854883) (lf 918820090991149084) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 954865381221597242) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 7453178237092054122508) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95117487743109) (lf 3506553) (lf 936856486444400708) (lf 95117487743109)) (node (lf 1351139264859291684) (lf 9150593952646429409308) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8707854109071898132676) (lf 981896875664425036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976913) (lf 738678302235164692) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013723795) (lf 837764092583575563) (lf 8191291225207982391364) (lf 12013723795)) (node (lf 1396180759362289702) (lf 1117009263874179112) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 48933972369429) (lf 111062486523978) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 882802294054748182) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 112155286831115) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 116553870213172) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 7453250292487068925960) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 7674584212968361459744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 101166210547750) (lf 2483134469)) (node (lf 94569074278532) (lf 918820090991247388) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 9150539925943575281722) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273498665) (lf 7453232280287582666764) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 3506559) (lf 130853695766616) (lf 647185)) (node (lf 103915460010125) (lf 102258474123304) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 909820588183601172) (lf 679987) (lf 679987))) (node (node (lf 1252017190627065862) (lf 109955995041803) (lf 8781650092559614853200) (lf 1252017190627065862)) (node (lf 9076626847213796245654) (lf 94564711301164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 134705745215592) (lf 16577716375) (lf 16577716375)) (node (lf 3227907) (lf 936831191771381782) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 136347495432203) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926090784102505085681668) (lf 981901273039798324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 891817188951375880) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 999900283084193824) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3375457) (lf 1044926379995103270) (lf 581639)) (node (lf 127005875364007) (lf 837755296893321244) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 1035940071326974016) (lf 13893198019) (lf 13893198019)) (node (lf 15638249672) (lf 936849886958714892) (lf 15638249672) (lf 15638249672))) (node (node (lf 1302663) (lf 85771235622940) (lf 114361558040656) (lf 1302663)) (node (lf 11745452199) (lf 100062269456424) (lf 11745452199) (lf 11745452199)) (node (lf 5436448841) (lf 134701180551188) (lf 5436448841) (lf 5436448841)) (node (lf 958549) (lf 122058542137364) (lf 958549) (lf 958549))) (node (node (lf 10738647176) (lf 100059853537291) (lf 10738647176) (lf 10738647176)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481672) (lf 882780298318872584) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326217) (lf 7453232287984164061210) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 981901273039798283) (lf 14966579355) (lf 14966579355)) (node (lf 954875284611965060) (lf 7379535399074901999670) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1153045214564941984) (lf 8191291192222633558024) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522869) (lf 936836689329520672) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 104465954013220) (lf 286731)) (node (lf 1008894837821505680) (lf 1117015862219309152) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259987013) (lf 8265096208204882935862) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 999876089398591500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3539313) (lf 111063023878218) (lf 1155211)) (node (lf 11611234467) (lf 918820092602056732) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 954873078876897352) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 1071933684510818316) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 123154362794024) (lf 1044949475510779984) (lf 11879456905)) (node (lf 12550856883) (lf 109957874253864) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 909815093511405600) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 792721505414021142) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407060603027) (lf 102258876825611) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475368992) (lf 100062269456436) (lf 21475368992) (lf 21475368992)) (node (lf 15101305051) (lf 8559982879317617229832) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 104463940124698) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3457357) (lf 7453250308979743342630) (lf 1335435)) (node (lf 8338730055520019054755) (lf 85768618180636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 1035930175722225722) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 6051252709085342334988) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 3375485) (lf 936857585956028486) (lf 95118293049477)) (node (lf 1351139264859242508) (lf 94561490010152) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8707854107422429315212) (lf 1117004865827799116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317522370664) (lf 909815090625380372) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004465171) (lf 981879282806915083) (lf 8560289157077627813956) (lf 29139004465171)) (node (lf 101717107957927) (lf 123152013983784) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308434414017740820) (lf 16443228344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941693) (lf 1044931880640380950) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888305635340) (lf 116557561364544) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 126450682822708) (lf 14161600707) (lf 14161600707)) (node (lf 6376087583) (lf 891809492369981448) (lf 6376087583) (lf 6376087583)) (node (lf 3244321) (lf 7453232291282698944544) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 882809991709884454) (lf 4630814725)) (node (lf 94569074278532) (lf 85768618278940) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 1008908577824047162) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500754985) (lf 7453250294686092181516) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 109960223064075) (lf 114361961480272) (lf 385055)) (node (lf 8707655931444491223180) (lf 116553870114856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 1117015860944076896) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 107763951239188) (lf 2007251) (lf 2007251))) (node (node (lf 12282159251) (lf 123151745187847) (lf 12282159251) (lf 12282159251)) (node (lf 16644513974) (lf 900814488306450476) (lf 16644513974) (lf 16644513974)) (node (lf 135254830104726) (lf 134705744511064) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 109960491728968) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 1117009263874179124) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457315872) (lf 7305793433487435923464) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 104464342777888) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3514795) (lf 96768432472106) (lf 1630343)) (node (lf 1035927981531652230) (lf 837755299309240348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 116554944118848) (lf 1679437) (lf 1679437)) (node (lf 15906463915) (lf 936853185493598220) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695903) (lf 954848892238331932) (lf 122058139484248) (lf 1695903)) (node (lf 16040452263) (lf 918836583665713192) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 111058526748692) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 999906875724562452) (lf 2023543) (lf 2023543))) (node (node (lf 12349341832) (lf 954863185621057590) (lf 12349341832) (lf 12349341832)) (node (lf 855787295844155546) (lf 954857685714108460) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275530) (lf 74772696432648) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 7231889373497756303386) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104918) (lf 1035944469373550603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 8264979114614571089974) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6913040483) (lf 1044909887320686600) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 1044923081460219936) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 1044936279626416164) (lf 548899)) (node (lf 2886000675) (lf 136348770959460) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 981884781036519478) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 7453160222693544607756) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3473779) (lf 127555698294888) (lf 1155085)) (node (lf 12550758563) (lf 954848889621086236) (lf 12550758563) (lf 12550758563)) (node (lf 130305886871693) (lf 1008916274405441608) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 82469277843476) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 9328951336) (lf 1044957172092174430) (lf 14027202705)) (node (lf 12550824083) (lf 981896874993221672) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1103496268921569316) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284712) (lf 792723704437309462) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120409073868947) (lf 981886979388424203) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 900822184887795764) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 828752500516749320) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7674755346455666966554) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3211601) (lf 909823892892762150) (lf 1597603)) (node (lf 55528894275619) (lf 7527046286976412385308) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514274869385) (lf 900822186766958650) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394278) (lf 7453205258689818394636) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 999910179762585674) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 918828887084204072) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 9150566961834990714964) (lf 5436465223) (lf 5436465223)) (node (lf 974965) (lf 96768029392916) (lf 974965) (lf 974965))) (node (node (lf 46732801122309) (lf 1116987273641295883) (lf 999907975236354118) (lf 46732801122309)) (node (lf 135802505339063) (lf 136347495727144) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154714497220) (lf 134703731900490) (lf 134154714497220) (lf 134154714497220)) (node (lf 25636552814) (lf 936853186164686870) (lf 25636552814) (lf 25636552814))) (node (node (lf 103914654638235) (lf 123154631229504) (lf 103914654638235) (lf 103914654638235)) (node (lf 1613893) (lf 1008916274136809524) (lf 1613893) (lf 1613893)) (node (lf 123710025195679) (lf 1044931879700856840) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 909823892490108960) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 56628540153895) (lf 819740898383806492) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175202411205714526218) (lf 1116994970223149114) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738601) (lf 104465416945676) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 85765396856843) (lf 891820490707484740) (lf 1187979)) (node (lf 1433647) (lf 126450682724392) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1103509461182251016) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 127555160834068) (lf 2023603) (lf 2023603))) (node (node (lf 1499287) (lf 6711312395) (lf 1499287) (lf 1499287)) (node (lf 172627285393434) (lf 94564711399468) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332287332425) (lf 7305541231908302716936) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 855771900465643546) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 954875276826345483) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 1117012562409111604) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212065) (lf 8191237149027105013768) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457325) (lf 882793493800976416) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 936849888971980842) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 954848888547180572) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 119853479051328) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 882782498684698636) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 85768618082315) (lf 936856487383924804) (lf 1140957193)) (node (lf 11879694508) (lf 1116994970222805032) (lf 11879694508) (lf 11879694508)) (node (lf 114912724066449) (lf 1103472078725873686) (lf 114912724066449) (lf 114912724066449)) (node (lf 974951) (lf 999907975236206612) (lf 974951) (lf 974951))) (node (node (lf 32437539397651) (lf 981884780365135883) (lf 32437539397651) (lf 32437539397651)) (node (lf 12684992669) (lf 981879283478380588) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350219) (lf 6272568599774962565128) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 8191120065332397817882) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 1008926169741606923) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 918834384642506806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 720652908340871180) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 828753601907441700) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 104465417142308) (lf 90117)) (node (lf 10805829789) (lf 1117012562409111563) (lf 10805829789) (lf 10805829789)) (node (lf 15503794375) (lf 1116992771199598646) (lf 15503794375) (lf 15503794375)) (node (lf 59930162274341) (lf 101164465160204) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 13490069641) (lf 3457383) (lf 7674755355251759988778) (lf 13490069641)) (node (lf 32438747504683) (lf 1116978477548437532) (lf 32438747504683) (lf 32438747504683)) (node (lf 12248998395249496195084) (lf 1117015860944044096) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857051963562) (lf 7674755338759085572108) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436088337) (lf 94560953106443) (lf 108864402554950) (lf 5436088337)) (node (lf 1466419) (lf 123151745286184) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 765696606900404250) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 1044949469739221012) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 100062269456395) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192430) (lf 837769590141796404) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245001371) (lf 8781325793804024987656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 96767358730266) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335429) (lf 3162443) (lf 8560172045895129923620) (lf 1335429)) (node (lf 12013838499) (lf 819740897712603164) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 9150620988537844842550) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 792718206208000012) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 12752126040) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 9150566931048665137180) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 954875277900152908) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 936833390257324052) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 136348770959400) (lf 909834882774548548) (lf 5570224147)) (node (lf 1387172460461588500) (lf 1008922871206674472) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569923) (lf 909818392046288934) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 7674593214670058078230) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539877081226) (lf 1116994971498381370) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644392003) (lf 1116994970222805044) (lf 6644392003) (lf 6644392003)) (node (lf 14832738461) (lf 7453232278088559411208) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 1044919782925336602) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 891813892429758502) (lf 2483101701)) (node (lf 55528088969221) (lf 819740897712701468) (lf 55528088969221) (lf 55528088969221)) (node (lf 114912455598217) (lf 8265096210403906191418) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 7453223273088327909388) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 3408255) (lf 1044949474571255888) (lf 139275)) (node (lf 130304007577765) (lf 1035922479140667432) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 1117009263874310228) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 909818389160312852) (lf 974899) (lf 974899))) (node (node (lf 10182981059645553156100) (lf 4295393291) (lf 1044949469739286608) (lf 10182981059645553156100)) (node (lf 135802505322647) (lf 918828887084269612) (lf 135802505322647) (lf 135802505322647)) (node (lf 14161600663) (lf 111063426048074) (lf 14161600663) (lf 14161600663)) (node (lf 3162371) (lf 8560172038198548529174) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228684) (lf 126452897726528) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55530505183301) (lf 112156897542196) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 101164197281800) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 104465953980448) (lf 3408169) (lf 3408169)))) (node (node (node (lf 73735) (lf 3244383) (lf 8781559997477323096102) (lf 73735)) (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 981896874993221696) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500509225) (lf 1044931879969292300) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302667) (lf 837755296490422283) (lf 108863999901766) (lf 1302667)) (node (lf 11879702695) (lf 954863182198259752) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 765688910319009804) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 111063425695764) (lf 2007157) (lf 2007157))) (node (node (lf 12416376969) (lf 837769595309211702) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648923) (lf 900814490185564204) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549304248956297300) (lf 765686706262409224) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3227913) (lf 7453223280784909303834) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 1117004865827602443) (lf 14966595743) (lf 14966595743)) (node (lf 918844288368394372) (lf 136347495727156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345375905) (lf 7674755336560062316552) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 7674755349754201849888) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 936845490522816548) (lf 155655)) (node (lf 15100813469) (lf 1035951066443415563) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 7822338321638029361206) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 909804095509004300) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 221195) (lf 3441009) (lf 12752191664) (lf 221195)) (node (lf 102816082665643) (lf 9150485866255372320796) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 918844281857867848) (lf 114912724082885) (lf 114912724082885)) (node (lf 892973) (lf 8560226075896518934540) (lf 892973) (lf 892973))) (node (node (lf 11879456909) (lf 109960223064104) (lf 1071967774740168778) (lf 11879456909)) (node (lf 3557187603) (lf 918844280247222312) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1103472079396962336) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 130849266401300) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1116992771199516683) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 954863182198259764) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999920078253801626) (lf 7305604282303086018568) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 936849887898239002) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3375437) (lf 8191291207615796346916) (lf 1335431)) (node (lf 15235080355) (lf 954848888546983964) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 981886979388473402) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 7674539165976971395084) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3539321) (lf 107763951403076) (lf 95118293082253)) (node (lf 11068532857727317475340) (lf 1035913683048103964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8117504253868195217548) (lf 1008918473428697164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944145) (lf 96767760924692) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013756563) (lf 94562295316491) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 1396180759362289686) (lf 1008926169741606952) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 48933972254741) (lf 134703731834954) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 909823891819020310) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 112159514787904) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 119852807749684) (lf 14161584323) (lf 14161584323)) (node (lf 6510338127) (lf 101166882029576) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 8191093047033168429088) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 999900283486847014) (lf 4630618117)) (node (lf 11544076450) (lf 954848888547082268) (lf 11544076450) (lf 11544076450)) (node (lf 936859236700815496) (lf 8265123232001670463546) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032807) (lf 828755799320117260) (lf 8121032807) (lf 8121032807))) (node (node (lf 90119) (lf 3539327) (lf 1044957171152650334) (lf 90119)) (node (lf 130303739076749) (lf 4295393320) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1035947767908565082) (lf 14027448523) (lf 14027448523)) (node (lf 13651122103079349665842) (lf 936842186350477332) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1252030384766599174) (lf 112155286732811) (lf 1044957166320730200) (lf 1252030384766599174)) (node (lf 9076653869361651826838) (lf 1035922479140732972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577519767) (lf 1103509465208782916) (lf 16577519767) (lf 16577519767)) (node (lf 3252619) (lf 8191291199919214952470) (lf 3252619) (lf 3252619))) (node (node (lf 990895282651873420) (lf 136348770959424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681079912863791333380) (lf 1008922871206674484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 909831587460890632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 882809991307231264) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3408225) (lf 104465417191466) (lf 1122439)) (node (lf 819750800901554310) (lf 7822257242551085383708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 1117004865827602496) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093896) (lf 101164465717260) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433735) (lf 918820090991050763) (lf 999913478834339920) (lf 1433735)) (node (lf 12819226795) (lf 1035927976698888232) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 134701583253524) (lf 6510223437) (lf 6510223437)) (node (lf 958517) (lf 127556100358164) (lf 958517) (lf 958517))) (node (node (lf 12349341846) (lf 100064886784054) (lf 12349341846) (lf 12349341846)) (node (lf 102816351084699) (lf 918828888695078956) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 891787497707831304) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7674593216869081333786) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 1008922873824018516) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 7527109351664846848054) (lf 1630279) (lf 1630279)) (node (lf 1153045214564843680) (lf 8560226073697495678984) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359031) (lf 8191291205416773091360) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 882806693040783396) (lf 548875)) (node (lf 1335331) (lf 126450683117579) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 954863183272247350) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 1044912086343385100) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3359091) (lf 114361558761552) (lf 1269899)) (node (lf 12550774955) (lf 9150503880653881835548) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849541) (lf 9150539933640156676168) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 96767089754132) (lf 1941709) (lf 1941709))) (node (node (lf 14026940553) (lf 123151745089547) (lf 1071971073275052112) (lf 14026940553)) (node (lf 12282388643) (lf 1035937872303685672) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 87968782680096) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988130267224) (lf 7674566193072293806102) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120409073885339) (lf 102263910039610) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475368992) (lf 1035927976698888244) (lf 21475368992) (lf 21475368992)) (node (lf 14832853205) (lf 7305631303900850290696) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 1071961175254482970) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3490125) (lf 101166882275366) (lf 1597579)) (node (lf 1351717) (lf 1035913683047612444) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1116994970222854202) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143297191) (lf 792721504742932492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 3391869) (lf 108863463030854) (lf 112710479093893)) (node (lf 97318390292645) (lf 819749693805658152) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 8265123246295321624660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317522370640) (lf 936836688792256532) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 46732801122323) (lf 1008900880973791243) (lf 8781695121958818873412) (lf 46732801122323)) (node (lf 101717107957911) (lf 1035951066443415592) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063486509076) (lf 134703329247300) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1810621) (lf 1071953478404653078) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 119852807749643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 136347495432244) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 909823890879496200) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 828755800662294560) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 909831589474156582) (lf 9463472261)) (node (lf 11544076420) (lf 1035913683047710748) (lf 11544076420) (lf 11544076420)) (node (lf 1663051) (lf 8486511182484352008250) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 765688908372852748) (lf 8121032805) (lf 8121032805))) (node (node (lf 647199) (lf 85771235426332) (lf 12752191576) (lf 647199)) (node (lf 8707709976289488486540) (lf 119852807651368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 1117019159478976612) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 108863462883348) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 123154362794036) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 954857684640202796) (lf 1531963) (lf 1531963)) (node (lf 135254024700054) (lf 1103512766159634536) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326211) (lf 6272613645666841002010) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 1035937874518523976) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 1008926169741606964) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457250336) (lf 7453367386077380771848) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 999903581619077152) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3539297) (lf 1044931881982558250) (lf 1122313)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 1035944469373550656) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878283) (lf 104463000600588) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 981870486713761803) (lf 127555697705048) (lf 1695919)) (node (lf 16040583343) (lf 954865381221548072) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 134703730999316) (lf 123709085573325) (lf 123709085573325)) (node (lf 991351) (lf 1044942872669356052) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 954863185889493046) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 8486457131592242069548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224275482) (lf 999873890375335944) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 7453250302382673575962) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1117009264881107028) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 837769592960401462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024067) (lf 8560289124092278980616) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 1071944679627096096) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 909831589339938852) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1117019160485757030) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 9150566945342316298294) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 7674521151578461880332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217707533) (lf 3539315) (lf 130854233178222) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 9150539909450900865052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 9150593976835685220424) (lf 121510062301381) (lf 121510062301381)) (node (lf 909415) (lf 1071939182068416532) (lf 909415) (lf 909415))) (node (node (lf 1204243) (lf 126452897726504) (lf 7674737355146901635140) (lf 1204243)) (node (lf 837769598262853778) (lf 1008918473160097832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916691) (lf 134701180977188) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 7453223278585886048278) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6862900449933387776138) (lf 102261292744715) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570601027) (lf 954865381221548084) (lf 5570601027) (lf 5570601027)) (node (lf 15101305037) (lf 7305649318299359805448) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 909811793030365210) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 96768164036646) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 7822194192156302082076) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 9150485882748046737466) (lf 128107132035271) (lf 128107132035271)) (node (lf 8781695141208057757862) (lf 7674566187574735667212) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 1044946176036372554) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 954857684640038952) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1008922871475208276) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 104464610787348) (lf 958547) (lf 958547))) (node (node (lf 10182836931262867980292) (lf 1116987274916986924) (lf 1044943972181147718) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 1117019159478976552) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 114361558278224) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 25636552798) (lf 104463671689238) (lf 25636552798) (lf 25636552798))) (node (node (lf 103914386186381) (lf 6711410695) (lf 103914386186381) (lf 103914386186381)) (node (lf 42336097181763) (lf 109957874253876) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321423) (lf 882806691161735176) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 936845490254381088) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 7453376409769309945894) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 7379517370382741323804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175256455500821782538) (lf 954873077803057216) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731139051561) (lf 891809492638416908) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 85771235524636) (lf 936856486981271620) (lf 1187975)) (node (lf 3154468903) (lf 136347495333928) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 134699569807372) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 12752191508) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 126450682724363) (lf 12282159251) (lf 12282159251)) (node (lf 172627285327898) (lf 1035922479140831276) (lf 172627285327898) (lf 172627285327898)) (node (lf 66526963769429) (lf 7453115184498247565320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7674566195271317061658) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 981896874993221643) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 123152013983796) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490641) (lf 8560172030501967134728) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 8191237162221244547104) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152082650513412) (lf 3424613) (lf 999900283755282474) (lf 9740205152082650513412)) (node (lf 57727112224777) (lf 981870486714056732) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 1035947767908483136) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857723248842) (lf 8191237151226128269324) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214731789) (lf 1035913683047514123) (lf 107764890927172) (lf 2214731789)) (node (lf 97318457409680) (lf 109955995140136) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556881) (lf 96767090532374) (lf 123709085556881) (lf 123709085556881)) (node (lf 974903) (lf 936859778536783892) (lf 974903) (lf 974903))) (node (node (lf 50029725442067) (lf 981884783653765174) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916332482716) (lf 1008900881242652716) (lf 103916332482716) (lf 103916332482716)) (node (lf 122610379350171) (lf 792716006916276232) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 882802294323183642) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293649) (lf 1008926172627337306) (lf 53330676293649) (lf 53330676293649)) (node (lf 113812943986883) (lf 954863182198341686) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007331) (lf 738667307118788620) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 8560036937906308562980) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 882802294994272292) (lf 155653)) (node (lf 123705863954589) (lf 1117012563684425818) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503777987) (lf 7822320307239519846454) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 104463000043532) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 900799099506311300) (lf 3285391) (lf 909820589123387434) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 7822320292945868685340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386380) (lf 126450683117632) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 909804096448970764) (lf 1941613) (lf 1941613))) (node (node (lf 10035389081661512712200) (lf 3489988619) (lf 936859785918808138) (lf 10035389081661512712200)) (node (lf 3691421747) (lf 6711410728) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 134702523695130) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 1071971067906097172) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897477251082) (lf 100064887078966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015844192414) (lf 100059853537332) (lf 105015844192414) (lf 105015844192414)) (node (lf 120410684874907) (lf 792718205939564552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 999895884635029530) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3195211) (lf 8560181053094384680996) (lf 1597573)) (node (lf 15235063971) (lf 85766202261532) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 900822184887844922) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 828747003226963980) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 127556100948072) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 1008892085149630492) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 84668301131796) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5570256915) (lf 94561490010123) (lf 8560199085085080240196) (lf 5570256915)) (node (lf 1499191) (lf 116554944118824) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1103509463195516966) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 792727002972241942) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 109960223064128) (lf 1286173) (lf 1286173)) (node (lf 97322144410151951708749891) (lf 109955995140148) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 792723705108398112) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 909828290939273254) (lf 4630585349)) (node (lf 55528894341157) (lf 837755296490618908) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595131529) (lf 954865382295502906) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274597) (lf 8560027917512914272268) (lf 7047274597) (lf 7047274597))) (node (node (lf 139271) (lf 3441023) (lf 1071971072335528016) (lf 139271)) (node (lf 103915728511117) (lf 1116987273641295912) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1008926170010091610) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 936839987327189012) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 9328656436) (lf 1071971067906162768) (lf 1237015)) (node (lf 7010591510958326464662) (lf 954857684640104492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 134703731949642) (lf 16577716423) (lf 16577716423)) (node (lf 3187075) (lf 7674737329858134196246) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 126450682822667) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 1035940071326974004) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 1044936277747367944) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 909828290536620064) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3318163) (lf 936839987864404006) (lf 188423)) (node (lf 100617059360931) (lf 819740900799725596) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 1008918473160097856) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 104465953816588) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433739) (lf 85766202163207) (lf 1071965575314260038) (lf 1433739)) (node (lf 12819243183) (lf 981884780365135912) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 134702523580428) (lf 53331750412361) (lf 53331750412361)) (node (lf 991349) (lf 114361960628244) (lf 991349) (lf 991349))) (node (node (lf 12416458889) (lf 837769590141796363) (lf 12416458889) (lf 12416458889)) (node (lf 105015911276715) (lf 9150485875051465343020) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248486494280) (lf 96766150213640) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3260681) (lf 792724804217389082) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 1117004867103031372) (lf 10671579287) (lf 10671579287)) (node (lf 954873085387358340) (lf 1117019159478976564) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153045214564942032) (lf 8560199052099731406856) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473717) (lf 8560199065293870940192) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 96768029818916) (lf 548871)) (node (lf 123705863938193) (lf 1117015861950873696) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 918834386253217846) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 936825693675880460) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 352267) (lf 3457393) (lf 107764488994884) (lf 352267)) (node (lf 11745468587) (lf 7822338307344378200092) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 9150503904843137646664) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693645) (lf 8781587004781436207116) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 116553870016523) (lf 114361960693840) (lf 14026940557)) (node (lf 3959873587) (lf 954873077803057192) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 134702523744288) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 6272586621870053474326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120407194837147) (lf 1116992772475125814) (lf 120407194837147) (lf 120407194837147)) (node (lf 2621505) (lf 981884780365135924) (lf 2621505) (lf 2621505)) (node (lf 990912328639266970) (lf 7453178234893030866952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 909831588668850202) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3391821) (lf 8560226089090658467876) (lf 1597575)) (node (lf 12013887651) (lf 981870486713860124) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 1008908577555349562) (lf 57730333810761) (lf 57730333810761)) (node (lf 127008828350631) (lf 693631314334793740) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 3187075) (lf 1044942877501489220) (lf 112710479126669)) (node (lf 1351139264859291660) (lf 1116978477548732444) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8707800064226900869260) (lf 9150593979034708475980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 101165807435796) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 999906875724726340) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 119853479051304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486623812) (lf 16443113560) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007229) (lf 936845489583292438) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 116553870213127) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 123151745286196) (lf 15235326147) (lf 15235326147)) (node (lf 6510338079) (lf 104465416912904) (lf 6510338079) (lf 6510338079)) (node (lf 3178785) (lf 8560027928508030550048) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 1044936279760633894) (lf 2483200005)) (node (lf 94569074278532) (lf 981870486713958428) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044945627757707400) (lf 981886980059775034) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274569) (lf 855777397084340236) (lf 7047274569) (lf 7047274569))) (node (node (lf 253963) (lf 85771235328007) (lf 107764891713604) (lf 253963)) (node (lf 6936768500368374268044) (lf 109955995041832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 1117012562409193562) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 93464394285076) (lf 2023669) (lf 2023669))) (node (node (lf 1252030385236402182) (lf 116553870114827) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076653868811560468630) (lf 1116987273641361452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830104774) (lf 1103509465343000646) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260675) (lf 8560226081394077073430) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853224588) (lf 918844280247222283) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 97926681115941660810297348) (lf 116554944118836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 936853185225162760) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 909831589071503392) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3440993) (lf 891809494651682858) (lf 1237127)) (node (lf 1035923583015338118) (lf 8043618171436002656284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 981901273039798336) (lf 14698504387) (lf 14698504387)) (node (lf 16644907208) (lf 882809989965053964) (lf 16644907208) (lf 16644907208))) (node (node (lf 1695879) (lf 954848891969896476) (lf 1044949475108126800) (lf 1695879)) (node (lf 16040452267) (lf 102258876825640) (lf 16040452267) (lf 16040452267)) (node (lf 6510223433) (lf 16443113492) (lf 6510223433) (lf 6510223433)) (node (lf 2040053) (lf 891820483057057812) (lf 2040053) (lf 2040053))) (node (node (lf 12349259912) (lf 900819990360948790) (lf 12349259912) (lf 12349259912)) (node (lf 855787295844221098) (lf 9150503889449974857772) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909905947) (lf 909801896485748744) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 792727003240677402) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 1008922871206674443) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 7822257256844736544822) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214430625952) (lf 8781587002582412951560) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408183) (lf 8560226086891635212320) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 909828290805055524) (lf 286739)) (node (lf 2617548835) (lf 136348502524004) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 1071933684510261260) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3391859) (lf 12349472856) (lf 1400971)) (node (lf 102816082649251) (lf 8043735265026314502172) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 981894676641169480) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 104463671148564) (lf 1941677) (lf 1941677))) (node (node (lf 11879587985) (lf 9060515880) (lf 122058542137432) (lf 11879587985)) (node (lf 12282388627) (lf 1117002666804314152) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 1103509462792863776) (lf 1745107) (lf 1745107)) (node (lf 141303956299961) (lf 720658409657204758) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407194820755) (lf 918836583665713163) (lf 120407194820755) (lf 120407194820755)) (node (lf 1597507) (lf 1116992771199516724) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 7453205256490795139080) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 7674728324857902694426) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3539277) (lf 104465417158694) (lf 1335443)) (node (lf 29139809902627) (lf 1116978477548240924) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912455614661) (lf 7527172404258653405242) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 828750301761896460) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 3416479) (lf 936859784979284042) (lf 112711552835717)) (node (lf 103915728511147) (lf 94562295316520) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 981901273710936148) (lf 1695823) (lf 1695823)) (node (lf 202317522337872) (lf 87966836064276) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29139004465157) (lf 94564711235595) (lf 936857580050448454) (lf 29139004465157)) (node (lf 105015777091751) (lf 1117015860944044072) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 134703463465030) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153055660864929980) (lf 882809990636142614) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1279039888305586188) (lf 119856096297024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 918844280247222324) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 936845488643768328) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 7453250305681208459296) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 936853187238428710) (lf 11074084997)) (node (lf 1368103) (lf 1116978477548339228) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 9150593969139103825978) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047258185) (lf 8191120057635816423436) (lf 7047258185) (lf 7047258185))) (node (node (lf 647215) (lf 774704900767711243) (lf 122058542874718) (lf 647215)) (node (lf 8707709974640019669132) (lf 123151745187880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 134702523547656) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 111062486171668) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 123151745187851) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 981879282807078956) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830006422) (lf 630578715964833800) (lf 135254830006422) (lf 135254830006422)) (node (lf 3416479) (lf 792721505682456602) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 1035937872303685643) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 119853479051316) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401054597152) (lf 7674728314962298044424) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 1044939577892864032) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 104465954062378) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 900805692213428252) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 1117009263874179136) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040878251) (lf 7453367388276404027404) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 981870490002604060) (lf 1071984267011932264) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 1008908577555300392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 114357061681172) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 936857579513495572) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 981884780365135879) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224209946) (lf 1071931485487005704) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 7674611231267590848538) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 1117009263874179083) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736542807803314182) (lf 8486340043499488362550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13060754226330580041762) (lf 675616911396077580) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3391803) (lf 8560289137286418513952) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 936853187104210980) (lf 1106053)) (node (lf 3422904355) (lf 1117019159478976523) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 1008906378800791606) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608643271) (lf 675616915825278988) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 42334217674757) (lf 3252619) (lf 108864403275846) (lf 42334217674757)) (node (lf 1417261) (lf 8265123215508996046876) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1035937872303915080) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 738675003700232212) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 126450682626059) (lf 891820484265033796) (lf 1543675923)) (node (lf 1387172460461703204) (lf 112156897542184) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794259) (lf 1103509463061299236) (lf 1794259) (lf 1794259)) (node (lf 1121531563521933496) (lf 8560027923010472411158) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043492070650799079562) (lf 102263910334522) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644342851) (lf 981886979388424244) (lf 6644342851) (lf 6644342851)) (node (lf 15101304989) (lf 8560027915313891016712) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 936833390794637338) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1044931881714122790) (lf 1089541)) (node (lf 55528357437477) (lf 8264916049926136627228) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 918836585276473402) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076843046387410583718) (lf 720652912099065868) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 1071967773800644682) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 981879282806915112) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 8486511196778003169364) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 936838887815544852) (lf 958515) (lf 958515))) (node (node (lf 10182981046450943836164) (lf 100064618266676) (lf 936859779073704010) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 819749693805723692) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155184283844) (lf 134704134553680) (lf 134155184283844) (lf 134155184283844)) (node (lf 25636487262) (lf 1044939577221775382) (lf 25636487262) (lf 25636487262))) (node (node (lf 121506572230797) (lf 9060515904) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692867) (lf 1117002666804314164) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321375) (lf 891813890416492552) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 96767761383456) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 7674755353052736733222) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 7527091322972686172188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 981894675969933376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032777) (lf 909823891147931660) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 819740903148535836) (lf 107764488273988) (lf 1302673)) (node (lf 7449468971) (lf 837769590141796392) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1103466580496564236) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 114361557975060) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 136348502523956) (lf 12282224791) (lf 12282224791)) (node (lf 1414162721943142426) (lf 1116987273641459756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 630578720528236552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 720660608680460314) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 1008918473160097803) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 1035951066443415604) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 7674737322161552801800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 8560172043696106668064) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152083120300038) (lf 3457381) (lf 909831589742592042) (lf 9740205152083120300038)) (node (lf 1333122667058085924) (lf 1008892084880932892) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535388872717) (lf 1117012562409111616) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248810) (lf 8560172032700990390284) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957261) (lf 1116978477548142599) (lf 1071964476205285444) (lf 5435957261)) (node (lf 97318457409680) (lf 112155286831144) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 909809595953266710) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 111056580591636) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 1008906378532012043) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 9150593961442522431532) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733439131) (lf 7305586267904576503816) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293455) (lf 891809493577941018) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976808796176) (lf 119853479051275) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13490512067) (lf 981884780365217846) (lf 13490512067) (lf 13490512067)) (node (lf 1859779) (lf 747674506507747340) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 828755800930730020) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 891809494249029668) (lf 286725)) (node (lf 15100813471) (lf 123154362826848) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 900819987743703094) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280612) (lf 882782497342128140) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3375473) (lf 8191291210914331230250) (lf 1138699)) (node (lf 10994466657705893576714) (lf 8265042150715703230492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124496039062568972) (lf 136347495727168) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893029) (lf 8781559983183671934988) (lf 893029) (lf 893029))) (node (node (lf 9731940489) (lf 100064618266664) (lf 111063425810506) (lf 9731940489)) (node (lf 3959857203) (lf 126450682822696) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 909811794976522266) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 122052099637268) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 1035927978913873974) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 900819985864507444) (lf 105015844126878) (lf 105015844126878)) (node (lf 999920078253867210) (lf 855768600722751496) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 104465953931290) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3244363) (lf 8560199067492894195748) (lf 1138823)) (node (lf 11476983971) (lf 900805692213231644) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 918836583665762362) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608413863) (lf 855768600991186956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 909834888680128580) (lf 81000834017453136196747268)) (node (lf 1351104630041640972) (lf 8486511165991677591580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 8265123241897275113548) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 1044919782924828692) (lf 7449976937) (lf 7449976937))) (node (node (lf 10403111059) (lf 819749693805658123) (lf 936856480538820676) (lf 10403111059)) (node (lf 65424633159703) (lf 1035944469373550632) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 16443179184) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 7453250300183650320406) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 109960491499584) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 112155286831156) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 792727002032717832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 7453223284083444187168) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 936849888703545382) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 85766202359836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 8486457139288823463994) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755045) (lf 828753600296828940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3473791) (lf 127555160834136) (lf 253969)) (node (lf 130304007577741) (lf 100059182432296) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8486511200076538052698) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 104465013489684) (lf 811059) (lf 811059))) (node (node (lf 10256632915856606773254) (lf 109960223064116) (lf 8560289163674697580624) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1008900880973856812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 114361960931408) (lf 14966907031) (lf 14966907031)) (node (lf 3195139) (lf 909809594007109654) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853224602) (lf 136348502523968) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 55531042086981) (lf 1117004865827602484) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 882809989696618504) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 101165807894560) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3342687) (lf 8191291208715307974694) (lf 319495)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 112156897542208) (lf 14698520779) (lf 14698520779)) (node (lf 16644907238) (lf 909828289194442764) (lf 16644907238) (lf 16644907238))) (node (node (lf 1695883) (lf 85766202163211) (lf 936859785516154954) (lf 1695883)) (node (lf 16040468655) (lf 1008906378532012072) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1103509461450686476) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 12751405076) (lf 958565) (lf 958565))) (node (node (lf 101165808402568) (lf 837769595577647158) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015911276699) (lf 7822338316140471222316) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248956297288) (lf 104462731608072) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3293449) (lf 828753601236353050) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 981901276059746388) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 837769590544482358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013431976714698912) (lf 936823495189987336) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 8781559994178788212768) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3457347) (lf 1044931881579905060) (lf 155659)) (node (lf 15100813457) (lf 1117015860944044043) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 8043735279319965663286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 76971719688204) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3482023) (lf 108864000622662) (lf 614411)) (node (lf 102815948431523) (lf 8265060165114212745244) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323595) (lf 8265096218100487585864) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693613) (lf 1044912086343942156) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715081) (lf 119852807553035) (lf 999913479236993104) (lf 10805715081)) (node (lf 3959840803) (lf 1008916274136809512) (lf 3959840803) (lf 3959840803)) (node (lf 5704933443) (lf 1103489671583268896) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583272) (lf 792718206879088662) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 102814874558611) (lf 102263641604154) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475368992) (lf 1008906378532012084) (lf 21475368992) (lf 21475368992)) (node (lf 999919527894007962) (lf 7674539163777948139528) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 936853186433122330) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3440973) (lf 828755801064947750) (lf 1204363)) (node (lf 15235113123) (lf 1008892084880736284) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 102261292793914) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 8191048000041778364428) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 3219847) (lf 909835988191756358) (lf 112711552868493)) (node (lf 11068532857727317475340) (lf 9150620974244193681436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 1035940071327170636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479568) (lf 104464342319124) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 945853788618670227) (lf 954857684640038923) (lf 1044942872669519940) (lf 945853788618670227)) (node (lf 105015777091763) (lf 1117012562409111592) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308436063486623764) (lf 134705745100904) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1941725) (lf 96767090294806) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 116553870213131) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 6711410740) (lf 13624729795) (lf 13624729795)) (node (lf 6376087631) (lf 882802293115224072) (lf 6376087631) (lf 6376087631)) (node (lf 3211553) (lf 828753601639006240) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 1071957877524906022) (lf 4630683653)) (node (lf 11074289796) (lf 1008892084880834588) (lf 11074289796) (lf 11074289796)) (node (lf 1044949476249747592) (lf 9150566947541339553850) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274537) (lf 7231889365801174908940) (lf 7047274537) (lf 7047274537))) (node (node (lf 385035) (lf 9328656391) (lf 111063426596938) (lf 385035)) (node (lf 8707709976289488486564) (lf 112155286732840) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 1035951066443448416) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 12349472788) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856606773254) (lf 119852807651339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 819749696892747820) (lf 16711622839) (lf 16711622839)) (node (lf 122059885166742) (lf 1103509466014089296) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293443) (lf 1044917583902081046) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 109960223293512) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 1035944469373550644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 104462732165128) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 936853186835775520) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3490145) (lf 909823893161197610) (lf 1368199)) (node (lf 1035927981061849222) (lf 8264979100320919928860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 1008922871206674496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960227) (lf 909831587729326092) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433759) (lf 954848888546885643) (lf 1071971072872398928) (lf 1433759)) (node (lf 12819226791) (lf 900822184887795752) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 134703328296980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 936856480001851412) (lf 2007253) (lf 2007253))) (node (node (lf 101165808402568) (lf 918834388870463542) (lf 101165808402568) (lf 101165808402568)) (node (lf 855787295844221082) (lf 8043735273822407524396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 936823494652624904) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 855777398023864346) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 116554944118795) (lf 14966841503) (lf 14966841503)) (node (lf 56630151012419) (lf 8043618185729653817398) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859683) (lf 999873890375893000) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 8781587015776552484896) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 936849888569327652) (lf 548883)) (node (lf 2885984291) (lf 136347495727115) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 8265123229802647207990) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 792716007184711692) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3424627) (lf 122058140155998) (lf 1663115)) (node (lf 12550791339) (lf 8265096193911231774748) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 9150566955237920948296) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 909809593067159572) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 6711214091) (lf 127556100358232) (lf 14027071633)) (node (lf 12550824099) (lf 954875276826345512) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 134702523777060) (lf 14698586323) (lf 14698586323)) (node (lf 141303956185273) (lf 8191075027137100775446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073901723) (lf 954865384644313146) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 102258876825652) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 792723703497785352) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 8560172040397571784730) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3178833) (lf 891809494383247398) (lf 1597587)) (node (lf 55528088969251) (lf 774704901304713244) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 855771899526119436) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552966797) (lf 3441021) (lf 111062486286410) (lf 112711552966797)) (node (lf 97318390292621) (lf 900814488306286632) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 8486484175180238897236) (lf 5436465227) (lf 5436465227)) (node (lf 202317388120144) (lf 1044923081459761172) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 46732801187861) (lf 1035922479140667403) (lf 8560226107782356140102) (lf 46732801187861)) (node (lf 105015777091735) (lf 126450683117608) (lf 105015777091735) (lf 105015777091735)) (node (lf 134155184283858) (lf 111063023394890) (lf 134155184283858) (lf 134155184283858)) (node (lf 210014640652382) (lf 909831588400414742) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88521223397517) (lf 123151745286155) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 954873077803057204) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 96766150770696) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 101166882226208) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 7453367402570055188518) (lf 13221568645)) (node (lf 30239724216359) (lf 6863008536317934354460) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 1035930175722520634) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258153) (lf 101166882062348) (lf 7047258153) (lf 7047258153))) (node (node (lf 81605370723245044590002182) (lf 774704907143184412) (lf 127556101013608) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 6711312424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 1103490769484300296) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 114361021104148) (lf 2023635) (lf 2023635))) (node (node (lf 1302679) (lf 123154631229492) (lf 1302679) (lf 1302679)) (node (lf 172627285393450) (lf 1008900880973955116) (lf 172627285393450) (lf 172627285393450)) (node (lf 1108007568218308758) (lf 6272523563778688778248) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 1035947767908483124) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 882780299661443080) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440941) (lf 7674728328156437577760) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 909828291207708714) (lf 9740205138888510980100)) (node (lf 57727112241189) (lf 918820090991345692) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 1008926169741606976) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 7674728317161321299980) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 1008892084880637963) (lf 891820491110137924) (lf 1187857)) (node (lf 97318457409680) (lf 1035930175722176552) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 134705744510996) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 108857557303316) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 981884783385329718) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 8265123224305089069100) (lf 12685107357) (lf 12685107357)) (node (lf 1558295504352788506) (lf 5682272789415183171592) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 765696604954247194) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732817) (lf 1117009265149542484) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106405347334) (lf 9150422830154240180278) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892579) (lf 693631310173995020) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 792724804888477732) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1044939578161299492) (lf 1138821)) (node (lf 11208532131) (lf 774704900767809564) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1035927976699265078) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 6051225687487578062860) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217805837) (lf 3375481) (lf 111063426531402) (lf 42334217805837)) (node (lf 24741897609229) (lf 981870487385358364) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1117002666804543560) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 101165404733460) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 136348502523944) (lf 8560181070686570725444) (lf 1812111379)) (node (lf 1387172460461703188) (lf 1035940071326973992) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728707) (lf 101166210785318) (lf 1728707) (lf 1728707)) (node (lf 25502318700) (lf 792724803948953622) (lf 25502318700) (lf 25502318700))) (node (node (lf 8043618172539944263818) (lf 1035930175722176523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033746499) (lf 1008908577555300404) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 792724803009429512) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 8191291202118238208026) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3375445) (lf 104465954029606) (lf 872488965)) (node (lf 29139809902597) (lf 774704904525938716) (lf 29139809902597) (lf 29139809902597)) (node (lf 128106595147913) (lf 9150503897146556252218) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8560009903114404757516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 114361021169744) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 1008900880973791272) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1044925280483049492) (lf 974947) (lf 974947))) (node (node (lf 10182981059645553156114) (lf 100059182432267) (lf 8560226109981379395658) (lf 10182981059645553156114)) (node (lf 105015642841255) (lf 94562295382060) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005383) (lf 134705074077790) (lf 14967005383) (lf 14967005383)) (node (lf 17249018081) (lf 7674728322658879438870) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638221) (lf 6711410699) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412128323) (lf 954875276826345524) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070927) (lf 909828288926007304) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 1044931881311469600) (lf 3260711) (lf 3260711)))) (node (node (node (lf 882795696314450053) (lf 3162463) (lf 909818390100131878) (lf 882795696314450053)) (node (lf 88859811120682653817520134) (lf 7822239228152575868956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 109957874253888) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032745) (lf 96766419206156) (lf 8121032745) (lf 8121032745))) (node (node (lf 1433745) (lf 819740897712504843) (lf 1044942878038360132) (lf 1433745)) (node (lf 7449468967) (lf 100059853537320) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103469879031496716) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 12348751892) (lf 1728691) (lf 1728691))) (node (node (lf 10805764233) (lf 136347495333899) (lf 10805764233) (lf 10805764233)) (node (lf 105016045559987) (lf 7822320301741961707564) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769417) (lf 675614712372822024) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 8560009910810986151962) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 112156897542155) (lf 10805829783) (lf 10805829783)) (node (lf 954875284611965122) (lf 1117015860944044084) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 141302345490593) (lf 891787498916200456) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375413) (lf 7453376406470775062560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907717) (lf 3539301) (lf 999903582290165802) (lf 9731907717)) (node (lf 1333122667058069512) (lf 85768618377244) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 59928820162573) (lf 123152013983808) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723052202) (lf 7453376395475658784780) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731785) (lf 1116978477548142603) (lf 909835989131280454) (lf 2214731785)) (node (lf 11879694480) (lf 116553870213160) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322191048) (lf 1103509462121775126) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 114355115524116) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 1008906381418037302) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 1035922479141126188) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733373595) (lf 7453160220494521352200) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 909823892087455770) (lf 3457297) (lf 3457297))) (node (node (lf 10625756950164884652048) (lf 119856096378970) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127007083520195) (lf 100062269538358) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859747) (lf 765688905285664780) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21943e0825b002a001c91d476780c61d9c3c99258a59f018c0a652cd81ba03bc17f52cb853a0bda964c2c106014b1e3a5879aa48b006c06b92450e8d1f4643287d0a58b03cc2834815913a2052961c22105a520863ff8820a4c7498c06b52c1844209223bbc77701ad462606b84ef23121dd295fd2a507254af608582f6a57749f40fe52b980c603e40508077256f1d8c3b7522780de489a95ac1e725670b941c34285811a0a1294cc6e525314ac6361873aa55f230c3fac8b50fe91f3e44287cea55b0bbc1c352ab907a1ffc3b947718fa221943b852a981ee0bfa951c10b25454a9e17182fea5230c1c948526d8122042c160926ca54b228c40252a385820bea950c2e304d54a7e387929d8e3e228445a88b28f8b223c3e2522785c6489a94dc5090ba14a66379870ea47b48f43e652979186215645a8854a40f10ec28147f3a40e1fca451c8a511451df63be80d6908322d442052958dd60c1c18f5293860e0d62948c35924170e3490587f2a51f0c1c18e528d83ce0e2a945c64722cd4a2618683588f071e0c4578760a50f1b9418383590fe6230444f870ea50b134407a528389ba170a930c10724c14a0610f8248a4f31bac1839278a4ff0a1c3e5c0d7248a1f2a3e4c8ad0f911ef644e87bca4fb1ec43b1c89d0ec549ee0328148829f01940a75279863a47dc1ac527791821fca93ac6eb063a484c387476d915e1db28b5c6cb0e3e45ac44952738eba1cea938c6e524df1d7490b4877a2b221da918c6cb246221da936c05901714976046806704324974143926b8f7649a645787caa4cf019c92e526583a206a406b80a324c71dd4456876aa4c3024402980b8a4bf014c0e547798ef2035a40ec89d1039497610c825ca4b70e7c1fc525980ea00140a3525780aa467a92ac0970f1f132c07a474b913a1e3a0a7c0d70ef21d2c3c7814e8f1722b43c5524180ca4902929c065008603fc03a922d81ae48b43af525185de01bc19a826aa49f22143ce524d82c6154a91bc32507051ee691b87b8a497075c0a3524985de0d223a2c7450f160522923c8ad0f711e664578798903322b440c5245915e1dda921c7ad03fd067e049819ea483048491fc0d70ef248f63a5878f02911e463c888850f7d48ee0a3807524731e2c91bc8ad0ebd48d63d79233915e1e0a918c8c111251d463a887c084a71f0406b87510ef9092e125802304a5068e04981a2a45f086412d41a3824e068a916c8ad0ee948ae06f838aa45301bc1779227843e09aa912c8c7111b1ac43acc759111945fe172918aa2bf015c8bf48bf8e721d7645f875d116322c438f47f18126068a1c2c6f322bd0e0e1c280ef070514d6078838687af1bbc1eb859f0a691d6e3ad87f0a3ef47dc3f952238dde1c6a115c22904561b82910c6ed0cca1c6290fc1590691487605684b2a43705f40d75219913e1d7445f92178de61cea90ac4ed0b9d484e45087e1916a1f823abc8a30eae20141c65211822e08428ffc71f0ba647fc459520f8d821cea906d1b30075482e3ae88008eab21543aa88c324131bec39d52078eba20041c75205871e0cac901c8010fd723043f55201908247fe45a886aa3fb07e41c751fb8dde14542d085368fc71f8c1c78757100947e645f91f791821f7a8fac31f236b1c7c8da87e2a3b30e3c401875511664762388c6e50e2147ce12c8328912f225c3654843914a210a429c85311821e828f8c85b10e21fea8f7c8c110a547b63ab87ef065547ae3d291e9914a1f8a8f3c5a3015a08340e451e585d60a6a8f1c50d0a260f2400d8811115a1d0a8f0c6930b2a119c25451df8e6e1abc45f88c1110d47762e785099146229443644ff89fe038428451db8df60ca28ecc6890e3d475e111822106e547562a3853f025d46161d79184a3a7474c6f384171bbd474e8e48deb083637728e8c73f0cd9473e1ba8372a39b037407085c2a3971c0438e51c9885a10546f051c780e21c1420440018012001400084b9082a0fc40a491c5903e470e4428790a3831024312c61d0c4a1b828dfc1e30b8546f607380ed007546ee34391b98dce18348dbc71f10f646d645288b6a367088c11286e08a9f1c142a7807109a610228d8c7010e3146be26e80f4a35b166c25751ab8daa1b6c2a851a98dfe1c728d3c5a90ba5217e456885ea34b166c25951a381b603a410851a196ba0dd4619519f80d6111c042519d8d2e1cd28cdc5dd2333133c283519785fe46560778210a32719b433486ff0dc1464603581110109463e03584450109463608a82fca317045417f5189915a20da8c3c2e70d49461604b84d308dd15562aa86d70a9d176e2f185e10e69175e2ed85d70e69460e2a8854f0e0a46028bcc097075245e28c0c4cd00e210d41d38408a2ef13348bb517f80d6044c2218084a2fb078c2ee84cf0b8545ee03584cd087a10228bcc48b099611ba8bbc43d0a0d45d638f838d116622d440151738b460de439a51718b461cd28b7c57122db1c7c429916b918222c28b4c2270535459e372870f0c0e45964508879916a21e28b1c71f0fb2223c45c44fd89ea13f407a51618dca1bcc31e86410c861a648afc70f22bb1ce48adc89f22b3230445f5157825a06728aac6db0dae18f431b82f104d5454e37286f70e21146628c851b0075454634586b6a29f0c341ab42a98d160aa2386c6e50e19453627484ed1959) (ReplayFast.packedGroup 6 0x3741c442cb85960b2439a536783e605a29b2c6210d494d8e186835926c349dc458535fa6461d7a9aec32506a14d5e01c83e2a693041c029935720723dfc83780670432022c0b28fb91daa42dc0d3811f22be0214853843d009e14ac9a490aea6b7204c23883caa69b110c9a69080a6af041c0358091213e40e47bf906f216a019c16d808b26b205947dc8ed5216e07440819356a6b312ec9ac81ef21714d6625a84bd01ea0bcc85e5357834e17349aac82324854d4e295813ca6a30bcc352534fa4f64b1c0c1534d809e14ac09e91e3a3c61e029a5c32507014d261cb813d0f0e1d329a3c075007e399a991c219248e1f2412d932305114d160c0879d05114d0e8d98250a6830e9c204533f827604f4947850f0ea61f7a99ec39707e54cee05d81c504214ce61a980f307014cde25180bca66b1a54167533383ae048493d533190161c7a168c4db01e90b36168873105994cbe12482250d014cb63438870a6570bcc1c35329874e10dc1f2532780b2042416481bf017146de34987348c1746dc3055325853a092a991c32506a60e02984c49f2611417e217905ea6430e9c1f2523b842e010c143923b00e94c7e1a98382a6071a5416940498092085c3b8c0a10ee20a1a975c76f25d31d2c93d52d38d0e4b4696f871e87570eb41d586e0a57301d491c924aa50f1c5c1a8526585e60e2292ec041023e075c92dc07524a71d7c8f1c78b24f5474e3f587dea3971d7439b51c990de173a8e0c833113146c628683c10a59465e28381c50a051efe384834c869748bc3df91c324950d161a286d90695094e033825291831bdc94348bd81f6499245dc51123c522e603891c0916f074c929454f8a9e154245ac10125a522ce260925a915f022495c48ad8dda472a452c64323a5227608a91969137074c981489780e24baa44ac07125d105260e9814891270224968488f85b64972442c42f239101e6031807880eb018c03a407b80c601ea03bc06300ed01f6031807c8c131b9c304460b8dce182a0c0c08b0301096e033825a814b022405240a78112029a143c08d050d060e0458182830f022c0c343f580d20fd21f9c06907e5028604480a088b3023c22c43f180d20fc21fcc06907f10fde03483f6830b022c0c2425f80ce097a131c06704c50976033825c84c3019c130414b80ca052a0a6c0650299051e032814688af023c22b445b811e116a051c08901450c863758320863f1bac18f43238dd60c8a299c6e90a6514c637485308a5f1ba4297431d8dd60c72144c08d05111176047845c8e1f1b9438747138dca1c4a296c6e90a591836373860c8c0b1b9c30246078dce181a441c6ed23612206452889690fb229444047ef914a1fba43dc8a510f521c645a8892905b22d441647d5916a1f523d1c8b50f451d2644e8748909b22744264785913a1e12411c8ad11291d0e4568742901b22b4411480b901a202a3fec80d0ff91fa640687e88fbb20343ee47c7901a1f1a3d5c80d0f5521be438886e90b721c442d484590e22112419c87110651ea643887a8874b223c1d24105911e0412433c88f110520c6447883090cb223c43e475391821d4a3ffc7ff10cd21463ff8850907b1ffc41e48178ffe205a2fac8650be9213e442884e8f6722143d94747915e1d1a409c8af10251ede45787b68e3f22f438f489991761c7a449c8b30e3d21d645c871e901f22dc38f46cb91361b2a3bfc8990d951d4e44986ca8beb21d42fa43a5901e0e92082c77f0209006e3a9801a8e9f1d3c00d474d8e9a006a3a4c74900351d1e3a3801a8e871d0c00d52bb81fe018c95d522f80ce48ba925c12100ca492a98ac1d126294a8603792a0a51f1bac947531d8dfe4882911c7012445479604a91e4a3531bb48d4531b80ba463a8bbc11322ed466e08b919a88df025c23740c18122030205ec091017909ae037826a84e701bc139426f80de09ba136c06f04d909c603782708537025414d5169812a45a238cc6ed0e3114de3778536881301c420440bb812202ea05cc091017102fe04880be8a7b1bbc29e45398dde14e229dc6ef0a75021603580848e3b1bb438e471b8dda1c6a8abc09322ad0676049819c8337024c0cd41a1812606828c8c0552321495e0899256a6330bcc942531782c6433a95dd2bb00e94c56045811f034e0602989c5fd00751f6644787d8838b128c2ed41c3838a1ccc0e14eb19d6206a40d38e0a9d6338e40d58eb0a623092c80d530f82ca433a986c69709514c2e0b29076a47b0484032923ca6130e9c1f153078b861f3e28e858c8f3b1f3c3ce5305822e140a414c7ff10511e5e4568796a60704740a3530185aa4bfe08582fea5fb00dc1f352fb82320bfa97cc09303d24b9a97bc43d0aa54bd60ef80f4a5e700e41f352f182a204ba977c1570aa54bb620185528ef701ac02a808481af1dec06b52eb887e0212974c119099a03d2973c11925cb133c07a4787910a1e1a971c8190ebd4b8644892df901a202c1c952dd88e2140a917c2db245d4b6e08c92d8904b22bc41252d9812a0b8407a477580c6035c3ba88ad0ebe01e400382528013018c03b800907e14b5e08592d580de0b8c07a52d3884a13ba968c03f0149496607082fea4771d8c3e6414980c6052244ac77501ad094e129825c8f8322d444a86ca8ecf018c13a804300e91d1603180770e8a1d7a00ac0630ece)) (q (ReplayFast.packedGroup 6 0xb941df8d23035234de3b884e5853a0be2270c4e509c24022691c119022a03841728fe51fc612f425c8fe726ca3f7a1dfc2e51c863a0c17c84bd26f63a1a151c5e31a460a8a1a5c4bb10450a8e10c82db077e0a1c1a58e671f8a3ee41518d3722e9348e2f1834b05ca0b6c0f087bda6461d7c9a3434b84320b6c1df8287053a0a241a982e51b960bdc06e932307021d7c1928075069600fc70c46cb80da07ac07a45e385ca4bfa1f6d37d202901260248f8c85073e642178f9a8093061409281fd0506042c08a8e6f1f9a06a410c82db0ee20a74024931086ab00fc212847d00ee0a8695b80a285070614092828304ea0b6c10c81fd054239bc77181ab1a461dc2150c5e320350a0e0c2812503fa0a0c0a2835505410e9602e83e686ab350c16d8219011a019c771811f008201d43af8761248e1f243a19233245e499c14485f30dfa0d540ba813d0a1e1b2c3ad832a854304940c282db0432023403382a1077e0a241aa8d431cde00fc03a875f0ec2491c411876d246648bc93386fd1dc61e5c1d243bf85b6023403387cd24d21d8c3de877700ea01f493384b5008a00fc20583ed0c1e39d49a08e7e854307f4092818505060efc7e68d4305423b8a6adc6930d010fbe901838c85430b6c10c808d00ce047c02081a700ea4d143af87610eca0d543cb92470e8648cc3d98183245e499c2f981ff0a221bf4150933e877f024403682db0432023403381df1dc6047c02080750ebe491c411874324ce12d41f780f521fe0b9c8858547099244221d2c11f03561d0c0c180a3027a17cc1f78511077e0e92141cf37050604849b5901b1a864b24737925b1dc5061609281fd030a356c6c68d9582224ce26adc2db04324ce406e8111021604546ad8d95035207447b48d7f1b7e372c6b68353023e4d127b4c1d105ca0b6c10c8121268a0d4c1c34ec38f16490a6e5c1eb05ca0cdc1c04da3870e0e241bb9376830b07f40c281111b9506160c28f8c8bc70b0412541858bc6372c09281fd262e3cdc16d8219030a48f41438d23853a0c022f1d30f1b95138e03692f48507075c79b418583a23f32092c1fd1a463da481893491b4645fc724803f01f2414c1728ec30bc63ec40e884e305ba418c17f80e10232417482b8077115e1d7c3b282a305061e5c3d98181030a07fc09285cb22dd415e2058431084a1064830905720b60e9c310840889c707f47b493491b4645fc72485e31f62074476180f9007e018c045933b0232417482f80770ebe1d843b288230eda1ecc05184e303fd4e0e23880a2a6774cec0fe4ec383563b0a9c0c5dd042145fe0fe810b2675178e0fe917f20a5169e085889d0602178c2f082c5058e1cd2150c063104648ec2d382a122dd4dfe2cf8734a6fb0b949515349a69207f29bdc2e5058646ba9bcc38926ef0c441b9534982224cee829933985ca0bfa98cc2e503de4b9a95dc1ef1da946be35290bb8bee1a0285bc51507ad42462e684eea0df0e5c1f841fd83fa424281cc1eb00da4c62804c1ff01461ebe3b687ae9f7300fc0d492ba8eff13749a843a5874a1dfa76ac2f3235d39763c2876e911f17dc31e4745a46604f2130c79104c107f644790391efe41bc72e82db04321d147dc81a901f6012480481fd1b664c943b84d298f2e060a0fece5d20720b6c7bf8fb9035203ec0248ed5008e40e416d81d10432047c9a2835503fa1e2c93d81631e55012614f80488e8b41bc7bf8e5d02ca36cc76a82db043206ac08f803f01f2022c0338d2924b609e485d81611e5642dc0eb92e90ede1de405184b508e21d1485a81172672140a3a2c42f0e891dc601f80f90ee1496e0d5811f007e03e410c808b05b6019c03a875f0ec2491c3e48743246648bc933828705121bf42f9829f06aa4cfa8cfc30706ad42f623e80a2a173044c8cf50af8b3e14da853c03f00e934ae3c59332911f427c048934920723dfc8378db300ce086416d808b1a563ee40e880ff267642d4086888f04ea09e480490bb214e496c795806d03d63b5408f81a7268a0d540fe8823096a03d417990bd0992131c85c8547215d429e02c8045214e127c22083e326eb00e4127525b824203fc0e887450116074409093392012496c85b41fd8f021eb409d81fd26e70c749acc7e12613200c1c6525b8852107485390af00b24c22447c10d01fe074404582db0432019c048888f00ea1d7c3b08797248e1f244119233245e499c14484b5061a1bf492d8f2b065601b40f587ed01ea3b5442a82f3023e069c09e90bd0e86060c28784c90ae1496e090925a911f043416d821900ce00f402290a7093e02f414e8287111e1f34934860f0ec61ddc8c0807d07da42ba99dc0ff03a23b5402081a726da01dc3b287b3216e494e2e681fe9a573dfc045906f05b608640338d2b03c204240b08f2b1daa075c090804126b2494c13a8279201242ec02c9327267606949a283532672465c07984cd09a20e0485790bd064a185c9b8d27b0f22098a99cc43b088242bc85383970e9b49ec8e1874ca4a7022c0eb935902420b6c10c834b064a4ce4929807aa6730784695840b26e206940df93452672465a9b8d37300b64dc29b9c1090176127c9b8d0b70852429a9b7c4cd0a01465e0849196a6b3042416d8067012242d4080936f00ee1d7c4119359097201c4857536fa16a4db621790b6a6d7494c3b3536981be) (q (ReplayFast.packedGroup 6 0x49dc68481931f313dce044808d0d160ab43ee8fb50e3d3426045808f011a342423386930b1a162c7b986db0cf60bb426e86a49a131714045808f0112278434484eb090a20cc44c8d091a0e132c7f1c10d0a093a161d784089cf31a5439a45339f3614ca4eac83112b60fa6375887487bf0f7c01283e8890739e44ea90ff13e2120c505855901123a1441a84ed1d12122c27f4e859cf2275487f89f10906282c2ac808f1d0a278427384ff227939e64ea90ff13e239e41e28a129cf3275487f89f10906282c2ac808f0112448c73c84ed224e124427f4f8d90ea1d6435b4e85811e0224742849f09da44f2764c10d017920d602d849507520f82417c3050fd20c72241c9d521fe27c4241891d143a1bb439f8ec90e6a20bc7f1808b011242041bc905a905f247450e873f13aa43fc4f884830dda023c045882f1d0e28047648735106a3e344f04f9b908a22627c6c7010a3a16d4272854d08c6117c20448358906247450e873f0116023c04483c1090e20ac41a92770f563e3447d85b5036207cc2f44ec993aa43fc4f88483011e022c4178e871402247450e873f0d2616d427285e50bd2132c982482fa1fe27c424186e910b6247450e873f105e1a1444c482f90ba1ff442c87d910b63e6a241c483141640c42cd85910b3a215c4f08a0111f6210c1e0850d1d9214c2241c08b011e02242ac92151d0e414c50088fb0b2a278427383c1090620bc4218ec90a654856047808910b220c490a8a010b2a278427383c10905485642a886b0ab216a490a50ff8116023c044934914024bd42cf859913c2282c273925d10b220c487f535f9062121a9a6c5a90ba14d262c985170a6d24769a488a112394d2650986870dca21c29a3c84110f21814362852ca6770f1c2434fb18a2e14ea7c6cf8d1f614cde044808d05594c96344880ea6471a2479b53178116022476481b2a6271c242ab53118e120d1a987c5150a712476379891d0e1d4c2e182832aa5eb145429b52cb8fee47a494a52c98e1205641a352a98526473a7c6c08b011a3e3294ec59508ce161a946c7a91131498e38481590aa149762d48574a4b721144548710a487215c91dc8430a5d48be3798710a31f0bac1c3517f91421c42885c86b10da2104451852f0d821c42884c4eb21ff1a2424250858d7e1812841c19320bb14742c44f9b9fca02240468f9b0e6a4174840c08b011a0dd47cc506386ea1cd2830c20d040a03d282fc089011a0de482ec2ad126d416e3fd895b11f61ea482bc1370365247632f891ca063022c04785910b3240c2829c08b011e16842cb903194023a1c4f850158d1227827ffd2770f413f9e149867c9fcb1a1c5094fe38d1624da7efc85b0aed3f16458830724ee0d727dcc8991f6b1bac4ad4fb186ee267a7d3c29306d93e6e37188989f33267c7c6c95b1ed30c1c1ae4f37811e022479b4f63a53a1c4279bc4eb09093c9e045808903f206c278dceb110ad3b2609b895a9d63228c3884e878a1a15da741c2eb06d24a3273fc08f0986208a73ac091021203d2733c5950b19390e02d80ba9c73045c9c04e198eda206a6e5d2e300f136fe0f1811725c922ce03288b3238a051a6c6c04700ca03ec6c6889b1b531e2c3b54d8d835a02826a2c5f70cf5350e2ce81cc9a6f4b8c03b4d239f1a3b8c0d58e6e8fa33a1c30b8e7e8f7b014c05d47af8b7e14742c3477183ca049c0cd462f8d2e12c22f5c58122ad179e2f587250bcd18a605087af03fd178e08885a780ae463a272c51d0b2216d42c344e18336067c096858687db046417d43b18bfe4c4a0fec6290c5e1b820c2c5a10e6904961d983b10dc101260fe8049024a06146d4810121060efc83e43558f7209720c2c1250092031c07b81851f6a03ec0818e5121063ed47b98ec9023e069c83b805302c60214793934d2109061698581258092061407c810103fa049474183bf1cdd049602481fd024a0d521dfc2e525f50d56024818501fe3f34024818503fa04048828d4501ee0d542d380b106010d566a280f7039e169c163c1bf0bb60bfc18080f3016e141212bc4cd0811073e1639336824b0b949544049824a07f402481cf07da095c83b42bf85ca4632151c50d0ae1095e764825709c23c9a12bc4e504ea3ffc17292a31ca24bec8418f7303560d54840805d0546022c03381d724960c9412b82bf1f6a4c941df42bf85ca04540f082f707020afc8eb824e89cb3b247b984e124ba3c9a270c2e503d60cdc1c443ed809241f21dfc03f115e02842709262854700fc3c6876d264a0282141c2150ece1ee412d41cf809207f46d4811105fe0444173867f0d2a0c02024c12503fa086416d818500920b940e782a31c5200fc97d828300ee1d7c3e484e48547073c17282a304ea4a8c7b142a3839e042c17292a31ec60b9416d92cb2475073e17282a303a2073c8c58fc4839f0a8c0e881d7039e09d41df82e505b608641f68e391d6234da1f6c2a303a2075c0e78275077e0b9408a82f7053a058410c82db1c321dc40d58e96877f0efc1f641cf8fa2178c15181cf05ca0b6c3de47d18bc60a8c1f681cf05ca0b6c9af87668bc70a8c0eb81d1039e0b9416d93230ebe1d9c03a803f0082382c1dfc2e525463c6c0b08fa685470b6c10c80670bc60a8c13a8279077d1df621b8408877f0efc172808d0efa1f44272c4e5050d0efe99c811901c2) (ReplayFast.packedGroup 6 0x3619281651af63a5c006905305ca3612006c16502c21b7c36c85510aa640c419281e124ca35ec165809919f61b7426c80711e663cc474b800d0606075c090927b0f1a49a43cc8f650136001c0238d631aea35b416e8455013a0a1a04dc1e109b201c4799832524ca026c1938d6d1f720d4c1c0804985de0122193c1d7024249ec3c692330eda209419284551f7206ac09e83530146029c374838101920bbc1728da71b3e0a7c193845907464cfa22ac1d7024249ec3c6882524d2358c6ba82dd0986116400c82891aca0d4c17283808137078426c80711e6611c404d8d6d08ee11e46b78d690bba10d4280409b8242075c7dc835307020b6417782e51b4e49ec3c692690112026c80a84551b65026e04d8d9f08b70864143400d83c213640388f331afe357c6c18d791aee011c0d5800d22fa3602006c4c305ba03f423b80a30ed61f24406845908b6003400c8e7f02fe0a2274bc6dd0db21b7c0b08553064a07842a8926509b201c48188f331af60b2c04c8cfb1e6200fc07c8ecd1e163c3c74b84771d3601dc21793391e5d3a5e01f8f2b1d2e3d1c17281ab085e3dea74dc769107a1d843b680f9007e028c0d281ab04223a6474d85c5085e12f42774f0f864a40c41658ecd03c21b7c36c81610aa235ec04c8cfb07120584172917d1e593c2e0b08d7b20a60b947874ecd859603e401f81e10db21b7c0b085530aa240c41928d7b1d9a3c2c7b68477096e414c172905b0ec21da43b6883d0146069410885c51efe13ba82dc0771eff10bc7c14f6d9d9a1b740f0926509b201c47998d7b013233ec7988f6d07113dee17b829d115d3db61728f7e9e170c9436f86d902c215442a9903105963b340f084d91af6026467d8f0b03c238e41c482e51f013c2e10585c29dfb21bc44c4cfb83c216d467d838306ee0842766c0f9007e018c04481e109b201c479992650dba075c090927b0f1a470c3cc876d0eca3d9403b856b08163cc47b68ecd07120b6417280d7216a130c8624ecd807e03e409081d724f6470c3b280770f1a1db4044842f1d9a3ee40d5835301460e0423b82e526d93b3677e8ecd1e160b741af4f6d81f200fc71c85dd0a0206949c1435f820212dc80a42cb864a078436f86d902c21544932855309b201c48188f330dba0d7c16581d7024249ec3c687991eca15ac79886829ecb4c7c0c34f61809e4d4a799c09505d603d2798d1851c2f1a4c33e4743820210bc03b435f864a1b7c36c81610aa240c42a98165246e0c5c1af82ef04d50d7e91b83251af60d7c71182e50e8533ee2da82110b2e072a1afc31706320d7c1b2835303c235ec03884d9012239d41728cfb210200f402d8e169e4b10a478fc52b0ac1385e03884d91cea0b647b68d851eca3e0c7bd8f61043210a413a905b00f51e0e214852b0f0601da6bdc36707051d0e192905285970c940f086df0db205842a8855300e2136489182cb1c2e17ce1728388859740c436c86df02c2154c038855109b205940f083251cea0bbc17282eb1e3e35ec79780410e860b2c2f981011e5a38e40d281b71e1e047c7928f3100b63ca4214852b00f61e0e3c1813c9e63078471c81bf036e177425182cf1d92124482f44a389461412792c1e11c7206dc67dd32700b21b4c36f86d9236602440f0838306324202165c6d90da61b7c13c82751e623c648d9805904924a1c16545f382c2059436c86df0aa601c40f0855109b239d41728d7b00820c949328f3305d63c941778f1f05b20244818830307060d7c1b38319062e3c3c840811f00b217cc13a8f188e8717640e082108be7023410c806719f601d43af92470e86499c1ca85f30c1e1bf4309840906563cc43f684370f820e6c794512383c23a4c6fa82e51ce943fe09587f0a10301c426c86d300760ebc82f820b0bbe176405c919d0175417e10881c1260d416e3af87c90511414e0f08388a063078419280df07114056032923e9fcb08641424fb9823a06ac0c0c1d725d21e6c0c04fb580ba00ea7b9c5f90e0e1b82742c0f301c209b401180849a13134c7424a1d86d24792180c10b01790be618080df05f1284e8f488049417454c500d15b0e7527c62d180b7039927864f08adb0cae2f8a4f0c65f0ca62b5a4adc69b0c9e1ac249bc5f10c0d247643788c891f716742f444838b3214ea1ebc91d143a24dc1eb873f12b6282a1ebc93713c21ea404483d711f6022c0d881f310b6120c4ad8a0b206217b427b901493c324dc42d88330f520f5c47d808b011e02240d881f30906256c50590310bda137c27b848513c1256e3d4808b10b6023c4ad925d13e24d24500495b87ae4c5c47d49379fca3ee21ebc3d714261a147dc43d794261a144ad8a0b0b3a120c49b8a010116023c044883310b63a1c4f8851507ae14ec4f083b9090d284e509891d143a1a1c373895b1416167439f86ed0e6a21d43ec905e92b7023c0458937140249748f7895b0dd6284c4eac6871161271638f87fd06b524de49b89c4933f0bac1c44937811602341bc8377126e256c4cf830706ba1fe43ec868b20bd27162cb891d143a1bb4045808d13aa1cd468489c5039607340c981f3133e1fcc1ad439190060e424eac9d51ee53e6637488749ee71a1404780890d26284c4f08487078e4d244f849d58d0a2752684c597123a2874045808d0e7e282c7b98937016e27843448f371056)))) (q (q (ReplayFast.packedGroup 6 0xc729e8c0ed01d201c403693d0a7ab1c049e9c07100da14542a953d18aa64f3e28e85c2a79b204c1e453cb99f603b4074807100da170c380851d0aa547268e4873aa7931a6c39b51c9a39223229e3d209278b0e349e1c80b119527c61bc89f0a783165c0c981c6a77f1f8418f53bd823a40529ddc0eb01b60bfa9dcc8d325294ede13a9000a76b0074015824ea76703b406d850680131d9440f841900114ec633b86790c6d4ebe8bd870902494eb6901838ea7570dd41b753a98b2e07329d3c397081e0fc29d2c21505be09729d1d1bd08114e8626d840885730ba415c82faa73f12549cec3a908dd4e6e08f81ab030516062c087f0a73308ac135517186ee45c29cbc56f030d0ede28f83b70dc14e562c19184a7270b6c13153918b2a117c3d7534f83ae04840d3934ea71f041c042538d8bca33ec27e538b86f2350a9c4c5f70d861b046a2867d08a60a042b891f106ad4e1e45088790c094e162b9885390a606c29c1c51527031c24370537d8d8e0c829bdc7090aa1235e36086c311ad4dde0f08f32a6db222435b536b88ce12c29b2c691013e122643a883109114d4e2d48570a67f0de434b80b705a54bf601092fca6631a3c11e82b08183016c06050bb812e025485d497b8dd625ea997cda12082104c821532790f6222a98fc4030c794c5e491865714314c16375880f23d20c721aac35500f14bb611e860ca5d317c4373916aa50f025c04985970b1548fe018826a9dfb3bf42e8523ba2b21ce291bc5a3095d48563528682a40b1a6439c4ead90e222843894e9f9d5a3a7c0d48e02a33b0c7c3f488ab0e2144b6048801f012a00c48ce4fcd8122025471b82cc9cb321943f24a11860a0c7a502c70525d927962cc92f493973aa40d48dfa870b1b941c249198cbe194c48c498d853e39624bdd1b5251d250645087e1251d24ee32f870e91c3195c30348db8a1a14ba46bc52f063e234e3f48846919f145c2c64475828a0caa196c32d12762504071814501ca036404880950702233c1868475240a234c46d86fb06561fb43f0831d046608ec46b858f85fe0b3223ac8e112f6272c480830d01c6036404b8093225a1ff41ac817d140a14742728e67131a163c1088a1113ca230c46485a503f221c443785d308ea3f32896c0931196263450289a782fa3e1a4c6c097012614742c785a5241125ee375896091c3039c0728097012a44b48ad48cf81c60364470898d240a456c392873f134e0844467897aa40b05844bf51ed90ea1d64357519d849e0b52446c88d10e9414e43a88650c090cb6196872f1edf025407380e5012e448a757c0e501b20bfa71bc01f0062093a359c8750eb21aca4bfc091012625ae4789052919f024c470896b12fe05f40fc8f588beb17d43a7432d934e0cb44674d238dee467247acee7035639ca478ce3d1d5e06ac71b48cf928224ec47a897b0dee0c340a280e501c602441c089b513ee0cac71e83590fea1fb2196c0e325ea24ec4a080e50122024c1c0832d11c205f47508e27035a3d640b08f86865b47b40a288f102fa1bdc18680970122021c04a80931a460d647508f6f1c4e1fdc3fd8047035a1fbc42d89f71eb20cb44d888cf02be0b6c286855d1b0e15cc07c8077098216c491648f18dee0c343728097012a23c4286832b0fda1f0443885ef0d0a1a028f6c6f7061a05148ce51e5a3da2312829d0531eb1474e3448898a0b71fa482d519d86561c443adc75b115541d618391f4937316a42b949a7812e024c3e7496d807e01dc95b8892927725040a28091012641d449d89a712da1c9439381ca934f038c072838092e717bc340496f8dee0c3418f91d3065525b686991fb12da269c4dc896f12e6156c4bf49b99362156c4dc49a78122024c2ce820b039125b686991fb0e6625b44b789b10ab615744dc89a7041617b42f484f70b4a46744d5496f8122024c4fb81f3038525b639991fb12e6156c2ae897f12da082c2f685e909ee16944b7919d8d1249c24fbc6f7061a481249dc0e320ea03944fb87310e4e0de41c0893aa0eb02440498161038524ee04b8091003e02548ad893b20ea399414f932f202127de07191fb01ca025c0488093233a07cc0b0838103961c942d1915b13ca27dc4e586e91cca433c1c7847b266146760488093038545f634c867ea2b71c0438d513d835a069c715512d8e46448e8d7867ea18b220446250b58eb221d2840d23b101d417e7cd852c928325044c9505b91561c3a829cea1035a389a71ec1a7035238124b3c1ab1c7925064b3814512820c1437d903187de0caa7dcc2e9044e09b27bfc2e31ec93dee02d80bc961b2c9458b83c316190a9637587e110e20a94191422d845a08bc3704f6d90aa21ac2e84f65843e09b27a3cec906f202ea795c1190a091df61d3877c9e1f04048054f0b9e16171c2e68fda9e1744b42e58fd89d9b042c15b80bc9d37079c1b4819a9d2f1be439c4e7f822a372e0f080f49b6704546d3c1e301e9361617082fa9b0713342814d8185c20acc110829a9aff1a1c49b4d7b8a1a15ca6bcc6530c1a45943874d778a3e15141d986e099f701b467d4d759e6603d404983729adb11dc2398e069acb0e7c25f841d1a6f34dc1f84d638d061a4c2374d5f90a21da267dc0710aa91dae08b81091c19115625c84191b960fda193c03f059711dc051409d8ade115a04dc63304e5) (ReplayFast.packedGroup 6 0x4a0602a928087eb0e5c1fa5393821a02fa7aec4dd03de170a4b3c219272523d647a8f9081db03b44b38f5ca87f166429b543d823204542f354378caa50da6b4c6550c9a19746694b139ad2192c32f8b129ad32c543278ca0914b35a4452543b82220bfa442cd691bd622146f854019776324409b8a889ad350046b45439a86e327c32f8b10a86f198432e8b3896170f1c1e28b0aa86b4c9c3584581825a160276ac06b020e3b52a19c053088e4e3a3dec1070f7928e651c8a3f078e28ea960c2b3258150c628b8588a85f17ec01d542d8c424e82a12c12d0b0a1fc2a01c051084618041e553f789aa4fda9fdc6930bfa119433d53f3a7e64fec51b8241147d4fee11d823d14a14fce50f8a31048a28829f8c7050c6d4ed60f58388a7670a4c16753878d361ce446287ef10fa0ca4363861aa58f1b5436786db04560b8c1364187a58e061a975c05b0171478e3468604a3471bd42f893870e1d37b62f886471bda1c3a8cbc5a3039946362cf853aa27306dc05d50b3836e0672858c50d0a59427602394249cb71eec12e4e2d8eae1c4a6d8c75104b935f6023811d1b6135660e6819c93d7160c0ce44a1904a1162016c4a1005a107420c89eb277642fa4f5c06d00d635f40b440ed835a069c71640e980da01c42aa80ed01d242c2016c4a100d6427420a840f1ab2375472d840b01da03a4038806d005a00742aa89eb07c242c69a485c29cb7102c250909d081e10540358d591cb637526acd09d1b36356420580ed01b614044f5d3f5279627ac2ac855d14194276036806b02d2102c03584a11afa379c2068dd7213a396e9fd8e5aa13b12846be93f3280540de1c985d510de20227bec6d70dbe0d3272dd2f5227136c60e992eb0949364e0e98cd7823a49ea4cbc1db24f518fe95287128943366c250863f081603b406d8071005a00749dd8cd7216610bc8588db100e2364c72d80f900de40dc23889970ec21d9c9da9006932f03e4038804100521db405180a5276a06940d590071efa0a7c4cb506d891645e47a3d34907c136c628089e507c1364e9d980ed01b600748cb849f1e8d362e0ed814699af366c250807119ae35f69f88d598bba33ea66bccd7085e10a488d4cd7a23a109489a4a1b837e1cd24f9c6870e3d279e2ca84ae932f427474d906c894301c4035863f0942377a252c1ad094923b604682190e8d129607d80a289431284293807100d614ac50d8dd0894301ac038806d01d200a44f98d931ab212846c5819d036e05a2250c06b00e227cc6c98d5919ae036c00e8d7d017602e46cd88ed09421a5c038806d0aaa4fd44f3817d132e0dd439a85df23451286038806b094212946ee84211ba123b69fa88ec9b3701ac03681689afb01ac038806d1afa04740eb927b0f1a48cc6c98d59034a04f40268d9b00d601c407592a31b61364e035807100da35f408e8d931b16075c8f1942a9b27011c035807100da35f408e80eb01d200a40ce81a5027a1e043c2878b0ede49ec06381d30142364c14e918d1b6127ce038806d269215542da93cb13d727ac2af89f2a857011c0d5813ca85304f4a13c7850f354fee016801d0b324feaa12c1ad2011508e02380fb1cb95086038806f0e0a18f2a0fc325029950762d987ff0f29506e3ff85b28c331a6c30c54198d363a5aa0bc0e900521fc41bb819ca82b1fa419154138dbe1b642ab463f8c7e169467d54118e1e484c18f540f904640543af800500e9503620d84271ba1502e20c90e8a81310bc870540380e201aca0088a5280610546f55407a80e4474219911ea80f10a4215913aa80b104c20f841d225d500620e9400a80701c403588a51be1500620c841f2285094e10c8252a7ff3964306526785b6499a141c275050528065009298a7fb486494c53fb8b360f826f0cde1081e376a9fcc51509054f4e82d8a10a76700b400e86ef07c93c1e13a90169df3102c3364ef78b3e14f26f7c6c3063d35ce4508d6b8fc228426b4cd69085e10c489d4d69a26a10cc89b4a1b881644e231fc63f00e201ac6b58a1b1dea10bc77b4a1b80e218fc77c8d6927e118fe50d863f081635cc9d984191bde4ed475e4def80de3b1413a89109ae7102c50d8413083a106478389e51ad244e47774d6980d601b42ee8168943701ac6b98a1b081600b400e93b31ade35a420a8def07c9286e036806b143605a26f6c753113d286e2ee8d71082a35ba31fc5c50c7e13b420580ed01b601c40358a1b0a0e377250dc63f081603b406d85071435369636d86d50aa5286e27693cb01da03ac037806b1b4a379c2af93d31436185c3528deca7ef160c2e148bd811622f29e9c55f0ab227cc38293d28c7f13b420580ed01b64fcc31f841f0a0e3c0a31fc4ed081603b406d807127ed18ee31f86d50c754fde2838ef4a7eb167c97a53f388164f2c33651dda3ba1c4a9f8c40b276539760d68e5c9bdf03b4036806b1bde05a49a491bea7df1bcc39b53ed88ce19ea9f5c697016e12ca920c1d724814fa645093e78fc20c729f2c241251d4f8e122868f0c1939760518e5d02794f061bb93c0a5db204c3b04eed8d1e4bb26b4c0711ad210642128eec9ad301c40358d6b081a35a29f0c75f10320fc270cce19014544e6016801d07c937be038806b1bde106489c4f9b8a5a1a1c7cd53df860a4dca9eec07100da154a9edc2751b6d4f666bf93d79cb2)) (q (ReplayFast.packedGroup 6 0xdc27e9d567221e17347e955678b92171c7e755658b9642faab1cfd1221a172c88a5561862e0c6401d555f812602440e5435f811e0d7aaaec209039a041c0b451f58dd647d2aadc13d246a07faa31d4630ae55566285853aaaaf4f1439c555584760c72aa9c5a10a7955469e294c8aa9f05cc2bb54f1826e51b29f3c13728294f8e11d950aa7af1bdca7851678de64a648b388a10d8e4f9a6bcc2450ca61a2c6bc93e30d864f5aaa6c5a924e5552e0fc85d0aa931bac9465547848a090455f55458e0e17ec3705543848a0904562554184822b0a7b1c6e51ec5106e21684270836446aa9fc6dd06d94a6e94d8710aa7b0c449c1553b84762cc2a9cc23d15a954de188837d06d954d62c9851700ba14eaa99c6ed06221c0c37055318dd621c2a97c7570e1d533ea67854caa5b1a3c438552b84824f7aa94c24504822ad2a93c3b50a99549639984b2a43b168c90e552380ba0f92a90c1f30bcd547e286905ea2ff0c143e0917ea68f0f1c9a3551d8ab630729bcc19d26f20dc2a8dc23b16494a2e2f886f5251554661208abaaa2f1bcca7855158622544e3838348a7d31614370505f8dd2417a8a9d3e922a55446191831f0d921b0c29886010e1d543e0f98392aa1b1c14201854ca9eb1bd4a7a550b860a0c724f6c59706ee27b2a0ad4150e3d20be417871eaa13156ca83c137295d541602c80baaa0707e496855018ab652be46b94aea9ff202c8fe54fd913246d418f884529f71b2429854f984660c72a7bc17320b953d6323870ea9e7518c29854f18dd63d8aa77c137210153b62248057089d53ae96f88caa6f306749bc54e983ba07841b854e786220dfc1b654e58de61be466954e386da079c0ce53e9860a4fa2a70c0b505a5537e38286e0a9bb4a5418f830517e5536e07883889d631bcc75854d98dca1b9c5f149d7805a275a4d2c02d134952060fc9480a9af0baca6ac1e7070d534e0b98f68a90f1a1ca4344f989f203d2a68c6ed0e7e1cd2a67c6db0c6d533695f8710a99705642aa54c98df61ce2a63c20301e953160b981caa987045c0e454c190b6232439b54bf8e0a1532a4cc7050c8141d63759074a4274a5490992989e371bcc2ad8f1b293152f632593c928a7514c46254bb8a4200eaa5cc6db0daa1532a5bca1123f21ce2a5ac1e52967049c0ce54b18c861c4aa57c7110a5f22843f088410a5d52b608b8506a9574fa438954a98ca61ac26f7c871101e22848f48def0e1d529e2f886450d0e414aa52c1370645528e8b69498a7931be49e454a18e021532a4fc37f068d527637f8636a93747a419154998a1a4d4aa4bc1372921525601d8319114b14843704885914a2212978c6db25e1524e0ad8521025d52460fc948f8fc62842952c393254a1c3a434d1ef10d15236012824e8a13142438951f79ed247dc9475219a4321c42a45c4f70bc952263328638a90f194c756548580ba12caa41c3d9096535ce6b99152a9034afc8a9547f8dca1ba45e8547d83ba03d2a3dc05d05ad51e643888a12531251e0168946a8ef194c54554758ab2156c54554738ab2156c64f54718e021b82a37c2e105fd51b60fc81aea8d7156409b81f91d6951a621d86410ccd519e0ee8210a8cb0884127452f8a5e518e364831ea8c31bcc7b1545f8ab2156c5de53d98c8a4f62505c6fb141518a607d8628a89b013ca2651a38c8e468a84ec0fb2139186637c861880130404004498d931a400aa2ec51d24c5516e07f81fe88ab040422a48b383b622ca3ebc6870fad50ae08a82109dab024476a53b38d2a4ecaa03c11f285523b603388eca80b5014a03539783b24e5a9b5c59526d54e0e37793828947043425148fb841623ea85ec0fd217939fe1728e7e830304840c048af807e22ba79bc5971e6d4b0602e92c0a7ef07a49fb49eb83d227aaa2bc9e501d1129602384a4a7d7168c9f54d7f8c8a35fa04dc2f101354b1e0f79264a107165c8414e3983c638e20e7c10d039d226e032889a912f044444b489381f2224a2c0c1e90b01187e30f92c6a71f1cfc8ad533780a64e3a2f5c1e90bd545a617491689e6f064c2c549ed8326162436f8372926f022c0468f6891231374241c2ed01e90aae15589370d2a169444886eb0d0a022c047808928b64cdca2b8875116220c48f78f37090e15d44f683b9078e24c4241892ea8b71bac3429162926f0aac44886eb0d0a023c044945b10ea24dc4f6872f0e46137c2f2545b91221a14a2ccf3710620fa2157c245055d515e34a893493db22443978685011e022404686951266282412282af0fa61f6c8f78833090e0ee41e389ed0a765156045808f0a16145c2bb89f89293087c135493790621212448c8910d26277a448c9370d2a224249bc685011a022412282af11c31f74375871e91231a4c49647d784822382155c7230d0a2414155895f0d2a1a4c448892512b2252c3eb823d0cae21ec49b860d07ae0f0c98e894885570aac48248918d0a022404694548557197c342808b011e022404686950d2624944ac894b047a0aac3eb87d30fba21ec8f788911dda181c35b83b9078e1b142758577129a25544a784838a2e120aa2ac695124a256411e82aaa8a7228c94c54518c9208f43478936a89f0b8c138544d8a560502a25c0350042093aa24c021006e511e1f293f507c5511610f826ea8871a1c3024d639ac619f2a20c6df0691) (q (ReplayFast.packedGroup 6 0x51e63729478ad7b0174b204fe389223f8ab5dc73f0e3148068f88572a3cb1bec8f292088a5b480429656b98d2645c26dfcdbf099a15323c7c1dd0126045c3c74a1b8382286ab5bc5450a7e08b2b5ac22b04dd59be020811f034e03fc0c1966f00ed5ace0ed8cd6ad6313149d356af89724e9ab56c78d24660502972c11300d607bc97256ab812a0ba407a56a9897e0e7c1f856a7823e07440c1422f853608bc33d56a58b920754a2d56a3824e27aa3c1c0410f055a861cb840f2d3f14ac1e44da9894a36a444d569d821a132c24880bb004a11bab46d68d100550c62c99430a7b309049ec569b8bee3f9a6b5d2171ad6230ab4cc7a928d95a5e90491f9a3f24a52b4ad4eb24115a4e38089c6ad23064c1bb836ead1f114c33d568d8fea4a4ab45c13714214a6e3fa8356941b156c94d495392a62442503c30d0651254e4a98a0704821a1c9e58a0d0cbe459a7d3c3751f4d5a263439224acb73f9c149953e9fcf1a547f3548b8b36522a004c4b9001157fe05b95feabcb165caf24ed583de3b529d9c37527654dae349936a91f71cfc47d55f38b22596aad0c5972be53ec62c98fb0a9b31baca6c4e5d8e061cfcad04ded8dce37b2163c10d058d12b60238e5c895712b439784aa9a6f109402280768293002420c91c30292005c0028d36a483022c920520d80aa4832a96c6e72a5914ce3748532ad0f1b9c4385685826e4a52b41c117250947ae8f5929489f313e41c756818b524822b3fc67d22d21902b3ec091012e12c2b3dc093012e1632b17d4051bae58bc6f85621ac365882b3cc15924c659de36f9310aceb1b5c36c812e804f0ddc049809501c603946d18026ace7041c05e55fd8b2e57f2b38c6dd0daa0d1ab37c7990ec118c631886e0acdb16942f4566b83de0e1aafed5fd0b1a1ebc0f480f48a03132c28056698e0e18f2b33d18f03c2079c0e4566583ba1fc2b31c03b031e55a2b30c311243d56563849594acbf07844cf565d8b6a596c0dc85e8acb716d482e5659810a05a2b2bc23b2c6159562da85e8aca7456435c873a914b1c144525651812602541b9564f8e4e0732835c5c101e926364c6906aac83025cb20564d8b864fdcb25c1ef06dd59262d2905cac8f586c9c055f3832257ca9c0c51d27015916983858aac870b84173867cab2f0374acb5565aaca3ef285ec04b217959061d4803aac7f49ec0078822876b0ed4237563d8fc60c72611c73b2412308a3e0c6990cf915b63fa87c10ada0d62a3fc6eb28fd58ee0ac921f26220bbc1365639836e05c2b1bc4d9081158d61a68350ac671bec9855631871a284c947562f8822377ab16c18d0b1158ae383961b0dc158a60208076ac4f04740e99014ac4b07bc2aa562381be03741c343338666154ab10c7091149586e189961a96fb2d945be855916e9587e0a88168ac3b1474afe561b862a00eab0cc4cf0a01585e178826c8e231bcc38856158e764abc1ad56138e12148418a86e0ac23168428c8536ac1f07340e582030fe1487e384921ea9570c1ca55560d816e48dab05c15906893f163758fc498471be461153b7a0664edc6d5560986360eaab03cc7d0b52320ab02c59d29a1531e10494c6ac0707841c35601a06609e46d555ff8b4618baafec5970b0d57ee183830517e125064a09298abf309648ed55ed89ce57b2afbc6890e3d57d683080f501564e2aaf9c5250b1157c63448f8cabdf05642a955ed87821564893516d8dd23a1c344916cabd71694a29d45327dd123e2478734abd31c1431c55e7a7fe0c72af2c1930b19578e32a8bbcabc3100c22655df87ce1122aeec7070c71576e11e82a8aa330914a8c55d98b6a420aaebc59d0e7e575610585ecaba7564445853c3a7861ce2910c6ff0e7e48823aec75d28313bb61e28eecaba30f0c776c65b1dd9573e27b85ec89e713ec27980f4ab9b168429b55cb87721132a17c7050dc217e62fc942eab931b242b952198de64862ae3c3770326420c2e0899eab8b0c1437d8880ab87100c22455c18faa200aadfc51f1ee51d562d48755137156f63739174ab771b749f855b9a3de35eaadbc6470cb22cca8bfc6f722fd56d64698530ab6756443ef523ba476221aa9cc2452a7156c60599196ab5f1ba493955ad82e6071aad5c6c10ae556a632b86b0ab4f48248fc950aab4b1bec93955a38dd649cc36191f4ab430d3c38d559f878a42c2970d2e10d6d45468a89599ab320e32aced3270d6d13e6509831e89e313c427c42d180e20b42ac7d58f1af5233e2d08193119d566e2a8855309b2170a8aec2f127311c468ae8710ab331d64403559781e21402a30c6e528c1565628f86e0ab2748cc40d5591a3de15caac7c857108642c2ac6c05b039556263819588933f0dcc4cf836eab17087c31e5589869e1c72ac3c87111861cf2ac2c8a710ce186a98fc705263d560e201844eab030c148fa557f88064fc292dc6f724b642c2abed16d1af555ee0e381cb021202f23dfc1590f7d26e628689b8aaf31c142e1853f09ba19029c3c6fb270d55de18286f70651517ea2f8bbd17be15645e8545faaee517c2af8bb6aaef2ee42ae8bca804f024c0139568a297450c7f885cb229555d6ab0836c852b00ac118829501e955ce08b921caae313ac2768bb4aadf07840e3556d8cba197c566556b8cba2ee2756c6e51d5955a61b78371012a5582ab3c093012a) (ReplayFast.packedGroup 6 0x1b3439086d1095a14ac6858d0f1a82352c0b1915f19fe17b46a78d9303a61d2c3d89253034a343421c85529a1f12b429586cd0da233e421f8445249a34ca686c6ed0dde517c09b947515521574bb64d0b8d9a1bbc3688d0d1a2a343c0b180572652154a256c9110d9a1bb436884ad1a1a34540b1855319c310fc33644adaee23384bb789110b9a12b40b18d411a7a111c67c44adaede173448886cd0da2154c2a88d0b266e33e46738d4f19fe03ec0899619023a11c42564d0b887e10f46a74cf98dda19b2670c9111a16495c68e8d1702c633e408e8d930f1a1e5491988511a324cdc6708047035a04f268cc40b088e15842e68d18a4af244436686d12ef2102c92b8d4102c633fc6c9879510a215842e692f71a9d495ebbc8055049e088412592572ee65dd2bbcc055049e0884125872d0e524cdc8c882d2aeeb102c222977502c634cc69e8d350b9a12e42b093a72eef206442457758d9a1b442a94d0b8d9a1b446868d151a16058c1258055049e08842a997738e5a1ca421f8897266e0b4abb8c9110e561c842e285ed2ee25dcc68a92571a155dce08997730ef64cdc0428d1719c200f40b180fb035a556c67c57718e561c842f685c512221bb402697712ee64cdc3368d4119ce058c07d81ad2ab633fabb9c9110816111c2b08d411092058c3c58d9319fd5dc63768d15088e19b2bb7c6ef19762c8c1208bcaaec7100c33351678d0e459a971c72b0d9a1c84368854d2ec6179291fd2e32d512c3e248810d0996140a106cb0f271a083491f43eb87d61532918d2310c0948fe3958721247e03d2aeacd4b00ba575284ec1d521395db66478137150d5dae971807aaed31714282576790322042bb2c49f1c855d8e21a843b1a95386607e96a908ee3862bb0c76d01455d7e3768be3026e2ab2baec5f120a55d6e6a084371a655d6608a82d6aeaf040469b5755840e16f42f45753826e2a2aba8c6f7254936fe9c68adb0d9a1b446df80f4ae9f330ca398cd0ae931574ba4574d993251cc64857498abe32eaaeac6ef26414f763298c90a71b1b3436881e303be154291fc5bb27192c3e56d872b0e4217a42f685bd09f9248e369872d12452b6e36686d127b9248eb28832c92235d24ba689230aba156c48897490dda2b6c09b89e095b7194c51849118e561c8456d95d50e561cb4aaf864312222c3c598923f2b6d2b6e36686d115b6154c036974f0e561cb4aaf86430dda48fcb86574f8ca62c4256dc72b0e5a1c8456d820b0bd207342a38169087a4cda56dcb0f1662100cadb4923ae9a1bb4b8686ed2e922b6c09b8a35123e248c321923f286e2c5291fc72b0d9e1b3439686d10806154c2a686370c7a055c91f574d8cae1bb4a1b97490c861cac36786cd0e5a1bb4368865f17c6285464f8a19026e2ab4ba685530a9a07b4ba586370c7a48fe26e82f1247e5d3ca6381ccae9f0434083844eae9b100cba5c6ed2e1948fe0368159247d5d2637686ef2e92195c32f8cc2ae931bb43778b250ca62ca2b50c04f2d41101e2038554ae8f1c1c1a65745abd25264201866cae871bec45f57418d2a5cfe2fb867c928309044a0573d88a635120c2c6ef06f20612b9dc2ef27315ce61229166ae6f0a3c8e746b58d321ad29abc02326ad5cd6177833527315cce1209166ac43588401d559dab3a183279bc4671e6d1d6e37b86512e3a1d6c94c573189ba13546a2564b83d2592ab97c51d0769329e2d1859d0b2e329a81ecdb9207a09d4807572da8322d6ab95c039006200ac01183772ae95ca628a95ef8e1257bab93c5a927dd556e08e81d32ab55c962c8859d033959ce0299672ae471454931525b8ab6496ab90c34f02b205b29f4d3e906e53d5e37b893a9c6b5c847ab8e348a77168429d51df8c8a1a6c37c91dead0702541769682ae4306b471a56d5853e11e4b6a571f8dfa5c7612c8a06ae37482c8a75719a132400413b9032ab5716a48ac91ef2b561cda680c5e5022e17a266fc6e910e1337666f8d01035a337266fc1ab034e337a447c88f0d495c5e0128084ae2b383c75281a91d6938d671a81a71c493d5e0d58f56ae1b5c3cb864f5f83563d7ab86d70d1672191459d571396722b6c1228ac4ae2308ec11e8be2ae1f197c329864b166d2cf659e8b9104762d3a59ec241047a2cf2b86c6570c9e334ab85c68b1f1948fe91f80f4ae13010c03b433d84e209b419e822aae0f00cc1f1570588165aa2b81c22d05355c0626a8583273913860f3836909c15bfe26a939cadfb15ac0ce56fb8eca213c2b056f9807e01dab7bc68b0d0e2d8ab7ac0dd01e2140ab79c5990bd95bb601096ecade307a40cd56ef811a022c7104e5b85b6396ab76c03707c5582601c80372c115bae40b8772add3015412756e786f21a54b0256e58226111c283933709fe132c25855638e7e17b2929c10324a53f4e7e9956285d3089c174826aa54f044495356e3999e33042ad8cd2adc34f14a0c56df85ce49648c35091882a4242b6ec4c9097a173a72dc8ed1cb55b6e2338e66adb30bc413856d782b205ba8bfc6eb22fd4bce02e92f304a15b5655c865716d55b4e39f8882ada3054c2a956cf850219fa862d0c50e755b3626a846ead971b7c36c8550ad9316cc0c1879910c15b1e34d864b07095b1628c853aad87141c23084b0918f219c46356c188da161ab5fc5210aa521dea0c88771afd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c149208df7231213bc23893952e5e15428c4c83b106e1d2cb1f4d6d896e023c081843f0b4e02147038d6d004a50b470a978b1bfa019c16f8e0302c6383c6fa85cd0842074c8c4578b887e189c7428408af1301ac08880f4a5b70b6c70092db1bfd3ed61d58fb4af0f12f470a578590a2159abc1c1651c055e0626383f6aeff0cd4701577d887252a2129c08d04a55dee19287759bfe3a0c6fb43558c260d543ba57798a8e38421aac00300220d52bbac35305095dce0b18e02aee34b2c949576d886e50b2aaac37901560732509c38d14265552bb1d7631bae10648935763881a104c6f34fab8b9a171c7d54fb38b963eca74fcc7f0ab631c271ace351d3d54e6a9c8b309e3708f4b88823b17aa2f6c78d8bccaebf14fc2a2822a9e2f3c4c2e38f16ac8b0dd4b22575b8ab62eb42ad813714f95ce663a8a83026e2eca5aecb5316ae156c5ae5311ac364c42b99c15702d958b62cb962c9df75ccc77d84791c195cce23e84731c155c560128408ade3074c0a6496d81f225b23bac2df04f21dd2b46c6ed06a2350280cc01707e137166cc9019209a09d46e24d99ad1a09e413b8d98ad1b3fe413d8da0ac8b473c0f3836cac6b081c2f355d5840e17a2921d601213140f628692430ae13d562e18f5501e9367e095819a82f340f46cf81791b2d53ee56595291609367e81e827b04ee367aa6fc1112953015c0424579884644d2249c4930af25bfaa34c02300720f929e1c13729f647d29c6c1f924354d7628a94de92331b948ba471d92321c7298bc13723e903b60769714a5c71a1485d52458de622fa8b9c6e525a11c7638e93169eab039c07180970126591238ec0e701ca025c04a86430e3a220c39186a50cfd1c7638e86430dfe1c6439287272abd1c7607386ff1eaa03940718097005e025401880930c861c6438e91730e4a1c9c1a787cf260e4de4135832d235618e28b9c6ff01ce039404b80950e321c8c8d74f558c865b4c98b4f518d2a42ea755c69722e53aa68f885769d3b1a2c8ba44f9860e13e2719ceab1c6606ac7aa49cb93963a72718ce311ea206ac754417984f209ec7fb417582ea05e492252b78622594290ac0950126459618891cea0b7039c0728097012a485277cc1a903fd399e1cf84bf07f136fe04a809306ea0dc26a6c039006e0c6a69fc0370a46399cb7885869a7b50645404d3986ea0adc172837303ce03d269ac6592e6534ce1ba8d33051e55d2699c03b033255a2697c29306ea4ecc693c2d5021602ea68bd3c3071d187e7dc861f0cf93436b46838e9a0b1cac39085ec99ff1a1ca544ce585e619f266ac4d726a12b6e95b8892895b106421284ac9247136c2714911826e288a371d1651afd12b6aea8d4c82872b6c48886cd0da2050c49184ad02da350421f8552895b248c0a186e3095a1b343688cd5271a154c2008ce499ab335449181430d9a1bb436897630aa533564888d2e924712b4488892302ca33e466a8cd899cb1cac396942b022a557c6724cd58082244425681430dda1b8c4918cd519fe04746828d4f020201dc3af878b26ba052a682c6cd0da215442a984d92959339636686d30dda39fc96a963499ab050c37184ad12221b34368840b0aa6154426c892302ca34d466c842f295a353a594c11d0295086e10a821b0639097e10a827504bd248e376866d1a81050e0ac8923095a05840af8cd5008224446a086e31652082468b8d3519ca34f408081431a193396256816102be24446a08cd51a6a345c10481df0dc61b3c36686ed1b7e03cc699814301f2339469382e725ae51a42834143834a12b40b0815f19aa0104488878300ee005c08f87610eca34144099233109e58e41e483cd02861594672868d2e7222ba699c6ed1a6611043364d358dda3be268bc4ad041205840af8cd5008224446a086e30dda14ac77c8d0d9a82343469e810100ee1d7c40c8d410dda345c3364d0d9a6636fc22092c4965312b40b0815f19aa01044888d4103be1b8c376821101ee042408b8ce51a7a10bc03b875f0ec21d9440c9233109e2ca42958d0d1a2f5d6c69a84b907ee183c3334b29895a05840af8cd5085e501c2b08d050b8e52d469f85830a8e34e4b548d348dc712b448886ed0b8a082c10386e302c2057c6a08cd500820564971852b08521584424884f10321d9403b80c902024e9c69e8d171a691b8e36686d10aa2169448886ed0dde416c37193fd19851b8e48886e30d9a1b442a885a520b62ca48b38911095a082c37186cd0da215442a985a520b62ca437686ef0b8a158c54d88492b4e04c43c5814b19fe5d8c3364b298dda1bbc9fe8cc304822ca282dc6cd0da2154437184ad0416244482d97712ed9416e256820b0a56244482d91bb2ebd416e36686d10aa2169448893fc9a331bdc82d950a8dc7346425681f312221b3436885510b4a1bb437193fd17651b8e37686e32ee64b4c5f157738d9a1b442a897718b4a4ff2a59d2bf253134660ac84ad02c21bb4105820703e6244437792e30a562ea45e897511a314b8e6a086d30e5a33e497185b52966267c1c18d30aedf2b545ed823d168d551e343959ca6eb01749ba83e4aa77551ca9d8b7aaedb04dc376975f2df7090451a52f78d8e0c7292bc24124f1346637781591715345e21d866c9a2b5bec03b44ad895a05a40ac86ed1a1f0d440b84d0b81fe01da256c9110e56) (ReplayFast.packedGroup 6 0x135c173978887f312e4206933c829f336cbaf814f04d909ce1d3976c84c7140c2cd8506829b0b8c0a6425b8d2a0b5a129c14502d1004e08c8252802300449dd8e0080230044bb58e0105ce4b9a008c0070062007c01980970e3a382c70984bf1c12188421d93a2800f5dac0178029006e001c70482631bee004425a84c7098a12fc25c8e151c22382c706858308de4fdc12d84f28023004470882730026098c6fb80071c12054c6fa845d023600a4017976b1c024be470683bf1bf2074c0a48d552f121354705808f20290efe139918b1c0109ceb1f8e0484b70bcc702414f85de3812009c029005e5dac07b979101ea133c7064011806a00446fe8e0505de11540088dfd1c0a0bbc0a98df503b6001c70482631bee04b4095845d023600d466d8d8b0f2a208412d814f011a023c0098dff1c160fe430782730cf20d04370425b806a096c307826c8023052c70080071c120efc70a86170716054c6fa81db08ba046c12d8011029d0efe70081531bea076c22e811b05ce1e7cbcc901484c7054c0b99675000e5afa12dc0071c12054c6fa811b005200bcbb580f72f2203d470684cf099638444598e0a829b5dfc1354007800e052e70283252ed658fc1c440799c0a38041df8e0c800f054c6fa845d0236001c25a84d909a613347088e0b1c1a076c0479791029d001e70080071c1a00dc03c8409005200bcbb591890232225412992d90991001e01b80790812183c22e97911ada3844707814d1aaa052c2178e010f26470c12d87510eca37f403b800704c535b6bc8803700f21024307852102a637d422e811b19b6076c25d814f011600446fb8dfd025618c203cc0791bfa380412dc0352ed646241718efa80f3096c6aa814b23861d943c9875100f23804064918884b710f47068e01231235b4bc340798816117403c82791c2610ec21b979b1c1901e603c800704b5052e0a98df50236052a8c4c38b02a637d422e811b006e00a4017976b19b603d444a978901ee04547068d551bf2074c0a3814f2386022c00187651bee01dc095812d081610c445c8e129df73bec70a863304d920a6bb582792e111e7e014802f2ed603dcbc880f509a23832318c62d0c6a1b8222ec45d2f1e117416c803504d518ae0a391c52d511526315863088bb37f416d8dff1c0a20a41b48037005e00a4010956105be385401a8cdb0cea11747088521292a1524097445d9bfa0b6c6ff82df1c2a19dc7058e0510520da46fb83531c0200bc22e80291cfe37e48c48e0d01aa034408d85cb0ade4e5ca0d879e905337f4bb582d91c0a0b6c6ff82df1c2a336c33a9613070111766fe8e0505b25dac1c382df1c2a135c70584db1c120e7c26e8e1105b637fc70280d502360d4c1b48df70ade4e5c3cf882908b9462616f8e152ed6134496d4efb897a131c2618e0d1c12382c04b88949b035e7403b4d6d89b65dac1739789003e1c7444b8e12916f15ac2d9438b85ca3812129c2e7250907f616e8286829b05340fe8e13004a225c70041fd829a0ebc70583a71c0e0e540fe8e0d1df612dc70684232f225e0c6fc8e0f0b9a13bc41d881528065e7a0fec14d02265c5a0a6c4d92c6e05346fe86330c4e385470986ab1c1a384c38e976b02264b54700414d89b2151c6fa853f2c6e5e0c6fc806b2ed6336c8c48e0d029a5e441298e130c3a188445c8e1505be49040fe8df71c0a35b40498367010a58ac9154253829a462470684d92f0637e4bb5871d2f4207f416c88b683fb58dc30785471bea074c702979104a649046ff8d811bed05368c48e0d2f0637e42a38df503a614fcb1b860f00d65dac66d80d5097a12dc70a8e0b285a07f404b8e132f42381495d82f3029a0c941c5807f2ac15e8613b979f9bf64644700579d885e383abcdcd371c0d5e4608081032f215e66046808f1bfe19dc7055797881a41ba1aac27905be0d52bcac5f70cee18e2bc9c48b0a055e466fc97831aa95e3ebbf8e04af1b189c136562583d65892bbcc79510420fdabb5d2cd1c011156192826a883f184420f976b07ed0a0e16e8e151c0211541415371822a138a491c4b707321162130c2f112450536130814c8023003c00893708993385407980df097a131c2648e0d1c12384420284030bee358c2da850688ab038406e80df01b21154b84cd55116f5e2470044558c6638243118e1301ee010c20f827b00f21d7c70081191c1a115425c84bd1c1218cc70a445582323834021860f116e115470448b7822a37e407b8063011a18cc70a82dd116e208c6fa81d52ef11ee63dc8078850704446aa81151bf2046470680f701be0a0c6fe97092f1a09b291cd239259d5c2607b81111aaa046470681151bf20a0c6fe80df2f1e3824b84826caf1f04546fc81111aaa046470680f702915c2607b81111aaa04546fc803903a60384204840b2e121d7c3c5814d1c0a0c949b4578d99b612e425d8e092ebe3842141c08d05b609d414188b7064a5dce25d84bd1c0a38449638e149b030da42c0807103de136479980f705d6336c70081111b0235546fd97731bfa4d2c141577385d23ee4383833f0c5a1b82b1fc2e51c01097600b801924f61e4412e5189a31238026b6c0551bf63804bb98e03022205946fc82771c26019c02b8e07004a50b470a82df1ada38348c4c3bf1c0935b66fa81d31c1e040c6b684210b9a12f470584d31a12)) (q (ReplayFast.packedGroup 6 0x533e3828403299d46c62ae91b0ae5b1a5c83151358d16203a3bac77522695c5e33291a8ae2b04dc0d74e5b8bda457c0b44e598c0e396472d57098e0a154a7decfbd217e082c71c56eb8d0e29faafed5fd08d603d4b1fc5c12c5955f637386e91921527e37687012e5e1b829bec129063549fe340867b05da1a92357d23b0d5d1d9e34d8766918f023493f461b8d365064463861aa4070a641184e5b860e0c825b7c34706920bbc44a4b5b861a43125a9c2191cb52d462f88dfa91171ba484043eb96a658fc1f5888b16b62d425afd20306512d6e5b186652dc22dfa445c88b2afa2adc3328ac296a32d44332949f16b5222e321937d168219945a5887d8d365a24a0c43ebac7e2d4c3218b5f0cca2dc45b985f10d0e1a6cb4486b12792222c2d285a910fa1c045b786190a3a0faab6cc55b2dd558feb1f855b2db25bae3438b70adb358fc2ad8b452c7e156cb52cabb1a6a2dc2b3ac6f7253f1b9494f55f189d657c2b27cf8d10e217341c8563f96ea190c5a68ac517024df612086870dd221d440791bb10ca47a4295937d0fad58363438b80abcf128440d55c98482507aa8bc69b0dd221c48f688c32a2d55f6321957d1581566628e929caafb1a1c374869b265a222446186af2a2f171c9e4549f8c862d6434d96892e592d4e2ac8b5309da190c5b886872b321adaa4ac80b0719421643a927310ca4212a28c6eb10e249c4a8b88030b920e3aa1ac04b07925bac051541f8dd621d438f88650fd24bdc30352058bde1afc902867ca837092436d96daa81f479446188cb0fc21fd4405940f25294c2e37d83050dd621c438f927323ea1fb440187fd0b524c2ca07c38f269e0d62a01d3a318e94fb6465873aa777157c91753a3869e456a9cbc88306a1409e75f8fad1c8a3c74813902d08ee36a296cc42325b14d2e9a582f303de0e1c1bb81cca697165c2ce8f5ca67b0c1caf353278c465b6293ac6470dea49d2976d21725cf230c96dc7f510aa57241ac4b0d833606840f4858696172c2c5868b1ca5b311f43008c8a976f2eec5dacbb5078e2eda586cb0d16160f045884b0b96162c32960c10f26ed4ae62b08849109a20643d883f101a603240ff5285898a17241f897770ac148e640d876107e2032403b523584f6180403d92ed079948ae265846ea45313042e485b2a31b10a4b52927d1a15462692992351ec1432e08f8782813b130404e507380b2072a7b6c1e12456084277dc0d901c60842742c5bb0bce13342aa4e158dd613b4709c6870caa3e32708c1dd033921a643485709c1b16a47b685729ad31a0416a84d7273d2c4e6b48b129c1716e4b164e098d264fb2703c03905360bb49fd4e058bfe0922701c6570d161a6ca1a94509c031a54149837505a937fe34494789bfb1bac8ba415582aa0c44a4f4dfb878e478a6fcc3dd231937de39284b29beb200cba087f51bbf0a041ab4dcb86f2071a6d3c51f080a154a6cac7270e665d526c0c05502d935563438d349a6f025c26a8da6828f051c7314cdb89ee469250ed0c10d56432a414c6890d0e32a23ced6170cf91dd6bb184251bbd1dae34b85028ecf1a1c32285f10d5e4c9c30244c980de380a1dfc379031e0dcc15d81c2871746d49f1434b8fd21a2c38f4283a29e4a24143879d0305094e34a82930d0109262338d5a829f12c408680b8829b1ba4abe414b8d2e58320a4c2f31b95051e839829f201d0356392964e81a3040c1a5407980b6590201ec6a509ae1a0200ac491017d004623080078d263512002c14b1c0200546fe800519b637d41c58e05000e37fc1418dfb043e0532003ce05002a37f40088cdb1bea13246aa83bf071603dc003976b044e01e46fb92b9007a010c6fd82b3049101e61b48e9b143a1fc42cb9554802b0e2c702936919b637d42648d55071603dc00a8dfb0ece1d7c3c5800501a2507a00ac0051c020b6c6b68dfe802300142648d55002237f416d82751c0237fc6b68dfa8023381400280d5029100161c5800500220054bb9876a802b132466d82531be9004600280111c12034c66d8df5071603dc07080df01b213246aa8325028e37f403c84bd096e385470583af002a20a4709976d1c0e48e469b41478716051c70681191c01051e0088e09097612f47088e150c66053a008c4b9098e13147068e1500223842002ce05000a37f40a38149aefe336c6fa838b01ee037c2648d5504e248a46fd827b1c02384c08c81150c4e38346fc81491c11051e70281471b0238020a3ccdb1bea0e2c07b80df09923554bb5808d01160334001800f1bfe37dc03a83690ebe1e2c9a58146800b38040028e0519b637d41c580f70992355408a8df903a600541928d81011a022c3ba4d8199b637d41c581151bf2074c07b84c91aaa018ca0740059c0a336c6fa838b01ee13246aa806304ea38046fd8119022a38346fc81d31b2a208c3af8d81000a40526caccdb1bea0e2c08a8df903a60234045977b1b2936061c580f7099236046aa4e0f81be09aa701c21f1f6936561c581191c1a336c6fa80f709923554046800f1bfe051c96091c31c0e1d9469b4d6d85660be266dc38b1c06381419b93688883132c220438b87163802220c4412f250e2e1c582fe91674eec96c47b985d2489c16a42d185ce0b4212fc25f00861ee244ac22b04d91e7e0428e852e2913267008d951c09117610f96e888ab) (q (ReplayFast.packedGroup 6 0x503cac392730d821b0c1ab82dd03ea32fc5ef94ef155107d6045887110d63bf4aa596dd03ea07ec47e8a9b01ae420492796a6a91f51fc40793c3a3d24e429b0c7330a3a49bc2c485a5005249c2937c02927861b949b085a524dd4abe90b92af25254f0e1ba837926c216940b9846300520a749e1540f916249cc93b86c306b14f0e9a493c29f8331548d08a73174607e47e053c3a8fe21c44588899118649dc3d492b118aa46845398ba329e23122958d2b106b14e46b9c929517654d861bc83750ee24b6628e8550a597463c1665011a1a2435c80892d91cc94756a308a5496a32d449498bf696a34a248d091fd14e5297632995e28a671bac09b948714e5139e9b0929288c70de41ba84630e021474af985b529ed118e399837506f2118c97a802909ce14cc5cb8a4517362e7c66f81f9072114ce1ba83790052118c273853314ba1bac1ba873325ea00a438f880b185247f46214a5d8e4e1ccc97a84e70a664e8c09b86eb0e3e226498b87e9108a0c14afd93c314ba0f1ca6e45339bfa29a2273c7270e664bd48ea84e71496175452344e789ce14cc2eaccdf261114ce5e581f9071e4b4440188010d721af43fa91590e76523c1ac44e7974e2eb45d486e910ea21942738ba5263a220c5d78bb10c862d42273ccdf10d61ba41e084e70ab214cc2ea81ad0911475697a83070dd64b2c98b897b11621c7c8fa92771016475457f824118e14b2e18386eb12f61c7c8fa880b071a289412097a2a3ab0e3c0d3929288c71c9c23188829f831bac77e4b6f9f761aac7e0446386ea0de423149e78dba2dba231c9e727221ccc23187010a3a1cb465285c12db61dc46cf979e994b1474a074af795ee28cc635c13720e9280637486eb15a1279e9c887010e4e4c74be1888280531c9c96593a32f6a16d42d2837506f24d24344802913ce31ac37986431401279e01497b50b7e16d4965837913ce38e4282811302b205a24f3c37926925efc01497b525961c2428e83750e6632942a9840313cd32963b885470f9e53b4224846d07cd279e96587090a3a154c01497bf2f6a16d41ba837925961c249a486890a3a1ccc396807107fa279c652845107ce016c7aa91d5113a05a28eac2cd1f7205e27aac68716393296bdf83fd00e200a4bda85c10b7e16d41bc92cb0a3a1cccb3d872d0f7a0204b23961b0bfe00ec8ea80830b063d54be0828d0599279eb3d944b23662c3490696bd08a100a6396837506f24b2cbda85c1194a147401496db1c721c243b88d9f02d24ebc2a940298e5a0dd41bc92cb2f6a170465287090a3a1cccb3d87312db6119c3b88d9f0336279c01a8029057a02bc33f92bb2c2e0d32be1c51d2db6119c3b885530e661cc43be843b09515f0639882b5230e19fabdfd2cb0e1214740ac855306ea0de49a497b52f7e1c9c9d185b50b4a1a24b6d86871946322c6588cab0ab24862bdfc5c10e121cb46cf9381024a17dcb1b4ca58a3a17dcb6d8d9f270131ae5498ca5178e04dc63557bd89da5e3abdad2cb06f20dd439997b4af772f6c52881f9175d5ee6396863106995ede0fc97a0af6b147482e877126f55e8695f922eacab47acb8a540faf5a161a605c1531b492fae186940f241129765fc8c0b17122974b2a8beaad33118c27285b50bca13dcbd652cba6921a241bc83750e661c9c9655655826e5e82a7bc7710aa1523e2d294f6a5971a1c9658c0d1522319c5e18ca3026e5244a478cab03e65952965d2cb08ce14742c3858d09ca16940b997b51722304c5328bf32d323072bdad20911861f843fa928917423114b458a70a597147463896eb185e2ffc5d781372db605cc9659288af671ccc97a57b1885e25b2bd7c6790dc131ae5e38a93187e31acbd08cacaf5b147482e87710a9d5eae36c8552af530cbc1c151f9a3f2485abd3c1a7071d5e96a838a68af4729fc09b8c70af4307e427c546b97fe30746098a6528d6301aaf6c47107be2f6c5e695ed17755e7e45c8552ad334a4c09b96990ff5499e5d08c4518a229c4a848c588f234a241ab93330f22499a586cb0d0b1935e66628cc917a635e45bb4ef983a23be2b37c68b0d614d1e3469346a6bb0744b37518d808a4632967c1d3259d34fe377935c88c7118c69f51df8d0e477a4a0c659128159762ce965c924711cc49152c180d64b02bcbc4b92f2d115604b8454a5af024496b56f981f25be2bcec2e52c053f8e2658fe2ad4f069cb5356ab80de5aaa013c033004d5e6e39f948aaddf0224b7741a383ca068abb2c10d2ec94836035920caaf31474abc4295862e0a52b26c4d52c99598e1bb96629847485c61157938d161acaa93c3af2a4d37b637a8decacbb1c9cb2e55c58dd65712157c68f055d009e00f8026ab9f166cae7554586265512a0ed41d19ad120e33d868109b6120abb1c1091c854e6e9cd9427280d44e608491389df303ec77c54418b3617b439184a8a237132cbc94ddd83ce3cca6e8c6d728811dd63ba9763083a10542078dd48eeb1dd46e88429084237726e8d11b085e37423bac77522395e66223844527d55e4617782708c0b1b9443a887110ca228438786bf0c0a0ee429c578f83f240dabc4c69b23d9538634b836b29c25582bc3c5a923915e0e3ec82b0aeff145cae6577b8d32514abb9c1f92d295db61ed8538aed73ee41b6575f8dce49cabaac69b2d124f22ae9c17d2ba5) (ReplayFast.packedGroup 6 0x1c2c1a843558e661c9c2f681f300520dd42d28379053a4e8c50593fd19ca0d5432f8aec99cb197c512435586aa2eac52bc17d25d90d5690b88c30fea4a4c1aa817d18d9282e8d08a83176631f4b9c817d035d264e36d86dd1b4a17dc2ff812f081200ec05a83d919b523d6340867f0dba0bc617887be86ab0c1c09b9317252a484c3ef8049a2b21a9c9f74033a4e24682004c37906ea1c9c14e8d9500124e8c0538033009246845cb89e52f4a30a2024c37506f200a46ca80490e4e1ccc2f280092746029c01985a513ca48640bb42b5a30a0ed42a94177a8062ecc63e973903e9029e0ac870900de01c40758553070e1b7c3df40339b2a1c9c39980490bca17b4004837500520de40cf80a702b207cc2d2803302ca0ad41c38176856b36541ba8355056a463c85143559b2a012439987270bca16942f681f300120564053837500520de4019816511ea264c39883552f3a0b9c3df861d8dba19f21aacd95033e0d5499590a286ab1c9c39985e50a7e17b40b293a302b21c240f9872d05ea0cbc370861d1f7a3e0c79790c91b6e40ec25e81d7020210c41aa461da18e1874333499380520dd41bc819f05de05da47ac00902b21c9c9d187090aa61b7c47a87bf04d2263eb868667222d23d600481591b4a36541ba8731231e3392019cd950e4e1ccc02485e50bda16ec107800906ea0564384816d00660d7c3ffc5530eb759dc1778dd086bf0d7c01283fd01090d7e0ac837506be360404080532c6e09a41a2979d259500ce0ac8709041e0e1c07a96772c1600cc38e85532f16445a1afc0e52c363f02053c00902b21c9c01483750e6601242f683791b2a067c14e80a706bd16ce09b8c4886bf428c1628f911e7623d40c040a7af3a0e1c8c782d905de3e0c79793330f1a49a481d8fe520e100263998727009217b410781f30bca16ec2d2837500520de46ca819f053a0e0c05396d3271e05840b289e500120d7c773969508c72e0c52b813717d90d7e2d281779dce0e3c7c8910d1e76373c40188010116047c3ad81010fea456439e873b097a1b0c80a82dd06ad00260cf8177001229645c28bfd17f604dc0fa40099f2244347738dcf0082040437d830d23ca1cec09081d72666230c46291c30fea1fbc3b2800906ae0ca403a975722060a0416d827521f609cc2318f3106be406c0bdc05d265105de0cf8c2914d2263c4c98b97185604dc07a8ea51ae23a6477f903d05b205ec0bb835e814f1c9c6ca83830e6617b40f985e50b4a067c05385b3243246822d9d6952f422fda053c1f3014e5a5490c8a67183605f47c840a7814e486460140a793ca282cb9c8ee68093029c1ba802906f236540cf804925663e42053c37500520de46ca819f1f0601263938733014e575467d85e91a0205cc01483750b66344c2aa91ab0ffe1334076937700920e1a689c15907051ffe67d8555099a4ddc39891ab08a61a022d9c7270e66029caea8cfb0bd234042e28029222a07646898f3b0aaa46ac99980ed0f2a441c3ff856f098216ca689c16121a503b6393873124aa0ebc8c2948b051a19f43518256814f029c0768e6b0bba03b41bc87271a2605c2076c5dd01da01cc05385c51aba38740b44edf8e964cca70ec37502b20e0c7734d5d80e60de41ba804102d205642a383831fa203fc6ae87b10ec601dc73991032eca104c87d4d5d83a2069ca2d40ed814e357407681631c3a0b147974d5d814e17742de83790e4e05140b48d1306ea397c9598e729a271ef4ae7933681db35741628db6814f17742e283750e661c9c14e8edf014e06a40e88ef90c521ec4023803f0e964ccc74c81631ae1029e2ee85a5014e4e8c1c18fd0814f0d440ac8f1526661e343cc876d24663c540eb81211a2602640b980ed1d6a396c0c19407008e3f6428680a7090211e48b74fc18e1249249884edf853a3f1c0d481d10c52011c76f48fd81f2429a3adc1d71e7506be0d787a50f4247a48f7946288c718743be430f83e659b20fdc7f506b20d6c187828683eb4ee446d402986ea0de423181f503f61c9c39989e528fe57cc3b881730b6a1394014851d0e625754b4c855126f6179468085e919f646ac0cd87050f1e07cc010828d2c8602ec33e82cd0d3208cc3ad8c75150623f45d9475b8eb62a049458a7e8eb71d6ca3c88fd16a3194c5d748fdaa925c523add74317f507ee393873306ea07d41bc95f30ee216d4272851d0e6215442f285e919f646ac378878f03e60a3433e86991a2d07d6bd981f50e121bc4231837506f200a414e81fb28fe1d6c47e8b51150629cc9858a6696a32d442ad946096a3514453c48fd8e6621c4458880324ee540c93985a520ba05cc5a8929328c2156c614475ba8fe1d6ca818a5523aa156c525475b976651842ad8ba883f7118c0fa870503f62f7cb638bdc83f707d4384837506f200a4afd81fb14de4c5c62141fb83ea1c241ba95fb08c60de4014870503f64c5c5548aa714c61d6c51741fb83ea1c242318705197e32f4608875b164507d6937936126921ccc28e858908c60de4014829d28fe203c8f481f5272246820fac37506f200a423181fb03ea23f454d41f586ea0de428e802908c6169414e856b03ea07eca3f88711186482493986f911fa2abc53394751dfb056450248fda8fe540a0fdd47f101e47a465f8bdf18aa5a1455441f5a8fe22c493b8fc1291e)))) (q (q (ReplayFast.packedGroup 6 0x1dec95992ca8a23171420595cf089a159c3de884d000a3a9c3d88ef886bf0dd46ca80a70b76056439393a300521cb41af866d0cce369427e95bf0a21344e5e789e099cb4d6418f4c7585e200cc62e872727461694014837903e6318627c838f100620043d19159242e30f262ec02906f21c9c9d182f100661ccc2f481f309f20e3c40188050f46228c61e89e1253130f65ec921b14a92f3e9ac929496a30a04ba04a758d0e45d24d3d6e1179d0bc639393a305e1268e2fa8a70933b13d42aa435f8e5a14fc21d8d7711710bc61ba82f113460d7c343899c86bf1c74a3c42f182b20dd46ca835f014e1ccc39382f10bda16ec0b4811301ea1ccc39385ed02260564384802906f21cc414689a72c861a04b4e82b5059a573c3bd49a782b21cb436e8da50bee4eba4c9c65328711446351851085e336541ba80a7041e0bc247ac6dd25e10ece343868918790bc66ca835f0b7603d40ac83750e1200a41d985531b4a1b7c28f82f10a230a346b142f1a6560bc21d9c37506be36541bc85bb01ea0564014819f0e6214441d9828d1326461433f932b11e925ce33381788a230d7c29f8d9506f216ec0ac8e390e1200a439687310dc214442418709056a0ebc684961b07b202d48d2451186be36542dd80f5051a1a8cba0435f805236541af87330e4e1cc42f28d0119f613d48d585110aa91ffe38487fe86bf1c241ba8d9502b2269c4d889730dbe5b2c2a989ad0b7603d41af816c936301ac0b649ad82b205aa4d3c7330e4e083c2f681132dad25ce96492ad243d23a69c187c12c3523963799410910358dc6d2403393ca00ca024c04917651f061d3972880932d44a3c8687175d00ce0248ba900665b4c3a1c64318e22bfc2fac6872b9113d60b085e880670dd40248c29005231b41bc8a7902fa00cc39987270bd236540cf84f50aaa05846898f8689eb012401987330e4e17941ba802918da2ea41bc8a7909ea316c63a8c2902fa19742fa88c117f517d602480330e4e1ccc2f28d0119f600a44d88d950e6205648d5851181da120a27acc2902fa1bac27b8c610d12139a024c02900661ccc39385e90bca33ec680872d0e62365402487012da64e3c0b085552d9646ac21d812502ff03b4a16867a80930dd41bc8029001200cc02487330e4e17a40f9829d02fe144427a91a117665ce490d87a523d25a1227ac55d184a2e94271c17d026e5952130c17d026e3a820bfc37506f200a401987330e4e17a40f98d010bca1cc414e948b09ea05fc0ac8161065a057c2718d7104c254341da83558d463512130c7270e6600242f285e909ea34041ba8379005201240bf826108a645e4b979185089a153432186f10e1e1434450889f0fc221548ac85771a7a05f46ae426186ea0cb4271828d0e6249fcbe0867f2972098421d924316125b1c583417f8e4e1ccc2f284f50aaa46ac20191850e6249fa024c7330e4e17a42f28a7b18562eac183804918fa157462e948b0be9012609b8c2b0e025b4c9c793a302c205941c196850aaa15443f3843b0a16359c4228c5d085214c2019c00900921c9c9d1835500520de4019817f18fa29ec6368bab0aba0c1c62e84f70beb318c2b1c689262d05fe019872700924e8c2d2837902fe143463a8a5714f105fe019872700924e8ca3f85a506f21cc40bf8c75175229e4379830702fa15cc42b885d10b622043fe88c90bde3da49f782810f8105fe019872700924e8ca3f83750b7a029c0ac870902fe0d52288ca830aba29d20bfc5a500120de40bf85110aba2a0cae985138d0e321a288c37914ea574c23fc68718bd05fe01485bb0b7a169427b82b502fe0e8e344868718cd05fe1bc873110e2574c4618a8311d24fbc27e828d22f900ce393804927460dd400483550b4a0a748d08c290aba309427b8c270d1200ca024c35500520dd42d2800906f21cc414e804906a205fc5348be7172e30ac6148d5d0df61bac182850d0fbe45648f787530ae21cdc22985ef0d3219ea0bfc5c502fe0e8c5c28bfd17f604dc0be850d2b664a521d1c70b074631b44d78ba9135a2bfc2b1817d10961d0c93c85130a2208fc11a8746874708045d581372d2d08060be850d0e8505fe53d8a59148e29e4375850d0df60c3439d90c511861fd442a914f0bea15c2024c5a50e4e16f41c185dd033e17148ad817f234229a45f38b97185235743798305026e47d43ef8049282105fe0bf89a718fa31b45fe8bab026e35aa0bfca7b14b23e1c7e1830d02fe08048f28edf0f610d56393837506aa0e0c39985ed03e6169401483790e620a746728d71271e05840b283a314d22e5c6158c291aba04dc28687df0fce47bc3d488450ae206d42988453013211e48d68c2687470a741bc802900121ccc39385ed03e60dd42de8383033e16942e2873108fe29ec4738a59148e239453c8a251ba21434375813302720e8c8a789730bea15c442b91e9251e2d6e1208a7e92e71bec5ad45f588a60a044b943a38df61fdc3fd91e90fde571442d928f2e3a15c411a8241074617d23a1d201251111fe23f8c6d1752158c6e8817d109e04d47c78d870eca1d0a23fcdd10a5204dc5d5817d029a4e147c78d8708fe5ec26e8cea11dca3a546b39333085e5e143ca4d71a3422a0c5d98c7d18ea300c0be97151ffe4a22672c5a519ca4ff26aecbe72d162e5a672ca0b0b4a434435692709417) (q (ReplayFast.packedGroup 6 0x16942d885af2996100c5ee8651070a4a64a59869f114207dc3e581fa8adb002411f89410ada2eb24a0c23f00520de42998bab12035edc52648738a662f220bac23f02ea0de452197b3171600a45c68009170a2e3c0fc82c902fa156c2868e0c8d5b007cb83423f847e0b2400483790d5a149cbad81372f46289432c824129551ab639992f5047e31c43438d3515fd08fe37280090e664bd411f81370d5a21cca8148dd8d0e304a439c02900120b2439992f5047e04dc356845b0d0e32d2356ccbb1aaa2c8a31fc6f50ca21c3a11fc56d0e664bd401483790c7e156c11f85a9152918fe164800906f228bc4a08aa48adb1d5c91745338b52486222dc1f904c10b2639992f506ea116c16486e5290e2e8222dc37506f20b24004870b08b614cc933445b86ea0de4399820105920dd41bc8a6b0012310c0fc8af30cbe18fc1c942c98e660dd41bc820100124bd42b68c4314d607e48b9837506f200242b6873325ea1a1c622417580120de41ba81750592116c2b6c55b14de04dc5cf445b85921ccc1ba837902ea0804004845b026e52045cf445b8a4e00a41ba837900121c2c5378a6d148a496c8a993d70c06499a164c73306ea0de40ba82c925ea29aa164c73306ea0de40ba82010dee002401492f5188631040fc82c90e1e16a4399837506f205d4100845b0ba64b7c439445b8d5a45ca164c17500120dd41bc87330402310c0fc92be840329a45cb813725ea30a20bac6f70dca00241bc817504025d6ca438f63059204dc5d742c986f25baa100c00900520de40ba873325ea31bc6368a790b52295a0bac30d0dee0a7498487f5229e4a240ba838f13ee201499987ef0f1a0ca4934817f85b6116a0bac30d0dee1c2c81881f3064a0514053c35102d500ce5e585a9179100260148379006605d400480a705922794a3f817f04010bc63c58d9282ff258c399872710e20bc437b817f1a2d0d7e2d2835e861f135c237420193ca1c9c3998731061e2f6452a8bd102fa080494485a50fea17a4401950e861f51fc18686fb05e20e3c68696951006200407687f522b22a8c8a7856d05024812178c1f311ba17a2164c0090066029c18687270e6605d40148379059233945ec8a5502fa4a243fd87fd0f52232c61e830f24110b260048033014e0c3401487270e6605d41bc86f705e2258448082c903e60e3c68b8c6113ee20142d281450fde155419484030c26194c5f042c9859217a24b1c7330e4e200c461838f061e485a4b0c6f72ea21c3c0f9889f0bd245642d29216920300cc00480a72ada0bc61868ce4814f05d41ba82f1014e0e0c1a88eda85e30dd4019817500120de44f2947f0df616ccaab82f111bb16949e342f18e661c9c2f482f103e64b422d9cba30b6629ca178c7330e4e17a40f9817f8d4e5d42004c033014e0dd41bc8029001205d40bf8b8317ee1c9c39986f30dd60bc42f481f329d652cc96886a70e710bc601980a706ea0de4014800902ea05fc5fb82c98b4a08fa0bfc17f0b4a237417891f914ce306c0be82c925250bc646e89e505e123765c68a4314ae2e52178c8dd026e0bc460a81a7255d2376533823fa78a485a0bfc7270e661cc42f481f302fe2794a3f823f05e2299ca5986f31a2e1a9c96842f1826e303c130c17d1a1908fe4f2947f0e661c9c2f481f3172a2e2c2ae8b87291647645c4417f89f22e345218b9502fa486c37987a122b247bc93b873906b20d6c34c86c9050215dc229867e82eb4e3cb69870104c200a439987270e6205d42d285e51a02267427a8d95087615448d5851f02fd05d64f28033278e0dd40538033001200a41bc873102ea118c11f8b8d14862e2c0be850d0ae6217442d87fd11924ac211fc307047e297c607817d06b20b263fd87fd10b6232c15ed20f0ae508fe294813714c208fc8ac91ef24ee1cf42b8919f0d32114cb67423f90020e320bac375014e00a4398817517de2e0c5f6850d2b4608fc3ef883f064614c43018bf2847f45648f7873d0e7615c434c86f908a635145fa41758066029c1bc8175179e290a0bac375014e0e0c01483791dd216f40cf8ea1011600cc399872702fa2e344ba84f9252a07cc0fb8e3d0fbe17b4b4e82bd05925d948ac8ee31d8e3aec770873d15ca130c1cc82dd047e085c0ba4261814e00cc014837906ea505c1c182f127aa240446e8963127a25dc1308970920333ec2d2806d00d64d9cb4a42f185e2144603689b086bf07ccb4a42f186a2029e4f2835f0e4e4e8c178803300520de439880a70b4a0e3440188010fea456439e92170e764ac434c86f901da2a8c9c48aae81db05f44bf40a785e200cc1ba8d95014e1c9c9d1835f02b200a41bc87330e62179468085e924c615548d581f30a3e133407689010a2225fc0be8d0d12c2120a4bfccb9026e2f62480c7330e4e05648d585551a024e8c6ca873112fe2404241497f8e4e1ccc2f281590aaa1334931851f0bd207cc8d58d011b2a1446379851104ae345ca5986990e3a03d432182692bd1144639393a308065c34952435f86ea365462e8727274616941bc815905e21c240198c75135a14441af86df2f52154c689816919c23baa288c0e50e3a0e1c9fe897f12010d7e1bc802900660bc439393a318ba169439983750012365463a8c610bda067c0ac8d1327fa396c1af81691a7a10f42884d3d86ea05a47758113266e) (ReplayFast.packedGroup 6 0xde401983750e6608fc5d18a5517b205f45d98bdf03f20b2443585d309da13ac5de8bc7216e2f440a6868717c50b265d18a5517b205f442a8d7b25ea2f4211fc009006600a45ec85a917bd03b6019800900520b240768bdf17b216a401982c906ea03b45d1823f00522f640be8bb300122f7c0fc92db0721144e0f4819e81db00cc164829d01da468411f802918fa05f40048c830a261d0a423d1f124b91d0e14e91a10dd63f1445882812b5616ce34c974081db5ecc0768009006600a4164823f06ea16cc62a8c4f189207e41c8850d0dd61f844208871064614c43018c588b674a543ef87e124ee200c949817d23fa3322076c00900660de401482c9047e0dd439981370b6207e4bd985b301da34322d8d2f5197d0b261648951047e211c399872711ba16c409b92f50e86220a46ec847047e0b240be89510012237448091eb28d924060be86eb0e4e4e8c94a87df23d249dc944890118392376423823f059205f44a880090e6604dc97a88dd1646495c65d48dd8e664bd44a8823f026e211c164817d0dd61c9c0fc93a32a061fcc46e42c992a208fc00483750e4e25544ba82c91106190c4b042c991064c7432181f905922bbc2fa8c3892eb30b498e8c2509da1bac7098c2e92c71a1c7c6495592a21c141ba87270e32190c4aa8c2f0bea2bb24aac7270e0a1c64321895100120dd44aa896195ea17d462849558e4e1c1438c864312a24c741ba87330dd6593c3438c390ab24bd46224951847e1c1400483750e4e25445cf8b9712aa1c643218ba10dce1a1cb274955972e07e498e82c917312546423823f02fa1c9c98e800912a22ee45d281f90fe64e8c5c34951908e08fc0048951175e0de4004823f0e4e211c0be89512f761fcc9d18b9092a31ccc4a88663175a156497a8ba892a305f43998951175a4bd45d483c50b52563a4a8c73325ea1b9cbde8bcb0a1a0f147cd49018d0e203a3f9c7f32511211e0148727108e2eac58088830c8617d463c48478e4e08fc00480290e66211c9d18901182e2cac4a0d52b198924064748c19292e4bd465a48e98dd621ce3439502908f2f4c422cbd50f971a1c37395028e2754ac54f423f806600241bc8727047e1c4c9d18aa88e271c9c1ba8379006608fc38987cb263a29cc55686872df625ea3e5c72706f200cc11f87130f962a2c70a8aac907f590c97d47e782d202140888113217d1f2e39393a3047d1c4e9d18a54859313b481b423f8e4e0de40048033047e0b245278a63145e54ac55242c98e4e0de4019823f05922944331c6872b790b263938379006608fc16486eb22ea11ee3438aac85931c9c1bc8033047e4c74441864308f60de41ba89a3059211fe2fa8a6488f7289c70a8a3085930de42fa8a8909da5c6c1c68281100e5d043ac86b4847f291c54188830c8607de51296eb2b9229fa074c6f7282100ce0fb823f0066484c32e873325ea07dc019823f01d24a543f387a9059200a41bc847f271a11ea23fc03303ee0b241bc9501047e0c1c8fa8687153111eea8092950fc2200c8fe8a9481d30b240fb823f060e00cc8fa950108fe03a43438c7081d307dc019823f252a1fa445587df24ee00240148379060e47d4399853d07b642dc074847b0cc61c4c53f8c7902fa0d62389c68d29ea26ac63485f711d111ee94a87e70f521f7c8f7830723ea0de437b919d0d0e29fc63c8c6702fa486c0d985c908f615d2331cbff0d1a2fe2317c4eb0d6d0b260fb823f00660024014837905922a9466285b182fa5dc22b6c7df24ee4a4a164c68703ee08fc0199074847f0b2428a8375001208fc2b68c370cba16c462846058dca37ba2d8c6870c0915b628a90b7076631443298604859307dc1ba8009047e00cc62182c90d0e3142164c6e510e2203c45091e910865444628423f86ea5ecc01981f706f20024164823f0ab61c2c5798d5524cd08fe1bc8375295e29ac0fc823e85935ecc1ba81f700665404614423f8726533440186c3277d07de019800900520dd4399823f03ee2e7c5cb8b9d05924bd45cd42c983f2156c885934c83ef002437281f7059222c4299c68717b50b2614e87310e660dd41bc8029001200cc11f81f72f6615b45e98bcb0a1a05f437291ef24ee3a1c2b9928908a616945c782c911421e8c43881b3013211ec3178bc0859314cc16494ca8a671c2ca2f85328593100c164456d97a62f2c286817d0e161b941dc8531107e211c42291ef0f56226474385730366114c23d85a501322f04257856d03423a94a2f855d12da110c6b0456d8a42054c8c14533aad61c4a164cbdb29ea2f720fbc23f00520de4385803305922eac0fc81f70a66169463045338a2a5c8c5c689f7071e0514402855111461c145eb94f517a907de11f802905922eac0fc800903ee5e82164c5a914ae08fe00483790e66293c11f855b25ea292a11fc3790052293400482c883f7457cb724033847e00cc004870b2f66517c01483790a6607ec4398bca8a672eac4808bd283f7002438597b3047e00cca2f837903f60b262998a4e83f7002438597b3047e00cca2f81fb17722b5433187131142210485883c517b507ee164817d00121c2cbd9823f0066517cab68713114205d642a89b8806705d4bd9800900520de411f82c9053a15b401981f797a6156c5e4403383ee156c525803314ad07de5d68955149e2b544a8817d14ae))) (q (ReplayFast.packedGroup 6 0x15340f681590b4a160c07a831b06e20b940a388d2825315b428e87e30cfa1ca43418e090d2a11ac164826f26921b8439188832ce61cc439786850ad601ac01d9647025604a40ca82512be641740e585530b4a10248bd80832e1a03d423d824d11a7308c9fe88c319be2dd223dd70d2ce60b9480f898f27e6435c0b2847b11a638fc7af8eb691a717347818f4d269e3e8223dd53b28f22f7a137c7230e621cbc34288d326921e94441870516261c2436c96730a3a01ac137847b0b06153c0af816302ae054c0e6824b00765eb403f836d01ea0b94b8c8b0b21bd11ee378905d0b4a11ea469c72f00d6020c040803b032a03d446981530e121b6428e812f03320e0a46dcac3157e545c55d48d38e0a1c2413789608c0f17248a5433f8e0a57cc82e85450c1106560ca85c120b90b2616487050e02199a164c6431c1219f434a96730e461a0c23587310e5e1ca4342851d0fc615b403586e111b6234c9a482c9067e57cc82e85a50b8225542a9978b12ea591c44b82f5039603d408789770c0e24044788a5092ef181c48097bb1eb125d6035807f01ea258617c82f492ab058c8ad866c867f14742c196cb0a9a058cbc5915b2e890b26704851d11a64d2439486e10d2a59cc398872f067e0d9c2c196cb194a057c164433f8a3a236c397905d03de1694af987230a3a1ca4370833f11a61a5439886851c12255219fc33f27465d124aac4ff0c8601ac336915b0b62059492f89518c0e2404af68bc292031bacad2946a8c0f1b9c9399085101e1afc37d8b0b10f62cf430348db8cd2234e0358081087e5b4401d47e3812e59ec397867e849b0a741268146869356bc1a447a580ae0f9a304c0830a0a020433395de863f05ccaf9831e8adb17f42368682863f0c7c087847f83c2084223dd47f24e50d26baf8cc2863f05cc23d806b021e165c23f856d012e0c7c36e86d502ca0784035810f01ea0bbc0af83492b8e0e0a18fc17300d6043c23d856d0b2e11fc04b814928360c7c33e45b1870655844cf456d8b2e07842c686db0d060bcc6d1447f81ce11ac2c5858d25761b6c341447b8b2e043c0358095258211ac2c5858d25761b6c704867b063f1cc434a925f2af50b260e193a9034508fe08c8506840353aca0c41f78db21b7431c41f583ea32c43488b8083eb1a3c3468b6c82eb090432b933c829b135c9ce40ed8d1222c2019c6490c1100a614885ff046100260fb8379006600240768aaf029a00a45568a350c925722014c1f706f200cc23d8009801200cc01481f7029a0dd40ba8c550e6616c40fa8cc882eb00cc01481f702ea05341ba81f904020b243f1823e859305d40fc87e3029a0dd4164817d006607dc57c8201026e149c00483790646090493342c9829a08040ba81f9006600a40fb83752e2a1e943d091e923de26e411fd685189d0806bd9817503f200cc01481f7029a0dd465c8261189107de0ba814d01da0dd4399872725ea07dc100823f03f20b2418f8c4715e64e8c5f683050dfa096422dcb5f071d0c7e0a6817503ee080422d823e859307e427181f90fc604dc508832327462b7412094dc847f08040ba83790e4e1ccc1ba80ed25ea05349d188830c8608fc164847f144508fe11f8a2a85930c14286831f0ada0b244d1456d8bea2aaa18fca330dfa2404518423f9106190c2fa8a98840305d401483790e4e0dd4076820114da2a8451693a305922982100c1f70e660dd407692f502ea00a41008c41196e2c840fc8727274608fc607420183ee05d40fc80290e4e0dd40a693a304021f8cb424201a92e2fba0fbc02900120de4393873306ea03b497a8175029a07dc6638c4b16562a7465996850fbe1facb8f93a3182d07de393873325ea07dc5378c4318a604dc9d195fb17e20c7c3ef8af50fd657e20fbc72703ee2a9c9d18a63059228ba0fbc72702fa07d465e93a318224a4c3fb8b230fde5c7a0fac17d02ef15b4b424175829a03b4004837906ea1ccc0ba8c2d14fa320497a8c6f026e31fc2f88b03048219243438e5882eb05d401487270e660dd41bc80ed006631f497a8c6d185631ec53d814d16024e8c5fe86fd2d0a1f7c3f5971c82eb1c9c399803302ea4bd4a01873306ea0de4076817502ee4bd4614817d18e605345fd86fd25261fdc3f7971d15fd05de97a8a7882eb14341bc814d01da0dd4393817502ee1c0438c8643040207d40fb420198624e8c5f38c2f060a1bf448041f582fa138cb4285c92b721f7a0bbc527006600240148379053a4684541817d2c0e35ec9e1885682eb0534076803300520de41ba829d02ea05dc8d0817d150505de14e837506f200a401980ed029a05d4393873302ee05f49d18a5915021bf4183850d120229fa0bbd3a3040105d629387330e4e05d43f681f5274605dc8d041f584020c1c0fa81371502296437e91f31449080653482011aba1d0e46988da829b03b401483750e661c9c0a692f50e862ea45d58bb1172e14349d18b85061a1bf45d789018d0e4ba23a1c73306ea03b40a692f5001200a43a1872712024e8c5638ad515a62b240fc817d0fe5240639393a312024c243fa88dd12a22f4c5c7817d251125460fc8393100a1fbc5c8971f17c124065cf8b9b03f20e4c4018cdf0d0e2e8246ec6e726591d0e1ba8379148a03b4529814d0e4e28849d18a4305930fbcb8f423fa75a5c7a0a6c0090052) (q (ReplayFast.packedGroup 6 0x49947f343318dce529a17bc6e106d65c0a166c6dd0db21b7c31e915d2b750aa633d868105da5c0a128c4ed09d630d2126c30d060e2e3a118d53b2edd029e05389ca835308c40d581a91d6508c600281a71c7508be35590c88453024ca3e4147976e2f341e08bc2814f38c40d681a71c3d01fe953847b00fe46a43ee909880ff18b431980a7004608a403f82e904d603cc52b407f814e008c928816302ca0c941a7807f266e1174522847b254e1f74166814713624c3c77583310a5618c203fc229014e01fc99b8633148a08bc39887331a8a134c15496ab0966365414a422f869e0c9411480a70046494403f933702c6059422e8a4508f608c4397824d045e1f749878250849b18cc39786df053a45a41b78d450afa114c15487dd261e11c48cb859b132508c61a78269064a494499b816302ca18cc22e8a4508f614f41188723049a0bdc6a282a908e212cc26f8a590c69264e4c993f31e36298ca9c81f91fa929663ee899314b2298ea7d823b047a2eba52cc68b1e7a4b847318da91db1264e7d68ebf1e3a36a472247dd932650dca1c8657162918d61a78325266e058c0b28251132650dc5b242518c6226c431a825106623bca31ac635169a17d45c046358aba2d046aa8b628c632dd45a28abb1aaa2dc2126c723266e09322a7cccd0b523342198ce7d1fba36347a142b99fea17348a342a989a65cba118c6d10e6a08c434a916884631b4439a82b90c6a073429e86df0a160dbc0b985eb0bd20cc42a7860905721a1414094d90d264dbc4f082311fa654ec806423184621c7c3ee8fd32a760aa22a7c5e90d0a153c349867126de409c13791172a76517a2a7c5e9053a5cb44d8936f28be09bca3c8cd12b922cd2198c5e90d0a14f4198829d2e5a44644f0863129b2226442d91150ae64b642a746319cf63d047ed8d8d1de10cc634294d90d264dbc88c889910b615cc4f0911525b20cc42a7c4271616325c69a8c94866335e478591288453153c11482e9066218c2114c54f0c6a11ec11487230c621c64198835084632df411896a48a9f18b431987290cfa4cdc39681650e5607343698729014e008c928802102c618cc52c916906de35144f5854e94b31cb4394824d88ba08be95382d6845318b4319867c814f4cdc0b181650c6a18cc22e8a4508f601ac04280d901be037407081130222029c01a8521049a49442a8961b2f7204bc31887290e56341416b84b30b864fdc0cc822f14c6050c69640a7948a02140708633022611ec08880dd01b24cdc0b2862d08ba01ac01d8229044e296405382cd0c5a18cc79884ab0c621cb43958d590386298c66e814327e6346a531cceb19ee33cc0028cef2daa33a252cc2270c5a18cc52bc51d1ac5291621c8a3580ae289e1d394468af3002416b4411882215e24fbd12f227610348a149b19e9e3fc47478d8d1e11012e23e804b081a0e5c1fc9767079526ae0e98fce934702240478e28931f5de493d497f90425ac24bbc65f213125d61ba836c814b12dc23b84ef255602924b0d5952c410f36295804f079925462d289510b923c5a4a8c9511e9125567968f110b9a3cba4a8c5cb1e29236e29288da9203281428f94ba91e3082c2ce8dca91b7148c01d48d3a79e1552448c69719b50b2e02381ab0595220640f91c32de108fe97d80f3047d13d62c8873f0a3a4e3c38085b509ea15421aac35524fd1f8e12984d71fcd1e7e02c824e8de31a542ff82910cf918261ba82932605181e37593e68adb1494097447b887e5e2c31380390f3e037c1364349a35657a219fc09511210b260f383671b3d0a5606e80f10a0d09465608abb078a2ada019c5f1048200ca0cac6ef26fd04a644091aa814f14743f1856d0cfa1a0c70486850e461ca439787310d2a04a40ca80a6846315742ad8b60832b190c03580232c8e14740ca870504565264ba2843f22b64bd4042816502c642e4aae854f0b4a17b44a841958cce19a4380915b087e4932053c67d0e52147409486950e461cbc4418195014e03bc06e85c10b12079cb8682fb2149029e2b6851d0fc61a0c33e87230e5211ac094806b0046591c0ca88830d0a5c34053840926920214118854f0aa61694378970d27fa0d22118c16326d2435a053c56d0a3a1f8c3418e090cfa1c8c394872f0e621a54235812900d6008cb23819504a2220cb3980832692029c0af81cd049608c414a8d9f2be641742a38608814f15b428e87e30cfa1a0c704869508d604a49a4806b010603d439188830e520654b86872f0e62008cb2382512ce61a142b580a702ca092c11886d92d96154c2c185b522f6072c23d82f5028e5c6418f88db1f45029e2b6851d0fc619f409487230e5201ac44180232c8e029a137c6071fda171c8a54251910600d4b39851d045608a4128970d04e203bc177836d04de066c97a833e84df07340b290d684a3008c04280df04e10656af48705045504a6341846b0cfa1a5439887291c1214743f1856d059209bc37093490f4a04a49f895e90806094428e806b00fe0654931826920d50656940851d2e7609ac07788d30b060652469c07f0a0659ccb65816320224332128c06b2c8e09367078084832b01ac010807f01ea09a41778371063504a62b6851d0fc619f439486831c121a5423582c904de4d243708723110659cc398868500d604a4010808100aa01fc2048b130aa6) (ReplayFast.packedGroup 6 0x1cbc2f644fd8ca613f22ddc4dd05ce03d227ec70b2e1a1c2c31b87dd02b21c743218a0508061b6ca6596690b7a16ec13480f509fa020cac143d387a612a2480c2672cd115b60c8856c8c6f278438587dd2e1e1c1c38e864308060564a658da52cd218dc134826709ba2404550808102d12e1e34c871093c31c2c3ee89e10e165c34201972893c32e1c4f0865f16612e1e32f8b2493c31c2c32f89e12a1228c25c1c3752cb52d9628f8b1296a313ac9b24a8b8d4e554252ec06d18bd296eb4085a902fa4b9a4dec50d2b6a4a524c4c5b525b1261e2cd85ec92df11b433d434986f2072605b85a303910c861908791193e302461d86e70d0e25bc5458349192e22c48ac927724121694468928892df47ec19047f3ad2a1fcc2d288d182e650c2460c5a92d291e463ee8bed17050d260be9362864355f41a48c9f181230ec5de8687061a1e44468871f2e861fa43fe86990d360c848a78ca116a22d923c8cc09193e1a1c649957d0f22325c38f87fd251205cc2cb86fb193e1a1cabe8bee8f230c3437d86870a1a45ac4389273116217bc46185a50b5249dc39c8c9b229e1a642ce820b050217a4391867c86930d246488c0527ba2fc21a4c349130e23044c4830d137a297432594770cb204dc508896f0fbe1fac93b8790938704dca0849bd930e0d245f688c093132e1c4c48a5a91831bcc6038bbb28022a2418694b7262e1a9c9094349869232449ee8bec8f231e44abb43498692194c5f68349980e2eec1a48b83137a270c105965d0b6a13942f38b0f1a850d26603898717765b1c64e830d2afa230432189bd1386082c1a48b9d13e25bda4ded3d70d4e1c42460c9871776301c4609479137a05ccb7b88f11385261e61c8be9130e2fc6343967497df59249394bed8d0e51e24ded57d137a1bdc3869487114221544208c91192a14348588ead17da0ee43f696f6937b55f4a438c068fdb168c4de43498df621c493987ed11861694194832b0e7209540a2869906912fb6450957d173a21c25e8c6a10d4603d25e7c6e720a5214e429857697931a4c0ca4bb781be46525cec6890d0e322a5cdc24526792e6632b900e972b543c4f84b6596ca2ef24c0c37913012e0e64f8c5f138e301a5bec1eb0aad2dd698082ce930f261c61d4b65848a2d925b0c1e72add007600e96c4867f007419f4229803a08a246dc01d11b5258600e89609203007448045b1803a16c2241c01d09052d0600e95fc966b00746ee4b21803a538258ac01d1a6d17e600e85f896270074a174af3803a495203cc01d00f12bbe00e8fb495bb0074b5e4013803a004a0a4c01d02912b2600e8d38957700746994ab7803a58aa106c01d04192abe00e9682954f0074aba478f803a1e3a551c01d2cc52a8600e94c6953b0074b204a95803a591a540c01d2c2113ce00e84f294f30074b0d4a73803a57d2278c01d09e129be00e956094d700749bb4a69803a36ca533c01d1e65298e00e8d7494b3007473f4a57803a39d2522c01d20c1285600e92ba9417007498c49d7803a4be207ac01d01e913f600e84fc8077007401d4519803a14624e9c01d22a9273e1d88fe68beb195c2fa49cba0be1b047b149c78dee54ba4e1d473193126f61bc80b72bfe072c229954e934b17dcb3f49898d0e31aa3cdc79b0f0a04ea4c3c6531871260634b80b705a925ce89891250ade3e5a4b8d27701d90dae1ba836a92bb1b7418892c70cf9251e149953f04a5233e00e83770326233c2369568923f590c95e477f8efe0da4b6d491b89ba4c1a3bfc69308ce092433f85f70efd138694e8f370db61654233824909c2162a48ac01d11b65b0401d490b8dc20ec600e83b091a35d4c649486d828a4b623ebc01d0d2a182414982530cfe1b74b2280128d6b0454a37451184ce5772075c11925a900ce379803281b71b7cbd540718b522832037c2590c9e4e1a035c6950cf9018625c83f0805b15ac237402b9b4a18f200ec51100e201ac436834f005a018400e891f122a246c34386672b96468a00ec02b003a1444436824f00c20d3c07580db00de01ac17f89728c6b137c35a462d8c9637fa030c51110da0d3c3168061142a245432f806d8de654ba030c06d0a2221b41a7862d00c22574120838d10060c2e43c87e125ee1f5a030c06110d901b6288886d069e247c030c70700e201bc2fb916080671a1c329929e805b00b44858947006609044e740338a2221b44a3834f13ae00b4485832512e226044e9863f114221e43f0831d06120c2c016890b0ca2251c468807100de01b40358061003a00ac4e7824f006640946ce8ffb1e3a01141cb86350e8e1e346c5498180e201bc2fb966892e3190c316851110da251c1a789d726e61b0ca9740e9860a03a24a9c379016e241e34b82d690db241c436493d818e01da483cd9b03e618b4038806d0aaa1694b4a486d90da254c4c489071279254e5058510920f5b4c48386430bea2602436cd9b12a601c403681f319f63694a2b85a512e24f2c4c48a0d0ab61bd42e8898710da508445194b0932707540ff46358c2e1854a2945f18be25612318ce090db64a72316c63100e201b467d8da50b4a4f4431696928c632694038806d19f636942d2862d138e5b4c39f931d0c86270cbaa89bc8c5b18b4a5e89c28c5b01c403794212932190cbbd457d85320dca1b5c29325520dc436e831103de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac8c24ab98d1a270c32c94789387194c6728ae10dee1b9438788a110e2339457086f715fa1c3c45087f514522ae456793d3138638f465b8af099cb194c6724e9585d25d02735c69520c50a965268fb1149506d615281b49aeb1a1c3448bc29a4b055c6924d5d8bfe480a639c5971ae9313e2fe8d5c92bb1b9c91849158b3a313a2b6d55f0ad90d961b2895c8eff39ac48a44e18efe13820bac68702e909be2d2826e86c7024c1b14ac9885631ca1a6c10b15910cf619e834c9cff1a1ca0f4b178aba14ba4e1c68d14522c5c4e18ae09cfb094c3f1846e9c7b38f49874e7b8d1a54c273ac4fd28f1347668e92989a4b17042aa4d1daa5a228258ecd1d1a4a09d466c4ab995722c726a6cd4d076d39ae04980970b15398e384815b0a42566a71cce39164d029607e80a49cb71a64b47453581e614d24f3c2670699235e36d89e6914b1684010960e880b229401d86df080a155a386c6e5248909961328d2e8a5f04dc46b852f0e19270e37b89c29cb304dcada968a8c5f1a243174e45af061f9271fc4e92ae22ee25b4c6890d162da25a1c6890d162d0a56dcadb11f938f662e805b1c0138e67dc826516e925be05580b117a225ba718c68922e938a62ae90b095731a343478ab8963b2b043488b1c9c3f076ca0e4e1d8156530a590c2911641163e345866f2db22dea072c09501220364072858e9c2b309497d4e13a4d605fa707cd09274219fa706d157296a1542703d645033937c60b085509bdf195c5c0430180b20c026f2c689195537863448f549bbb1a2c3438ac09bb7334455681f9190d2dee3438b7a9baf1a2c4464dd189e646b26dfc699117d182e373860a951f13b42748a8e9b67015c54e4da38cfa19fc2fe846e93ef0ec44fb803a92df345c04a83b112de00ea6cfc4dd24fd36369448d8d229d2dee3458b7a9b3b1a2c3438b589b371a3438f4d958bee55fa6c6c28102e6506a6c5c6e72eb90bf608c82fc87130db41c48d8786da079c1b94d79816a00ea337c68b2c1912ce2ff866e85fb590c17e44b18e661cc425984b1052a044c579466f876219bc04a8d169aeb4a1c46d85889ae3064c2cb852308da16326b0c0f329b52d9eb3a8cdc93ef381c6ae466f876219d433780e51ac1106eba697492e9d1046208841b1aea44ac20a911e882310444fb44179ae21a343478b66882310448938417223935d6210840f226d0fee1d783fb24fd349e69382ce9ae32dc43488ca285371a4c6ad829b0cf532368a68c8c9ad713dc34991a49ad31a243438cb09acf1cfc38d4419a21a373c20c910296fb1b6436f81ef16f935862fe8d17237a1a926aec4651ab5356626a867e8f5f11ac3d74d3d8d161a243438b6a824b04942a94d3985c64e6269bc3a7238d34ce2b78de4993734cc64d8433084e10b46ea4cf3ac5e5014a068cf296cb17dc452c8a516ca00ea69ac11d2d5a335a699cc9b1a6610a42108dea9a67376c217912a9a2700dc1f24b1b89da13a458d4c9b9a26326c21184251be1326e6f3842b2285323664684eb193533be2d085a307bd18566778d348c2734cc6d046118c22184c30a90e48c23410c308904e9a6b438ca058dc29a67410c20c90469a5f00f433e446988d219ea14dc2ed0535346e68b9187007a17f48de4d178cfa19fc04b83b09a2744bc89384311bad341681d93db201914062468500853f3fe4723829f205d33ee020803f000933cea028de093a71b6c36b89d299df33bc6e084151b7933be20e9408845f08bc8634ceb8f8609fa4c4c70902b22622674d2932f4e4a52672c68d28f133862ae950699bb54746094cdb8b4a54823f6c7ed216132f604a809105a932e699b8da093870c144e14cb7a512069cba84cb38482542a652c9f11943254c35a8980992f09645d84c91a7d62a740a54c8baa5253ec11e8b3e93971a441e089ca9903040caad42cb81fa0b2a256c40b095931560818c548a2317ec288494786ea251a63ac5bd2c69268e04589a2964335a433e436386c62c82639c0432469107e263841e959302445644c6f8cae5a22636c1d92d9131ae36d9578968314745a04c698cae5d521dfc319077d31860ea922881a30754068425f84ea097a256c4310959317634a8d2e98ab12e48484c538e02549a55dcdbf15752a9eab38aa6989f29140e34c4b8166017a117c22f217d1fb61dc87ec98931c8c39382ce86030b041804c4795aa156c5684c43983a304c5c8950914c931060f39264987b4a3ca858bf29877065c61d858b0dbe592a61dc1970b190b3636982cc97f3100c61d86df02ae592c2aa46518e161944adb8bf898771c1420192ee93a7562c4e9402b8e0a100c0154c378d224f5a608cc11059d1e463858790986b22c48ac92090b924b420cac697032930c694d88c2985b03d40cb95f2985317e431c4b279f7230a20e6c059039915b655081cc82a305442b646378e4618da325c65f0c962c9c5994c2984da0b8c1674c2581be03cc282479d9f721e72611c1e72655306eacb921098235414169433d85c60cf2607c0e101e20842604c3112ed61efa328c55b0ca25b8a593c55b164d19463288b2497f32fe45984c0596922dc4a848b7a97f759dc44a4bf98ca2333a5fbc51d2c7d2fc636d858697df016c0e64be986fa0dfc07a4bbd80120b5229ec59f0a6e167c28c83dd0a792786a5481688f3f0b3c3cf82d28c6f) (ReplayFast.packedGroup 6 0x429ebab847307324f343b05099aeee1592848c41d210b0e7c25f93e12df14206355904ea0c311c41ef40a5853a029245ac8b51021363623e9434916f4d747b340d981b2429a431c4b72089036606c80e110c6037c45b8faf14d240ca45bd0811b4200fc82488632122418482385cd1a161d843b2876d0f663be47b39085208236342388477116d42168408da1007e424468587610eda4184823847d1b19248e7b388b7ae02411245ac8192f2d218e83090472096218c2e3904890c7412c84c8e4710c63ebc08a903290c742140ea9061208e12ec84880f701c222d441d886309de11c423b847d208a410445b939c916b42443b196f8907322d441c88251245429e7239099821640ca848d061208e412421790859b4242060889032a0e320344914ec3835a3b0c6c9506b885210cc20e9041209a09cc82150618226045c0b84d8d894a3b024eac6e713a933de67b873497e31f545f8867c99a7482c6c646fd8dfa1a6caab414b816e4dac66984670d2e3824378867f0db61b7436786d5051a5b6c0a58aef04b5414e0e5828129a527b60c9829313d93c7627e93fc99a7064429296da97cb1a541bc82d7266a02c478e49d784960be4807414b8b46052c4eb85869677334c59d8be493db0dac4f64f5d9eba593433f503d8dd61a2407692d124ee3a9e0f98ea6a0771c94391837901565d64aaa502b8b4602dc1bc902aa06f16a40be92daa06302dc815c38d10061fd4a6292929dc71ba4a7e44f18d2e13c47718c90a04f1becaa64e458d164f8c11d8e44967717d459d4a8b89fa2ba448cca8b1231409607f9354a03742ec5e84ba5974a2bec2fa8c5e9f8b05842aa44198832406c7e2501f8b065b32097c6db0dba04ba7b4c6e71ed117c637a85f129e9406e217841d220140662b78c6ca0235c4c80897112a862d32808cb392e222e0266fc8410fc22ae466f4e7d9d5a39f27ffc2412c61279e36f86d713cd3fee1ba829326f10cf636a86dd067a59c27fac22326f93f9608495049bef1c8c6fb4fdd8c8622b27edcc8b29f62ebc11d8b589e6f154c2aa851d23993b7e16a82d71d770b84a1d4cf38e4e1c8c17c92cd11660b5261dcb712a362f3245cc53f1171095e64d825719e51dfe61d877e9bbf4aa436e82528d8f1b1c6ef920498770ddc2cb869308ce3aec79b8c3b0da21b6c2eb8ede9f731baca0a45458a8a14fc8d9479d9142227c42a915919d109967dc82650f3922d625b847311693f668fd93f51c850d9e1b390fe891f1e2c40c84c52032265a246c48d091d3f1e14682d49f8b372420a8dcc8d6b1ad42f34fc181e649627dfd65f2755344e0108d129f7b0edc2374fb58e06359a7d5c4fd070914b6360852c9f37463c95982d296df2dbc7df414f829e13fa78bc4d50b853a8e16a86b505ad06a60d48f5b035244f47514a8f94ae0b5a543ca8f150d1d6e3ad8f168c371be430d4f97862a524a618cc310e712c362ca846716193e462d491dc9f0716a464a4f698dd21bac5e64d1bac86346a7afc23319492d2eaa08b4a97f75b0c27f43458e061bb45fd83449eb306dc1694f558b42563429d4f4d878a2efa7a1d0af07c614e27a0d23b2cdd3cf61888fa6825317f40944f339f5640aa798c693253a119c6cf463997a218e2797c6991a89385e5e88e169e5b345c34084d702910b0e34b82c301d13c7614883fe9e37147c01d4f15851e5caa75bc5991e29146e0f1959a8a331a542d083792aa65dfcae683db07aa1b6c28d85191d6e2c82448c0b507b2224278bc3872ced3c5628c85369e23015c1f24ef3ab620f92778c7f51d4d3bae2d180b329093ba62fb8bd12afd3b8e2d180b329053b7e34991ad0cf6356c056833e9db3063c1b94d9f9b3e19ea48dc46500751dfe1bb8ebb0db6246a1ffc5972b421dfa1fdc3ff07f53b1e9fd8e17053200ea75dc4672bc9246e2d184671c123cdc0c98c3b12353ade34a8e7d2c1e0aec340867d09ae0ed2756c03929193a9ead692929cb7396c55148cf8b42064c467958d1f6118166c68e090ffa1a643024ea586ea0a4c9d98e01189e024405a8a6f154e35841a64ea1816a0f9274cc2930711396e14c8aa69bff16943184d5d851603d26aac6992d3533a6b938e5b26a513862338253128e1b6c2704b899c124a7434c95ea8cb30a4cb4d86a3071103a62b18659178633a427e86590ac6319c54880e9171232aa674c6590ac6319c54880e919563034a848ca32ee616a49a48ca881d3158c32c8bc30cb2158c6338a9101d23034672c4fd00d903a66729581151603a2672c13713ca328a62ec65f165930b618b8d5c96a3228445587e10fea202c67449c184b22f82302c8cb2991158e34489190ac516de6df8d948ac7158c32c8a7f0b6e31fc3028e3d185e37fc27e8bff2692296c63c46058cb216dc63f8a7f0ac62d64372930f07722d422dbc9e50ac7158c32c8a7f18e22ebc09b89c1295e3a7c3028c5d1c021a549d985b7004a02a436e8e7d0fc6590c61646058cb22d64348860509fa56045ff45638cb229fc2b18c2e996f00241bd4563975e0c1c2b18c708a630f1c2984bf18502576a5c4c1f9296516de7008c5d25523e9c9d9834d0042079c0ce97250fc616dc2358bf0957304dc191860329e5196632c84fd17d9270e2fb8ab68cb32ae44e1865917121bdc38788a10fc232cc3728d7510e12e266aa8b8895e3)) (q (ReplayFast.packedGroup 6 0xe8606c977c81a7412482180d3208241b482384150741034e821904901a6057c7908ec1081e0fcc1d0841fa336412a069d04908160e8426f906d088e410482680d30613057c79040d3a0860e5c760852b00d207cc023808901b2347c08e83f32096078c20f93a707ea034c3088cd71a6a1d3419f878d0f2a0c24817881310a2085c1e692750ac9107e29580471036207c409884f0792158424091fe87e75acc8e296b08743410c8248ec1208e005c07e81a503563d9c0af8f2107c20fcc82585c707410fce2c184d5237d0f867608d210b8a0e8482585830bbe27ac2ec8513006e5b348db8361207d0e8608e84b903b6123c4c78837109213bc3168566863f114c17d8ec1008e412406c80fb03aa06b42e49009002e07fc238906d0f62410440e96b1208610f415042bf9d82412406c82a1091641042958471075e134c8e38453057e412c96c85070b8a0bec0af909d1f5d0bee6d080f900e90afe2b58ec10a8e160c7908f6703ae4e6a150c4d30a0505368248ec1092246149a48b0f086a10ec21e9041209a14ac81983011ff236643008b2480eb41248228ec11b42010403a9047085e171c03b875f0eca213c14f814d1e3e410214fc819208a134c26b9043209e1a6cbc0414da09201d482385c71b4210bc25d8ec1008201dc3b4883d09de11c49ce856b26920f7c09ecda12092411c2178ec1008201dc3af878b2d663c8409e881909760534821844f0c8601841fb83a10c35053616890c4827b3b040ef81e5116e3eba03ad0491b42036426580750a0a3b0402080d908e212442458e47208210a415081a5035a06ac7d794671ecd01d626f90491d82368402085c500ea11c427b849109163bdc7239041085214ac03b82a112da1d843b281ad0d16204c4278c5b07a215a432992e080eb17148248ec11b42010409e80750ebe1d943c5884f2d663c840a68f25208105366d080971d82010406c84412236413421a9043083e413c81c903e827b368406c813d0882446c9218dc5086a0c048218e47222a442c7b3413d8b8a41247608041208210a42958d14814b3b0402084cb099a41146b29042814748fc03b403f8b320f7a00bd033002e433400b813d053a36846b18ec10146047c7b39047008e0a842388477208a0ea480f904b007e3ebc15f903e802f358c00b805d1d82028c08e8f21023e3d9c0f29047008e036498d904d010a057c2058faf20921734355904f206611541739045014a0bea00bc09901b2005c14e814c802f411c07e8ec1008e02843b7881d063e41346b1829f00ae028c08f8f6701260474790801701b202140af840b08723ebc82490430b9a18a425c83f303aa184481f8a1520950c7e14f8d6301b2169a14fc29f027b368486688ae81473b0402390471ac641246c68e1901463684b7c8761246604f429388af053a0a8423892f3053f0a7404c80d9029b40cc6c2829e8147358c06c977d014505261d48f472309028e8238d632092363470c8ec1008e028c2388149027a1e043c4879710a2053482585c70ac105361d48ec1203e5bfc7b3856b2d4e3ebc18f903e8293411c6c68d630752028c23880570a4e0f84222904d0d56413c819814d1a4a1152051d047208612e46b190491b1a386407e8ec1008e0364051876f0ee620743c2883d027a13bc62a85270b8e3ebc82583f7162a0524222904d2262184270cc41522a6410a6c6d0491ac6411c760804701b2411423b8d8d1b42386420594a89c33358c7608047208e412482284771b1a368406c8e192efa410a6c6c42f0541358e82390411ac610848244d63a08e41047609049217a1dbc3c280fd0a563d8400b8d8c906b025c76080472df20a842389185203e15ac88f8f66894b125406c8e4323f612541d4805b07cd00fe76081ad0b9600fa0a4c8351c8e03f41d4904309723b0402b83e108e241240a4815f1f5e12949558c548293025c06c8f210aaa36940b584d5162a0b649208f67207e160c53581491ac5457620a9048a2a7102c06c915d2952454a8aec40b075203648ae91850afe458488d9046a2c3137c20590cd25ea015c1f0515d8816036424594a9219945560448ec101b204740ed901519ae0b643c682290eda12947d751539b42454c2059155091643328aad18528620f7a8a9c40b01b24124217904722f2122c2c195f32c31447e76081ab023e1d7c3cb818303b2412c81f84d5223d453606c8af3227b40cc172903ea2630bcc81f506d8752015c221906ca24b15ac8bc511d83e605aa695cd2b0f0144562e29115223a3eba88fca592065447626580972066296481f5115811213140348ec101b2075407d81ad26aa07fc16c87b115e61d2c0f28cd71e41442e76085c503564124636cec1023e1314636856b22f24104883d6b12b263d82872c47108ee0f8402d8e4685a31c7406c86ab20660b4482750bb808a342a411d091209101f624a9045096e102c21c84371b4241340808863107620dc3b1882300fa0b6485d9600a1bf10a482450d7a2be36824c9c41d2091218e238849510c613ba01fc0f92df200fc3b2904b0f66264a866d0471b4210bc82450c9899a481a150d6f901f20a8277cc2d901e9248e6d0807b2df2490c6e2926d1c8d0c9e40c878b07e2005c93d403f820600fcb7c87610eca1db43d980a3064e3be42388922a18b10dc82650bba546371285cc2ff2065) (q (ReplayFast.packedGroup 6 0x411c82084210b8e14ac2b08ec1023e212c42492330f163d84b5981a7038103160698e4700ea014c8248ec101b2410c06280bb08e2124424a904703fe4102062c0bf209641248218ec100163d9c08f80d31c8e069488384a5208101d605f904b00163d9c0698e472092114c06c8da100ea411c81984cb092205341809043083a03140d2976918d90316760976501d2410429590992d6102fe76080d31c8e412405f8471092212548239041018a3684bab876110265a8482182878a8e05b2062c0bf01a6391c24a90410922411c23890491d8203140ff904283833c8407ec15f1f5d031605f80d31c8e03f405a80b71d82412424a90410a56013c248904708423bdc23880c500163d9c08f81c11ff20a1c7b08a850f1210fc40b904d0c020f42143c287112e40ca143cec11ff24124820852b1dee41343008c4502fa478465a41c1817e034c72380fd016e49b481940fd8496034c72380bf092a3bdc82080d91d82002c7b3811f08e2124482381c10172069407e8faf20923d843c387652eae368402784210a561e2440b83c907360f443c087970b4a114c68f8ff90c0645bc0c1815f03ae3c820e0cec1209214ac027842100a601646d08ff92eae1d84409923307a25464a2640bf89aa3b040058f67023e034c723904901b20a2482081c1017e02f4b3981a5004a36847b090cb08de1e04063856b1a51070676082892082013c26a800b1ece047c04580d31c8e412406c829d03820094029805908de36847fc856b00c610a49ae8faf162a0b64146902f042e0a1c3e687630e925d5c1cb9047029a410a0e0c2892082031400580d31c8e036405d81a501fa3ebc0e0829e8543057c6d040fd9d8241240058f67023e07448c480fd208d0a7e34a809701b2372c58a828d207e285433e8d1711ea0e0a144c0d3094a391a062c00b01a6391c8248ec101b20a7c062852b05110a7e00580d31c8e3b0406c804f0513410424a836b1ef503161a98ec100163d9c0628faf01b244f458a41ff916a5a82062c11f034e50a498a401985ca40ca005c0d31c8e025c06c800b209613542c181e901ea00640d289eb033e00d4010812b017602e47d3849905160dd4172879e80330a84823904901a6391c005904b09aa160c9cf904108423b04295804f03d2036404b80f5018a3c8408e8f610f021e243e48819102e5abc821918508e20f2400c81ff0a2606dc7d785cd190107fe16c8353052e0a2481740c58016412c0698e472d4606dc0b880d31c8e002c82596a3036e3ebc0dd85830346049c26a939f208207a406c809701ea0a84823904900a60314238849903fe0a5c72d8a151a2d07fe2108ec10a56013c1ca83af0792410c068c81510763152062c0d31c8e412415090470016412cb5181b71f5e17342c184d5273e41042108ec10a565b349ca83952572410a005c2a1208e034c723904908a63b042e38075018a0afc0db8faf03aa0bec08181ff0f621eb43a596b31e420794093800b2082125470c829f012e036418f80f48017040c2e381d503fe1ec43c287ad012e114c76080d908423d84005800f053e3be406842bf818a034c72384530542411c03a80532092171c2d28ec10f7a125424b90411dee14ac54b85e70bca1cfc0af8a9b14563c8432f83f32066413444b9042818b034c72384530542411c03a90490b8e12ec76081a50f7a11c424a9041009e14ac21080c509de20ec40a884d07a200cc2b440c58542411c82480d31c8e069422980750f7a125482084211d82013c23892610b8e12ec0b980c50186040c7d7903302be0adc9368f21205e3fe410b8e1f1176214a03acda1020201d2150c0d31c8e114c06c8d2109220a8482582bf034a1ef49c98da100ea03fc8198faf0d2a0b142ed9466857f0afc2c28d2101b2034c72382a12096124482483cd2c5a07743de97651f5e36848c69040879b0afc2bf934901b2034c7238491099641247608af3079a02ec9c997652a0a008482080e9033614ac54d903306ea1a54a688f2a879b0afc69080d901a6391c150904b0922412404b8453036e56847d782fb063e368407f8074863f014cb39803b22621bc217dc5c91d820e541d483af2082410c295840f25710afe69080d901a6391c150904b0922132c8248ec12d3a4e7c8c2846f036e410482183951f5e14ac2079284854312442c181e9203e5a7401b80250bfa06ec3f880bd0d2a3f9c2eb928281a7034c7d7831f20963b040d6801701fb44740f6914c81a7412404b8ec101a6368407c80fd20861074b7c82a11ece06ac865911f002e449482042a181a6368482480fd20861074b7c8765109e1d84409875f1032114c17d904b1d82160c1509179208214ac1cb93a707ea15941e684c70c8e17c2150c45301a60bec82585831b42412407e9043083a135407c9047002e0694b5191bf07c23c8207ec45301a60bec8258da1209203f47b382a1002e0694b51816c854317749fb40fd875e03e476081ab219620d48a9904081a7412476080d91a42034c1d783a1208214ac07e843d22f60a8415f815f1e4211547b38d2b280d11562fb809703ba1e3c22a8e17052e599207ec0d30742410426980991d823484823801708fa06940d58f6703ba057c790848101fa412c9ca85831ad6170a07ec0fd09764552240c3af09a6471c22a89eb25b2067222acd09012e00d4010812b16c9) (ReplayFast.packedGroup 6 0xe6402780191f5e023c05187470f1a01a2051c00b208a0e6423c8ec10a56013c05283cf023a00647d782390282028c3c040a59d8200647d7881101471e2c034d6b3083d000600c8faf0002057c8218da113263b0402080a501460694005904520860e7c03480191f5e023c69090852d5248e47238821246606dc3b48f6700f6047c3a3813b206608d41638ff900b2073a052c0a500323ebc000815f0c25029600c8faf208e0004052810105410296005904520865aa4410876900323ebc0008ec12c520a82051c001208600647d7800b208a3b04052904702be368430980410202028a052c0191f5e0004005904520860e7c76080d902be368402090492122107472396a924725d9440f88132082213cb50852b08e21594a82856280fb00647d7800b208a3b040208101107201dc8208769107a13bc23884772ec6391a000d043001641141cf84bf00020294005904520863c8400080b92d52102c1cf84bf00fa3b0408e8069011e03645949333064a3d9c81f877b1ff2013422c88270e92085c741902e8173002c822839f097e579a03ecf212086002c8228ec11b42010405c807d2d5102e676080011e420474005904520860e7c25f840b0c2601848258997014b12843c640618032466c7d740019d823c840059045208612fc2388001208211e472380611b424cbc027906f00fb207c41091c30ed224f466b40619d8204740059045097e00647d780530f7a44e40d28f672092075c2078f61064e1e02000cf210002411c238904300323ebc06c80611c8e01f46d084430aaa02862ee961880fb002c411904480c33c84000904700323ebc69090332eca016c0e782c6800311c4760811d00164114821839f00d200647d7808f01b211dc2398e472082016c7bd91391ece075c81982b7058241248178ff90002085c3a6401981420314723807d0032018c65c40198032028482385cb0206002c82284c103aa023c76080d10ef21ddc9aa9269034a069c7b380610142029482090470206002c8228019098207540478ec1074e02e49de8f208173036405080c51c8e0294820805b01720a740488127296a1dc401d8abb06a60da41098285205d01860509047208645740059045073e20740508061208d034616c80d92171029603e80a1018a391c00c90470b96002c8228839197101f600c80a1208e172c081800b208a1304760840b00fa4104027839908e613bc41d88152d3e412203ec0d12086102c05080c51c8e006482385cb03aa002c822808f1d82036421c8da100c6052403e80a481a3102c05080c51c8e006482385cb02060754005904501b20e7c06b90412092018440f881d0f6620ec068925281af002c822839f0032028482385cb0206130423984ef1076207403040a5834a390a050c183001641140529041003213040ea808f1d82412429580a11b42035c7b380fd0ad6053488e94b50346554c0fe840f208645dc82480a52082002c8228ec10a56006406b8f67029a023c26081d5030602846d0911d01fa15aca5a81a32aa607f4213904d06ee07cca198d4283fb006482485c9191e59849c78791192505360059045011e02948208019098207540c180a11b423b042958399081610f4942904281fb0294820801920923b0429585c901fa21240a6840b0ac1053682480fd10923b0400590450032029482084c10a5617241cc80d918c21584430840f104a410c22b84cd25b903f600590450032217c63040d7823e069c2b78f61284e5a9a052c183003202947908ec1023a0534205800b208a13040ea808f202a03fc81994df1b41029607e915f1b42035c7b3809303ca412407f80630016411400c84c103aa023c06c85c9014a3be481241c18866412206bcda101fe3b04031800b208a006426081d5011e15bcb53924f01ae060e16c92fb2065053682480fd0032075476085c921ae05260208d0b24fa516a07ecec1034a06b4bb28e468033412c0059045003212fc82185472239006600c903e81a306944318e428143018c21480ff245a42ea00cc1f302e23b0482480a1208214ac825800b208a036400c904f1daa2854723809308f2508c05ec11f1ecd006676080a12082013c82581ef01b200642678a67205e07cc005904505ba40cc505809301223d9c0e18e351c8e233423c88bc8143006486b904b03de036400c84cf14ce40bc824800b208a023c76080ff014210748359043209e151c16e96271e41028607f8ec10082412c00c8d0b0ec21db405e8e47035a028414e903305ca0fb205ec091141640ca00cd0492096002c8228ec101b2411c06281030b9a391c0488a15209e00646d08041107210bc68590410ebe1da402d87c9107a40cc43180bd1d9a0c0414e902f1ff2085c0fe4019818a391c82490472096002c8228ec10032410c07e904108e603440a440fda08e036482580c51c8e024450a904f0d56413422280fc829311ccb5040fd818a034a00cc0d9012207bc26c801901e9034e99b8e46818b3b040d68016817f1c7406c86ab206616ec8274075a07e413482382f32101002e0698e4700ea014c062800b2082125421c8148801705340d280c5075e134c03a800b1ece02fc82581d91d82047c0698e4720923d843c0878b0f2e5acc0c18f210ad611bc2489047231203f20a6c0d31c8e01d402980bf2096002c7b390491d82036405d8491092a)))) (q (q (ReplayFast.packedGroup 6 0x7245e0829f17720f0c71f86e70d121222150cbe91e790a7e05181c912ae14620e4c1c915a90a266aa94c8818b210442a80c48393072432b8bda850f4894a6441c983921a645d6838d100e1d6429986b084bf482c5d641c984722f742fb8bad01465a6c0358e09038a0a045e9920b175a028c1ad835702e605f435e8a4f06f207245ed81f325a50766a6488c30fea4a240ec914f118a1fbc503832b247a05fa11cd6e1175908d61ba8e988147028c5ee8b4715aa380c5ed40a3846a2f7c05182871771028e14485f717b6195411a8bdf168e2b5417c82310496097c806900101461c5c13f82390f861cc45f8428997b61b9c5a3869905122ee432a8dd6851308d45ef82878cca097e5ed8ad505f208c41258b9884732b545a38bdb046209fc3e188792ba23bb45e08bc9014908d60198bda843b39d45ef41ff8d0e37920fec71f0ffa503c1ac835b0b5e087446341df8dd61a2c44c41d583aa1a3c12282b10dd646d419181ad25a1075634788e0839f3f04966811925f622cca9b41c598a22e7c2fa8af483830f0c346865b04824ffc65941bf8bea2cba0c1c71f1f1a202c26f839303e6558a0a6c59b2e590526b2192fe8283118c191413d826e3b8a081cb3d158e2acc1228ae882034fcc11881f91fb503f61a0889481c70a2c27840d98b7e420a06bcbd12d35034e37486eb171503462c29156819314343ce40c79b4635845c140c58a1a1fb205fc5a306f202dc8298980817b02c416940b98b365342052cbcb197617d459140a38d0e10a4217959c813b32fc73a8687197501f6375838a80d30904343968719d5012e025806100d22fb2025c06100d2092c17c80a50cce19b4307804b00fa0d4419280bd1f4a05840b28eb91e32365c08e804108162ca48e1876500ee031c0648f0f131e10ec803407d84960be404e900080970294336840b0cce01a4030824b05f2012c03e80b906a202fc6cb80c501463c6419b90028147102c0518d0a818b010475c40bf881602e40f9860f02d20cec19b8dad01fe097c81a40b98c1e092c8008dab008603fc685825f0ebe000440c86230c4e426cbc0908e80fb092c19286f706a21c3c80088ab292a3f6a025c0a50cda102c333860f04960be42228447087e012c1a8832500f9012e800908d2126423c028804b07f20e5c72b881b26b659ca03ec0a50cda111c22281f300fa092c17c816301723c647498f2912aa14ac11893f9187502e617c80a50cda10fc22384450cce183c12580b911361e5441080bf017b02f47ed40bfa00a402c1fc9006817b0184034806c81733b447698ed711020fe2052c06900c2092c17c900f00da3f6a051c75f0f164b3a04ed4b31fb501f6030806900fa38b47ed407d84960be480640758b361674074406980c2197c3298b050ca6197c545406180c201a46f78ac480d3536474e801880c3404433794d900c2507c8ba8bb280c319bca6c9175190d00665848bb30bea321a00bc26f0572452a005c0e303d204bc01d400180020294825400180c241040008017086a411c005904500ea11dc723805b08e200647d791391ece01a46d081010ade04f203ac0691b42005c2058ec1008200040309041086a411c08080770ed220f40059045096e10dc826904900323ebc27785c72096078c05f4061a092005c2058ec100d23684020800100323ebc00590451a420e6429590a7208e133421d904d15923fe403087612df201ec4918e47248606fc1638301038a128a030cec1209214ac0348da1001641141cc8001002e010420590a7208e10ec8268ac91ff200647d780d9102648cc1e4847108f2391ca8281a5036e02f47b0401780d2368400b904121be005c8208069000200647d7800b208a3b0406c9049261e14ac0b6854b00c211c423c8e4700ea11cc9b7904680eb11c46b3820b19263f942b14061802e3b0482090490a5601a40b681532e66002c82280a5209613041cc8da1008200647d783c91022205c406876908ae0274b7c856b1ece42cc72340178146005c030904700164114000807504e6413c26183a700d23684824842f014a412c2e38c8900fa47ec87240a580d20a1c00040a380d2368403090470202002c822800100ea09cc82784c31d8201042389049085e01dc3b4883d09de171c143904a802f018400c8faf00163b0427289e50146391c00b81a50356344c7088f6681472794000805b2641018600080d9099a140c69080d90002029472384cd0016411403a8273209e130c00c8faf1d8211c424d849d00c23c842a385432096161c28385c50bb602847b381b92969028608f81ab2031018606c8001014a391c266800b208a01d4139904f09860284030904a814301a46d080f91d8201040ed915519ae3d9c3c681ab2ec101d60348da1000203648268075208e46040518f21014a391c0e08ec1023a413438e80691b4200647d7800b01b25be43af878b24f6076c81f904b142a001c05040a5893e360a051c001230240fc826871d01b240e42fb95e880eb413400080191f5e01d479081df05a101d60348da1209a10c47608041020201dc3af878b09be000400c8faf01b2335c99981db1ece412c26c8075045101a600083a1209201a4823800b208a3b04820804f07321084239852b079241c44084069a2be00647d7830920924104000843d01b21dec7fc80d31d820474032800b208a) (q (ReplayFast.packedGroup 6 0x12cc0ce80a10aaa12dc24940a1830a4c3cb7691fb2692145400f84a113ca0eb4259819d0a6e4d5c00484a3181e12dca5c854d0db2267c19080a11b6605c2190c32101c21cbc0b184190a02134433d44b79ac2303c1d384cd07c60174074896b1fa62aa2251c01f06a2128a20cc3830831128e9879349273a0614b768515003e47ec25089e5075a12cc0ce86ad0012028460d8bb702be4dc42518f43074e153430a86d91f7e0c82050c185261e5bb48fd9349033a007c004851502e2015c7a183a70a9a1b644cf83831f0e434c7e190d5219e3b6c73285c909820282259c0f102ae124e2aa8d370aa10eb69a4930f13ca06148e683ad03da078c4f043ada69227942e184d9003e358494191cd23f6061498796ed033a586428a853709261cbc00483ad07c6015c33d86dd133e106419043ad875a19ea250d1fb0f7a02440c2801f001214544f29349261e1284a2493572eca016c06e9369239a00ec0ce83a7297e153436c836f064219ac44244a5823213fc34b8bfa85a317fc16844a380124bd4987872f28f512867ec930e893b4b0c16b449b8cce11421eac0390931061698785152eda47ec85b801f07aa4bd439285990b26126424d8185093a303c8df449d82d205ac22293968937054ca5a803b153a377c19641858a2a543497a85930d2a0f5485b91ab0aaa06148c28401051a1a9433d44998d2a17fc148818488f300ec5379736861f594423b803a805f025c48d401fa6925ca4017831108f2007c36e85151bf2279434a91850cf61a64987805d07b609cc074824d1ad23234a6c86b2830b19f41878680803f007c34a8009030a02c4452953520760c9c5a04479805e0c541898695001211e465e803b0f824c3a23cc02f0626093a0cac02100ba54d429d819c805f4e0c2ff86950e12002428a86ef02b24c3c094802f07b6093c65e890a82b71d040ca402f82b614847cb87090aa207a401789e5093500be0ad85210e125afc21b849d0aa24bf4a25815b0a4228147cb8693005e0084384803508f207a418a961f2b12012c0048e390f7e296424c449d88725afa24dd3491cc5126634b82d70f3e02bc533449784ea4082247ce390f7d1226392872720e5120602e8055089511e620096bf1e36154a23bc2230442381c8eb44738b923cca231c2e9289e0b3a22cc0df2589115e6fd86c50a6111561ef83e500b6241a221c24104762daa21ac51d22ad107e3439580880b2e4409b8a6487f7083c27d96f287f34a540e243f59e0e37021f9c71f0c160f863f492f6879f4a3c0e243cdab92028a1ccc18f189e0ec43498aa7188219f2165c2cb02b23d3a165cf09064a024c7d1924b0f261d443c6876d0242025c8a080911d1e025484490f3008e0b2c8a19117066a41a44768967073e0e64307913b230244ba1e4c3791cf10e86329916687371b0c27e870e80fb1a2c03e43958b52561a1c5c68d2b910d9e97a872524450d5e3918ea301a90d063a18a10817b0de405e433b869e26b2193c6951f8d04a62fb812886470ddc46742c78daa0b1a18fc3791c3900560868014861317ec480430183ce0d9a008c6a100210bee382840485bb1a544b742d38aba272a168c6951641049628f8124858f1b3c46b42ad8d160ab2162c5fd07f50afe2fb84b285732bec5668dfd0d0e072214fc72525e9097e9ac968a849b4bd4392888284731bac89a823b2935087627e929883b30c5c3cf41c998be087464c81d9180e072411c93c7151216948418f8284732eec0d2977329223e0c9a49400843b07643c88c9f03920874abe8e9d16c60dd48ba868501722e7210ecbbb0b3207643c88c9f0e7e1bb460381c9060a2c445098e6b16c5076611c821c8393072412681c91cba08740e4cc39180e0c8412f81c923f607620e4cc0704be2a2414f81c919310a7ebb9950303f23e0c3f9957c84bf1a14b7b8b9d04be2a24b708c9d0bee181464a8a5b19320a2600480b884bf2e74b7b96e719324f1c6698f82849b339464f41c983925b4a10ecbbb1932093434296f7173a087461c902b151247f40fc880309f240dca009349192908764e8831106ea138479e82932552361c7ae837d043a313c64f86ed0e06097ca5a8ffb22ae155c01a802116ca383a12fc2931e7a0df499f918b13e109366fe8bba8473087472e8c9e843b13f452e41c983922d8c58896571775072633681c90b320766abe917483931a5400494d0833f2c5c05240a3833e2e3c37d8289038a09345d6823917ba028c14e825f229e0a04ba0869903b24f1a0cfc1c917821a2410e828904be07140e480a30d2a2f04344823917ba0a7c1ab86bd06061b0c0cf8f2f117d0a7e0e48bad17821a2411c8bdd01460a04ba091750d321ae4aab419f88a61bb411c8bdd0e0e0a240e281c9053e293c2fb8bc10d122eb405186e10a16067c34c806b05020ac45e985170baa0292158c17d1d520d6a0cfc289038a0a7c527823917ba0ac407980f108d61a841c3819f17a605f47c942b1839208e45ee85f7293d0a260e4823917ba17dc5e0868901460dd47f3825305261f8c34c870d17be1bb437f8289062254cc9f483b4851308e45ee80a3171e0a248ac89d517b50a7e14f80a50dd207245e0868922ea2eb214fcbdb01461a540e48bc10d120a7c5dc8e3f0caa0f0c15886b72b3a2224443823310f21fd48ac8e0123c61b1c0e242b18132) (ReplayFast.packedGroup 6 0x19dc33c87170321068e00180cd01120be473040cf819a19e43388fe30112000c17e8e60819b19e4001867722d2003c06680cf03460a540f4869b07ad07a637f94888347509433c86770dda068ca1286790dda309438082f68347382487f9470819f033c001800f05f2000c06594d70112068c2e38e5e8347022473840cf8cf219c4001800f036e3f8c065891f019e55942e38fba832306dcb1c816b2ce638240d140cf8b92172c19d8383221903360018677001e032c06781b71fc603342e585c92289033e00180cb0cee02240678e8d0b8e3a42067c00f0e02022400180cb0cf219dc0678e410f1e077461294251c12068c2a840cf8cee02242e48e90819b3fbc2e38ff2801f003c33b800f0006022c04486710cf20334717891f1f0903360078003019a033c17083ec831b124476440cf9fc6022c0448e22819b003c33c86710006022c04480cd1c56247c7c040cd801e19e400180cb0b9613ac06780cd135216a470489b2819f24b470485a912610336044808d0981003e001808b01120234b778f791fc63dd47bb85c7001d032e0458089011a003e0e28933099e0d6a001c00f0006033c4d18089011e023472880cd1cde588c59a400f801e033400180cf01961a54044808f011a39444d180f10fe204b487f86ed031a19d4a38418d9346068c8d5867a819f032c066800f019e03cc07883870322118428040cf831a000cb7780cd06f2033c95a9302819f000c067418d8e02033400786ed031a463c0c890ff284a5eba0c8c00301160224713418d819a000c1bc808b011206342d196671c4e0de400181dd232d063600783b5230a5284065c00f00061c0406580f103d2078c0f689a306920ad2065c00f019a000c78b87010dda268c3f890ff0b0200d437085c30112023c07984dd09b217dc06583d6819b03340c6818b04060d220c6c003019a0de42d181cb019a000c0c68369267e06442f9418d9e2a03340c68297267e0b9c5c1418d831e000c06683790dda5ae4349818d19223bac1ab418d810e063c278818d0b46122c2528608831b1a4c04387d7246d03360018089011e033404682931ca10336149800f00065bbc0c58191019a0c046b0818c83230224046834f1c9506363768fbd0c121c0c2f940cf8112023472640cd9c022e0c3398e7c81971f441368e48801f27b48fd800f0006032c0c681910d2e0de4043808f01120234233936b029648dc72882ed155e004c14884f105ae3ab477940cb88ce268a007c59700060de40458089011a003c71096671c4d003e00785830112023c04680031ca20a342cb87af0195003e28e8701032247ec00183790dda069404380892c3a11b40668b41064e0a3490683a5001e0012066c5970f5e000c06f859701970de42b640c389464c8a001c0b7053a030c06580cd019e022c047808d056e000c15d89dd13f20714344835b03fa1fec35d8fde8577022c0478089011a14c2001c379058a0adc05580b1016e0aec4ee8689016e277405580b106f206940618003010e022c04692a90d2a377c1ea82930dba0c4418c80791412345c1b88f710fc625f479680a3078e0bcc3658f532b02556c78642bb810e022c04692a90d2a377c14986dd06323f8c68b8f7506e23cb450a8f530b963de215bc2c50b2e0cfc1ff80ab016e022c04689ed09f63dd47c782bb056e0bacb358be489f7021c045808d09da13ac4e6899506b61ff4465941907ae2fdc3328ee887ff3f8c3e7433f858a02c405b86ed13ba1a244f68597067e021c045808d038a0d6c3fe88cb28320f5c23685f707fe31cc46d85a5156e48244be43ff811602341488d030e3d0cfe043808b011e341c2c6858b0a4a148c2d28479281e0712162c4fb0e460b14281818d032202ac05882bf0cf61a04148833f07fd140e16281b7016e0a740d2808b011e0224046850303461484298c531105644244ca89db108e0d6a298c08b011a49dc298835b133114c68f785278116023c92e45218186000c06580cd019e022c04789dd13f2071434481fd0dd2344467e955b19e1140e16284fb0e4602c40c78499857e094a162c2c509f64fdc39180b1016e1264ad083ff08d60afc111949e89334fdc05b849927ee14060d191850dda1c04a0985571f7a03c4a124499816e0f540588087031e314c01d42c589f61c8c05b80870116023423782c503fe28240e286e7138911be05580b1016e27b40c5818f05264ecc06b83d5057e346a162c4fb27ee3f8c39181b7016202dc24c846f1fc61c8c162846d0752068c224871702d512660db80ab0162126423681a32cb1126627d93f71fc61c8c05880b708df1404624849907fe3f042374499815602dc24c86f1031a11ac80d91868a0306dc14694d51fa513ee0de86ed079112eeb7384ba801f030c0078089011a355c72987831c9d12ee25d892509f6140c4a644bb8a0212ea289c089011a0ab2280c37711f6169472e808b011a140449489270df65852280c089011a14044c893c712c9140e2ce92f48a03133c49b44fb8dd213be044808d055a1a2c8b144cf8ff2131e3ec82ac898708ec48644c1855a57041c944bb8556581225cd05712bd12de49b895e89674f8c49044a39066474a250c4e113c61a3450b44938476244a20cc6531a390fe6385804a875b0fe4051432187aa093a050c9e5094247ec0c2801f0a2a4c3c9a496ed075a))) (q (ReplayFast.packedGroup 6 0x33406380cb01461bac1ba80cf014a000c043885b1132282434680ed13b9033e4fc808b011e0224743885d0f56415c05140cd8196022c04680cd13fa033c1ba894f13320d6c3fb91e927ca243a067c0cb0d2a030c39f86ed1cf202e42cc89db036e27a2066c0c30e7e031c376808b011e033406780091cf216648b689ee819f022c04780890dce1a340d188b111321eac8f78833036215d424281f30b4a137c2f340cd819e21743d580090d2a030c04580890172033482b894a819f022c0478e870012033634a80c30e7e1bb473c80b90b322762063c003016623dc066885b019e031a066c0cb000623cc045808f1d0e279447740c78006237c34a80b311ee032c06187fb11920334a64837505261a6405c80c6825735846d140cf9cba030a059c0cb0186000c045808f011a171409588f3001249742d480b310ba237c3fe80cd06220aac1498fa71eba033a0a5c05b08f104ae045808f02563c9c3d091ef24ba1eac065818d13f904ae00480cb0006021c045808f0112250c4d9925d10b2217441887ab0ffa415c49b89af13220644076c53d1dee00d423b82d08197030c3768003010e052c065859509c2119c28e87cf253a2c349a4812b0b4a00d401089af16ca1ba41eb89bf0d361be434391ca8197052c07689a926461a2441880ca836f023c044868d078e4d7c7cc41a38dce366a0a5c08b011a03b40a58f270f4249dc1ad87a710621eac0478089221206344ef84e11335063637389f2829703b4001808f0112052c27088eb11f21b9c34691c12211052e90580cc81db1a5406186ed0006022c04480ed11ce26dc39f859120c626444a189370ff61ea482b9349135d03b634a80c301da0dd4270814b13ba282434686e7011e022443a8831090e0ee41e38fb10149052e2c894d081db030c07684f5038903b6045808d24160d6a066c003011602341ad88e281970fa44a140c38186022404680cb12721a2c15687d926923e644fa40cb8186272406680cb0942268490584b681974a34061800311fe022c044934901950336375895e8187000c47f89c9140603347938a0f0186000c47f808b011212e4066c08b011e1e848f78e8713ea149c4f28a0e819712e44fa400f8b325bcc9fc943f2eca45e42f485eb1345000e00180cb1406003c49c80cd0fa647bc045808f09de1aec2bb40cd8006003c2898938801f052c4f68003001e278c0a58087011e022450180cd10b220c414983d5142e03b434680b1090e0f1c54089f481db03348f78003001e278c044808d19c603b2007c14b0006002400780b7142e063450180cd10ae216443d87591c0208cc49086871afe56a46aa83d6831b02dc043819323ce0d244d196ef040a117c6ae414b80060024043808f0112268425b87fb10b60334501818d13c602dc233814b1cde308c4d1418d8006003c25b927713ca27d437480ec819b003c001808b011e3a1c061c9e513e9003e0018a0f12be032c501852710ba1ff400789371341003e001895f141e032c50186eb018624e4293885b11320aac004800f1316022404683110b520a4c79e8a171eba1a3472a80b713c5032e00180c31272032c4f689a08197000c4e4895f0dd6030c49c89370fea49dc4018b9501da278a061c00312be1bac277400f8006257c0018a0f001e24e400180c3134227b40598a028187000c4e486eb011640ac944897113c5003e0018089011a12cc26387e4800712ec00781bd0006030c499897d01460c1450989128187000c0de80c3001e032c4988979129e0c14509890e819702cc045808f124e032c49f40b38116023c92e92972d01003e00780b3019a0da40c693f7069e59e20c6c0b3001e03341b481a2819b022c04781bb01160224066834f1c49033606686ed001e0c4438183b701660a64043803b00a65c82066c00f031e3e5a059c00f0006030c1a7831106ee0dcc0c787030dda023c044808d20ee392c1db964d036e41ec0fe8ffd031a02cc91580cc831b02347fe808f20ee0224725818d019b03344998493014507f604686ed06221c0c0479077076e0224725808700b200ec10f96608187003c061834f03f9030e00780030efe06f404382bb018602943748b6922e9030e15b8925125a1bac06142bb832635c41bb851706463d545fb85b0856f023c044808d056e1a2c15687db106644241f4894a856f022404684c6837b000c007892b136e06f44d9877f13521a44a2c8942837b26dc00181bd125507f618883770116023c04485972d22064c1bf837d1f1238942358a57038d06f64a1808b011e032e0ef885b24b9003e065800f069e022c047808d1f1241dca6b90ce83770d3c7c441a3811e0d3c86740cb801e000c0478089011a0e0c83e8e6f213e0b8495e400f801e1694001808b019606ec49489251a1a07cc0d140cb800624ac4c8808b011a032a0ddd309011202343ea82ac819f0d3c83d40cb928647dc11d8908801f023406780cb001e022472a81b706760e0c83f41a38116023449496150df60cec49340cf8006022c04680cf126624a42d4835b12621fe4418932308ce24b2067c089011a033c0e285a913320ab43ed88332646119c4ca4191a64626a2067c08b011a0d6c3fc87d901120ab2066cfb320f1032e00780030cee19c433c80cd019e032c0d181b7123e064450e8b6f045e17348a44191837619c437681bd0e6a) (q (ReplayFast.packedGroup 6 0x313427c813719524fd465a41bd8dd6540a09ac10518ee028c0e28cc51ffe2caa082c1d5020a2cac051894118ed04161bf81d508420414098cb010bea31e2082c3050dd61bec0fc9491011e47f46fe97730402116cb1e81350262201440388010d0a1a1c2d585ad00ce085411987ef22b258cca6480030d3a1aa40de825d01ee09d4082809916f20dd416a82d705160bfa0eac37f03aa2e345fe8c1715ca47f4401830b18310dfe53d81d514c229343898a2c83ab07545168a4d0bea2a7a0eac0610622075420289b516aa3cf41be837f25523fec8ab8c79004200dc46e89c31186506463d4405880a0754188845f19922ddc3818455275652d4231445580c2117c662868703aa2ddc4fd84550dd60c441be837f25523fec8ab8021006e270c3ae8cc688bf11540ea845f16f217d455e4463869e0d1a22fc061242a0dd40fc83111e7a4aa4149837d06fe53fc9bc820122ae063401080371386332a22ac0a3084321145d541d583aa028c5d5808f0dce2f520eac6eb03aa31e40478cc483ab17d40ea8b00880b087445084051156237463c94ff1989101646e8a9e829b01840a6430b84820c2a0dfcccd037e2f62061c033183231745ea83050186346411993f501d10ffe373868d22e90fb601983e907da03a45d78c670d1208cc372882e849317fc01a8299062e0cfc12494e286f717fc01a80230de23b1c1bd43ed80660fa453f86f727ea0ac45d78305026e504432f8b0487d324644e343d78e460ba4b9f4335884207220a1c4051825026e319809b00721022030c14300c101ee205807a80c30184696414380c2050c676420d853a012a04ac6150391018603092cd0dda0d442f98d3080c31b4c03082e505c61efa030c0610dda4bec97f943b012a083467c87dd1a820cd46a4420d8da23bf204ac6d11dfa1bb4025829d0dde072433687dd1a9e339c66c8425095a352c58e906115b5018637686670dda5c34b4692cd012a018436786d30e525b7c1328fe725661efa04ac03307ae5d2c37786cf0e521b446609299114e1d6404a8ccf019218bc6658f31195d025604a83d72e961bbc6608be10d9e1ca4b21872b0e5a1c841068aab026e33da106c6ef198208340e4855d1aa10f5e376970d0d9e1ca4b218d2f07ae19dc34d8d5287af1b3c39486cd0da2367c93f867b09b6153204ac6cf0e52025404b8680879f03c448a43b7851a590c981439b88a63cba0e4c1c917490e461c9880b031907261c6880311ba0722055c0ab01623cf41888be925521f8c0c783b086df55c4051435b9d4e52ca043c5a9010d067e051819f15490d2604a80971ab50cfe18b857c867708cc168432391ba1a2c5b842a78aba0a9a180c59d07910ae658d82b885fb14242e842f784620b42161cfcd1c6e0b0c65e42edaa461152175c1e10be506f60ed81bc85a30f3c05142ab85562b2a114c375176e303c11482111f7e0dfc1b742c59c26259a15dc3771cb5031e12280c6856f1bfcb5d42b198e22bfc2fa8ba8855f44642e48fd4855b47d4364888a8557325c5c241df897a077a153c55f01490946188837d04d21efa102c70b2dc610645b941fd849603a2001c0030e99077e0019354837b000c80a401b8006006a0ddc0030ef106de001874e8363000c3a4419184a207120a5c5432a2504aea22846281db5cfc59d40cf8e02147c2a940cda63e100c60585f881972ed41e18f4c818f1a3ca0f40c3996a2a7c09b88e48167037c0708a72813f19a4456408f8d16540a046c49d2dd1022e6678b3104b23072044c6e90e3d021ea7f93ec801f2f1c52a809f1699000e001800f1142032a007c08f0006087404582330112021c0018ea501d227b4046800f019a1a64aab408b81161f840598002811b215400186c10dee031a045c08f043a000a044c7d501120234076812b011624bc261894c811704ac41687d50116030c067412b811e1fd43ea80030a26249449a89370ca653d4494870f07ae1bdc2fb953d124d03b6156808f0fc2000c492950b063a0e6c49340b3806602ca047c757001d021e3fa80030066021a045c7d5011203b4045892f26622432045c0ed0faa0224046808b055e4cc4482408b925a2494047808b10aa3a1c49887f50f46022449b905712521dfc46a40ed8faa033e044808d055a24d2066c69505262e0c4f6812a8197032c019893b122d032e3798002818f022c047857712f1030e04780890d1a4cea059c9832a162562043c959126e266a007c9bf0066000e00189090006250c0078969010e24ac0448e44801f030c063808b0112003c0d881f30675003e00189430f52021c00181df1255000e0438003124a031c0438003001e02cc499400f8186000c0438e5d124e240c001808727be090449a4003818e022404680cb019a07cc0fc89130006131c3d34003818e022c0448003121a415c482400381861cfc0019349001d03360638391011602243d181b08197032c11d823d12b1032e044808d054e1f64403838c818f000c46c80030dd6021c27788d481673c9c0fc87a910120e4a043c0b3019a032c06380cf014a27e4061808b011e023404381c506b60ac43fb850b0d821b243f796150e02007c2d2855108ea25f2043c0b3019a032c06380cf014a030c04589f90006021c04780ed0aea51542d290af0a721c042a68185289215448c283a7296a052c4d140ed8166) (ReplayFast.packedGroup 6 0xd345de4089871a202c27284671ad202244f28cc28a3340ac6b4451781862ab40be89e5198605dc5f14513a0562f8a284c51d2db64a740b985a525610d66400915910061fd440585c50d2202244388cc30d721af439d83590b4a23442a7450386ea54dc5ba450180223cf430480af17d113ee00482d289eb13d406144ef8dd62232225cd890ade374a180c7750896072201fc73f130e00fcab140bfa51e08cc05f406180c20c02274c0611a990f2603083c881fb018407e433d80c20cf2267c06111711236030848c899301842a244c780c22252261c061138513060308e7885f7018417d44bd80c2242a092c061024912ee0308624897301848db44b780c234e2259c06116c90aa603082a8895b01844b044a580c25ae2251c061162512860308aee892701842a4449180c24fa2243c0612c111216030973488ef0184755447580c2286a235c0612d6d118e03096b488bf0184906445580c2584a210c0612b291016030938087fb0184aa243fb80c245c21f0c06120c508ae030822a878b01849cc422d80c208b21dec0611aed0eae0308f72874301841d5437f80c246ca199c0610bad0c3e03085da861701848c942d380c21cd2141c0610dc1070643485d2836f1b7453c83fd036d01ce0b18073031106fe34a92151e7a0a4c1508a151ab106260df855480e701cc0b281c10106058c040843f087210f40c485e7037f169478e418989fa1c2c0c4824b037e54ec2ad9519187506fe8118ebf1f5a40b429585cd013906261fe8009050604bc9f582c3001600ec37886991f55002e03080352c26398c00591aa825f01841ea81bf064200ec0749613025e06247314283a3c206fc0a8c0610d2a1c241fe840100124b6454a8a790b8217fc1d880f5049e05441468d268437156c17b41d5801248540e1cbe91811070698784392e5106fe04980911c6e070c0744073837e075402a816502c638dc03981c1049501ce1198e7509fa087445387c500e60a0c4c486850d12086c13f8ace850709fc568421b818613dc2f385a50106087445088550546114c7428c75288203d421c821a83ab06fc040816502c6020c0ea84f72b9e179c2de87270e16012c0728283051a54dc6278c4914f24acc95387be85071c2c02580e51d0a03d210dc0f31b4a0d520eacd751ce9070675b90b726920f520dfc70b00e602040df804b01ca070485b851901d10706051855b043a228446e8bcc837f087445387c509fa08cc38481bd04fe311a0dec061030a14549a141b780c21c2419986e08267165406140c59b6206da043c03300db01b40438bff23f60fb2043c3f900da072406283ed14ca2e440438bf316a24eec4f28c1c810f0fb43798a650e1602844f284e1183a021c06140c5a3f601b60e4806d07da29945c88ce1182501b60d2806d056226ec5ff8baf0aba0c149178d731142227c09981390fc21fd442087eb018a30bcabb92190e22348c16f821b0b4a076c0de40c58aba48bc44f915911421b940628d9d10e106f634c81bd21620ef400141bd81860a0c31882d318cd01b632e806c818b21044f680c305261a5428691b1018a3034902917e8187018418581c903aa31e40df81c105620c3c06184e909da318c63b8ca70e7e5ae461583c916aa06f45d5430f83aa31e418581c90caa070415883c50d0e2c045d582412b390c2e0ea81bf06160c3c63d86652b110c3e0ea8c7916021a6c6378e968617075463c868701862ff437d830b061e0dfc63d869b0c8a0cc41dc93eb09be1aba1bfc30b01860c3c05b869706f206fc33285f7194a4c7c1db8948861f075463c830f0cae2c02187c1bf03aa31e41878c7718c613ac06191fb05620f1c3b38c7b0cca2ff437d86871b2a1a64357430f837e030cb73830b83aa2d545fe8bab00fa2c020eac1d50cc62f5215bc6871bf9075633181d485171a1c32b830b26d907560ea8305165a284c5bc80c31bfa20a47af93de851319340e441d583aa306213ec0ab1c010956182963c80d3195c03441d580c2030c0ea8b7906f227fc0df87031bfa20a42d180b72062313465286090622512c0e793eb09920d3c90f41d58dd63a720dfc1bf006607545968c19037e09547ab41d583aa06fc10e82559156202c1c68c7883ab012c0ea8233018632940df8687043a22843728255048245d45d5425595a639ec58c41d5837e087445387590f8a228443c84fd0186012c34a81d505122f5c56987070bee33fc34386b704fa1a6430684df04aa19ec32083b927d64612144c3a1037d07560df86e30439068e346860b07c2068a0e0d1fb018503b634c869b01d906f634583c50caa2e6a082c4e90391030e0618105037a37f2082cbd5018606f4ade40c3975604140618c7d1cba2ff418281c10392488463d8c7927b22c020e0cbab020a030c63e8e5d17fa0c145808c7927b2070415b8c7a83832c042058bab020a030c63e8e5d17fa1cfc4da8a7b037a0704120830b0cd21bec631860711861a4c2cd82b1017214f41fd837b0d322f4439b85a52ba906f60de86870d162de20dec1bd01861a1c66641bd8d0a04143438689051232a209ac3c50391030e0618ce5043a22840de813514f60ac466f8c78837b00cc5ea41358e16012c00f80c282630dd41874105820a04c45d54105820a29344228134820b04d408281bd14da28b47ff8a9e837b23a40fc81bd0d12))))) (q (q (q (ReplayFast.packedGroup 6 0xb0a04ec0d9010e087445087a300e207cc38581430b4a517406181fd031216a4051809d154a04dc0da41fd8b52106410e88a110821f8427e870b0146027410d8a3c82870364043821d115221bc45088410fc221e427e807103e61c2c0fe841902860814051809d04372ae4a3c4205883217440738205168a54646bf41fd843a22ac40588a910de22843f0870b03fa039c1ac41fd814602745528231294906266028a3e828728ec51e80e78ab6174206cc08702b21c24b91851503c64d24acd408783e601c406c8207041e00cc1f6898517fe021c3858ae901ce307c20185f717a2012c74a949881cf4afc31f40d980e203640438185216e07f206cc07100660fb4621407181b2082c01991fb03e6039c004807102860e3c8b9880505fa3ac20a1cbaf17fe3a7c6338c3716b101c68fd820b006607cc0a186f31d3e2e1c038414381b2021c105803323f6082410181f3071e2014451922f19ba5d4438e818881cf1c2c10580e70b461d0425c4071856231fc0388a0d1bfe030a073c2e101b2082c01991fb0412080c0f980e70dba1b543798143052e165cb3d821b056231fc5d78bff1d3e28341828d230b4a21b217ecb690ab6105a14bc0d9041600cc8fd8209040607cc061959b00e20cb410d414381b2082c01991fb0412080c0f980272b8e0bf2073c0d9010e082c01991fb052e0e0c07382e10412141419e8705140a100c141816102be113c7fa814321a50cf6385820b0e821bcc82d83c115420d6c69e429781ce1c2c0138aa1052e0cf21e0cf630ca24a7a1adc69508ea0eda19ec04b13da1a541ea96430f3d039e06c820b006647ec104820303e6039c0798b4105fb030c10d807085c31c2c06c820b23f60824101804b0d2a07cc36d82e12c86462a170c0330a3a030c0388fcd043501c615886f300e231fa10dc08700660e3c40288a3245e3374ba881898c863ba432540d9a3f607cc10e88ab1016036417e855b06b1036610e88a1108247ec10580a504360b8406c8189018610040e4855d06790b861ad820b23f60294051821d11421fd43f081f305c10d6e10d820b0146087445081592a621a14b988406831305640c4433dab3e0cf210dc15923f6082c101821b06d60d6c013825115410dae15381c9140a100c469421b841647ec05280a30436087445087f50fc208240f981c305c3071416883ad060e0d6c17085290782090473d8ded017e2c7a1adc20b014607148fd80a50436087445088410fea1f8427e81f3067a10649a3836b09c242c405f8ca706b631921b5c0a30fc20b4430195308387009c0e1433d84160bf40f9833c85fb07cc10e88a910de13f417e85a502b21c249a692d90185086e10591fb03e61ccc1bb80090372086c20c83c106d61386bd08b5686d713f41b543c1883213f438594b316b9086e10e88ab101622843f08359043613f419e836b85fa169482e85a901850d661c782b0867b5e8463f42e18e165b8c37a8e9f09fa4a920a1c1f30c8605640a1833d01d1050e0ac82e10c861c2c85b814312a6082c2c7803316cd050e0ac8033216e0b840b083ed02863b3a170c1570c861c2c08a835901d21a4c1708f6f01ea0044333435982b207cc19ec20b23f600cc66e97511d3d0b8617082e70e161a4cb9f866684c33d3c7f88e8f1b523c220fad43b254e0a3417282e72c863df4ba0833c835f0f040e4417789b64c4a044cc8717c6012c13081f50a4605dc1498aad0112030c668854f1bb65dcc0d78c2102e64592130c089018607d455685010a4107d60bb84e506d6012a0bbcc590112030c0bb81f5155a376c13041f582ee316428981f482ef1bac8ba8c5902ee146462c81f589ce2e020bbc517011305dc04481f519a22ab4a6c84e12a0505de62c81f5155a14742998b8106b23344af9817317c605dca1f8cc286b307d455691fd100620041ac87f522b21424658453398b22f8c0fa85232ee213e40b995f31bb507d664394d903ea45d2273c30714262ce20fac51d17c614cc0fa877f2db631640b984e68a672f8c643859706f2144caec8c59206235a2293c37f049d148e556813719860284556813727ea330a270c66f09c235a2289c5130a432f8c6b48dfc8a2713942898c5889cb148c66885210a4e13940fa91fb28fe45d2298c38f25a2594c40044e599a21484349877f018613941c78803100221548ac873d0e761a6436094e52e7a15c2272c5a306ee07cc27281c68a4f0c444f692a9018605cc15e838c8a473084293852318b1149e66885270b524f1a293cbe301862fac2cb851d0b4a16240b992908a4730848fd8cc319a206941a9852124125a5446188c503e621543f78be32c6606046bd93c1018513965f1817309ca1a142738c590e820fea15ec803100221548ac82bc89cf4a4464344e599a22f8ca6c817309ca030c0c984e718b113962d4954d11621b04ac8436b86d6321c34b829301da13945f1436b86d6321c39194d91d3a01845c0436babb2030c1b58c872bb2030c6b494d902e6279466185231d0e114c2928e9d170114960c782930932094c33f80bd0bee5b7a291d1ef0a462f8a1b5cc8729b23a745c0856b06d6377c95491850dbe1b642a645238dd622c2290c5c50b4a420c2a745018ad6069428b8c590d2e0a4c07684e585261a5c50c838d2aae200c36186fb29ca1f8418e8c210a02004411983111e7a) (ReplayFast.packedGroup 6 0x50c10e88a710ce13f419280110e16056400589ad028201cc333847108163c241308f4f1fe2226c08e81d30f1a03948978439092a44ec315914081cb204c07280110066013c1e883cb0a5e0e741cb86191555050e1fc800b02b2002434a8169266e02340fa825a811b4cdc8c8808c82830564005816881cb00cc00896c717c103262d481508167542c947814080eb100c2fb8d95263e0b344e98492802300441fc40718d2a17dc14696430d460bd2036c5f705d209ac351806a8023052400886990cbe0e12008c7050bee004403582e9006601b4201864080230fe4038801106223d4406483150606087445087f50fc2228c2fb80e502aa39d46ba831d046603a403a83790286583c140828d01620d7453c8173079e02ca0aac6e50766203a059cf5101661a542fb8a7317a211a2072c07100223d44064831506260c0c36f821d1156202c45087e10b22055418e823301d20f2470582dd01c90556019838d175d03961bc831d04660d5a064c0110dbe13f42fb8b89002201c42fb834907f203940e483110b360c5406480b706f2583a072c6931122039453c40c9843a004418880c900e20fe40aa80c30b361b7c45387591142210427e815d1c52114c1dc80070c6a4c320aac03305622f340aa8a9882bb030c10e88a110aa0a8c2d29262819301c42cd92f480e3004418a83130622087444f9159114221543f088a30bee1b9403883490d26057417b829b13ee119c061880f19d20324191859f07ba55620aec0710022057400f81c9062a0c4436f84fd00661c2c20d81b7161a067c2768f91018506de385874108ed057636f8efc81eb0a0c3f18253076a0dd412982930921004603883f9036a002400886930bee0d2420280c31a7e115438382830a1608740ae80f501ba0a840e185a3016e583a07ac07107f206d40ae800900221a4c2fb8349080a030c69f84550e0e0a0c285821d01ea06dc14982910fe212b40e185a3063e563490e41c3913e456445088550fc200cc67480a501462a9409b83ac836f17dc27e806b0d320e120dac5f70692037c077828d1c2d057603883f9001217dc3838693069234fc202842108aa1c2c0da81b70342070c3df8267095a224405a866d02ba13cc6e891a515ba0bb40a185f705064ec429f86b482bb05742de800b03e1070e2fb840508aa06dc004869306920e1cb01966b02ba4b340e18291095a02d412d96e902d1070e00485f7080a1a04981969d0bcd06de14996451ff506d600480110bee0d2405b8a45232d062601a8188833b095c0e4415596a231120a8d599018505260198b0519ca00cc574803307d22c120a1c695059e052416a41318756130a059c0dd0165036606c936b016a093a00ec59f2cfa0072097c697095e3a8425440e78d2e0dd414982490f3d038e0c5818f016e0de434b933f093a038a072c4f70b3611941e940db9c6e039206cc2911c090276a4a8c8480e3036404e81c9001601c40ac84fd064a1c2c025866d266e0a7405082a713610366038809d09fe072438580d901d2012c3368ead0142548c64d40d9813a47ec1ef807109fe0724385866d19350276005815902d21c2c0258071013a020400581590e12369c502851d025d0276385800b09fa26b40398667222e1c2c00584fd009602844d680730cce0b2c040808300e20564384832f024a1e9404e844902a204ba04ed177184a4b942aa40718e16012c384815900163a144c482b500e231d42de96f5299646ac2018e750d0a49fa038c00902b2002c74289890e1203640438723225a027406d80712aaa03d206dc00b0e1205644c4800901b2021c391912d013a3a1415a938b14e602c406d937b0666149c09880e704d238e2098d2b3231e4cd2073d5ef2c161efc53c81b7074e07248e893371935036e36d8354813b027407440d98e5e01d42ce912d013b512c756819d02d2117402a845f0f7a3df423c8f9a80e3037c12881c280171c2c00580710bbe1764025808780121302038c70b0016081c10780871312532c0ac91ab24c6147c038809d196e1d6c0b283f905861a54241830f09a6461407a828d076e385c70784950935027603880870016262410387091c1a0564b65870b2552012a005c09d01b2021c0ac870909fa01c400580db2a2a09440aa8267181e08441b580e71e6d036e005809d01b2021c0ac870909fa01c45db9603068e582cb3b8313140a072415380db01cf5e34879400b813a0364043815900e21c2c0b280e700961c246078bb7196e3bec10e88a910de22843f081f300164b642d281e314d2295c1b5825b0ba20cea005c70900161b7c28d96ca80173bec5db96030e12002c01080231cea1a1465b84fd2e8e04c410881e30aaa100cbc681c9054e445a098c109022a045c79b82d708065e342508c9b0391002e3848da714f2002cba382670075039e1fc8087062201c40988228813b021c038809d181e039c0ea81318212045430440e7826201c45db826d00e22edcb0180870262303c0a1809d0012036410e88ab101622a443788a10fc205640f987bf1efa0c0c9bd85a503c629a452b85c304b615ac119824f00ba0b4418e80e7054a47f45d4413180e22edc04e8087004600d401c8313036a089410f84050f7e04c4b0141b5810e0c4c0388bb7181e050c04e800901d21a5c24781e114b22a3a0c4c3152c75050e04e800900e2)) (q (ReplayFast.packedGroup 6 0x18241ba80ab05fd00961498975062e0c645c1894709ae0dd41b886951ede03a40a48197004a02d40174025817600940164149852625d418c8b83128e135c1ba83710d2a035cb7e918705f63042074c29312ea0c641ba837102ba251a00ec2930d2a3dbc1ba80e90dba0c64340814906e2056c00e815d81ba02a4b7e82ed14dd056e36e83170dbe0dd4700860901560bfc06e8195049d052614980e90dba01ac3f186950d024da49a880d7003a4b34304401d8d2a007412840e985261a541ba82351f4e591406f85f305e63044304801d0cfd005e03986e910e2200c0248017026e56041c681488183064c06140a182660bec254401f87723b8a00bcdfd01d1003e00f80c10fba005c12589e5003e003c06093f50439005e00f80a1001227940ad400fa7ea003c06089e509fd003e9fa800f003e0304336400f801e0b4497a400f8182003c5789137228609a41ab83a907c6015c6f5400fa27e40b400f800b001e028412a400fa28647ec00b8037205a007c00580c104fa44ac1d3913706ae37ac3de800f0012537c12d400fa3f6450c060913706ae37ac3de8e8b003e002c007824502ba06ac7814017a61e47ec8a180c113ca007c00596ed07c63c0c02b805b1bd63a2c1ab9137035606dc0cf80170d1a07cc0ee401782d2151c00b41dd80161b9c7f681dd1f4215bc8ff41ab835a06ac7f68fa103bb0774b7e43679f42451c2b7913e849b35bc77f83211e0506f67348f8b03563b720c2c035062e475c1108d872df903060c2804b003f007c28a870113ca4bd41268367261e57349fa82d107720e6c0c2866507b610dc0de80c105f234f4231855302a6055c0b096fd077a4fcc0808e32877b190c05391b905f209b47fb439b849a0e6c33443b59fa6028a1cdc51507365c240ab94bf13ca4bd4168872f2e620c4a1cdd3f5261e093497a82d10e5e09cc5788d4486fb0c8c6cb42a39fb608c4081810111810a7e0f183128417378c2b78de883eb189c334401f803e0a7c9d1401f803e012a0e1c2a105aa1684a3f81c324e60a8c458915924e61b0410541c38b3a0b542d485a303861a240fa8dfd014503962fa80e484171cbc8b7839b0e79073618a81050d6d068e01a80390bfe00ec14c8d170d02063e26b802c831700b4891414389ba0c4a076c3c7034502f61e383b48123012c039c37701da1674013820b0316063c0a18073077a02f41be80910c12462c17f81cd139e4d2ca1e40bd8d2a009c2f992650179050e07689e51f4e082c188819302e60f0442b88c50d2a14945c184530d323a1ca648142878347a40248303041653e41dec695004e11bc700439585260dc2105c0ed04160ddc076859d038d03b607682d50e820f22076c00b0d0e1b9c34a829301da01241ca83bc817b02f44e743bd9bfa07d20d0d6fd0342591402543bb8dd242d21dbcdf31a6636421dac6e707e50ece514868d1bf90eb69b48d610a0d0eae1ce8aeb0cae307a1cec64f0c8a2ba2144c289062a2baa1c3d35914210e16265802c80ef102c03b4205881608121b5c40b07e10da620583f683930eec0e4435d881a07221adc41503910d6620981c886af10740e44355884a07221a8c43103910d2621481c8868f10b40e4433d8846072219dc42b03910cce27681c8865f103c0e4432d884e0722191c42f03910c8621981c8863f15640e443158cc20722189c56b0b850c3e2b587f0834315ac0d040c38b12030a17ec58d01850bee23380c2832f065c06142f58b0a030a176c46d01850b862dc80c285bb15ec06142d78b6a030a0ccc1990185064e0c980c285ab165c06142d18b26030a167c59101850b2e28e80c285870ef426740e38126038a15fc1f308e503ee07d8ec281571a541db4091812202aa06bcf5101ad03f607e97908137136c04d42b58e0a369a0ecc37703b101962fc82fa8007019400142a786ea3efa152c3750cb103f617780fc80935364150804885471be41124049a2ea0122150c687001503262d280c8853721dc11242978caa0722148d3370af109f61e181c884db29945188259155509a622484110391098605181c5046225ea12bc627276d09560ea824503e10946a828e3c803b0dd412480b5092a00720ecc3191db106cea3f831106e61c7c8ba81730f5603a410381b2817f02941589503017d02261ba81d88017002c04440ed801603b2007c00b001d00660058018844b002c59d421d8016323210dc00b1ad1081e0059738840b002c2b241fd801630ca0fac00b190507c60058b6c83ab002c5e341c3801632b20dbc00b1525067e0058aa882bb002c520415580162e8a0a4c00b1805050e0058c148283002c61f40e980162a0a072c00b15f103660058b4c817f002c54d409d901e22c48f49277017d01ce1b494d6807b0c44141403384aa1724ad340118b3612e2005c07300160fe4008803d0022052432f9299113e456445180330dca4c94a0c8cae807b0de42d180b7194a00f4a25824f00ba0364b07403d8d2a17fc3788291076e00f2039c70b00225c3401992991156199c039814906a2027434d90f52dbe25da039c0730d2a0fe2039c01100160fe41bb92b713da0a4c13e80ab2a6e512c3048d2f2dbe3f0497d82bf1dd6368a005c03300160fb45ff875700220524019863f183d002e1fc800905861c240a1800b01d2512c75681410102117c28e83208017) (q (ReplayFast.packedGroup 6 0x3f4022901700f604ac34c8243046e08f400d80930d2a1bc40aa800100ce010c1fa90790cfa0204222843f02fe0ec486d90e10f9a046c1cb81b082ab002c04f80fd0cca01140048b26825701ec095800b21de027c07e8665008a405c00d81730d362f84642823b16fe424c9488fc118ae38047f38b830dba0d32095c00b013e03f433280dbadbe424a03dc00b013e03f43328643008a006c69d80db0e061c6c391872700f62cdc34d8dd721de5e2456096df1bc2014499a8ca503123a6cb05407b801e002c343809f01b61c0c38d87270e4605d419290e901fa199432180451a765e2456c8b33018e0fac028807b058a000206dc00b013e03f433286431a76036c57480e915d5036e005915b271e43a40229017003634ec06d90d11d06079c2f98c4881fb22b400540458016027cb8b800b0036024c04f944b04960a7409590eb008a438424085552942131412781e50596084c110821f061e41e4000835302aa0b6c14287cd103a0dac1b4839f0c2e439c66a90ee808b002c04f870101fa43b421b843f21b63704022824f06fe150c0b64045808a027c87480591cd23b7407c852b00ee357c102412b80164e3c380801b27ee439c095854709923604127412b84960a7400d809f21c2120425f839f049e0dac1098221043e0dfc40d90790002160493482db2ee903f67ee800a8037002c00d88ac81b73f6c1188ddd1869006e0bb801b00f741e414680db05264344b1185352c061b2c0b5404387ea3aec849401b82f6006c021800107ea424ca1d82e521a1010e005817b013e5c5c34a800900a1006e005829d02f6027cb8b801b0002010c38d87230e4e014671c812a8087002c04f97170dae03f4868401b813e05ec80b821721d23e2c03381950ebe1ed40218dc1088a10fc0c590db21c201441cb824716a6006c4bf91de8087010c03d41958f9205fa0bdce3728963ab40bd803b043e088c125847921a2487c1c1418b823e3b720bdc09f21d23e2c040805d00b2370486d8e69037a3b7407c90ca82eb3ed4005409f8016027c37f871b0e461c9c0ba9337011a3b7c0bbc2f921250236046824a82eb003c005809f235243a46e0835721c2189c000834921b609cc877860f02f64c8480b83f500b64e9473492470ebe23f20b3c4af07bd027e04f800a82bb003c9ba415b894e11d20aac039029329bc1478974828f2e443b38b92825b19246c540f58d121a1c6064099862a1a2404c40b981ea002c7b48bcd05620e344008809101645644378dfd1d3a57dc3428b711946002405c80a503f204b4298873d0d52174a096c0c919463da4afb40f581ea02940968e5d001504b607a80a5056204b40a485a5028e166c1ff8bbe82932e2c90488dd1185051e005873f056217a40f98390828313d4005413180120042096c6871bfa0ac207ac7cb056103a6343978881cb4e3c00540d9826a05d2060c5a50b520b5406040cb8196051a06bc00b04e20f1436d949c81a312342748384817f02fc06880d701b20cec1058d8e81b344842b78f9481af0d4419e844a81a303441a8833d1bb103466f4833b225102fe1db897306aa0d9a05dc0bb017e37241a49102817f0cbc1ac8dce817743ec6e3835721ed02d64b5898d143d02ae21a899e8057002c332802a8153507c051409d83fe32ac04cc1051f19024651285f5148d01ce69e80a30462507a035cbe11bfa3212032c0a3009728bc2fa8aa480932d6c512403d94de12f201bcdc321ba0d64871400b801e002a00cc875101e21944218456802f173c29691c88017012c024800b0032081c1509075002d006602482a11bf9005e00b81fc8017006410682a1001637f406c400b812200dc02480e5001500de0e1804906f200dc81e8018806f00641068091006e070c0ea814103e20de41e48741007a07cc7789308807b34340b988f0806f012ca3f8037054202740244037801602440728154805f0bec257402d8d260bec2fb80070d021a641408c30804b07bc1894021866608c200ec79f043e312200bc01d0c120a4c1ba80172a6e38041198f3d06224aa4a738695001601cc01083391f82448c068803d0bee5c34024944b03420bec10d941e80430074304829306ea005ca9b943b009200848c581668043007470082330c12005c18892a906ea0a4ca738f3d0d2a002c039812706865bf4010805d039e028410d80f50bee5c34a0f401d802e0a4c1ba80730132007405a80a9043609440d9401d80e6005c00e831125520a4c1ba95370d2a3dbc010812d024e04c41638d2e80430c44954829306ea54dca7386951ede0ec424c8d2f01a204c200ec01706224aa414983752a6e1a547b78073003a008401b8199004a02ec070818a804b1a547b78017003a0c44954812d1e7a0cdc14980af17d206fc23081770cfd0076149807306ea00741248c4f1af1007618882931e7a0ce434a80f507620164281401785261a547b7800b0dce01cc00e80251ac24da4017806b0df2089415285f72e821a8c06b86df06320c5c16483650d024ed45be8065075e02d4016821b0186005c16780be80d700bc012936900e60a4c34a8f6f00160dd403593b3182208cc02c8c4f14de0a9414d406b805e00946b080730526002c373834d24da1b74752806b043636fa017c02526d24ce4304402580e60dd44a38b830ce6009430480ab287600bc08a8d0e805f) (ReplayFast.packedGroup 6 0x50ec1728ee48033002c76b805b003e1994b6f80191e0a1a6c59b40198016016c00f800f0056005c049866500361c5c3218cf5003203a458340198d0e00640748b1f013e329459987cb1465027e58f8ca5029a2bda049c2f91dad007e0058f03003e3b5c7e092cd00360d3c0498f010e3a1c04b698313059612dc762827904ee35bc75e8ead2896117a00fc00b1e06003c02d801b069e005c015801f160a107c56f401f870e0e745748aeb0d0e007a049c5a51e06016c0498ed7013e02c475985c91dfd02c676b801b231605941718d6f04f23b1204fc65700165b4c3278ccf299e560c173943a8127024c04f800b2da62cc204fc00b0b4a006c3808eff0b9216a475982cb1be1024e007805b1e06191434380170056024c0508b33003f007cae140939dfe003c00b802b00b6006c2e48eb302ca007c228405b813e3c0c77f805b1dea0d5c6b780b10bc63b5a02dc00b0162016c00d809f1e0628d46b780931dca0d3c6b0405b801e027c78186271d8a183c0588a351ade09cc78283a707ca548c1ef805b1d7a11c40028275274a3b5c3dd82f90eda0a7444940b9801e3c42058ced71dde3bfc1a48d6f266e04448c882f905fe0024193409f813e190c76b94df0499027e777832d1dfd024e77f834906ae3bbc3be8ef480f305f4948402b801600ac01280a52bae002c39f80b915321a3c3468a8d026228ea015c00b004a0294aeb802a807b575c005402b80a6002c01280a5002e00f401587030016018c32196ba80c71bac7c6403d856254ac00595d7008100ae00595d7005500ce16a8086804b0ac400b82b70066009400b82b118261bec6fe93c72f0e1a242d28151194500ce012801705621bac01e8033186a08cc74e86870d122dc46518ca500a702e454c4041817228aa01ecae30bea304a015c0b914bd0096005834f0035005e005801b069e00360058017001a027c6a38ee5221a00945658ad1063e14ac56b87671d3a2b64558802b140a100c98e86652b06274c17492a71891009604f800d1dca005c79c910d023a009418f807b1716069409f87810f16364cb5985d3123a4822012c00b001a3b9400b8f39221a006c08e8025222204ac0b28fcf1b261e343ca92331042513487c84392202033c3d284711afa39c424a970522090096005809f001a3b9400b87010b8a443400d87170cca05ac29590f9088a10dc0b4811b0aaa3cdc067824b074a078c23b8210802f006c0b08017034a003404f85c5004a006c7728fcf221e07b40b18dcd00c603fc02080531f1e074408f803d02760c4c3c08785096a136426e84d5103206ec8809113220a1a7c7334053a21a151c9fb91011aca441201ec11f0f365a9a012c5a51fa5005e006809f003601ec0b1801b02c2005c012800b1dca3f3c7e98dcd221a14ac0d681f90a820c7c87c8e711596036c02d87010a4d009652393c71485005e2d285c5003605841da400d813e006c006833703d60e0c2f98161004a01ec01e812706c25bf400b90c11f76172485f40178016006c0b186e90b4a151c16e83010772005c18f844f0cca1c5c0a382d30df61a14939403d8016006c19b936902c20e0c1a993b505e60bbc16c8d6103d6299c2f98145007a1c0402985a50a8e01e418191e5170a05fc52140798016267c8e787270e32190c03c81a9148e454451b4079a4c24bac18040538596030c39787330c3a0dca01ec5c50b520c4c7cf8feb1e02419c84381d1034e047c0bb40258036003419b936902c235840f58a670be60e0c04f85c506ee00f41b981c70dbe0b540608024807b17140c985a9004b0c4c860400d8016027c00d800d007a014c1a7800b02e617141c18d611716064c2d480252d02230c42a87010aa2142c2b94053801605cc00d834f0706064c2d48755057a0e345c2403d801a027c00582c903ce171400d834f26d211fc380843502d20a0c094800b0102079c00d834f0706358416480930e0210d40928551004a066401e400d813e003403d800b0b8a006c1a7936908fe0e0c1a9805300f2290c058818112a24f1a058c00b0e02006c7ce8755063e0b2c242817a80f307e41c78f5b1e262024090886f234d014e005801b069e0e0c4a28acb170a291c0d48169266e014c930837500de2ec45fc82b50b61003600581a5013e171400d834f070635841a9800d0b5200940b6400d80160d3c1c1802706ee35849b485c505aa2d840e581c714ce267c0f9816503b21b7c18b80c301820bf40c385d3001a01e402c8c4b016221ac0698b4310e1061e0058d6103de4c1c38082cb0aa60ebc2d8417f83f23eea0bdc2cb140a05ec52996e1148d05ee005801b069e05fc0908f5b02f63daa0bfcf131e4605ee0fc82aa8243075c090417784324d120b6cf4b03023e7a090d3330242061a0b5c9a70561055639895248257373419082790236428491390548237373406dc00b203a09d413d90a120aa4444332944e813f002c00d809f01450286b69800a813f0d3c00595d700f61ba404f8b8514ea2e4204fc00b013e1bfcb5d86432bae01ec37486fb01b602846ba927319b64b4206dc6e912c62eba04fc00b2bae01ec04f86e901b62ec40508e311789036e04f96e100de2b2a050c00b0e7e166c4c3835f0bc9027e5c296e1172501ee05c8a4a808b1a4c05040438e6234ba00dc00b013e03f433281770036036c877401b813e)))) (q (q (ReplayFast.packedGroup 6 0x94083809300e601fc0e9811d1b2603ec3c6831f0e8901ce01c8f10806b008402181130096003c01a80dd004a013c01c8023006229bc0688643020e038406f8409058612ec51a82cb1ed24da40a480c30496026c15184b120523ea415f80730139029e0108113009e012c02d80df01ba009408380930072008c0188a6f06a6010c0708e3b1c36364c3c68799262a38ac0538409097602fc21a40a78042044c0258107001e00e47448e81065e3c4473b404b8172037c06e80250042041c089804f006a00e4011803114de034402180e1081212ec1658a3526d20524061824b013610d415184b1014e012a049c039004600c453780c102c6024c39380d5015608b41c440bfa6d2030a05cc021022602e49b480be8173008401c80b881a304c43999725133d030e01c803100460aea03fcf491e8a0cbc79f402f826600ba027c0dd01be0e04021800f0042041c089802501ee084c01c807f02c63c4405f847b285a030c068805b1f9e3ce4738804f135604746be81c90005034619a8f3b1dce39cc7e8847d1af9030e87c90fb1dc241447368f351f9643f403382df035a074c2e681de817f02fc881910d06ba43ea05fc0bf22020cbc87c40bf866a0d6c87b407f8242010c0078021020e044408980390e461c9c07480f9093a006c7888f691bee34f438f87e906660bda021c0fd0042038401c81630086102400c80e901b63cda021c04301fa0084011811b26d200d40078113020e044401280e101ba00e401880b10bf204fc07f87230e4e035424e819b017e01fc4b580c31fa631ac15484c908d60c4c17d9469131a012c51c90f8818707140518a2f147a595c53e40bf9e2209a2021c0fd0042008c08d8035020e009406e8039006229bc02180b10bf203fc141872701aa043c4cf404381fa046c9b480df0085012e1998a868043012c0108668808700e4011803114de00d41d8829900860db205dc6e90dd601ea056c32306b636f2025c0210072012a04dc039004600c453780df05320e22025c183033900a60ac8f368017002c180402181361a4c056809b0e6200e40188023004229bc14c836c804300e401183e3004202b405d402181361cc43978723005200c401a80230bf202c401c942d004213fc680853f08d60b5c1fe80d10d05008601c800f00460f8c056809b0e5e1a140188035004a18dc0a283fd094605ec181836f032205a44bd854700420d5419a8dce80433c2c01080a52aaa4c5c02540ada6d202c404d87230236024a04dc09b015a030c086811904ce02fa061c09b04ce008c01c803114f21efa05fd623185a182412540ad8136099c0118039006229e401480350bf2003ca3483010236052c185409b804a026c0a280ac816b2dec13040ad8306045204dd369001e51a405d8039016208b4014942d2e7d00a60188035004617e4058802501c2037c01c80ff0e461c9439380e900520ff41158283045a0dfc31e8c2914de46bc513809b01d20354086810b015a05ec0bc82b881374da401280dd01be00d40cd81690a8e030c5ba82a305f205e40bb80b5002a05ea014c0b101fe1c9c084810f00520c242a189e7067e588a014c0b101fe1c8c084810f0dbe03a43928031006a008c2fc80e101ba0b2c189809b044e088431e8c29144e00a433b80be813702c40188035004617e4012809b0c7a05162a18168813702c407f800f0e4651a408a809b2e7d02fe0a780be822b4da405d410f81ba10d2084c0250162042416580dd006a0c3c05880ff0e4e1c8c01880230532068c0b58398821303fc3938725038d0096084811501c2061c01c8145285a006400780a1081218cc08b810f004905de19980a316064f7c57340258e4e1c8c24e9469049637dc0bc8c2d1a7a2c2c13082b9224e0c7c0124145841e06240cc81970d0a00e407081870212045408b810f0812189c00794690316037c0cf81770466088c1108145071205ec1b7897b032105de01c80e1030e045408b810f0812189c007946902ed067e0c481990d26065a0c0c31f0301066601c80e1030e042408a8117021e1024313800f28d20554004820f049605de0bb8194832f083c0c480e10072061c2048109022a045c0878627001e51a40c582d3093a3da41258177032a37742559573049204cc2298041294609820bbcd0502ee0cd41918dae82ef0014015852b02ed065658582b92151062e391872701d203e46fb849d0036092c9db82b8831300e40708187238e102401a803100460064614851107ad061e08b810f0602060e007946883030ccc886417f863e417a0bed375205209d485f906528d24a820bdc38321f20e0c88683491b9900fe01f82b082ef375424b9058807f04d40d78c66801700fc005416d8306002a0b5d589001505460f4800a828f0d140054145a746002a09fd6bb001504eeb73800a8263558c005412ba63a002a094d4a10015049ebcd800a824b23ec0054121a2b6002a08fd1a90015046e1a7800a81ff1c6400540f98e2e002a074c73f0015036e38a800a819f1c0c00540c18e02002a058c6ff0015027e332800a81271c6c005407793822e4200fc2f90496402a00cc8830015001676b809f0032024c160800500b633ec07c80770016016c00f80190cca3dfc762809305663b2c14e81950ebd006675e80191dae002c02d801f01261994b6f86950c3e3b1413a809f9ade) (q (ReplayFast.packedGroup 6 0x430c1908db480e70c8c1a38db880d736dc85f8351218d016e2758ba680ab046c00040498002012408d824114ca0c1402a826d00af0fbc8ed40558002012408d824114ca4fcc02a8a910d2e554434c973f2d360a04b8d8a7080ab01243448dfc808f011c02a82b114ee03b453f4055a7be011a028c051008f011c523405181760124028824101322a42028c3b31461011e52483ff14a1009601286e914e9009601286e901d22b5c04c8bc31d3a166c0438b48804b097c000811b004a01440d781370dd203a40238c0d15d2166c0b6823900f21a145a783e117e5014609b850d01d23b8c72c89bd0d1230345f9868b029a2d3a012c1370049013e020807b0bea014a025c0010236040cb4a8fda808f000408d8643051202c409f40398952121c097401d8e4e1c8c174801d05c6489c5ba40378c761a844474035801e0ac2014c911158d009609a86871dc5008696685f280371dec02a8021049d000609087230e4e0004012801b05d200a400e8fc125ae1ee2014c00101fa0be4014803503ea0214847403585f24252014c12100360004060807f08c61c8c17480fd264e1b6c33e401b8002048439180c1006a006c03f84c70db6099200dc0370052039401c801b02b2012a01cc2f9212a0d6c8474037806a000409087270e4603f401c809f006e50ec22e829080733d94028403782421c8c393912d0052009400080371f8203ac04a4037805200dc00781210e464dd41ef802501ca15e44a980af042205c201ac02902b21ffa014c15901fa000431381210e460b1c1324025800203f40778157004a011c313847b0072051a012c0dd01de000407e80e5001e09c4135809f0c4e008ca348295004900060008029006a03f421f8047ac4a4b3484540298002037407e80350b4e0484391872501ca07ec014805b266e37da01cc1e103d605ba01ad733000100a600092cd01e20374090872301ca0a5484a801b00524cdca5480570ef615e2014c0730069000601480fd007210fc000921f0dbe57ba000c06b005200e404180fd088e006c03f804f01ca000403b9095008e1a1c04e84eb015a173463490011f6e08f45a58241042232945e2404781ca03f403f8447003610fc060808b008e17341658fb702be154a03bc0e501fa00a403f8039088e006c0078f6900ee2c1459b86fd15d101de3438077056e1d7458340778c86028c56c8acb09d61be434d8f412a062b3c5589799144101ae01c802901fa10fc223804f01ca030471b944b1d5a117c04982cb00d6023403b8b30811b0304a258e371d5a117c165823301fa111c21f868701fa190c07280a900ef006c2d4807721e215542e6815f1f9101de07283131ac2422a035c0c1007200a4a258e371d5a117c16580fd088e006c03f804f0002011c343809b2129011e07e864301ca022c2d4806b0d52425c0a1909a807300a403f804f01fa190c09087270e4600e48968047212a4edc0008ead011a024c04d806b80ee01ac34d84ee8137003c7b4807f01fa190c04e80ad18d2572404d409d81fa190c07283cc811b00a40278047276e3ab484a81210e461c9c01c912d011a024e90f81591b0229e2046c1210e461c9c89680fd01260234a2580b7267e127414684f0812703940ff80f5015a4f1c1d1408d80fe03940b88bb7181e0844352811721361aa400d4047807200a403f80e5008e37843438b0516622cdc06493c91196202c5ca91fd1461011e014807f008e2c1c6fe8ad8808f1a6c37c800f1ed222fa01cc00f00523da403f804f01fa190c12593b71bba21c444480390d361ac201ccad9166e031c561402980520234023801b01ca00dc26694ad02e100de01c8036811b013c0908723266e00a402b85790e4e023202bc24b001e0394090872301fa1c940fd801b020a4cdc6fb836f032a42542218335202500a609087250e46039400780fd018200a499b8a3503f652a402b80211e6e054c54e81668053013c84a804f001e03f49ba93b702421c8c072805b0052006c24f85791402190c049869923da1a2c1f58abe81270394027800f01fa4dd49db802900360484391805b09163514334402989be00a484a404f824203940078093047e006c027804726ea344ca3483df05f204843938725013a32845f78c90813b039444e8170809f3f040274093813a003c7b480fd0c861a6c44680ab013a000412c86872dc2024c5ff40ad8b4a16a42e382cb003610ec09440ab813a03f4321869b10fa2c14049955115d1027603f809d160e2b6415b8b36813b003c7b4807f01fa190c072809d199e3214af88caf0126307c053c0c9278d02760078f6900fe1a1c2fa809ba2ea2ec2049d60b2cc24aca042c35b065e0d5c00d908d22be36aa03fc09f023d01ce08f8047015a057412b405b857213fc00d404f8222464499b8cf28097030479b91990aa9011e0238335064636ea023d0dd06aa370a021c0c10aa6155414f82ca807300e46de834921b100e619783571b7500d619a832306b636ec9a08dbc80630e0c9b48d6114d60bac1538f59045100a600d83231b55009604283008043008401280230086046c01c803114f200a423d921e805305d40678028804b003c0108113004a00e40258035008e3fa47f0832f1e223f5a023c021009e012c01180df01ba009408380930fce029c0108113001e013c025805b035a00d402380df01ba) (ReplayFast.packedGroup 6 0x8a00ec00328963ab471b8055003a5784058845f087a274a00ec12b0e4a02c412583751d5a512c71b930d08a25ba422f91d7030a0bd200cd1d7003a122400c401d804e015401d8aa3077e07649b48d6114d5000e02a8003003a1b9c32b82970c8a1a1c8ba8adf160e1bec2db401d80720074001805500e20eac37d830526b20c7401e86fd166d00f61c6827716bd00e6007801d000601547b48e9d007a0c548ba812b0d4e554401c8b90807b003c7b4805515d22b5c5928ac1070e45d409b8de1194a28c200ec03d016204fc001871d00aa2ebc5ff801d160900f602a8bff160a01bc642401d862a01f4095801d16b100e60748003062a1bac38e8055000a307401c801d803a03342018081089a53b40bc83d91c2900e602a803505f22cf45a7900d1f4a1734bc940038142003c027803d060a1bac03286fb0096015401c95811bfa203c43888b1056247a43f788c324ee329409c950b0d2a49cc45f832906561a6410a8003003e1d4c9028281229e309c617838b15d900e6344868700ca013c0258055194a0e8c0ff8de1278e01bcaa88caf0d32001401c84ff04dd00f6032804b007a32946ba403d801e3da40518065009e1bec02a9273117e169434c869b003e0e0c039803c80cb0be403280791fb6403a03cc00f1ed23a7403f917480cb013c0328b7b1b3a029c69e40658dd6013c4078dfd23d23f6ca85404f80aa013c17c8103201d013e0078055006a034c0258ca501ea2232025c04b0146015403c804f00c901e657385f51839013e00780a5014604dcb4595810fc21a1c401838d18fd012e00780bb0096013c03c813700aa01ec01a8083011e07e427c8873169e2fcc4468ea501e9020e56f85f517fd01ee09b968b292256043ef83a322b203249044079809601ec03c8dfd27be1a1c0248a3080f3015403c407b812229fa027c00f009d01e651185f514c9012e00780bb2be201ec03c89d7009604047ed808f25a201fe3438b4880f72e9c6ba917480f3003c05d80551d4a0e0c85292cd28563f54bdd868722ea2b2c5c286fb1d4a2ebc5cb8687061a409c037802d176101de32b8bae80e7003c00281f31ed22ec49698be080e32f84b708bae80db003c065406b8142028a031c2150189012e9f989d6807b0abc88b4035807a1a6c34c804b006a2bac6008bf51ffe2e4a01ac6870dce00d48ba8b84806b0adc5f38adf00c600e406c803480c72b7c120865705f2092c007900f0562027c06c404b983e2ba45ff8b9117e6595c1c683071bea2d3a01ec69b0d3200f460f8bff2d36003c5a78c130d16175201ec699001e018c058804b0c860a5c32b80ff07ae00f2031c69b15d617d45c9404b80962e2cb4d810313ae027c02f404b8d0e008c081941e807b1a6c34c8aeb0bee054201cc6950de202c404f974100da5e546a240238de21a541ba829300462e0a017c133010d00ae2d482fa804700843cf40038246076c00782b10a1e000a00fd3b317063f9c14985f30dba5912003c05d28c9000607c8000800b003c000801f000e008c04f816507be0c043138005005e00ac6d78323215100be0028023013e007c1ef90ab0002008c04f8165003e0f7c00383010c4e00aa002c0010046027c0b28007003e0f7c1808627000a00bc1aa802b1b6d00be00080050046027c00f8165000e0f7c1808627217e00ae17c918b1d5e3f0452c8070800b008c04f8007066a0014295802a803f0004017803d004603e400f859b196e12e200fc001005e00f40078007004607cc08d8f6d003e013c04f80b103021a5c05181c500ca138c09982fb007100f6007803d113a303c5db801f06ea01aa00fc0010046227400381650096027c00f823106660fac85f401f813e007a02fc1352375012e0008023000e05940f98f69013e1a2c438880307263f6c00f403d8002008c04f800702ca03e40f9859b0bca05342d2804b003f092c17c8063003d00be000802301f21294000802f004603e423b8007007a027c19980b4805f00040078023013e017c689805501f2056ca3484770b46001c0f98073007a129418d807709761a145bd850b095e00bc22980c9038101de000805f004603e423b800f013e01540398d1328d20ee4003803d063612ec285802b02fe02d2039c001004603e41018209094a02c4349901b1349018e1be900c80bf000408d8001004603e42d1805f037212e202fc5a3000e017c0aa81ca80bf000401180f9000e00f4252800f08ee07cc23a868507063da404f8261030201ca003c0010046027c08b8007219213fc2f0919b01f2267200ac06300f5001e00081170046027c07c8077099a098c003876b09f5001e03b824b0002008c04f80f92336188408b84cd295a05940b081252d96001c04b8441002a123402f837b096501de0008023013e466c7e24073a5a20ac2035c609052653a452b40438146181c03240238bee00040218055016203fc0748c0f113a0594011801d0c7a100ca56806a808702c407f802300aa00740008023016203fc3938723225a058410187252aba00de05885f70c71008e007800102ca01ccac1800102c201cc05880ff01d2008c07984030085008e000816500e6015420180b1089a00dc05880ff059a0e8439182e904d6008c2fd83e709161a02039c055016203fc0748073295a116426884cd01ae18ea039c00105f20594035c06b00e6))) (q (ReplayFast.packedGroup 6 0x14c09b8eb48013009c000800f0012000c321800b000a00344c384df003e1a1c00a401f8482000c32181352a8d0026001864300160034120805f001e0294199828a800f002c0038009002317d400540098002006c642800500161bac02a8b05003e000c321809f0042261c26f8011001236747c64021801e00045ff82b118fe01f418f8b5908ee29fc09b8341005d007e00782b118ce01545ff8305160a000c1d1809f00fa4c5c01f83df020a2d6453f813b18fe13fc18f912680370154b708017001a01bc5ff40198d1206bc09e40018002000a00bc00b0bea0032005c00d0036008c005801d17c1002e00186430046007c00d801917c2002c99b801709be01548a88b490bee1a5441f86090051005e0078017001e006c0118be1000a2f340018001003e00b2005c00f0036008c5f08005179a000c000801f00160084016c5ed130e0b3c6ba806d2a3d0086007800b002f028c19980168017008c00d8be10006002c313801f0032000426f8021014613fc11f978f1a0a294423b824a8017003c001801f0032006c7b480010c86002c05183332f1e294401684ff08ee5c2c5a4402d801e007c6f3830100aa05f2005c02300362f84002800b0043006c00c802317c2000c0008643003e137c02a8b9122a22d242fb8695004220fc014c3832145009e334800280475b8400c401f803e000c321800100aa006c5c8800f0df6006400d8bcd00e204ac18f80a300422e84b8d9557050216ca010c14d1aaa35d4143401f80f2006200dc6872b7a006600d8019003b027c001401995962ec400c8b3f1c062eba00dcbaf001e2b2c18a82b1026a006459f868f1916183443c888910fe1f1c12582f9201a09fc19186b68033003c5d78acb0562000c3438019026a027c5d883bb12b500665d7868700062b2c00c809f025a2ec200ccbaf0d0e000c00086430d2a2b2c334800500321a646aa973f172e0a0400d8889039a1adc5d384df0666261c051401b8fea01548a78b848033000c5d786870c861ac4444888710f24564a2186bf0e71004e0128140801b001c56b8007001e1a1c5658a0122e9001e02a800f1402001c0068fdb001e2b7c37d830505622c143439317117e003c001800704662c1451282b100021a6434d8b07003211dc04f801f079201841e38cef020a0e0c27f90f8801b001c001801315d2003c5718a010c861a1c01a88bf0d7e1be40068bce8027003c50083050df6004c1c796950402116c40188051002019c3f087ef22b22844b1994c9009a076c08e869d04ba018a009c3050c863a746fe86870026015c34382152aa24e941c687bb10061edc3f08247009a2842009d3872832085446188c50fc21fbc5089633009a091c17887b4800f001c00d93df001e000c3218ad115ae21dc009401b9596003c1588007060a006c98b86871609006e007800700460ac400180010c86006458283c706622c1c04f81052a8d0066512847715f900360068aea800f001c02a8ac6802746ec56c800d813e04d2003c0030c86015473f8ae8800701540018233000e004c006801b0d0e2ba402a80030466001c009800d00361a1c9ef8b04801b0064009800d0142001c001823300424f7c0118ead1aaa0072011c6eb156a0d2ca8540218006092c0078007002601545718019000a000c11989f115d2378405e8ae0803b003c11986fb27be0ac400e8b028037003c02086eb0e3e3ee43f4950b00510066006800300aa092ca2580188027003400180550496512c00980198d2a0a4c01196df0c12022402c897519aa1262009c00d0006092c6aa800f0142001c001823300264f7c15883050df60014006824b06ea3ab400d8c7f0d0e195c021801913e2064c63283a50a1a0f1c4ae91330bde063c129401b800e000c119801b002500761ba8019032605cc2d494c11371006e9ef86fb0dd6542c3ef87e922b21c7c39b80c90745004e006800304960dd47568e370142001c1198055006a17d460e801b259a00846b6922712ea2a9c1b8830303ee01740b99305063a004c07a87df2b56011200dc055000601d40079375062a42b4863801b069236e2006c0070dd6000c1198055001a1c7c4bd880b0fd2542c1c68be6801b02840038003046601543438689187a00743ef800d0df60c149ef915918ce31fc6179681005900763438027003a001c02a80f517fe40ac5f940278496000a00ec0030496003c02a80030466001c059800d0dd61fa438f87e1100606343ef91590706007439c86990d4e42946b69740803b1bec1c68bfe801b1f7c8ac94190fd21f84401818d071a3212003c06b00aa009c00785c5000e0154018800d1c2a35d4001824b1ed247b400e8699004500c60078f69000e35d44388803071a016a003c003046601540038383004e00c488b85cd1faa0014039887700e100c60078055004e000c71b8f69001a00c4966922702323e3401b868700e100c602a8007003a009e013800f1ed245d434386a72aa22e42013c0771595007602a83832149001e00780031d5a092c2e2805506ea001c199800d075a08fc1ca83631f4d001e007800304960dd434b8ead289638dc2e28055003a001c02e8aa7049e11e45379369004235840f38a6300621274179849f16de08bc2e68016803b000c12583751d5a00744f8801901c60014013401d803a000c12580e7004f000c12580552dbe) (q (ReplayFast.packedGroup 3 0x34002800900161bac04c8001000e003400586eb002a015400c93c71bfa55442d286850d3204940098d45005602d200cc0030c862d3c01a8dd6802b001c005844327be01546064001800e27c402a8c0d027600049e385a9195500060008032801f003c7b4401380020fea004c017001e014c00480070016004c02a801904be3032009c05514ca003c0288046801300240098055000e00340058a6500924f7a009c00f000e0024029800b002a0c7c02a801304be307200ac00f000e00240298027000a00540fc8007001604dc156868b04be000402a92e3000a2d3c60e81b50b3600944c385e905c213ca00ac00f0016) (ReplayFast.packedGroup 2 0x20074001801b001a004464280550016307c9ef83050df60e3413a8b5e8007000400180070016003c00d801d001a00040348ccf00aa307c9e385a5071a049c40595f7195d000e02a80070016003c00d800100060034321801d0bea57c460f93c7019232ba000c017004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37640 : (runProg 6 (evenMask 217) (s37640,get4 s37640 0) p37640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h31 h46 h56 h63 h64 h74 h76 h84 h90 h96 h107 h108 h114 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z7512 u24 24) u28 28),(R u1 Z3 1)⟩,⟨(R Z781 u12 12),Z4631,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u107 Z1796 107),(R Z5438 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2576,(R (R Z6890 u24 24) u74 74),Z2576,Z2576⟩⟩,⟨⟨(R u76 Z182 76),Z3787,Z7661,(R u76 Z182 76)⟩,⟨Z1023,(R Z4986 u96 96),Z1023,Z1023⟩,⟨Z1943,(R Z5633 u96 96),Z1943,Z1943⟩,⟨(R (R u117 Z2770 117) u125 125),Z7017,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4116,(R Z7777 u31 31),(R u7 Z341 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5119 u84 84) u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2078,Z6234,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7164 u74 74),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z620,(R Z4346 u114 114),Z620,Z620⟩,⟨(R Z1600 u96 96),(R Z5301 u114 114),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3412,(R Z7348 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3651,Z7541,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4905 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z5497 u114 114),Z1829,Z1829⟩,⟨Z2645,Z6920,Z2645,Z2645⟩⟩,⟨⟨Z268,Z3859,(R (R Z7700 u24 24) u31 31),Z268⟩,⟨Z1083,Z5031,Z1083,Z1083⟩,⟨Z1965,Z5700,Z1965,Z1965⟩,⟨(R u117 Z2863 117),(R (R Z7059 u31 31) u74 74),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4183 u84 84),Z7803,(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),(R Z5149 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7217 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z650,Z4415,Z650,Z650⟩,⟨(R u1 Z1675 1),(R (R Z5334 u90 90) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2393 126),(R Z6808 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,Z7390,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨Z879,Z4935,Z879,Z879⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨Z2665,Z6945,Z2665,Z2665⟩⟩,⟨⟨Z298,Z3881,(R Z7724 u24 24),Z298⟩,⟨Z1114,(R (R Z5067 u84 84) u114 114),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5774 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R (R Z7097 u28 28) u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4260 u90 90),(R Z7838 u108 108),(R Z464 u12 12)⟩,⟨Z1385,(R Z5196 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2228 107),(R Z6562 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7269,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z693,(R (R Z4448 u96 96) u114 114),Z693,Z693⟩,⟨Z1723,(R Z5366 u90 90),Z1723,Z1723⟩,⟨(R u107 Z2440 107),(R Z6843 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R Z7443 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3752,Z7621,Z88⟩,⟨Z942,Z4958,Z942,Z942⟩,⟨(R u117 Z1900 117),(R Z5598 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2685 56),(R Z6989 u24 24),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4064,(R Z7749 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5091 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,Z6046,Z2031,Z2031⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7137 u31 31) u74 74),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4308 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1476,Z5251,Z1476,Z1476⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6732 u74 74),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3352,(R Z7309 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),Z4535,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,(R (R Z5403 u90 90) u114 114),Z1760,Z1760⟩,⟨Z2495,Z6867,Z2495,Z2495⟩,⟨Z3564,Z7469,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z7516 u24 24),(R u1 Z7 1)⟩,⟨(R u76 Z795 76),(R Z4651 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1814,Z5452,Z1814,Z1814⟩,⟨Z2584,(R Z6894 u74 74),Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7683 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4996 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1950 u46 46),Z5656,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7027 u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4139 u84 84) u96 96),(R Z7784 u31 31),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R (R Z5125 u84 84) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u120 120),Z6273,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7168 u74 74) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z626,Z4362,Z626,Z626⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5316 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2344 u125 125),Z6771,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,(R Z7356 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7557 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4910 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z5511 u96 96),Z1833,Z1833⟩,⟨Z2651,Z6926,Z2651,Z2651⟩⟩,⟨⟨Z285,Z3863,(R Z7707 u24 24),Z285⟩,⟨(R (R Z1098 u24 24) u30 30),Z5040,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1971,(R Z5726 u114 114),Z1971,Z1971⟩,⟨(R u56 Z2881 56),(R Z7068 u74 74),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4199,Z7809,(R u65 Z427 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5155 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2140,(R Z6509 u24 24),Z2140,Z2140⟩,⟨(R u126 Z3204 126),(R Z7240 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,(R Z4427 u96 96),Z654,Z654⟩,⟨(R u65 Z1692 65),(R (R Z5342 u90 90) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2404 63),Z6823,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,Z7406,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R (R Z7593 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4941 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),Z5549,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2670,Z6965,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R (R Z7729 u24 24) u108 108),(R u7 Z306 7)⟩,⟨Z1119,(R (R Z5074 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7112 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4267 u90 90),Z7847,(R (R Z515 u12 12) u43 43)⟩,⟨Z1391,(R (R Z5202 u90 90) u114 114),Z1391,Z1391⟩,⟨(R u107 Z2234 107),(R Z6594 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,(R Z7283 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z702,(R Z4463 u96 96),Z702,Z702⟩,⟨Z1734,(R Z5374 u90 90),Z1734,Z1734⟩,⟨Z2461,(R Z6849 u31 31),Z2461,Z2461⟩,⟨Z3517,(R Z7450 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R Z7628 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R Z4966 u96 96),Z961,Z961⟩,⟨(R u117 Z1909 117),(R Z5603 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6996 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4072 u96 96),(R (R Z7759 u28 28) u108 108),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5096 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2042 56),(R Z6114 u74 74),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7142 u31 31) u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),(R Z4319 u96 96),(R (R u76 (R Z594 u74 74) 76) u108 108),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨(R Z2268 u12 12),(R Z6740 u74 74),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3359,Z7326,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z4559,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u114 114),Z5419,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2503 u108 108),Z6875,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3570,(R Z7479 u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R (R Z7522 u28 28) u31 31),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),Z4668,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1821,Z5466,Z1821,Z1821⟩,⟨Z2619,(R Z6898 u74 74),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3832,(R (R Z7691 u24 24) u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5006 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z5666 u114 114),Z1954,Z1954⟩,⟨(R u62 Z2792 62),(R Z7033 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4162 u84 84),(R Z7789 u31 31),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R (R Z5132 u84 84) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6325,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7191 u24 24),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z632,(R Z4371 u96 96),Z632,Z632⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u31 31) u64 64),(R (R Z5321 u90 90) u114 114),(R (R (R (R Z1630 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2377 126),Z6777,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R Z7366 u31 31) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z7572,(R u65 Z29 65)⟩,⟨Z859,(R (R Z4915 u84 84) u114 114),Z859,Z859⟩,⟨Z1837,(R Z5516 u96 96),Z1837,Z1837⟩,⟨Z2657,Z6932,Z2657,Z2657⟩⟩,⟨⟨Z290,Z3873,(R Z7713 u24 24),Z290⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5057 u84 84) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z1975,(R Z5741 u114 114),Z1975,Z1975⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),(R Z7076 u74 74),(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z446,Z4223,Z7815,Z446⟩,⟨Z1369,(R (R Z5172 u84 84) u114 114),Z1369,Z1369⟩,⟨(R Z2161 u46 46),(R (R Z6534 u28 28) u31 31),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3208 126),(R Z7246 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4432 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5347 u90 90) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2417 63),(R Z6832 u24 24),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3471,Z7417,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R Z7597 u31 31),(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4946 u90 90) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1870 u108 108),(R Z5566 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2675,Z6976,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),Z3927,(R (R Z7736 u28 28) u31 31),(R u7 Z314 7)⟩,⟨Z1125,(R (R Z5078 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u71 Z2013 71),(R Z5841 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R (R Z7120 u24 24) u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4285 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5235 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6694 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,Z7293,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4492 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,(R Z5380 u90 90),Z1738,Z1738⟩,⟨(R (R Z2477 u46 46) u64 64),Z6856,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,(R (R Z7457 u31 31) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R (R Z7639 u24 24) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R Z4973 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R (R Z5611 u96 96) u114 114),Z1924,Z1924⟩,⟨(R u117 Z2755 117),(R Z7004 u31 31),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4084,(R (R Z7763 u28 28) u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5104 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R Z6145 u74 74),Z2057,Z2057⟩,⟨Z3018,(R Z7149 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z4330,(R (R u76 (R Z598 u74 74) 76) u108 108),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,⟨(R Z1497 u125 125),(R Z5271 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6744 u74 74) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z7335,Z3378,Z3378⟩⟩,⟨⟨Z754,Z4571,Z754,Z754⟩,⟨(R Z1787 u43 43),Z5424,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2509 57),(R Z6879 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z7484 u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z7529 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4688 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z5482 u114 114),Z1825,Z1825⟩,⟨Z2634,Z6911,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3839,(R (R Z7695 u24 24) u28 28),Z247⟩,⟨(R u117 Z1067 117),(R Z5015 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1960,(R Z5687 u114 114),Z1960,Z1960⟩,⟨Z2825,(R (R Z7049 u74 74) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4168 u84 84) u114 114),(R Z7794 u31 31),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z5140 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6382,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u108 108),(R Z7204 u24 24),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z644,Z4391,Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5328 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),(R Z6796 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7383,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z7582 u24 24),(R u65 Z33 65)⟩,⟨Z873,Z4926,Z873,Z873⟩,⟨Z1848,(R Z5526 u114 114),Z1848,Z1848⟩,⟨Z2661,Z6940,Z2661,Z2661⟩⟩,⟨⟨Z294,Z3877,(R Z7720 u24 24),Z294⟩,⟨Z1106,(R Z5062 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z5766,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2933 57),(R (R Z7084 u24 24) u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z460,Z4247,(R Z7827 u108 108),Z460⟩,⟨Z1374,(R (R Z5181 u84 84) u114 114),Z1374,Z1374⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6546 u28 28),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7260 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z681,(R Z4444 u96 96),Z681,Z681⟩,⟨Z1712,(R Z5356 u90 90),Z1712,Z1712⟩,⟨Z2431,(R Z6837 u24 24),Z2431,Z2431⟩,⟨Z3498,(R Z7438 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z7607,(R u65 Z67 65)⟩,⟨Z926,(R Z4953 u96 96),Z926,Z926⟩,⟨(R Z1894 u53 53),(R Z5575 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2681,(R (R Z6983 u24 24) u31 31),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),(R Z4059 u90 90),(R Z7741 u28 28),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5083 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6022,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R (R Z7126 u24 24) u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4291 u90 90) u114 114),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5241 u96 96) u114 114),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2253,Z6724,Z2253,Z2253⟩,⟨Z3335,(R Z7298 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),Z4515,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R Z5395 u90 90),Z1751,Z1751⟩,⟨Z2484,Z6860,Z2484,Z2484⟩,⟨Z3531,(R Z7464 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z164,Z3776,(R Z7647 u28 28),Z164⟩,⟨Z980,(R Z4981 u96 96),Z980,Z980⟩,⟨Z1931,(R (R Z5626 u96 96) u114 114),Z1931,Z1931⟩,⟨(R u117 Z2764 117),(R Z7012 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4099 u114 114),(R Z7771 u31 31),(R u7 Z335 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5113 u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2069,Z6178,Z2069,Z2069⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7155 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z605,Z4339,Z605,Z605⟩,⟨(R u126 Z1546 126),(R Z5286 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2323,Z6752,Z2323,Z2323⟩,⟨Z3385,Z7340,Z3385,Z3385⟩⟩,⟨⟨Z774,Z4623,Z774,Z774⟩,⟨(R Z1791 u43 43),(R Z5432 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2547 121),(R Z6886 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7491 u28 28),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R (R Z7513 u24 24) u31 31),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),Z4643,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u107 Z1799 107),(R Z5441 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2579,(R (R Z6891 u28 28) u74 74),Z2579,Z2579⟩⟩,⟨⟨(R u76 Z185 76),Z3789,Z7673,(R u76 Z185 76)⟩,⟨Z1025,(R Z4989 u96 96),Z1025,Z1025⟩,⟨(R Z1946 u46 46),(R Z5636 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7022,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4123 u84 84),(R (R Z7778 u31 31) u108 108),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5120 u84 84) u96 96),Z1235,Z1235⟩,⟨(R Z2079 u120 120),Z6245,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),(R Z7165 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,(R Z4347 u114 114),Z621,Z621⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5313 u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2336,Z6763,Z2336,Z2336⟩,⟨Z3413,(R (R Z7349 u24 24) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3661,Z7544,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4906 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z5501,Z1830,Z1830⟩,⟨Z2646,(R Z6921 u24 24),Z2646,Z2646⟩⟩,⟨⟨Z269,Z3860,(R (R (R Z7701 u24 24) u31 31) u108 108),Z269⟩,⟨Z1086,Z5034,Z1086,Z1086⟩,⟨Z1966,(R Z5711 u114 114),Z1966,Z1966⟩,⟨(R u117 Z2864 117),(R Z7063 u74 74),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4184 u84 84),(R Z7804 u108 108),(R u1 Z402 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5150 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z6425,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),Z7222,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z651,Z4416,Z651,Z651⟩,⟨(R u1 Z1678 1),(R Z5338 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2394 126),Z6812,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,(R Z7393 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨Z880,(R Z4937 u90 90),Z880,Z880⟩,⟨Z1857,Z5544,Z1857,Z1857⟩,⟨Z2666,Z6953,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z3882,(R Z7725 u24 24),(R u7 Z302 7)⟩,⟨Z1115,(R Z5068 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R Z5777 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7101 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4263 u90 90) u96 96),(R Z7844 u108 108),(R Z466 u12 12)⟩,⟨Z1386,(R Z5197 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2230 107),(R Z6577 u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3317,Z7270,Z3317,Z3317⟩⟩,⟨⟨(R Z699 u74 74),(R Z4450 u96 96),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1724,(R (R Z5367 u90 90) u114 114),Z1724,Z1724⟩,⟨(R Z2451 u127 127),(R (R Z6844 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,(R (R Z7444 u28 28) u31 31),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3753,Z7622,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4959,Z943,Z943⟩,⟨Z1902,(R Z5600 u96 96),Z1902,Z1902⟩,⟨Z2686,(R Z6990 u24 24),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z324 71),Z4067,(R (R Z7750 u28 28) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5092 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,Z6053,Z2032,Z2032⟩,⟨Z2965,(R (R Z7139 u31 31) u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z580 76),Z4314,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1479,(R Z5252 u114 114),Z1479,Z1479⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6736 u74 74),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3353,Z7314,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z4547,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u114 114),(R (R Z5406 u90 90) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2500,Z6869,Z2500,Z2500⟩,⟨Z3566,Z7474,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7517 u24 24),(R u1 Z9 1)⟩,⟨(R u76 Z797 76),Z4655,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨Z2585,(R Z6895 u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R (R (R Z7688 u24 24) u28 28) u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z5000,Z1051,Z1051⟩,⟨Z1951,(R Z5657 u114 114),Z1951,Z1951⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7029,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4142 u84 84),(R Z7786 u31 31),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5127 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨Z3071,(R (R Z7169 u74 74) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z628,Z4363,Z628,Z628⟩,⟨(R Z1605 u127 127),(R Z5317 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2345 u125 125),Z6772,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R Z7357 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z7558,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4911 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z5513 u96 96),Z1834,Z1834⟩,⟨Z2652,Z6927,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3864,(R (R Z7708 u24 24) u108 108),Z287⟩,⟨(R Z1099 u24 24),(R Z5042 u114 114),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1972,(R Z5732 u114 114),Z1972,Z1972⟩,⟨(R u56 Z2884 56),(R (R Z7071 u24 24) u74 74),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4203 u96 96),Z7810,(R u65 Z430 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5165 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2151,(R Z6510 u24 24),Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R Z7242 u24 24),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,(R Z4428 u96 96),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5344 u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2409 63),(R (R Z6829 u24 24) u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3458,Z7408,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4942 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1866 u108 108),Z5559,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2671 56),(R Z6972 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z307 7),Z3886,(R Z7730 u24 24),(R u7 Z307 7)⟩,⟨Z1121,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z5823 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7113 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4271 u90 90),(R Z7849 u108 108),(R (R Z517 u12 12) u43 43)⟩,⟨Z1392,(R Z5203 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z6622,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,Z7284,Z3322,Z3322⟩⟩,⟨⟨(R Z703 u74 74),(R Z4464 u96 96),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1735,(R Z5375 u90 90),Z1735,Z1735⟩,⟨Z2463,(R Z6850 u31 31),Z2463,Z2463⟩,⟨Z3519,(R Z7453 u31 31),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R (R Z7634 u24 24) u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),Z4969,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),(R Z5606 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2716 u84 84) u114 114),(R (R Z6997 u28 28) u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z328 71),Z4079,(R Z7760 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5097 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2044 56),(R Z6122 u74 74),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7143 u31 31) u74 74),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u108 108),(R Z4320 u96 96),(R (R u76 (R Z595 u74 74) 76) u108 108),(R (R u76 (R Z595 u74 74) 76) u108 108)⟩,⟨Z1490,(R Z5262 u114 114),Z1490,Z1490⟩,⟨Z2295,(R Z6741 u74 74),Z2295,Z2295⟩,⟨Z3372,Z7327,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4562,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z5420,Z1765,Z1765⟩,⟨(R Z2505 u108 108),Z6876,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3572,Z7480,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7523 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R Z4675 u114 114),Z811,Z811⟩,⟨Z1822,(R Z5467 u114 114),Z1822,Z1822⟩,⟨Z2620,(R Z6899 u74 74),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R (R Z7692 u24 24) u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1058 117),Z5010,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7042 u24 24) u74 74),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4163 u84 84),(R Z7790 u31 31),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z5133 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),(R Z6333 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7197,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z635,(R Z4372 u96 96),Z635,Z635⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5322 u90 90),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z6786,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7369 u31 31),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7578 u24 24) u28 28),(R u65 Z30 65)⟩,⟨Z864,(R Z4916 u84 84),Z864,Z864⟩,⟨Z1838,(R Z5519 u96 96),Z1838,Z1838⟩,⟨Z2658,(R Z6935 u24 24),Z2658,Z2658⟩⟩,⟨⟨Z291,Z3874,(R (R Z7714 u24 24) u108 108),Z291⟩,⟨Z1103,(R Z5058 u84 84),Z1103,Z1103⟩,⟨Z1976,Z5761,Z1976,Z1976⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z7077 u74 74),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z450,Z4227,Z7817,Z450⟩,⟨Z1370,(R Z5173 u84 84),Z1370,Z1370⟩,⟨(R Z2162 u46 46),(R Z6538 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3209 126),(R Z7247 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4439 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),(R Z6833 u24 24),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3472,(R Z7424 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7599 u31 31),(R u65 Z62 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4947 u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u56 Z2677 56),(R Z6978 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4052 u84 84),(R (R (R Z7737 u28 28) u31 31) u108 108),(R u7 Z315 7)⟩,⟨Z1126,(R (R Z5080 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u71 Z2016 71),(R Z5855 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R (R Z7121 u24 24) u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4286 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1447,(R Z5237 u96 96),Z1447,Z1447⟩,⟨(R (R u107 Z2239 107) u108 108),Z6710,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3327,Z7295,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),Z4494,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,(R Z5390 u90 90),Z1739,Z1739⟩,⟨(R (R Z2478 u46 46) u64 64),Z6857,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3527,(R Z7458 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7641 u24 24),Z141⟩,⟨Z969,Z4977,Z969,Z969⟩,⟨Z1925,(R Z5612 u96 96),Z1925,Z1925⟩,⟨(R u117 Z2757 117),(R (R Z7005 u31 31) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4091,(R (R Z7764 u28 28) u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5105 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z6146 u74 74),Z2058,Z2058⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7150 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z599,Z4332,Z599,Z599⟩,⟨(R Z1498 u125 125),Z5272,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6745 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩,⟨⟨Z758,Z4582,Z758,Z758⟩,⟨Z1788,(R Z5425 u114 114),Z1788,Z1788⟩,⟨(R u57 Z2521 57),Z6881,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z7485 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7533 u31 31),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4702,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,Z5486,Z1826,Z1826⟩,⟨Z2635,Z6912,Z2635,Z2635⟩⟩,⟨⟨Z263,Z3841,(R (R Z7696 u24 24) u28 28),Z263⟩,⟨Z1070,Z5019,Z1070,Z1070⟩,⟨Z1961,Z5691,Z1961,Z1961⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7052 u74 74),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z387,(R Z4170 u84 84),Z7798,Z387⟩,⟨(R Z1282 u90 90),(R Z5141 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2119 121),(R Z6386 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),Z7209,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z646,(R Z4399 u114 114),Z646,Z646⟩,⟨(R u1 Z1668 1),(R Z5330 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2388 126),Z6799,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7384 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7584 u24 24) u108 108),(R u65 Z34 65)⟩,⟨Z875,Z4927,Z875,Z875⟩,⟨Z1850,Z5530,Z1850,Z1850⟩,⟨Z2662,Z6941,Z2662,Z2662⟩⟩,⟨⟨Z295,Z3878,(R Z7721 u24 24),Z295⟩,⟨Z1108,(R Z5063 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5768 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),(R (R Z7086 u31 31) u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4248,(R Z7828 u108 108),(R Z461 u12 12)⟩,⟨Z1375,(R Z5185 u84 84),Z1375,Z1375⟩,⟨(R Z2187 u74 74),(R Z6549 u28 28),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7261 u31 31) u108 108),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z686,(R (R Z4445 u96 96) u114 114),Z686,Z686⟩,⟨Z1713,(R (R Z5357 u90 90) u114 114),Z1713,Z1713⟩,⟨(R u107 Z2432 107),(R Z6840 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,(R Z7439 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7612,(R u65 Z68 65)⟩,⟨Z938,Z4954,Z938,Z938⟩,⟨(R Z1895 u53 53),(R Z5588 u96 96),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2682,(R Z6985 u24 24),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),(R Z4060 u90 90),(R Z7743 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6030 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R (R (R Z7128 u28 28) u31 31) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4295 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5242 u96 96),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2254,Z6725,Z2254,Z2254⟩,⟨Z3339,Z7302,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4523,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R (R Z5397 u90 90) u114 114),Z1753,Z1753⟩,⟨Z2488,Z6861,Z2488,Z2488⟩,⟨Z3533,Z7465,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3778,(R Z7649 u28 28),(R Z165 u12 12)⟩,⟨Z986,(R Z4983 u96 96),Z986,Z986⟩,⟨Z1934,(R Z5627 u96 96),Z1934,Z1934⟩,⟨(R (R u117 Z2766 117) u125 125),Z7013,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4103,(R (R Z7772 u31 31) u108 108),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5115 u84 84) u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2071,(R Z6189 u24 24),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7158 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z606,Z4340,Z606,Z606⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5292 u114 114),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2325,(R Z6753 u24 24),Z2325,Z2325⟩,⟨Z3386,(R Z7345 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z778,Z4624,Z778,Z778⟩,⟨Z1792,(R Z5433 u96 96),Z1792,Z1792⟩,⟨(R u121 Z2548 121),(R Z6887 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7499,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7514 u24 24),(R u1 Z5 1)⟩,⟨Z788,Z4644,Z788,Z788⟩,⟨(R u107 Z1805 107),Z5444,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2581,(R (R Z6892 u31 31) u74 74),Z2581,Z2581⟩⟩,⟨⟨(R Z190 u84 84),Z3823,(R Z7674 u108 108),(R Z190 u84 84)⟩,⟨Z1044,Z4992,Z1044,Z1044⟩,⟨(R Z1948 u46 46),(R (R Z5638 u96 96) u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2772,(R Z7023 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R Z360 u24 24),(R (R Z4127 u84 84) u90 90),(R Z7782 u31 31),(R Z360 u24 24)⟩,⟨(R u57 Z1239 57),(R (R (R Z5121 u84 84) u96 96) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),(R Z6254 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7166 u74 74),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z623,(R Z4348 u114 114),Z623,Z623⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5314 u90 90) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2339,(R Z6768 u24 24),Z2339,Z2339⟩,⟨Z3415,(R Z7350 u24 24),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,Z7550,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z4908 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5509 u96 96),Z1831,Z1831⟩,⟨Z2647,(R Z6922 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z270,Z3861,(R (R Z7703 u24 24) u31 31),Z270⟩,⟨Z1095,(R Z5036 u114 114),Z1095,Z1095⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7064 u74 74) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4191 u90 90),Z7806,(R u1 Z405 1)⟩,⟨Z1341,(R (R Z5151 u84 84) u114 114),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z7227 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,(R Z4422 u96 96),Z652,Z652⟩,⟨Z1680,(R (R Z5340 u90 90) u96 96),Z1680,Z1680⟩,⟨Z2401,Z6813,Z2401,Z2401⟩,⟨Z3454,(R Z7400 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z882,(R Z4938 u90 90),Z882,Z882⟩,⟨Z1860,(R Z5545 u114 114),Z1860,Z1860⟩,⟨(R u56 Z2667 56),Z6957,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z303 7),Z3883,(R Z7726 u24 24),(R u7 Z303 7)⟩,⟨Z1116,(R Z5071 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z5817 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z7102 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R (R Z4264 u90 90) u96 96),(R Z7845 u108 108),Z493⟩,⟨Z1388,(R Z5198 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2232 107),(R Z6578 u31 31),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,Z7273,Z3318,Z3318⟩⟩,⟨⟨(R Z700 u74 74),(R Z4451 u96 96),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1726,(R Z5368 u90 90),Z1726,Z1726⟩,⟨Z2454,(R Z6846 u28 28),Z2454,Z2454⟩,⟨Z3512,(R Z7447 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R Z7623 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z4960 u114 114),Z954,Z954⟩,⟨(R u117 Z1903 117),(R Z5601 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,(R (R Z6992 u28 28) u31 31),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z325 71),(R Z4069 u96 96),(R Z7753 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5094 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z6062 u28 28),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7140 u31 31) u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4315,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1484,Z5256,Z1484,Z1484⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R Z6737 u24 24) u74 74),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3355,(R Z7321 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4548,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u114 114),(R Z5410 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2501 u108 108),Z6872,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3568,Z7477,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R (R Z7518 u24 24) u108 108),(R u1 Z11 1)⟩,⟨Z799,Z4666,Z799,Z799⟩,⟨Z1819,(R Z5458 u114 114),Z1819,Z1819⟩,⟨Z2586,(R Z6896 u74 74),Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R (R Z7689 u24 24) u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),Z5002,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,Z5661,Z1952,Z1952⟩,⟨(R u62 Z2789 62),Z7030,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4151 u84 84),(R (R Z7787 u31 31) u108 108),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z5128 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6310 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),Z7176,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z629,Z4364,Z629,Z629⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R Z5319 u90 90),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2346 u125 125),Z6773,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R Z7364 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,Z7559,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z4913 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,(R Z5514 u96 96),Z1835,Z1835⟩,⟨Z2655,(R Z6928 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z288,Z3866,(R Z7710 u24 24),Z288⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5045 u114 114),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨(R u56 Z2890 56),(R (R Z7072 u28 28) u74 74),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R Z7812 u108 108),(R u65 Z431 65)⟩,⟨(R Z1367 u31 31),(R (R Z5166 u84 84) u114 114),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2157 u46 46),(R (R Z6518 u24 24) u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3206 126),(R Z7243 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,(R Z4429 u96 96),Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5345 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2411 63),(R (R Z6830 u24 24) u31 31),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3469,Z7409,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R Z7595 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4944 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1868 u108 108),(R Z5560 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2672 56),(R Z6973 u31 31),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3898,(R (R Z7733 u28 28) u31 31),(R u7 Z308 7)⟩,⟨Z1123,(R (R Z5076 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R Z5826 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R (R Z7114 u74 74) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4275 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1393,(R Z5206 u90 90),Z1393,Z1393⟩,⟨(R (R u107 Z2236 107) u108 108),Z6646,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3323,Z7285,Z3323,Z3323⟩⟩,⟨⟨(R Z704 u74 74),Z4471,(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1736,(R (R Z5376 u90 90) u114 114),Z1736,Z1736⟩,⟨Z2472,(R Z6851 u31 31),Z2472,Z2472⟩,⟨Z3521,(R Z7455 u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R Z7636 u24 24),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z4971,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5609 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7001 u31 31),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4082,(R Z7761 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z5102 u84 84) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2047 56),(R (R Z6126 u24 24) u74 74),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7145 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),Z4324,(R (R u76 (R Z596 u74 74) 76) u108 108),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2308,(R Z6742 u74 74),Z2308,Z2308⟩,⟨Z3373,(R Z7332 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z5421,Z1771,Z1771⟩,⟨(R Z2506 u108 108),Z6877,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3574,Z7481,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7525 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4686 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨Z2623,(R Z6900 u74 74),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R (R (R Z7693 u24 24) u28 28) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z5013,Z1060,Z1060⟩,⟨Z1957,(R Z5681 u114 114),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7044 u31 31) u74 74),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4166 u84 84) u114 114),(R (R Z7791 u31 31) u108 108),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5136 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6342,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3104,(R Z7198 u108 108),Z3104,Z3104⟩⟩,⟨⟨Z638,Z4379,Z638,Z638⟩,⟨Z1659,(R Z5325 u90 90),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6787,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z7372,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R (R Z7579 u24 24) u31 31),(R u65 Z31 65)⟩,⟨Z866,(R Z4919 u84 84),Z866,Z866⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨Z2659,(R Z6936 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z292,Z3875,(R Z7718 u24 24),Z292⟩,⟨Z1104,(R (R Z5060 u84 84) u96 96),Z1104,Z1104⟩,⟨Z1977,(R Z5762 u114 114),Z1977,Z1977⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R Z7078 u74 74) u108 108),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨Z457,(R Z4231 u114 114),(R Z7823 u108 108),Z457⟩,⟨Z1372,(R Z5176 u84 84),Z1372,Z1372⟩,⟨(R Z2183 u108 108),(R Z6542 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7257 u31 31),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4440 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5352 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),(R Z6834 u24 24),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3488,Z7428,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R Z7600 u31 31),(R u65 Z64 65)⟩,⟨Z917,(R Z4950 u90 90),Z917,Z917⟩,⟨Z1873,Z5570,Z1873,Z1873⟩,⟨(R u56 Z2678 56),Z6979,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z316 7),Z4055,(R (R Z7738 u28 28) u31 31),(R u7 Z316 7)⟩,⟨Z1127,(R (R Z5081 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u71 Z2018 71),(R Z5990 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R (R Z7122 u24 24) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4287 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1464,(R Z5239 u96 96),Z1464,Z1464⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6713 u74 74),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3331,(R Z7296 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z714 7),Z4495,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R (R Z5391 u90 90) u114 114),Z1740,Z1740⟩,⟨(R (R Z2480 u46 46) u64 64),Z6858,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3528,(R Z7459 u31 31),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3773,(R (R Z7643 u28 28) u31 31),(R Z162 u12 12)⟩,⟨Z973,(R Z4979 u96 96),Z973,Z973⟩,⟨Z1927,(R Z5615 u96 96),Z1927,Z1927⟩,⟨(R u117 Z2758 117),Z7010,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4092,(R Z7768 u28 28),(R u71 Z333 71)⟩,⟨Z1177,(R Z5108 u84 84),Z1177,Z1177⟩,⟨Z2061,(R Z6149 u74 74),Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R Z7153 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,Z4337,Z602,Z602⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6747 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7338,Z3382,Z3382⟩⟩,⟨⟨Z768,Z4583,Z768,Z768⟩,⟨(R Z1789 u43 43),Z5426,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2530 u53 53),(R Z6884 u74 74),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3591,Z7486,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7534 u31 31),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z4703,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,(R Z5488 u114 114),Z1827,Z1827⟩,⟨Z2642,(R Z6913 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z266,Z3854,(R (R Z7698 u24 24) u31 31),Z266⟩,⟨Z1076,Z5029,Z1076,Z1076⟩,⟨Z1962,(R Z5693 u114 114),Z1962,Z1962⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7054 u74 74),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4171 u84 84),(R Z7799 u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5142 u84 84) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6394,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3121 u108 108),Z7213,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z647,(R Z4400 u114 114),Z647,Z647⟩,⟨(R u1 Z1669 1),(R Z5332 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2390 126),Z6804,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z7388 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7586 u24 24),Z35⟩,⟨Z877,Z4930,Z877,Z877⟩,⟨Z1851,(R Z5536 u114 114),Z1851,Z1851⟩,⟨Z2663,(R Z6942 u108 108),Z2663,Z2663⟩⟩,⟨⟨Z296,Z3879,(R Z7722 u24 24),Z296⟩,⟨Z1110,(R Z5065 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z5769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2937 57),(R Z7090 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4254 u90 90),(R Z7833 u108 108),(R Z462 u12 12)⟩,⟨Z1376,(R Z5193 u90 90),Z1376,Z1376⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6550 u28 28),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7263 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,(R (R Z4446 u96 96) u114 114),Z687,Z687⟩,⟨Z1714,(R Z5361 u90 90),Z1714,Z1714⟩,⟨(R u107 Z2434 107),(R Z6841 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,(R (R Z7440 u24 24) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7618,(R u65 Z71 65)⟩,⟨Z940,Z4955,Z940,Z940⟩,⟨(R Z1897 u53 53),(R Z5590 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2683 56),(R Z6986 u24 24),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4062,(R (R Z7744 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5088 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6038,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4306 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5245 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,(R Z6727 u108 108),Z2256,Z2256⟩,⟨Z3341,(R Z7303 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z733 71),Z4527,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R Z5398 u90 90),Z1756,Z1756⟩,⟨Z2489,Z6864,Z2489,Z2489⟩,⟨Z3534,Z7466,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3780,(R Z7654 u31 31),(R Z166 u12 12)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4984 u96 96),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1937,(R Z5630 u96 96),Z1937,Z1937⟩,⟨(R (R u117 Z2767 117) u125 125),Z7014,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4113,(R Z7775 u31 31),(R u7 Z338 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5116 u84 84) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2074,Z6209,Z2074,Z2074⟩,⟨(R u57 Z3033 57),(R (R Z7159 u74 74) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4343,Z609,Z609⟩,⟨Z1590,Z5296,Z1590,Z1590⟩,⟨Z2328,Z6757,Z2328,Z2328⟩,⟨Z3388,(R Z7346 u24 24),Z3388,Z3388⟩⟩,⟨⟨(R Z779 u12 12),(R Z4627 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u107 Z1793 107),(R Z5435 u96 96),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6888 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3596,(R Z7502 u28 28),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R Z7515 u24 24),(R u1 Z6 1)⟩,⟨(R u76 Z791 76),(R Z4650 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u107 Z1808 107),(R Z5448 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2582,(R Z6893 u74 74),Z2582,Z2582⟩⟩,⟨⟨Z194,Z3826,Z7679,Z194⟩,⟨(R Z1046 u53 53),Z4995,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1949 u46 46),(R (R Z5641 u96 96) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7026,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4130 u84 84),(R (R Z7783 u31 31) u108 108),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R Z5122 u84 84) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),Z6269,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),(R (R Z7167 u74 74) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4350,Z625,Z625⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5315 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2342 u125 125),(R Z6770 u31 31),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,(R (R Z7353 u28 28) u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3665,Z7555,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z4909 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R Z5510 u96 96),Z1832,Z1832⟩,⟨Z2649,(R Z6923 u31 31),Z2649,Z2649⟩⟩,⟨⟨Z272,Z3862,(R Z7706 u24 24),Z272⟩,⟨(R (R Z1097 u24 24) u30 30),Z5037,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1969,Z5725,Z1969,Z1969⟩,⟨(R u56 Z2879 56),(R Z7066 u74 74),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4195,(R Z7808 u108 108),(R u65 Z424 65)⟩,⟨Z1361,(R Z5152 u84 84),Z1361,Z1361⟩,⟨Z2136,(R (R Z6494 u24 24) u28 28),Z2136,Z2136⟩,⟨(R u126 Z3203 126),Z7232,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,(R Z4424 u96 96),Z653,Z653⟩,⟨(R u65 Z1689 65),(R (R Z5341 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,(R Z6818 u24 24),Z2403,Z2403⟩,⟨Z3455,Z7405,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨Z887,(R (R Z4939 u90 90) u96 96),Z887,Z887⟩,⟨Z1863,Z5546,Z1863,Z1863⟩,⟨Z2668,(R Z6961 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3884,(R (R Z7728 u24 24) u108 108),(R u7 Z304 7)⟩,⟨Z1118,(R (R Z5073 u84 84) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z7109 u31 31) u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4266 u90 90),Z7846,(R Z514 u12 12)⟩,⟨Z1390,(R Z5201 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2233 107),(R Z6581 u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,(R Z7279 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z701 u74 74),(R Z4462 u96 96),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1729,(R Z5371 u90 90),Z1729,Z1729⟩,⟨Z2459,(R Z6848 u31 31),Z2459,Z2459⟩,⟨Z3515,(R (R Z7449 u28 28) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,Z7624,(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨(R u117 Z1905 117),(R (R Z5602 u96 96) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6995 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4071 u96 96),(R Z7754 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5095 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7141 u31 31) u74 74) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4316,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1485,Z5258,Z1485,Z1485⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z6739 u31 31) u74 74),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3357,(R Z7322 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4558,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u114 114),(R Z5418 u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2502 u108 108),(R Z6874 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3569,Z7478,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3627,(R Z7520 u24 24),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),Z4667,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1820,Z5465,Z1820,Z1820⟩,⟨Z2613,(R (R Z6897 u74 74) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R (R Z7690 u24 24) u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5005,Z1054,Z1054⟩,⟨Z1953,Z5665,Z1953,Z1953⟩,⟨(R u62 Z2790 62),(R Z7032 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4159 u84 84),(R Z7788 u31 31),(R u71 Z365 71)⟩,⟨(R u57 Z1253 57),(R Z5131 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2091 57),Z6318,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7177 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z631,(R Z4370 u96 96),Z631,Z631⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5320 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2347 u125 125),Z6774,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7365 u31 31),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z4914 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R (R Z5515 u96 96) u114 114),Z1836,Z1836⟩,⟨Z2656,Z6929,Z2656,Z2656⟩⟩,⟨⟨Z289,Z3868,(R Z7712 u24 24),Z289⟩,⟨(R Z1101 u30 30),Z5049,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,(R Z5738 u114 114),Z1974,Z1974⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z7073 u31 31) u74 74),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4215,(R Z7813 u108 108),(R Z436 u74 74)⟩,⟨Z1368,(R Z5170 u84 84),Z1368,Z1368⟩,⟨(R Z2159 u46 46),(R Z6526 u24 24),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3207 126),(R (R Z7244 u24 24) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4431 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2415 63),(R Z6831 u24 24),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3470,(R Z7413 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4945 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1869 u108 108),Z5564,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2673 56),Z6974,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3922 u96 96),(R (R Z7735 u28 28) u31 31),(R u7 Z309 7)⟩,⟨Z1124,(R (R Z5077 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u71 Z2012 71),(R Z5838 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R (R (R Z7118 u24 24) u28 28) u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4283 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u76 Z1430 76),(R Z5216 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6682,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3325,(R Z7288 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z705,(R Z4490 u114 114),Z705,Z705⟩,⟨Z1737,(R Z5377 u90 90),Z1737,Z1737⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6852 u31 31) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,(R Z7456 u31 31),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R Z7637 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),Z4972,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R Z5610 u96 96),Z1919,Z1919⟩,⟨(R u117 Z2746 117),(R Z7003 u31 31),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4083,(R Z7762 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5103 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z6138 u74 74),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7147 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4328,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1496 u125 125),Z5269,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,(R Z6743 u74 74),Z2310,Z2310⟩,⟨Z3375,(R Z7334 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z4567 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1777,Z5423,Z1777,Z1777⟩,⟨Z2507,(R Z6878 u108 108),Z2507,Z2507⟩,⟨Z3575,Z7482,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4687 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z5481,Z1824,Z1824⟩,⟨Z2632,(R Z6906 u24 24),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R (R Z7694 u24 24) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1064 117),Z5014,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,Z5685,Z1959,Z1959⟩,⟨(R u126 Z2818 126),(R Z7047 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4167 u84 84) u114 114),(R (R Z7792 u31 31) u108 108),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5138 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z6362 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3115,Z7199,Z3115,Z3115⟩⟩,⟨⟨Z641,Z4382,Z641,Z641⟩,⟨(R u1 Z1663 1),(R (R Z5327 u90 90) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),(R Z6795 u24 24),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z7375,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7581 u24 24),(R u65 Z32 65)⟩,⟨Z868,(R Z4921 u90 90),Z868,Z868⟩,⟨Z1847,Z5525,Z1847,Z1847⟩,⟨Z2660,(R Z6937 u31 31),Z2660,Z2660⟩⟩,⟨⟨Z293,Z3876,(R (R Z7719 u24 24) u108 108),Z293⟩,⟨Z1105,(R Z5061 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5763,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),(R Z7080 u74 74),(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,Z4235,Z7825,Z459⟩,⟨Z1373,(R (R Z5178 u84 84) u114 114),Z1373,Z1373⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6545 u28 28),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7259 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,(R Z4443 u96 96),Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5353 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,(R (R Z6835 u24 24) u108 108),Z2429,Z2429⟩,⟨Z3489,(R (R Z7434 u24 24) u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,Z7606,(R u65 Z65 65)⟩,⟨Z922,Z4952,Z922,Z922⟩,⟨Z1893,(R Z5572 u114 114),Z1893,Z1893⟩,⟨(R u56 Z2679 56),(R (R Z6982 u24 24) u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4056,(R (R Z7739 u28 28) u31 31),(R u7 Z317 7)⟩,⟨Z1128,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1128,Z1128⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R (R Z7123 u24 24) u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4288 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5240 u96 96),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u107 Z2241 107),Z6719,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3333,(R Z7297 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R Z5392 u90 90),Z1749,Z1749⟩,⟨Z2482,(R Z6859 u108 108),Z2482,Z2482⟩,⟨Z3530,Z7463,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,(R Z7646 u28 28),(R Z163 u12 12)⟩,⟨Z974,(R Z4980 u96 96),Z974,Z974⟩,⟨Z1928,(R Z5625 u96 96),Z1928,Z1928⟩,⟨(R u117 Z2761 117),Z7011,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,Z4095,(R Z7769 u31 31),Z334⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5110 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2067,(R Z6162 u74 74),Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R (R Z7154 u74 74) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z603,Z4338,Z603,Z603⟩,⟨(R u126 Z1536 126),Z5285,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6748,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R Z7339 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z772,Z4584,Z772,Z772⟩,⟨(R Z1790 u43 43),Z5429,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6885 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z7490 u24 24),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7537 u31 31),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4904 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z5494 u114 114),Z1828,Z1828⟩,⟨Z2643,Z6918,Z2643,Z2643⟩⟩,⟨⟨Z267,Z3858,(R (R Z7699 u24 24) u31 31),Z267⟩,⟨Z1082,(R Z5030 u114 114),Z1082,Z1082⟩,⟨Z1963,(R Z5696 u114 114),Z1963,Z1963⟩,⟨(R u63 Z2843 63),(R (R Z7058 u28 28) u74 74),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4182 u84 84),Z7801,(R u1 Z392 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5143 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6409 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7216 u24 24),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z649,Z4403,Z649,Z649⟩,⟨(R u1 Z1672 1),(R Z5333 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),(R Z6807 u24 24),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,Z7389,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R (R Z7588 u28 28) u31 31),(R u1 Z36 1)⟩,⟨Z878,(R Z4931 u114 114),Z878,Z878⟩,⟨Z1854,Z5540,Z1854,Z1854⟩,⟨Z2664,Z6944,Z2664,Z2664⟩⟩,⟨⟨Z297,Z3880,(R (R Z7723 u24 24) u108 108),Z297⟩,⟨Z1113,(R Z5066 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7093 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4255 u90 90),Z7835,(R Z463 u12 12)⟩,⟨Z1378,(R (R Z5195 u90 90) u96 96),Z1378,Z1378⟩,⟨(R u107 Z2226 107),(R Z6558 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3302 126),Z7267,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z692,(R (R Z4447 u96 96) u114 114),Z692,Z692⟩,⟨Z1717,(R Z5363 u90 90),Z1717,Z1717⟩,⟨(R u107 Z2438 107),(R Z6842 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z7442 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3750,(R Z7619 u108 108),(R Z87 u74 74)⟩,⟨Z941,Z4956,Z941,Z941⟩,⟨Z1899,(R (R Z5592 u96 96) u114 114),Z1899,Z1899⟩,⟨(R u56 Z2684 56),(R (R Z6988 u24 24) u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4063,(R Z7746 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5089 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6042,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R (R Z7133 u28 28) u74 74) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4307 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1474,Z5248,Z1474,Z1474⟩,⟨Z2259,(R Z6731 u74 74),Z2259,Z2259⟩,⟨Z3351,Z7305,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),(R Z4531 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u114 114),(R Z5401 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2490,(R Z6865 u108 108),Z2490,Z2490⟩,⟨Z3563,Z7468,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3783,(R Z7657 u31 31),(R u76 Z178 76)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4985 u96 96) u114 114),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z1940,(R (R Z5632 u96 96) u114 114),Z1940,Z1940⟩,⟨(R (R u117 Z2769 117) u125 125),Z7016,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4115,(R Z7776 u31 31),(R u7 Z339 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5117 u84 84) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2077 u120 120),Z6226,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R (R Z7163 u74 74) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,Z4344,Z615,Z615⟩,⟨Z1591,(R Z5298 u114 114),Z1591,Z1591⟩,⟨Z2330,Z6758,Z2330,Z2330⟩,⟨Z3395,(R Z7347 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z780 u12 12),(R Z4628 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1794,(R (R Z5437 u96 96) u114 114),Z1794,Z1794⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6889 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37640 ok37640)
