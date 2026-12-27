import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83566776221707) (lf 855758700689211400) (lf 57349)) (node (lf 127005875298467) (lf 9150485864056349065240) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 8043681236124437119030) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 134702523645972) (lf 958549) (lf 958549))) (node (node (lf 110511187435657) (lf 864785690750451723) (lf 101165002440724) (lf 110511187435657)) (node (lf 16040583343) (lf 14630469690) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 1035953265466703930) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 134702925594656) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 119852807700491) (lf 828755801064947750) (lf 1543675923)) (node (lf 1564735) (lf 918828887084269612) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 109959619362888) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 1130507971886301232) (lf 3457325) (lf 3457325))) (node (node (lf 14832328845) (lf 1026943869403299936) (lf 14832328845) (lf 14832328845)) (node (lf 125908377247941) (lf 918839882200645684) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121000009) (lf 1103463281693196296) (lf 8121000009) (lf 8121000009)) (node (lf 3211615) (lf 8191020976244990836744) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335429) (lf 1116976279532273688) (lf 6051198665889813790732) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 8486511163792654336024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679505) (lf 9150566945342316298294) (lf 1679505) (lf 1679505)) (node (lf 16577781943) (lf 137999849668630) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652990688889487364) (lf 9328607284) (lf 91264163037206) (lf 9887652990688889487364)) (node (lf 864788446912544912) (lf 12885934144) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 8043699256020504772672) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 134702523777060) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235091) (lf 1008911876090232839) (lf 8781650069469870669862) (lf 117108257235091)) (node (lf 105565935485086) (lf 8043645201829859950636) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332555800609) (lf 1026932872340865100) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 138003608961118) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 136348770959466) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 109959619084340) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 1103478674856214536) (lf 7315742797) (lf 7315742797)) (node (lf 3359083) (lf 7453178234893030866952) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 8191048000041778364428) (lf 2483101701)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1035933474257109050) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 134705073340438) (lf 2056411) (lf 2056411))) (node (node (lf 647199) (lf 136348502523956) (lf 738675005982015514) (lf 647199)) (node (lf 11437512784544503578646) (lf 136353133035596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 8486511185782886891584) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 1103478676869480486) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 1035937874518523976) (lf 104465953243198) (lf 18143619768329)) (node (lf 1153027620231151800) (lf 8265060173910305767468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6913024035) (lf 1026937271729553492) (lf 6913024035) (lf 6913024035)) (node (lf 3195205) (lf 138002265882694) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1035951066443415604) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 1103512759717183496) (lf 1958065) (lf 1958065)) (node (lf 3408249) (lf 7231862342004387381256) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 909804095509413900) (lf 13221666949)) (node (lf 7449485359) (lf 16643981364) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1117004865827602490) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 1130511268944838682) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1695919) (lf 1026920777309929483) (lf 12348604448) (lf 1695919)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029609626) (lf 918844283602698312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244321) (lf 1130525563401519142) (lf 3244321) (lf 3244321))) (node (node (lf 972878684850651272) (lf 981901276328181844) (lf 1071978769453793374) (lf 972878684850651272)) (node (lf 46734412161093) (lf 9150593961442522431532) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788124324) (lf 1117015860944126048) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490125) (lf 6493884492663606050824) (lf 3490125) (lf 3490125))) (node (node (lf 10773348923200854310916) (lf 7379517368183718068248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551710733) (lf 1026920777309962294) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007251) (lf 1130507969470382092) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 7453250292487068925960) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548869) (lf 900803497686532120) (lf 7969876220142187741192) (lf 548869)) (node (lf 1035927981061849222) (lf 8486421091800106762264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1827023) (lf 9150485880549023481910) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 1103489670777962516) (lf 2007253) (lf 2007253))) (node (node (lf 900803497552822404) (lf 954857688331354156) (lf 882786895523250196) (lf 900803497552822404)) (node (lf 35737416605713) (lf 868410) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972287513) (lf 1117019159478976570) (lf 48933972287513) (lf 48933972287513)) (node (lf 3285391) (lf 16442245152) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 126452897726522) (lf 855785095410728998) (lf 10403094675)) (node (lf 69823350956087) (lf 1116987273641361452) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 8412670172889455689804) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 1103500667773452336) (lf 3260721) (lf 3260721))) (node (node (lf 120956615032972) (lf 1117015860944044043) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172896167502018) (lf 1026926274868150324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084363) (lf 1130488177992351752) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408225) (lf 747672307484508168) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335431) (lf 11543085067) (lf 828743704692031500) (lf 1335431)) (node (lf 94569476931722) (lf 9150611964845915668504) (lf 94569476931722) (lf 94569476931722)) (node (lf 1843345) (lf 9150593966940080570422) (lf 1843345) (lf 1843345)) (node (lf 136905775325369) (lf 16443179030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13758505101) (lf 112159514787892) (lf 107764488110102) (lf 13758505101)) (node (lf 3959873587) (lf 123158724870216) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 9150503900445091135552) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 1103489671851704356) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235077) (lf 1116998269764829248) (lf 972878685991010346) (lf 117108257235077)) (node (lf 35738356162593) (lf 9150449846254446313516) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323098144) (lf 1035940072937799756) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3506491) (lf 138001460543550) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 136348771008632) (lf 12819095707) (lf 12819095707)) (node (lf 5973286983) (lf 112157300195380) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 1103486371437723656) (lf 7315497005) (lf 7315497005)) (node (lf 3539307) (lf 792708304429383688) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 13691347020) (lf 828753600296828940) (lf 4630618117)) (node (lf 97318390243469) (lf 11543756844) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 918844280247222330) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 137999044313114) (lf 893021) (lf 893021))) (node (node (lf 1187975) (lf 8456142859) (lf 909828290133966874) (lf 1187975)) (node (lf 135802505339063) (lf 125358553464916) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 1026926276613275712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 101166210834470) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233365) (lf 954875280248963148) (lf 1071961177267748926) (lf 48930482233365)) (node (lf 1597507) (lf 9150503889449974857772) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 9150593986731289870426) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 138004682096710) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 774702702684110872) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 125352782102580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 134699569823756) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 6272640657369000624136) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 1106026) (lf 81368558256148) (lf 188423)) (node (lf 4228243495) (lf 109963377180726) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 1026937269984591930) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 1130522264061280282) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214731789) (lf 1116992772475125814) (lf 999906875724562464) (lf 2214731789)) (node (lf 136352328261784) (lf 126459138850916) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869909) (lf 954873080621727816) (lf 6241869909) (lf 6241869909)) (node (lf 3309861) (lf 1130500274902138922) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 1035944471588290644) (lf 999906875724578884) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 1035922479409578028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 125352782151780) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 7453115184498247565320) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642914) (lf 1026904284635545624) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980293) (lf 100064014319670) (lf 13758980293) (lf 13758980293)) (node (lf 2023635) (lf 1130514566540247052) (lf 2023635) (lf 2023635)) (node (lf 83571943604235) (lf 7231916385199915925512) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 548875) (lf 981868287690473483) (lf 972852292208869384) (lf 548875)) (node (lf 25841543503907) (lf 8265096191712208519192) (lf 25841543503907) (lf 25841543503907)) (node (lf 16040845519) (lf 9150503894947532996662) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130534358286712852) (lf 8121147447) (lf 8121147447))) (node (node (lf 221195) (lf 1026915282100977708) (lf 1071938082557181972) (lf 221195)) (node (lf 1369129474381430800) (lf 112163071557696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526963769369) (lf 7527172407557188288576) (lf 66526963769369) (lf 66526963769369)) (node (lf 3416479) (lf 138003205521440) (lf 3416479) (lf 3416479))) (node (node (lf 14161240211) (lf 136348502523962) (lf 972878685722574886) (lf 14161240211)) (node (lf 96114251527134608856825886) (lf 900814488306401324) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321423) (lf 8265123241897275113548) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 138001461477438) (lf 3424565) (lf 3424565))) (node (node (lf 120958896734348) (lf 1117018060974129252) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412670172895966150788) (lf 105561572507700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 137997836353544) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539297) (lf 882780298318888968) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 1138740) (lf 7453151215494289850380) (lf 1597579)) (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 100064014712886) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812229816) (lf 134703328296982) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046280383705464964) (lf 119852807651339) (lf 122058139484182) (lf 7527046280383705464964)) (node (lf 1387172460461703188) (lf 136352864600136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903762026697) (lf 8412670166292385923136) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 1103492970386636836) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 918844284206678088) (lf 855785096081817648) (lf 84022336846697872777953286)) (node (lf 175926222913568) (lf 8043681230626878980140) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305049) (lf 8265123246295321624660) (lf 15101305049) (lf 15101305049)) (node (lf 3309887) (lf 1130522266477199422) (lf 3309887) (lf 3309887))) (node (node (lf 35736342700049) (lf 10201022488) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166948361) (lf 1008922871206674484) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 134699301781512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 74771488571400) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 14630871130) (lf 792710504929165324) (lf 9463472261)) (node (lf 792728653582860428) (lf 13422362676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 109958276907066) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056381) (lf 1130494776270176282) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 864791188308672523) (lf 882795691481792544) (lf 1302667)) (node (lf 1107986675685277862) (lf 14228111444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825607806998102042) (lf 105561572851776) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3490073) (lf 1103489671985922086) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421438472) (lf 1008918476045942860) (lf 111063023042630) (lf 10330573015638421438472)) (node (lf 13624713411) (lf 954857686116761644) (lf 13624713411) (lf 13624713411)) (node (lf 7315693637) (lf 1026940570264436826) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 1130525566756962392) (lf 3342663) (lf 3342663))) (node (node (lf 15235080355) (lf 8486276976612030644248) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8456585268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007667) (lf 137998104789004) (lf 1007667) (lf 1007667)) (node (lf 3391869) (lf 7231871349203642138632) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 16643981323) (lf 81368558338068) (lf 1368199)) (node (lf 11879702695) (lf 123157516910646) (lf 11879702695) (lf 11879702695)) (node (lf 16577716441) (lf 119853881704506) (lf 16577716441) (lf 16577716441)) (node (lf 17249018081) (lf 137999715434528) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 105562176487482) (lf 747687702794911780) (lf 3288604689)) (node (lf 32439015923739) (lf 15435907174) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 9150593976835685220424) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1130511270018580522) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 116556688949259) (lf 1071978764487606342) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 1116987274044571692) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 16845283360) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227993) (lf 5682263782215928414216) (lf 3227993) (lf 3227993))) (node (node (lf 125355869642884) (lf 864774699795087384) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832738501) (lf 8043645207327418089526) (lf 14832738501) (lf 14832738501)) (node (lf 2056371) (lf 137998641578004) (lf 2056371) (lf 2056371)) (node (lf 10201653272) (lf 855785093397463048) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904286984699928) (lf 8781623031379431981064) (lf 77978150488493595035746308)) (node (lf 58827831861283) (lf 954846692342661144) (lf 58827831861283) (lf 58827831861283)) (node (lf 1843407) (lf 8265123229802647207990) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 16844587030) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 94566456066059) (lf 4697882646) (lf 1269899)) (node (lf 106114751766673) (lf 125357211287616) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 8412616123096857378880) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 1103473179177041956) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 8456192011) (lf 882796791127900198) (lf 46732801155093)) (node (lf 106115691372703) (lf 1035922479140782124) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 8412724216084984234060) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 134703731900490) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 125353654730852) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1008916274136809524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 1103473177297993736) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506533) (lf 999873890375352328) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 1105978) (lf 76970511745036) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 954868679756480570) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 134703730999318) (lf 1040507) (lf 1040507))) (node (node (lf 647185) (lf 125351036878859) (lf 107756837699606) (lf 647185)) (node (lf 34638307680279) (lf 123158993305676) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903761928345) (lf 8265123235300205346880) (lf 136903761928345) (lf 136903761928345)) (node (lf 3293455) (lf 1130525563267301412) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 981894679258415176) (lf 882802288686039088) (lf 1253401)) (node (lf 106115557171377) (lf 900814490588217388) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 8486511196778003169364) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 138001863196740) (lf 3440961) (lf 3440961))) (node (node (lf 10625756950164884619280) (lf 116558433779736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13490495625) (lf 1026940568519524404) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 1103500665089097736) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 1071931485487104008) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 15301640199) (lf 972878683977744396) (lf 10000375941)) (node (lf 1433647) (lf 15033172020) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 1008918473160097850) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007261) (lf 134702523695130) (lf 2007261) (lf 2007261))) (node (node (lf 1433735) (lf 954863185889493046) (lf 93463186325536) (lf 1433735)) (node (lf 136902151184567) (lf 14630600794) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 8265060189303468556360) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 1103492970520854566) (lf 3277083) (lf 3277083))) (node (node (lf 119309428007049) (lf 1117004866834595916) (lf 972888582535184458) (lf 119309428007049)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 8486529217773582450784) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 630578716099051528) (lf 3293515) (lf 3293515))) (node (node (lf 29140078338083) (lf 1035911484024455192) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982089117834) (lf 918834384642457654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 1103478675124649996) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3506557) (lf 8781397851398063046664) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 94567328546860) (lf 7010510426915794632724) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 12214845494) (lf 12819226795) (lf 12819226795)) (node (lf 16510550226) (lf 1035951066443415610) (lf 16510550226) (lf 16510550226)) (node (lf 17248821441) (lf 138000118136864) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456905) (lf 109960491499578) (lf 792723699068698660) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 1032298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810651) (lf 1026930674659786824) (lf 1810651) (lf 1810651)) (node (lf 3244331) (lf 1103512761998884906) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 119853881704459) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747322053) (lf 125351036928052) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 16443179131) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 7231790284410349322248) (lf 3440987) (lf 3440987))) (node (node (lf 10847144907794593103878) (lf 8265042148516679974936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1130493676355878932) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 83571943833624) (lf 972878683709308936) (lf 83571943833624) (lf 83571943833624)))))) (node (node (node (node (node (lf 90117) (lf 83572212318232) (lf 7969849198544423469064) (lf 90117)) (node (lf 127005875364007) (lf 900803496814116888) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 8265042165009354391606) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 138001058529300) (lf 958517) (lf 958517))) (node (node (lf 684626317392527492) (lf 900814492534374444) (lf 999900282278887444) (lf 684626317392527492)) (node (lf 8781505959783715651750) (lf 15033172026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 125351439925306) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 138001460477984) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 123154631229498) (lf 765703200816054310) (lf 1812111379)) (node (lf 35738356244535) (lf 981879282806980652) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 1117002667207360584) (lf 1810645) (lf 1810645)) (node (lf 3178801) (lf 134701986136112) (lf 3178801) (lf 3178801))) (node (node (lf 12684796045) (lf 1026943869671735392) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 954868679756480564) (lf 117111747289221) (lf 117111747289221)) (node (lf 197918938923080) (lf 1130484879457419272) (lf 197918938923080) (lf 197918938923080)) (node (lf 3318163) (lf 693629111150755848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 83571944439832) (lf 6124985642184786214924) (lf 1597573)) (node (lf 783720904639398026) (lf 9150593950447406153752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843401) (lf 981884782781349942) (lf 1843401) (lf 1843401)) (node (lf 2023607) (lf 134701583253526) (lf 2023607) (lf 2023607))) (node (node (lf 9887797105876965343236) (lf 105557411659787) (lf 101166881308694) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 112163608428616) (lf 3691421747) (lf 3691421747)) (node (lf 15101272217) (lf 8265060184905422045248) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 101166076616740) (lf 3293449) (lf 3293449))) (node (node (lf 14295408787) (lf 1008911876090232843) (lf 828759099868315690) (lf 14295408787)) (node (lf 864796144030826654) (lf 8265006130714777223212) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348696) (lf 9150611993433217990732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391803) (lf 138004682702958) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 8456585227) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 954875276826345524) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 1130500272620437512) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 738665108095631368) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 12886040640) (lf 8781343810401557757964) (lf 4630585349)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 105560230330426) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 138003608223766) (lf 1007709) (lf 1007709))) (node (node (lf 647215) (lf 136347495333899) (lf 828753601236353050) (lf 647215)) (node (lf 105015777091763) (lf 13691240524) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 1008911876761583680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326229) (lf 1130500274633703462) (lf 3326229) (lf 3326229))) (node (node (lf 48930482233367) (lf 109960223342664) (lf 909831590682116158) (lf 48930482233367)) (node (lf 1153027620231151792) (lf 8412634126500250615852) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023779) (lf 1117009263874359380) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 134704670638150) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 10201415704) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1117015860944044084) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105521) (lf 1130534357481406472) (lf 2105521) (lf 2105521)) (node (lf 3424633) (lf 738665110377365512) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 15435874315) (lf 972854491232124940) (lf 13221798021)) (node (lf 3154468903) (lf 1032244) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 112158642372666) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975096895) (lf 137999044624410) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7600842271574581133446) (lf 1035927978913873974) (lf 118759604551712) (lf 7600842271574581133446)) (node (lf 1116998273120780440) (lf 15033253984) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224362949183415074970) (lf 8265096218100487585864) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277089) (lf 1103512761730449446) (lf 3277089) (lf 3277089))) (node (node (lf 118759605084296) (lf 1008922873824018516) (lf 972881979022819390) (lf 118759605084296)) (node (lf 55530505183301) (lf 1026915280154820652) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1117015861346893920) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 828739306377019400) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565667) (lf 8412535036313332006936) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285601153092) (lf 1035927976698921014) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007219) (lf 1103489670241091596) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 7969759126551875895304) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548871) (lf 918817895927611416) (lf 8191237149027105013768) (lf 548871)) (node (lf 1035927981531652230) (lf 9150503878454858579992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1958095) (lf 900819989488533558) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 1130514567077117972) (lf 2023543) (lf 2023543))) (node (node (lf 900803498022609030) (lf 981879282806915079) (lf 909808493555925012) (lf 900803498022609030)) (node (lf 11215908654132681342992) (lf 16643981370) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 136347495776314) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 16844898336) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 126453166161978) (lf 882806693175001126) (lf 12013707411)) (node (lf 69823350956063) (lf 94566456131628) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 954875278302806092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 1130525564072607792) (lf 3309873) (lf 3309873))) (node (node (lf 120958896783508) (lf 1117015862219309152) (lf 120958896783508) (lf 120958896783508)) (node (lf 7822338331541218279556) (lf 1035933474257109044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030211084331) (lf 74774642688008) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440993) (lf 765686706262425608) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 11543863340) (lf 7010429357724455305228) (lf 1597575)) (node (lf 95668988559498) (lf 1026904286380720152) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008919579920498832) (lf 1026920779055136822) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 141303956054201) (lf 16845832214) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11610988677) (lf 116557292929076) (lf 12348604438) (lf 11610988677)) (node (lf 12282388643) (lf 125357748158536) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493385) (lf 918839885556187200) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244301) (lf 1130511269615927332) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 1116998270033264704) (lf 999900283755282474) (lf 14295408773)) (node (lf 175926223028272) (lf 864785694911365164) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 1117004865827848268) (lf 15101321437) (lf 15101321437)) (node (lf 3522875) (lf 909831586185822270) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 94568200896536) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1117004865827602484) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1130507969201946632) (lf 1957999) (lf 1957999)) (node (lf 3211631) (lf 101164196823048) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483200005) (lf 14227767303) (lf 747674508655378444) (lf 2483200005)) (node (lf 103915728511117) (lf 12214255668) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 954873077803057210) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711434936395595868) (lf 1103472078994309146) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302673) (lf 100064618299446) (lf 1071957876719599642) (lf 1302673)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 9150620994035402981440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 138001058676774) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 954875280517398604) (lf 107764488126532) (lf 48929945329673)) (node (lf 4765294659) (lf 918828890439909420) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1008926171754922074) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 1130522267282505802) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 7084324427007554584600) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1117019159478976564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 137998104707084) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 6494001586253917896712) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 868363) (lf 972858889278242836) (lf 319495)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1117009263874179130) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 1130525562596212762) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288473613) (lf 100064618856502) (lf 111055641034784) (lf 3288473613)) (node (lf 34638576115755) (lf 15301689444) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 8412697192288196706376) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 134702523826218) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 1071964470836248644) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 1035922480751755308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1117019159479009382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7969624018563054534664) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 83571339903000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738507) (lf 7379562420672666271798) (lf 14832738507) (lf 14832738507)) (node (lf 2023603) (lf 1103500665357533196) (lf 2023603) (lf 2023603)) (node (lf 1105931) (lf 792708305905909768) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 286739) (lf 1008889888475185176) (lf 999873890375745544) (lf 286739)) (node (lf 32438747504683) (lf 8412670144302153367576) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695949) (lf 918834387998048310) (lf 1695949) (lf 1695949)) (node (lf 8523800679) (lf 134700509380630) (lf 8523800679) (lf 8523800679))) (node (node (lf 352267) (lf 1035922481355735084) (lf 855768595756695574) (lf 352267)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426767385) (lf 7822320312737077985344) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 134705073340448) (lf 3449251) (lf 3449251))) (node (node (lf 945853788618653843) (lf 136347495383051) (lf 999900283486847014) (lf 945853788618653843)) (node (lf 96114251527134608588390430) (lf 918828887084318764) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321375) (lf 981896876067078220) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 134703329247300) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167501956) (lf 918844280247222324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 58830516477995) (lf 1103472077786349576) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 74771488489480) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 12214919222) (lf 7969660049559096819724) (lf 1335443)) (node (lf 59926672416811) (lf 11543199788) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745107) (lf 1116992771602710582) (lf 1745107) (lf 1745107)) (node (lf 1121531563521802424) (lf 138001863180310) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 139271) (lf 119856096297012) (lf 130854232637462) (lf 139271)) (node (lf 11363716796102272647188) (lf 13422805064) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311307448473) (lf 954868681233039424) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211535) (lf 1130514568150859812) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 918844284475113544) (lf 972878686393663536) (lf 10256524826167014998022)) (node (lf 106115691421881) (lf 8265042159511796252716) (lf 106115691421881) (lf 106115691421881)) (node (lf 17248821465) (lf 8412697198885266473044) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 105563317338136) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899512329) (lf 1117009263874179124) (lf 4899512329) (lf 4899512329)) (node (lf 13503584176538449985582) (lf 137997836664840) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342703) (lf 909801896485847048) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 855785093665898508) (lf 10000343173)) (node (lf 846773498580123788) (lf 13690830900) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726246480931749908) (lf 1117002666804314170) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105589) (lf 1103475377529241626) (lf 2105589) (lf 2105589))) (node (node (lf 1433739) (lf 900819990092513334) (lf 90164651393056) (lf 1433739)) (node (lf 1107989974287311014) (lf 123159932829786) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733373595) (lf 1116998269160849472) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 1130511269750145062) (lf 3162395) (lf 3162395))) (node (node (lf 101715094446217) (lf 1026932874287022156) (lf 118759604551750) (lf 101715094446217)) (node (lf 14161584323) (lf 9150539918246993887276) (lf 14161584323) (lf 14161584323)) (node (lf 7315693605) (lf 1117012562409242714) (lf 7315693605) (lf 7315693605)) (node (lf 3162443) (lf 1130534362850115672) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 774702707247513624) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 136347898544180) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1103472078054785036) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 747672309632122888) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 16644137080) (lf 972858889278324756) (lf 1122313)) (node (lf 12819243183) (lf 125356540198966) (lf 12819243183) (lf 12819243183)) (node (lf 135254830153938) (lf 1117012562409111610) (lf 135254830153938) (lf 135254830153938)) (node (lf 17249018049) (lf 134701314785312) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731940489) (lf 105557411708939) (lf 828755800930730020) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 136354877866086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305051) (lf 1008916276150272072) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 138000118366250) (lf 3326247) (lf 3326247))) (node (node (lf 10671579283) (lf 1008926169741606923) (lf 10671579283) (lf 10671579283)) (node (lf 117111747289283) (lf 900819985864507444) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857387704486) (lf 137999850315814) (lf 130857387704486) (lf 130857387704486)) (node (lf 3277145) (lf 666607513789169672) (lf 3277145) (lf 3277145))) (node (node (lf 1368103) (lf 7527172385566955733016) (lf 1368103) (lf 1368103)) (node (lf 13758931085) (lf 8412580088802280210486) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 134700106776596) (lf 1859795) (lf 1859795)) (node (lf 10200743947) (lf 882806691161735176) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 1106053) (lf 1026904284635267083) (lf 666609712141336588) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 8412697165899917639704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101173961) (lf 8412697182392592056374) (lf 15101173961) (lf 15101173961)) (node (lf 2040055) (lf 134701180551190) (lf 2040055) (lf 2040055))) (node (node (lf 1400971) (lf 100064618266676) (lf 118753161642006) (lf 1400971)) (node (lf 12953460909) (lf 126456722931776) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 9150485886046581620800) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 1103475378200330276) (lf 3178761) (lf 3178761))) (node (node (lf 10182836929063844724740) (lf 900825487650652224) (lf 972868784883286054) (lf 10182836929063844724740)) (node (lf 864796144030826654) (lf 94565114003500) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 1008918473831350348) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 138002266783818) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 12027736542807803314182) (lf 1026930672914726964) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288167125515646877738) (lf 1130494775062216712) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 1071931485487022088) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 475147) (lf 6272586616372495335436) (lf 1089541)) (node (lf 11068532859376786292772) (lf 116559775957036) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 981890277923356730) (lf 1794259) (lf 1794259)) (node (lf 1007723) (lf 138002265882646) (lf 1007723) (lf 1007723))) (node (node (lf 253963) (lf 125353654517812) (lf 999906875724562454) (lf 253963)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150593986187708924056) (lf 9150566950839874437184) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326223) (lf 1103512761596231716) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 909823886718713904) (lf 18143619768341)) (node (lf 141300197695665) (lf 9150485875051465343020) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 9150593983432754987092) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 1130514570298343492) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 119856968712216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502109321) (lf 1117012562409111604) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407076245678) (lf 1130522262853320712) (lf 131407076245678) (lf 131407076245678)) (node (lf 3424627) (lf 6125057697579801018376) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 999900281742016524) (lf 11074117765)) (node (lf 3288719403) (lf 15301640244) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1026932871938015290) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 138001058578458) (lf 2007229) (lf 2007229))) (node (node (lf 1695879) (lf 981884783653765174) (lf 96761721258016) (lf 1695879)) (node (lf 136901614297241) (lf 136354072559706) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 8412634141893413404744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 1130514568285077542) (lf 3293467) (lf 3293467))) (node (node (lf 101165338624136) (lf 1117004867103031372) (lf 999910180299456586) (lf 101165338624136)) (node (lf 1613893) (lf 8412724198492798189612) (lf 1613893) (lf 1613893)) (node (lf 134155788370116) (lf 1026943867457142880) (lf 134155788370116) (lf 134155788370116)) (node (lf 3375437) (lf 630578716770140168) (lf 3375437) (lf 3375437))) (node (node (lf 55528894341157) (lf 83569997676568) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 954863182198292534) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1130500272888872972) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 6494019600652427411464) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205143286557491204) (lf 819749693805658123) (lf 747678906701889556) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 12885426234) (lf 16040452267) (lf 16040452267)) (node (lf 16510599384) (lf 123152416636986) (lf 16510599384) (lf 16510599384)) (node (lf 3162371) (lf 138000520839200) (lf 3162371) (lf 3162371))) (node (node (lf 1187977) (lf 112155286781963) (lf 7453277329477995986980) (lf 1187977)) (node (lf 12953559213) (lf 16644030584) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9150620998433449492552) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 1130534359763107882) (lf 3309867) (lf 3309867))) (node (node (lf 10403094669) (lf 1117012562409111563) (lf 10403094669) (lf 10403094669)) (node (lf 125907840344261) (lf 136347495383092) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016421) (lf 138001460928574) (lf 8121016421) (lf 8121016421)) (node (lf 3473755) (lf 666607516339306504) (lf 3473755) (lf 3473755))) (node (node (lf 10847144912192639614982) (lf 8412616101106624823320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 864791192469504054) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 1103473178103300116) (lf 2007157) (lf 2007157)) (node (lf 819738704125280280) (lf 999900281473581064) (lf 819738704125280280) (lf 819738704125280280)))))) (node (node (node (node (node (lf 155653) (lf 864774700399067160) (lf 882780298453483528) (lf 155653)) (node (lf 819750800901554310) (lf 7822338305145354944536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 8412616117599299239990) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1103486372243030036) (lf 2040053) (lf 2040053))) (node (node (lf 7379382255801213173892) (lf 900814492802809900) (lf 1071957876316946452) (lf 7379382255801213173892)) (node (lf 1450033) (lf 15301640250) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 125352782102586) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 134703328296992) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 125351036928011) (lf 828759099599880230) (lf 1812127763)) (node (lf 35738356244527) (lf 1008900880973856812) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810637) (lf 8043735291414593568844) (lf 1810637) (lf 1810637)) (node (lf 3211569) (lf 138000521019440) (lf 3211569) (lf 3211569))) (node (node (lf 14832279693) (lf 1035951068658057312) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311429) (lf 981890277923356724) (lf 125907840311429) (lf 125907840311429)) (node (lf 197920146899016) (lf 134699301388296) (lf 197920146899016) (lf 197920146899016)) (node (lf 3342687) (lf 74768938352648) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138823) (lf 11543085063) (lf 6272559594774731063308) (lf 1138823)) (node (lf 783720904639398026) (lf 8486529178191163850776) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101141137) (lf 8412724203990356328502) (lf 15101141137) (lf 15101141137)) (node (lf 2039929) (lf 138000118136854) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017446539126980612) (lf 109960223064116) (lf 96761721258006) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 116561655005256) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 8486421113790339317824) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 1103486373316771876) (lf 3326217) (lf 3326217))) (node (node (lf 10268876933) (lf 1035933476472012864) (lf 855785095679164458) (lf 10268876933)) (node (lf 105015575691422) (lf 8412580083304722071596) (lf 105015575691422) (lf 105015575691422)) (node (lf 12986944728738600517664) (lf 1026932873683042380) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440955) (lf 1103489673596534846) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 136348502573176) (lf 6375596055) (lf 6375596055)) (node (lf 4899528773) (lf 1008918473160097844) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 134702523547656) (lf 7315693645) (lf 7315693645)) (node (lf 3441003) (lf 747672307484590088) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 76970511826956) (lf 1409392645)) (node (lf 103915460059277) (lf 11543593004) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 1116998268757737530) (lf 48933972369429) (lf 48933972369429)) (node (lf 958573) (lf 138004682096662) (lf 958573) (lf 958573))) (node (node (lf 81605370723245044590002182) (lf 136348770959412) (lf 7010528444612839030810) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 119860995244116) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 9150593972437638709312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 101166210785318) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 1117002667811340360) (lf 972881985465417790) (lf 48929945346057)) (node (lf 1153027620231119024) (lf 8486421102795223040044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 1117009264277127252) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 138003608223814) (lf 3342661) (lf 3342661))) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 123153758814260) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181819056) (lf 1103463281961631756) (lf 17181819056) (lf 17181819056)) (node (lf 3449251) (lf 7453223270889304653832) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 15436177510) (lf 1071933684510670860) (lf 1105927)) (node (lf 4228243499) (lf 12214288438) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 981901273039798330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 1130514567479771162) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 100064887128118) (lf 122058139484192) (lf 1187857)) (node (lf 136351858475160) (lf 136354475212896) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810525) (lf 8412670170690432434248) (lf 1810525) (lf 1810525)) (node (lf 3293473) (lf 1130534359494672422) (lf 3293473) (lf 3293473))) (node (node (lf 972878684850651272) (lf 1008922874092453972) (lf 909834881834991684) (lf 972878684850651272)) (node (lf 55531042054213) (lf 9150611975841031946284) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927751) (lf 1035953265735155812) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 7231754255613330292744) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 8486322012608304431128) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939107644646129676) (lf 100062672142390) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056439) (lf 134699570216972) (lf 2056439) (lf 2056439)) (node (lf 3506559) (lf 828759097586614280) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155659) (lf 954846692946640920) (lf 8781532959386884407304) (lf 155659)) (node (lf 8486322024707295297670) (lf 918817895323631640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 8043699250522946633782) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 1103500665894404116) (lf 8523817079) (lf 8523817079))) (node (node (lf 1138699) (lf 981879286095626284) (lf 972858889278636052) (lf 1138699)) (node (lf 1369121227842879504) (lf 1032250) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769417) (lf 8456585274) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 138002265882656) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 7114014731) (lf 101166210400294) (lf 14161191059)) (node (lf 69823216705591) (lf 7379517379178834346028) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 9150539935839179931724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 1130534360165761072) (lf 3375413) (lf 3375413))) (node (node (lf 120958896783500) (lf 123154363039840) (lf 120958896783500) (lf 120958896783500)) (node (lf 8412634141899923931268) (lf 105560230330420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930564976683) (lf 134699301470216) (lf 59930564976683) (lf 59930564976683)) (node (lf 3490145) (lf 792708304429301768) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 1105972) (lf 7231790286609372577804) (lf 1204363)) (node (lf 1417261) (lf 83571340296216) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1035927976967716918) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 134702925594646) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13758472325) (lf 116553870114827) (lf 111063023042582) (lf 13758472325)) (node (lf 12282388627) (lf 126457259802696) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 8043735284817523802176) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 134701180829732) (lf 3260685) (lf 3260685))) (node (node (lf 954846693886673028) (lf 105562176995392) (lf 1071957877793341482) (lf 954846693886673028)) (node (lf 175926223028256) (lf 7527172396562072010796) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321433) (lf 112158642618444) (lf 15101321433) (lf 15101321433)) (node (lf 3244351) (lf 1130514569895690302) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 10200973336) (lf 14966841503) (lf 14966841503)) (node (lf 4899528713) (lf 112158642372660) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324327) (lf 1103489669972656136) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244399) (lf 855758700152094728) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 828755799320117260) (lf 4630683653)) (node (lf 103915460010125) (lf 475188) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 1008916274136809530) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105595) (lf 1130493676758532122) (lf 2105595) (lf 2105595))) (node (node (lf 1433745) (lf 100059450884107) (lf 7453340374375221149722) (lf 1433745)) (node (lf 855785096552530086) (lf 14227947604) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357895706) (lf 1035933475868033088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 1103486373450989606) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233353) (lf 981896874993221643) (lf 972885284000301124) (lf 48930482233353)) (node (lf 5033730115) (lf 8043735273822407524396) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 8486529214475047567450) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 1130525565817438282) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 7379472332187444281368) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 126452293746740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 1130488178260787212) (lf 1007715) (lf 1007715)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 1138794) (lf 747678904554356756) (lf 581639)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 116556688949306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544365527102) (lf 1130534358689366042) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214731785) (lf 100064014286859) (lf 118753161953312) (lf 2214731785)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 981894678385999944) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 138001058709546) (lf 3227943) (lf 3227943))) (node (node (lf 10404224882845061103626) (lf 1117009265149542484) (lf 999917870841004102) (lf 10404224882845061103626)) (node (lf 97926681115941660810297348) (lf 1116987273641803820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941351) (lf 136347898544234) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 8190984947447971807240) (lf 3539285) (lf 3539285))) (node (node (lf 125355399856260) (lf 7379562404179991855128) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980237) (lf 7527136373262611120182) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 1130525561656688652) (lf 2056419) (lf 2056419)) (node (lf 112159246352395) (lf 7453277314084833198088) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548883) (lf 1008889885857349643) (lf 7969903241739952013320) (lf 548883)) (node (lf 58827831877675) (lf 8486457120597125791768) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190345) (lf 8265096208204882935862) (lf 15101190345) (lf 15101190345)) (node (lf 8523800631) (lf 137999044263958) (lf 8523800631) (lf 8523800631))) (node (node (lf 614411) (lf 94567328989228) (lf 999883785980035094) (lf 614411)) (node (lf 11879702701) (lf 119859653066816) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210304249880) (lf 8043681241621995257920) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 138003608223776) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 136348770959418) (lf 1071957877524906022) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 1008900880973905964) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070927) (lf 9150566957436944203852) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 16443179078) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 125353386295396) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 954873077803057204) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 1130493675550572552) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 909801896485765128) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 12214255627) (lf 8191020978444014092300) (lf 1597587)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 900825483422728250) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410180837560) (lf 16442245142) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 253969) (lf 123154631229492) (lf 104458302767126) (lf 253969)) (node (lf 1387172460461588500) (lf 116561923440716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136904298930377) (lf 9150539929242110165056) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 1103500666968145956) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856673923078) (lf 954873081225707592) (lf 999900284157935664) (lf 10256632915856673923078)) (node (lf 106115691389105) (lf 8412616112101741101100) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 981901275455766612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 1130534361105285182) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293649) (lf 109961363914776) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286921) (lf 116556688949300) (lf 5973286921) (lf 5973286921)) (node (lf 13503584176538181550126) (lf 1103492968507588616) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 972852292208558088) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 101164465569804) (lf 11074084997)) (node (lf 846771849111306380) (lf 14227767348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400518164) (lf 109959619084346) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105565) (lf 1130496975293464602) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 918834388602028086) (lf 101166210138144) (lf 1695883)) (node (lf 1107989974220161190) (lf 125358956118106) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066955) (lf 7822338331533634011208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 134701315047462) (lf 3195163) (lf 3195163))) (node (node (lf 119307280490633) (lf 1035940073541779532) (lf 122058139484230) (lf 119307280490633)) (node (lf 15235326147) (lf 8265123224305089069100) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 119855224012890) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 1130534363252768862) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 900803493190074392) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 864791188308705334) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1103475376589717516) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 7453232278088559411208) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9739988966106397196292) (lf 1032203) (lf 999880487445200916) (lf 9739988966106397196292)) (node (lf 16040468655) (lf 12214681654) (lf 16040468655) (lf 16040468655)) (node (lf 14899937490) (lf 119855223881786) (lf 14899937490) (lf 14899937490)) (node (lf 2105569) (lf 137999849668640) (lf 2105569) (lf 2105569))) (node (node (lf 11879456909) (lf 109960223064122) (lf 765702101304426532) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 15436071014) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853205) (lf 1026930673317609544) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 1130514568553513002) (lf 3162411) (lf 3162411))) (node (node (lf 14698143899) (lf 1008926172627337306) (lf 14698143899) (lf 14698143899)) (node (lf 125907840311491) (lf 1116992771199516724) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255434215590) (lf 138000118751274) (lf 135255434215590) (lf 135255434215590)) (node (lf 3359067) (lf 6124985639985762959368) (lf 3359067) (lf 3359067))) (node (node (lf 30239724199971) (lf 7822320290746845429784) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832738445) (lf 8486367065097252634678) (lf 14832738445) (lf 14832738445)) (node (lf 1859763) (lf 137998641659924) (lf 1859763) (lf 1859763)) (node (lf 774702701744422923) (lf 101164197134344) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 1138821) (lf 1026904287253135384) (lf 5682263784414951669772) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 981868290106933272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679561) (lf 8486484158687564480566) (lf 1679561) (lf 1679561)) (node (lf 16712130743) (lf 137999715434518) (lf 16712130743) (lf 16712130743))) (node (node (lf 1663115) (lf 100059182432267) (lf 882795691481792534) (lf 1663115)) (node (lf 11879686289) (lf 12885770304) (lf 11879686289) (lf 11879686289)) (node (lf 14564368537) (lf 900825487046672448) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 1103478676735262756) (lf 3211529) (lf 3211529))) (node (node (lf 10182981044251920580612) (lf 954868683179196480) (lf 999890383050162214) (lf 10182981044251920580612)) (node (lf 105565935550638) (lf 1116987273641410604) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690051105) (lf 9150593979034708475980) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 134704671424600) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 126452897923174) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 109958276907060) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176132714901618730) (lf 1103475376321282056) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3309929) (lf 693629111553441800) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 1138746) (lf 7010456379322219577356) (lf 872488965)) (node (lf 11068532857727317475340) (lf 119858310889516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728707) (lf 1008911876090232890) (lf 1728707) (lf 1728707)) (node (lf 1007707) (lf 134704670638102) (lf 1007707) (lf 1007707))) (node (node (lf 253959) (lf 126452897726516) (lf 118753161953302) (lf 253959)) (node (lf 65425170161687) (lf 126457528238156) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 981890280339488832) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 1130534359360454692) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 1008916277022687304) (lf 972874282441424944) (lf 13745439023113)) (node (lf 869299194305118384) (lf 900814491930394668) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181492323) (lf 1008922873220038740) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 1103500669115629636) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 119855223881780) (lf 14564270217) (lf 14564270217)) (node (lf 2105583) (lf 1103503963624030216) (lf 2105583) (lf 2105583)) (node (lf 3252619) (lf 6272631650169745866760) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 7453340366678639755276) (lf 13221601413)) (node (lf 3288719399) (lf 15435874356) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 1035940071326974010) (lf 121510599237829) (lf 121510599237829)) (node (lf 1810621) (lf 1103486372645683226) (lf 1810621) (lf 1810621))) (node (node (lf 1433759) (lf 1008906381418037302) (lf 104465953177632) (lf 1433759)) (node (lf 136902151184537) (lf 14630764634) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 918844282260521032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178785) (lf 1103500667102363686) (lf 3178785) (lf 3178785))) (node (node (lf 118757524668552) (lf 981901276059746388) (lf 1071967774337515594) (lf 118757524668552)) (node (lf 42336097181763) (lf 8486511174787770613804) (lf 42336097181763) (lf 42336097181763)) (node (lf 134155788370084) (lf 9150612004428334268512) (lf 134155788370084) (lf 134155788370084)) (node (lf 3391821) (lf 6124949611188743929864) (lf 3391821) (lf 3391821))) (node (node (lf 55528894275589) (lf 1116976278525083672) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 981884780365168694) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 134702523580428) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 828755799051681800) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143287027277830) (lf 819749699509993516) (lf 792714902975676436) (lf 9740205143287027277830)) (node (lf 12819226791) (lf 13422362682) (lf 12819226791) (lf 12819226791)) (node (lf 16510599378) (lf 1117015860944044090) (lf 16510599378) (lf 16510599378)) (node (lf 3187075) (lf 16443179040) (lf 3187075) (lf 3187075))) (node (node (lf 1450129) (lf 116553870163979) (lf 855785095276511268) (lf 1450129)) (node (lf 1581245) (lf 94561892728876) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 1035937873914544200) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 138001058758704) (lf 3326251) (lf 3326251))) (node (node (lf 12684845205) (lf 1117012563684425818) (lf 12684845205) (lf 12684845205)) (node (lf 125908377215173) (lf 8456192052) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040457) (lf 1103458883646619656) (lf 6913040457) (lf 6913040457)) (node (lf 3490139) (lf 7453151213295266594824) (lf 3490139) (lf 3490139))) (node (node (lf 10847144912193109417990) (lf 8486403077401597247512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 7527172402059630149686) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 1130494775867523092) (lf 991349) (lf 991349)) (node (lf 819738704393715736) (lf 1071957875511640072) (lf 819738704393715736) (lf 819738704393715736)))))) (node (node (node (node (node (lf 286725) (lf 900803497418096664) (lf 7453367386077380771848) (lf 286725)) (node (lf 1035923583015338118) (lf 8412634115505134338072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 900819988146356278) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 1130507970007253012) (lf 2007269) (lf 2007269))) (node (node (lf 900799099506311300) (lf 954857684640038923) (lf 855765297758978068) (lf 900799099506311300)) (node (lf 35737416622125) (lf 15435874362) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865737) (lf 126450951569466) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 138001863180320) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 125353654517818) (lf 792724798580326438) (lf 3422773267)) (node (lf 69823350956091) (lf 94565113954348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 8265096220299510841420) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 1130514568956166192) (lf 3244337) (lf 3244337))) (node (node (lf 103364428988556) (lf 1117015861950873696) (lf 103364428988556) (lf 103364428988556)) (node (lf 125908377182341) (lf 1008911876090232884) (lf 125908377182341) (lf 125908377182341)) (node (lf 197920146882632) (lf 137997836271624) (lf 197920146882632) (lf 197920146882632)) (node (lf 3375457) (lf 738665108095549448) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204359) (lf 11543830572) (lf 6493920523659648335884) (lf 1204359)) (node (lf 95669055742090) (lf 1026904285038542872) (lf 95669055742090) (lf 95669055742090)) (node (lf 1646737) (lf 8486511180285328752694) (lf 1646737) (lf 1646737)) (node (lf 1693419988264583256) (lf 138000520839190) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11611021453) (lf 109960491499572) (lf 104465953177622) (lf 11611021453)) (node (lf 3557187619) (lf 119860189937736) (lf 3557187619) (lf 3557187619)) (node (lf 14564270233) (lf 918839884214009920) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 1130507971080994852) (lf 3178765) (lf 3178765))) (node (node (lf 14295441557) (lf 1035933476740448320) (lf 909828291207708714) (lf 14295441557)) (node (lf 1581121) (lf 864785693569187884) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 1035940071595622476) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473723) (lf 1130511271360757822) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 136347898544139) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1026932871938015284) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 138001058430984) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 765686706262507528) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 13422911560) (lf 7453223273088327909388) (lf 2483134469)) (node (lf 103915728511141) (lf 136350985551916) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995624981) (lf 105561572507706) (lf 51132995624981) (lf 51132995624981)) (node (lf 958557) (lf 134700509429786) (lf 958557) (lf 958557))) (node (node (lf 1187979) (lf 9060728884) (lf 101165405093914) (lf 1187979)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 1008911878103760960) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 134702523793446) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 109960223506504) (lf 999903583229689918) (lf 18143619751945)) (node (lf 1153027620096901296) (lf 918828889097732140) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789603) (lf 1008926170412744794) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 134706147213382) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 10201579544) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1117018059967332404) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007735) (lf 1130484879725854732) (lf 1007735) (lf 1007735)) (node (lf 3506553) (lf 7969732104954111623176) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 868359) (lf 101165002047508) (lf 73735)) (node (lf 7449468971) (lf 105565330604086) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 1008922871206674490) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 1103500666297057306) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 107756837699616) (lf 1140957193)) (node (lf 1116998273120780440) (lf 15033417824) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321755) (lf 9150539933640156676168) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 1103478677137915946) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 1026937272333533268) (lf 972885277557702724) (lf 1269787)) (node (lf 55531042086981) (lf 1026915281496997932) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1117018059967381604) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 630578719320277000) (lf 3424597) (lf 3424597))) (node (node (lf 94569074278532) (lf 900803493190123544) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285601103884) (lf 1116992771199549494) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023651) (lf 137998105100300) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 7010555456314998652936) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286731) (lf 981868290710913048) (lf 909801896486158344) (lf 286731)) (node (lf 1400875) (lf 8043735262827291246616) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8486421108292781178934) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1130522263658627092) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 1008900883859898412) (lf 999880487445512212) (lf 106507)) (node (lf 11215908654132681342992) (lf 109964048269376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287234073) (lf 136347898544186) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 134704670638112) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 9329000506) (lf 909828290939273254) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 864785690750566444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 954875279644983372) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 134702926594110) (lf 3391797) (lf 3391797))) (node (node (lf 990895282450497676) (lf 1035953267681312868) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8412670170696942895236) (lf 1116998268757737524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801099) (lf 74775045341192) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 101164196741128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 425995) (lf 666609715362562060) (lf 1335435)) (node (lf 26941055131685) (lf 11543150636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1035927978309894198) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 138001460477974) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13758734477) (lf 116557561364532) (lf 118759604551702) (lf 13758734477)) (node (lf 1387172460461703204) (lf 13422641224) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709622493337) (lf 8265096213702441074752) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293453) (lf 137999715713060) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 105561572507659) (lf 7453340383171314171946) (lf 30238247673875)) (node (lf 1441187619047604256) (lf 7822320301741961707564) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 1117004866230616140) (lf 17248821471) (lf 17248821471)) (node (lf 3277119) (lf 1103500668712976446) (lf 3277119) (lf 3277119))) (node (node (lf 122058542669978) (lf 100065759117336) (lf 122058542669978) (lf 122058542669978)) (node (lf 5973286981) (lf 981901273039798324) (lf 5973286981) (lf 5973286981)) (node (lf 69826438324303) (lf 1130511267736879112) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 882780298318970888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 14630838362) (lf 7010528436916257636364) (lf 4630814725)) (node (lf 846773498580123812) (lf 12885426228) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 1026930672914726970) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056413) (lf 1103473178505953306) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 864791193073483830) (lf 8191210137324945391642) (lf 1695889)) (node (lf 1107989974287311026) (lf 136353669906516) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 104576584816600607743361050) (lf 1116998268758081600) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 1130507971215212582) (lf 3326231) (lf 3326231))) (node (node (lf 10330573011789929414664) (lf 981896878281670732) (lf 999906881764573252) (lf 10330573011789929414664)) (node (lf 5033746499) (lf 8265096202707324796972) (lf 5033746499) (lf 5033746499)) (node (lf 6778806309) (lf 1026940568922259546) (lf 6778806309) (lf 6778806309)) (node (lf 3293511) (lf 1130534361910591562) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 8412490000317058220056) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 136347495776308) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 134699569905676) (lf 1007699) (lf 1007699)) (node (lf 3375485) (lf 7010510420318724866056) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122439) (lf 16644104312) (lf 101165002129428) (lf 1122439)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 14967054547) (lf 1008926169741606970) (lf 14967054547) (lf 14967054547)) (node (lf 2105593) (lf 134701180551200) (lf 2105593) (lf 2105593))) (node (node (lf 3288473609) (lf 105557411708935) (lf 828753601907441700) (lf 3288473609)) (node (lf 34638576050203) (lf 15301853284) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 8412724213885960978504) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 1130507971483648042) (lf 3260711) (lf 3260711))) (node (node (lf 10404368998033136959498) (lf 116557293273172) (lf 1071975465952673862) (lf 10404368998033136959498)) (node (lf 117111478853827) (lf 94566456573996) (lf 117111478853827) (lf 117111478853827)) (node (lf 135255904018658) (lf 137997837049864) (lf 135255904018658) (lf 135255904018658)) (node (lf 3178841) (lf 8781280757807751200776) (lf 3178841) (lf 3178841))) (node (node (lf 1026915284114751620) (lf 7527136356769936703512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 1130534357749841932) (lf 2056403) (lf 2056403)) (node (lf 116557292929035) (lf 7969786148149640167432) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 548899) (lf 1008889888743620632) (lf 8191327221019652587528) (lf 548899)) (node (lf 58827831894059) (lf 9150539907251877609496) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695945) (lf 9150539923744552026166) (lf 1695945) (lf 1695945)) (node (lf 7986798647) (lf 16441933846) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 12348293142) (lf 1155211)) (node (lf 12953460911) (lf 123158187999296) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 8265042170506912530496) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 138004682096672) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122323) (lf 9060728890) (lf 855775193363628070) (lf 46732801122323)) (node (lf 106115691372719) (lf 1026915279751823404) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 981896877409255500) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 16845832262) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 125352782102539) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 981894675969933364) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 109412288176133265261609002) (lf 747672312786239496) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 972852292208476168) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 12214951990) (lf 8781316788803793485836) (lf 1597603)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 918839882200645690) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 16844898326) (lf 2056315) (lf 2056315))) (node (node (lf 385041) (lf 125353386082356) (lf 999903577189629974) (lf 385041)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 136904298930329) (lf 954868682575216704) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260687) (lf 1103503965503078436) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 981894678989979720) (lf 1071957878195994672) (lf 10256632915856606773254)) (node (lf 141300197744825) (lf 8486403088396713525292) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 8412724220483030745172) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 134703328313412) (lf 3408193) (lf 3408193))) (node (node (lf 10625612834976808763408) (lf 112160387203096) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14564270277) (lf 1008926169741606964) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 1130514566271811592) (lf 16040911055) (lf 16040911055)) (node (lf 3359091) (lf 999873890375434248) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 15033524320) (lf 909828289194442764) (lf 13221568645)) (node (lf 846773498580074636) (lf 14630469684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530437) (lf 981896874993221690) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105533) (lf 1130500273828397082) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 954863185621057590) (lf 91264163037216) (lf 1302663)) (node (lf 106115288719513) (lf 126458467762266) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 8043699260418551283784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 137999849930790) (lf 3244315) (lf 3244315))) (node (node (lf 119309428007061) (lf 112159515033676) (lf 130854232637510) (lf 119309428007061)) (node (lf 14161633475) (lf 981879283881033772) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1117012562812010586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260747) (lf 5460866824533992112136) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 1026904284635496472) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 900819985864540214) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 1130496974353940492) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 7969741112153366380552) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 1138814) (lf 828753600833699860) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 1026943867054456890) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105537) (lf 134701583253536) (lf 2105537) (lf 2105537))) (node (node (lf 1187981) (lf 109955995090955) (lf 7453250307880231714852) (lf 1187981)) (node (lf 11585104751532957843482) (lf 16643981418) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 9150611991234194735176) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 1130525563669954602) (lf 3195179) (lf 3195179))) (node (node (lf 14698111123) (lf 1026940571136852058) (lf 14698111123) (lf 14698111123)) (node (lf 125908377182403) (lf 109955995090996) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255904018598) (lf 138000521404464) (lf 135255904018598) (lf 135255904018598)) (node (lf 3391835) (lf 828743704423596040) (lf 3391835) (lf 3391835))) (node (node (lf 10846928735012479320070) (lf 8043681219631762702360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 864791191127326774) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 1103472078591655956) (lf 1728691) (lf 1728691)) (node (lf 774702708119928856) (lf 909828288926007304) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1204357) (lf 1035911486239457304) (lf 666609712812425228) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 8412724187497681911832) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843405) (lf 981884781439172662) (lf 1843405) (lf 1843405)) (node (lf 2023655) (lf 134701314785302) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 3892740107) (lf 101166210138134) (lf 1155085)) (node (lf 12953460881) (lf 136352327729216) (lf 12953460881) (lf 12953460881)) (node (lf 15101272265) (lf 7822338327135587500096) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 1130500274499485732) (lf 3227913) (lf 3227913))) (node (node (lf 10268876947) (lf 981890277923356683) (lf 8781559997477323096102) (lf 10268876947)) (node (lf 105565935550622) (lf 7379562415175108132908) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690018337) (lf 1008918475173527628) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 134705074077790) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 136347495776267) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1117002666804314164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742821) (lf 1130496974085505032) (lf 7315742821) (lf 7315742821)) (node (lf 3342697) (lf 828747002958528520) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 12885426183) (lf 7453178237092054122508) (lf 1409359877)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 1026926274868150330) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 138003205521430) (lf 1007675) (lf 1007675))) (node (node (lf 385055) (lf 9329000500) (lf 122052099489814) (lf 385055)) (node (lf 11437512784544503578662) (lf 13691076684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 8412724209487914467392) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195157) (lf 1130496976098770982) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 1026930675263766600) (lf 882809992917844030) (lf 48929945346069)) (node (lf 9445602264933595545776) (lf 7822338316140471222316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024067) (lf 9150611997831264501844) (lf 6913024067) (lf 6913024067)) (node (lf 3178821) (lf 1103512763743715396) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (node (lf 118760746287240) (lf 1026943867054456884) (lf 118760746287240) (lf 118760746287240)) (node (lf 17248936113) (lf 1130525561388253192) (lf 17248936113) (lf 17248936113)) (node (lf 3375481) (lf 6493992579054663139336) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 882782497476739084) (lf 11074183301)) (node (lf 4228259887) (lf 868404) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 112157300195386) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058959936684220) (lf 1130507970409906202) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1695903) (lf 1026920779659116598) (lf 107764488110112) (lf 1695903)) (node (lf 105565532897432) (lf 125359358771296) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956933029675162) (lf 9150503904843137646664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211553) (lf 1130522264866586662) (lf 3211553) (lf 3211553))) (node (node (lf 118759605084308) (lf 981901273039798283) (lf 1071975470918910040) (lf 118759605084308)) (node (lf 46734143692867) (lf 1008900881645305900) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099004218327990436) (lf 1035951066711900256) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 6272523563778688778248) (lf 3457357) (lf 3457357))) (node (node (lf 10773132750418740527108) (lf 83571339853848) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 51132458688525) (lf 1008906378532044854) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007267) (lf 1103486371706159116) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 765686708141637640) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370117) (lf 94561892663307) (lf 855785094202769428) (lf 110511187370117)) (node (lf 16040452263) (lf 14227767354) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 123153758814266) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 16845832224) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 119855827861562) (lf 972867685371658276) (lf 1204243)) (node (lf 1548461) (lf 864785690750517292) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 1117002666804592712) (lf 1843421) (lf 1843421)) (node (lf 3440941) (lf 1103486374122078256) (lf 3440941) (lf 3440941))) (node (node (lf 12684845197) (lf 119855223881739) (lf 12684845197) (lf 12684845197)) (node (lf 125907571875973) (lf 900825483422728244) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016393) (lf 1130480481410842632) (lf 8121016393) (lf 8121016393)) (node (lf 3539291) (lf 7969660047360073564168) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120685952352403462) (lf 900803495471939608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 7822320307239519846454) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 1103475377126588436) (lf 958565) (lf 958565)) (node (lf 83571943882776) (lf 7231979435594699227144) (lf 83571943882776) (lf 83571943882776)))))))
set_option maxRecDepth 524288 in
private def p34855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xadc92f8e44a51b4a1402d927901054a2e3e586eaa4d34a1410b82491e1a090c77d805b24f21944326832506420d1c16b92691b864a260378082a50b19443279285250f06a40c65285842e49f4139924b06414a0e3e686d4a50313140b7527f827206da93ec65124f7094c12b809b04f249d293cc2170ca2031c06580cd06420a6407b825324ef095c93ac1c704551d1e3e58746a4e71ad4342874b072d1d5e3e686b2801705bc36a86d90d021a243598757018a002c1e44217842e3c8a938c6d90f5e1d5a933c6dd037149862f885e500e20b44918421783e23bec10b806f01ae03646e18321066a3a5c9348f0c842f498410b8f0d066a0c846f7c0cb0541085e0f88efb042e08bc75e82311bde498474b92671b8649a603380f12482096c0499269035a06a47aa8e451cda48cc0a0926f820a49b606286b524d71a143648132a4d3096c1909263864e498a933c05b0ca2193c07981e7010600cc0a9818b24cb06a49085261842e07c477d86510c9e033406e825904e63c3411782311d7a37bc02d9261063a0c9c74b92631b86020c0f38153006648440c55263a4c60504722526381e249040db86e30d121c241485261819a07c477d821704e63c341178ebd046237bc13e8ee50386096406e82b724c2391292fc06b03ee1bac33e869b01de490492f8141000a01d2930c05b03ce00cc9088e6d033a041492d8e9724be370c0a98082a4bf01ac0a0813103ee497636587af0ddd496e328864f03154966098807524af1b1492ac7cb0d35494e36f92518f9a1afa925c3351e4507c604d81f0a4730fb41ea521b81fe041490d51ad813a46b22adc68d0de1085e2f785e5042e08660d6847c842f2914519882b03e23bec10b82190ab629042cf853b104a20a43208a3d149249141809239063a0c8415b827d04e63b9478681f70dda1a1435a924b018a493e0788e96a49b0144041524b8c6e48cc1e3866d0b2a49263f087a38fa61e8a91ccf23064e2914519882b03e23bec10b88251052491419a8e971e1a03c491f83f92471491e37880c50d1a1ae20f8c279044d07a60f4802103e149169208e96817b02fc05e9243838607da599c5191ea9156e2ad9231166549060cb8e44a47f0a2c91ec0c50e0648ee3e586b0a4731904078828b0e061c2433e86890d621b8c06292331eaa48de28c92358a3606ea919c4011e9148c606b80d906492cce3268b33245f09cc2e24b338ab648a419281ad03523d547228e971666370c0a0922d8c8217bc2f28a49147a26ac2848a3f094611da599cb3301063c8c328864f2457054c0c5522981960334192522380e209f4708c1c504092cb603780888ab717b42ee920b165a370c0378b3324460eec2ad4b2d965a482c32685ed0bca17742ae855b0c5e018c16d8e4503ce00cc4d5813d1c22489e230812ca44b01c413e81c5040d488e328864d0112021c0ac80cb019a03e459cc34706412cce2f685dd00aa015c2af4b2da41611fc32086370bda1774180855d0ab6291c91183b7232e2cc459e8b391e9e18341e28669165a1f741c0841f0d322cbc599878709d21424291522380c6488c1d68f48a44746746e152218046487e01b81e6a43b015c8ce521ba42239b290cc613242f19a490ac7dd0d32484e3e7864aa4231904907c09902f148361638f22a41717bc18fc5e508f10c7618f80dd0639482614085bb0e3f037c19043798c120de428084648d2f1a5c38f51e5a3ca1c82903c609093618c20e7c1cf03a217e2054c2fd0a0a02a234ac44f0ed6189c34a87c6a3f7192c8fd87d0a40b1834388520389ce148a8ead1d50e4148063e0870f8fa61c3a8ffc285065547f630e86050ce60b6431851fb8d2247e63c48522a3ef1814337862ca3eb072c01c51f38d321cd28f8c6150cd547be0d9832ca3db0cb416087350e331f7c38c51eb8a461d943e98788a3d31824219849d0a06049c23347118c7219aa349c711065a1a4c39c51e78fba47963ef870ca3c7140c32f51e1856246be32591af0e21477e2fe8626a3bb13dc32f51db8ce6474a3ddc7bb0bb11d9e3e287668da31a5436851d98efa1e3c39451d78ec61dd63ef8774a3ab1f7c3df51d38c0a18b28e8c6930e3a0b028e7c7c50e210a7e14f829701c502a6054818ca31b17b42ef918ca39b0bf432f51cb84ee08928e4c5230f861f143c551c78c0e156a8e2c61506120afa8e1c01f006a0e2a8e0c279044946fe03780f901050006003800104ba07e48dec28d23771bac3e587028c67186c31951b985f6197a8dbc74d236b1ebc36551b381aa036c01c51b18c961e548d7c7c50fa9072e0e481cb0bf146b620683d8a357186c31651a9877a02128d3c41101c546962f385f308ed18d63028634a34701bc07c808688f711ec2f48474a34314bc295865ea33f36dc2628dbea32f02741a89196a33b01bc07d83b9010d466e2048518a33301bc07d83b90109465e1f4840707a14656325832b0fa21f4c39b51938c22124431351918a0a0bfc32f518f8bde17848c6c2fd0a0a197a8c5c4eb0c7a0f142d091898992192c3ba91878fbe1f3a8c2c27b044d088e0e682228f271f4c3c951838476192c38087b50fad460627e865ea2ff139c265517d8f7e45ee3ef87dca2f317cc2f485750ade09fc10251778bfa18443134439886e10e401c51758bfa189c2e582aea2e718fc154830305e5) (ReplayFast.packedGroup 6 0x8b40de920ca5c7490c15b831d064e0a42970c7bd0dd91a462b88690a58f01bc96392d381f6020a963c6510c9e007c0289287a4ca063276fc6e11da71ef434f408d80d64b1a044c00b011a3b4c7108089032e39d2046c08d0122024c7288ebf03524a1a769c0f11ce902260058e2100d2085c96d8261018a1ad434286c90e96022473a4dfd856e49e2044c06925b64b4c09c81410276050c6cd8dfd1dbe01bc029808907763b5c769834b0aca0e7a969d2d325bf01a409952dd828206da96dc4031dad49e60349278a5a703fc08292d2a5b30abc8f282f4a5af1f7c39052d581de03ac91c8d7ea5a7499472852d181be0c92967c641013a0f541f68de6a59b03c40778d90a597065c0ce8e48a5371bdc94d828ca59319342e252c7807e01d2962cedb0ad63d02354c7cd0d5148f691e828ca30f176432591870f6d485690a866aa58717f490a92048d331a643ee8710a5831f3437b5293a5261bb295fc06b25454af676d8db7254603bc8de52bb832a4ae606280a3256f1ac43e586a6a56b03ac11b828ca5671944327805100a6063a91cc40724714ac61ff84031e811a3e3a880c50d1e1aea346c6eb0de219f4346869b0e9e48ea957c6b501894ab606286b10d6a19f4342869b0e9648ee91d8078a5571ef43a552a98de21e0c3a752a7a4de0a32952c1bd04554a8e0e181f8a54315ac9485239812e190491c5291869e0e7a943d21104f200cc1154efd88063c12005c00b24fa07c49438efd1dd93c8607f810524ca395277ec21700164a1c13e80710ca219340498efd068e0c7419082b70196064c0d681a91c5639fc7909291027204ec04180531c054a7e03a800502614a76354929b8f9a1c1277ec00b250e3bf294cc05301054a5e04e840701c54a1e13e86510c9e0b1c9438324a51f4a3c06252958f7a1b22790c2611c5639fc72d8069020a03c40988f210d924a4e3de86b4a523369c034826101de39fc72d8f2102820414947c6b7236a04c2005c27d00160714038928d840e4a162f685e50add49e606286b50d0a1b2409b526f8d1a1c2a934d2691cd6069470a5269833a0684721523b80120e6275cc091012639526fcc1c51117016c0f3400b84fa1944326800b06420c94163834681671f2c362400b801609f404b9261042e032c0c981ad0352222c0498267016601c474f8e1d1c9a39c475c80f1080a3c8c09c813b028237e46ca8059010502ce10b827d012e4984005888b04ce024c0d481ad0326032c328824f0c8202cc73d8e571c4e3c2c2028eaf1b46014405883ed1e0e16442628ad89e4701a49374eaf80d201040768141166701d4340c0c524761a6a059c21704fa025c930800b111607040d481ad0326037c328824f00e208bc5998eaf012e190405980f10d0248e47464eaf84ce024c75787030cfa1ac4790ce2b1e4201a420280c49d5f099c1464b5784fa01c4599c2c70409222e13e8071040a0b1c77646d98f5e1b62340c267012619041ff859116ae087437b86810d6603140788e49098a3a52005c65104fa025c930824f00e2085c00582c704021a44599888b1dd93aae328864d01962ce2599c6910042025c2f685dd14be03dc058841d07e6021c557855f1666076c5754b339d5636541d38eae9117085454685ad150d1a465228a490b5a290a005c03324ca00dc010865104fa025c930824f03e61904180831d24520c9419380b101be064c0d683db07b2002c7138e251c32390c70e8e151c76098404980f1080a1314117888b247d002e328824f00d2002c59985910d2229d2599c26701263c1c7598e8d1e9a08bc0788405247d1a4632086370b2229145448ad915f20aa430a82bf0e361a4439182f5098a3ae41178f0a801739e47748e551dee3bd407882610122041420284c50015085e3288217250a025c599868904fa3c8c1279261839a08aa791c68924963c8a927c563073d492e19a9245858e0c72344d2450d113af68dd828a8d132ccc75e8ee5037e01ac942809724f2085c9278f0d04e6090477d809304c61a24925832506420adc19a81f70dda1ef493086b501c60fe4062524b842e4a141208efb04c6024c03581ad1eaa48cc06286b50d0a1bb492182b724951a267728217250a493c78682411df6098c5998e971d7a06fc93c80ed1b86014493481a91c8a39b408286892497492c18e468980de01ac15b81f70dde020c34481390d9604c2934c2730be21794192832124bf0cd4168524f96663af477281bf250a025c10b822d0ca20a141278279045600cc9328e6d0122497c927920ca4bf09e49428097045600a493c83f92466038c0d68f54a41b097403580c5247e1ad41938685063a1bb415b81f696674a1410b822d0486092477d8f0d0126096c5998193035a3d547228e97246601a407880c50d6a1a14376920d1dca48fc9219255864e0adc18e5241a4aa1baa906c07104fa07149068204a43706740984f5384fa0b42599ce97250a085c1248f0d0c824904078926901b2038413e8ee500d6497c6e1928d02724a3c15b8f2302b239147a9921b02621b1433e86dd0372146c28f8b32a51f49a406c827d1dca497c6e1928d027201ac942821704923c340789241063a0c9c0db8e450dba486c931c67d0d8a04ca92fd285042e090c77d926904fa3b941248f0d04b6497c931831ca4bf4a1410b82491e1a090c77d81c304b6)) (q (ReplayFast.packedGroup 6 0x1c8a980c06701da065c0db813125ff4a5437047cf8bca17bc3e752fd81ea092415052f98e421ce297bc1cd04ee08aa95ec3a71cc14a660ac84768df71bec00c87830d1549861388204a403192c3e087d30fa1467e0db8e91a4d61b82735c051032139a67348e19029a361a734c1450286364271fce3f1d2205046dd4e0f8bca17bc23b4df58ca219340a983409be3032c06b929894eb170472246958bfa10bc24584e90d2921ae1388e1090d30cd418e4867813219040bc86510c9e00cc00f810903ce09240c847778fa61dda3e7c50708ed1f0e14287358b561712390c7c50f85189e35c80c48a17126c17444d195122be4328864d09a20c04183830d153a29d41a1834105b20b5c57b8a5f138617f430682a50a161c8439a82b10e2e1cf43e486270922124c5718423155d1cd64e188690ca2193c2ee85ef022a04640a38acd08d6064402e80f50106361a390c2d915ee17f416b89c314be219c90092608a172a2457c84d1061a29d4328864d06020c1c54e834114be0a9416c8af70c1a17f416b864115b2193c7248e190a1637d415881090e2e484439e81ab0f923a54313850908fe21aa285c9c30ca2193c2ee85ef022a046409e8acd1b2211ac0c880570f9d134654486510c9e18dc268850b1c9220949328e191bea007c0c887cf0e421cd23e7c86913864b8c09e8d908e4313442858e4903524bac14082732591142e2688af90c9e193428589c30f9e4af452f8af70c06183497b87210e561f7c39e87bf0fce189c902847f0a3e141c435c53515c51f3e28593008e6b21ac97c450b8272142c26888690ca2193c39a8115028e38546c39265003e1d9697181908e6b38544128df08a1713443208ad915f21f3c28589c30366050c09d8ae30e6a1d92435c7e10fa61c8c8cf47659cd2209470747358942125c57b8acd0bfa1834313842f09d21f04227866b8fa61d92285c4d10f9e0c9c18e82b715122be40cb864115b221ac2f885e50c6e39ac190825904fa0b4416d92f715ee297c390872b0bfa183415287df0e7a1c3439a87e705620cac335810101e2142a735c64115b22be4327864d035206b497e8e6a8f9f134454e87cf25fe4c064e192f90fc21f4c39192f6a5ff04ec72d88251c054be63208ad915f2193c32692f915ee481428392fd8a122b8c97dc4a30a694be62ee85e50c9a12a431852618c0604ec15847cf95124bdc39087cf0fbe2bdc38692bd1386297c09d8d7b8c060a9415847cf8bfa4982268ca890ca218dc3268d7b1d0638bc26882850f9e2a741a08a5f24c20a9417a526195f22a242f685e50c6e1c84392872b0fbe1f1439e87bf0e3a1f9c4338a750552185415f81f30cd2159c2d5857115e1219e16c82d715ee270c30681430c4d1f3e544863723e6467a268ce831cbe35ec3208ad90c6e3c04268822d25a63bbc11992f70e421f7c3e7864b09ce13ac571841f157d134678080f11cbe38bc0cb864115b22be443586510c6e29144338eef04a6096c0bd8e0702024bdc39584d10e7a1f9c93052f7951218dc8cf52618cd219b430a850b8a1649e2433ca8915f221b42f885e50c6e083c17b872b0e7a1f9c2688f350cd209ec30a926105aa29d2268c72b0e7a1f9c3bf864115b22be431b8867080a0ffc33585c909a1219e130886b10ce48f297ac22b1ddd4bc61938bf725e23232979cb1b16de0c1c5934c3198862fde5fb8303061a33425fbcc31060e2fda8f9c32b23e61c82978c30917c94bbe15282aea5a7026496952d983520c92969c229044e00cc06e9210a4b70aa418682f4a45b0fcc058519f85ea0a9452f47dd8fbe1f7490246918d7e1f3434e4089850a17b42f28089042e002c3484b399caa16447324219a33e3622044c219050202243268651050a2ce210cc5e50bde08627a8c40b01c520a612d825d1d7d05a62088518817b01a46cf8ef302820eb403e40899ea20a1405e8089050226ac0b4925b03524994192801f058e3af47108e750282366a0b4c6510c9e20940b4805903192096084926482d30a1405e80891ea23af49668115104a20a43208a3d146629242d583010c6e28bc30182a505621c5c386873d0fbe1f9c39082f305ea096c0b4923d0a1619b27a8c285017a022414086510c9e193409c92bd25d606a40d6818b024e055c29a8a3b148e48b451f84831ea148360e281e6817b194432792e7050202f4906815325d606a40c552c78c064b6295ec2dd05b60c72906d2c701793af603792d2817b07c497380bd05023af495e926502723ae490692eb864a0b5c190520da59a06b40f8920d245a3bda95ec1f11d7a499475c92e7259a02f49068d9f1cf238940a089aaa41b0a0412e806b038648341fc85bb0ac646f49514ebda5ce0a0496680bd03e24af406f85bb0ac600b401a864101be0f6412e81f300d605cc75c8a3d148a48f41e38ebca57b00d401692e705024b3405e825d03e601ac0f8864106420c9c51e8a45105248fc1fc83c70b760f642b18ebda57a3bd205ed2e7050209740f88193016a4bac1928321056e0c9c75e80bca5db3a340cb8e3aa5b30a9496c52cba59638540ca8e18a5d739e40cb8e248eaf087406287570ded4ba63e586f4a5cf0a1496452e381e6020a967c40307f24b3c9584685a59e38dc01e814100e919f60358261018a1ad434286ed0d6219f438192e2a5cb026c13c82270456) (ReplayFast.packedGroup 6 0x48ec0a0931d1cb51abe07785c11cf51a162008f2886230c44135826d1d9d0c4677282691e6907ee18881fb26d2064c06e80671c2a388472180910d5e4d143428e2514ea3914135872d0de203bc07393471c4d29d60fd93691c2a0c4472180df01ba38849a286af0122064c03385bb0ac64a94378825d14e91bc692381f88d0b07ec1888e43268a388435793691c2a02440c980df01ba019c13186851c8a16ec2b181f90de21e0c35c80c5254b03bc53ac5c11c4d1a160fd8e2104c60c44721934526d23854048819300ce1a1471d84c50b22386407680c50d661f3436a8755079a00540b74685a6d23854048819301be0344033864107b238dc1a483510ad638cc1d383990e961ef435a80c501da3862188c1fb1c4206b47178e190be2179416a831106524bc49a68e2714ea1abc9b48e15012209a4076819301be019c95286f10f061ae435180c5078e100c3428e3aa54b09a40fb830323770c24546431183f6388435781ad1c5e09a406f80dd00ce0c440fc85630b763914396c56b1c6d1abe06e80d1037a070c1158e248623019c0fd81ad1c5e4da470a8e211c3203b48dd82690dd61f2c381831105224d0a188c1fb1c3203b49b48e15012238840d68e2f04d2064c03386f10f061ae406286ed0f7a1cb437c86af254a38940e182ef062208842d78a74a54b4da470a80911c3203b406e80d1044e4ccc11693711b9546ee04882690326037c06e80d10c824a9437886eb0dda1e0c3e587bd0d721c0c39680c5061e0bbc712822b044e00dc11683d9051638ec71383ff14e919f62018e8a83f707ec9be867d04d20aec9a991baa5cb08b411351bba6d2392233ec67d03f63a0a36dc25d01be03742dd856303f246ec148467d83f64bd474a86db26fa4da4724934f0cfa09741318e7b1cf20a6c0f8467da6d23924048819301be037406880671cfe0cd473d80ef0cfa3a5c2dd856305221c1c3de86ed03f24a8c9a8467d9cf61014972867d1cf11b6e0fd936927064bd436d8e48a5eb06b474146db83f64e0c74a832726fa4d3c9c286db04ba09ac9c393428db74bd40828067271207e437887830e9e4e2c79684c50db54e2e06f80d10c820f64794834908020e7a9c4c0df01ba158c2dd85671e691b6e04881930db605ba3dcc7d30f7217629c2d2f5020a064c0339389270a07da9c4c25d04d63c049c3c5c11e694d3e9be81fb063a0adc9a9825d04d64d3c73d53858de21e0c3668136a7074df42f885e506020aec16a938194f24dfe1838a64a6a704140c98067026e1b2c3d786ef26a54df60fd8e74a69b19049a68303061231d25f8c64117e232f41868c3a83f707ec0a080ed00ce4df437087bd0d3e1b2403a81410326019c0028132a6fb05040768193036d4dee033804100e94de614d8342a6eb0bbc18753739da61c1a362c10501224dca0fdc32703f61b149ba5263a4c61a6a97ac0dd01a206f40e192f48d8b4da415b831d0576397c082814101da064c03386c51d233a440dc46c58ca2193c9b4818d056e0c7415d8e5f020a05040c980df0196019c28d81330d8a1f2c34d937907423ca41d3842b07e63c9a9bcc14101da4dde033807ca6eb0c9c0fd82b7063a05049b4819300ce39447678091020a0c0c9b9c16d24d749ac36b5371807a02829b7c14101da097492c536d8ac616ea74fc5bb1e1907ee9b686510c9e4da40c680670282064c9b7931d0d8a1f2c34d86cb0f5e1bbc0a080ed0326037c06e806724b201d412e826304d6001c0208e9f03f64ccc2b185bb1df54dbe0a080ed26d2064c06e925904ba098c72b93331ca94db6328864f26d206340a080ed0326019c7288091020a4c7436586c90f5e1ef435b86d702da05bc9b692391db54db604881930be217942628ee1035a0b5476792f1060a0f1c062536b84ca096c780536983564d9e2f285ef08f94d961fd8f44a6c7019c02183b300ed4d861368efaa6bf4ca47798f051d163ca413280ef26bb0ca4148535b81be037406b80d10c823cb41ec8f29006e0d24927820c9c23037406b8e10a6b3037c06e80d701a2019c32083d91c6e00dc1a48351041a38cc2b183a707314d5e2b18206a477037c06e80670b76158c71b83ad24754d5633285b4a54b0374068924303ee4a94712535381ba034492181f726a34a9473c525980ce4a7c3c186f103ee004c0039258a53f019c35186cd253d48ce2029232a5274a4c0fe534f8b823a5a9a6c64118460c1c5ee534b80ce050409a5349818a1ac43e5870305214d1e9998dcaa68b100471b53439e020aec713534184e64b6299fc105033a024c17782bb02da4c7499ed2950dad49d69788c429d3f3a7c774809b24e94cee99d8e6ca64f071c993533b85de3bea99cc3d91e0d1d0e3de8742a66f07a40f69335838e094a3a8c7330ea14cce04b8241044d4ade95b80c4a663016c121932f838e079a996c6b301894cae77482ef1e014ca604d92f6a64f026c11f82289dbf3b7c0db5325858e0d0a734c29b04a52d5e0e28b569c7f39a471f530182824c02991c2ef02d94c8603380e7014201dc98fced30d554c760828130a6370bbc10d531980e221aa98bc1a9262b09cc19052858b6e4a12989c6510c9e09c415080cb01ea4c46908810903214c3e328864f261b017c02d8190a61716dc2b75309860e0caa983c26f04554c162f685dd0ab94c0e3f087238fa6))) (q (q (ReplayFast.packedGroup 6 0x1e2005d369001603bc073807d1cae373491c85c11dd9088677b8dd7098a07ee91c8ef480fb002c07780ed03f639ec03e924b1cfd01f600580ed01ce374491c8e8d03f64ca473c807d1d2e16443208e8304420bbc1a68c711d0e0f0c1f98c5e8443002c07680e71ba248e474681fb265239e403e8e970b2203bc73d80b726d23ae474182ef1c3204141108e71038a0924445422180ce01040e086fb044101f600580ed0d5d002e9b4807d0016398a35dc6bb018919f672184c51c75002e00581ad00fa4da40fd93291d72064c0338e8b1c6e19f4082814124d519f671b8ef31e520414991416b9c3a3bc2005c00b03f64da40d7924b1e2e01f69b481fb26523ae40c980670e5a372c03e8e6d1caa37b413380c480fb1b1439681fb2652190403e816b18e24d9c0d68eef1e6a3c142c88f2c82d701f4362819300ce05ac0d692f50cfa38ba0b5cdcb0e5a4da40fd93291d72064c03381af042e37e406282670d960414712407d8d8a372c396936903f64ca475c819300ce05ac03e80c51e424d9a03ec6c500164da40fd93291d72064c35987cd0daa05bc082807d1c5d05ae3628dcb0e5a4da40fd93291d72064c033816b1c6603143658f21835a3bc677782671e691b2e0fd932926d2064c06f80d100ce19040d7821704ce39e47128ef7098a04cc77a86cb07b21ebc1a483510e9a0e5c1d38ef09c671b140c986b50f7a1b246fc81ad25ea04cc7174df98d6a1ef436486b10f961b7400581fb26d2064c03381af249639fc6fc8141036e495498e4df99b9607ec06f80dd01ae03443208e43098a38ec1ec8df906a238ca782d36903f64ca475c8dcb0326019c362872d1e6a3bbc13380c501be037406b80d10c820f646fc83511e4d37b66e5872d03f64da406f80dd01ae03443208eed07b237e41a88e608267019c0a081328d8b4da40fd93291d72372c0c980670e5a387406286b50f7a1b2435887cb0dba37b43628e789bdb1cb46f68eed26d207ec9948eb91b96064c0338e1d018a1acc3e686f705de3c8410d822d1e093c8639681fb01ba035c0de928c9e0b1cb46f68eed05de4da40fd93291d72372c0c980671c3a031435b87af0e5e002c06580dd01ae17b42f2856f04160a8415b8327061d3bb60fd932926d22ce62688b391cd93a7e2c883cc8d8b4da40fd93291caa064c0338e2502824c743628303036d387613293609bdb48e46f64e158a0e4d9a6fcc6b50f7a1d2c1a4803700ce0e9c9ab83989bdb4da46f0c6510c9e06326e5c72d03f64ca49b4819300ce100c7368efb042e3cd41778e970cfa3912396c5c1001501f69258e2a801707ec9b4819301be0374033807d1cae1cb478081ad001639ec7138f0b0b76050408285631e0a0eb42008133236e0e72396c07d26d21944327872d1e0a0fec70a8f068e5b01f4782936903f64ca475c807d1dd209940c98067018a1ad43de874b01be034432083ad0e5a0e641a4834f26711cb606f80dd0ac6159474f467d82821b1215ec3ad0d0901f633e825f01be037415e81fb0b76158c03e936926523ae40c980d10ca219047248e791d160bbc1d6868507f63a341ea9239083a094c6e8823116211a1603392ac8cfb0af40fd80df01ba16ec2b1807d26d24ca475c819300ce4bd473c8e8b1d2a096c1d68401062b1a3c1ce42bd80fa3a5c033936903f601f4005932914ea1a1475c819301be0344320872d1cf2164433e80c50d6a1ef43a58315057a39941ec8e6306920d4495e8396862b19f406f80d100ce19042d68e8d07b23a2c1a4835107320e9c74342bd85de4da40fd93291d72064c03380c50d661ad435b87cd0f7a1ebc36a874b0e5e0c5415b82bd020a05b215ec1fb26b238ea15cc2bd0572461a396c4d11cf20bbc544470b8442004c0b64685a6523ae40c992f51cbe3ccc3428e2f018a041435987cd0daa4a040c98685018a1ad43de874b1bfa4d6a05ed2b11e920fec7a7407d8e5a4da40fd93291d72064c033870b045a02f412d822f0462372c6f081ad1bda01f491c869b1e9a1f2c9b28de78d6203126e5cdcb03f5378638580bd046208b403e870b017a08c412d81fb26d24ca475c819300ce1a6c34f87cb0f7a1ac438380c526be4d741fd8de124723cb26e5c1411b9637e470e407d81960344033807d26c601d41d68f39007648b46f340bd83f61cb499480731dee06b453a8eef1c4a4d749b980bc8e1707ec396936926523ae40c980670ca23bb412992390e163bdc7798ef5035a0fec53a923c8e1707ec32893291dda094c91c872d26d23ae40c9806704b648ec0d6870b1e420ca47318e6507f648fa91dc1fb26d24ca475c819300ce3d147a683fb24793c8612d864d03f619449948eed04a648e49b48eb90326019c32083430e160ca4177923f051e30ec62187070e0a0f1c3de87cd1e821a7c37b83ad0436001c03c4eed83f64ca4328864d01120d0c53a870b065228d2385c0671e520eb4717828d02821c2c03e87830d45396e19482ef161d1cb69b486510c9e1cb41fe84011e82385691c818c8e5b19342e2850726d21cb40d74a75a6d6097c777472d83f64da49948eb90326019c3969245064e29d412d934894eb07ec994819300ce01cc7128f210282498c05e472d83f64ca4328864d068e0c7415b872d04b63bb2396d36903f64ca475c819300ce031435886b50f961ef434d874b0d92) (ReplayFast.packedGroup 6 0x67c04886510c9e48cc06286b10f961b74959818d037606dc079851f027246a47a544c3897e086c3208be50786378426184090a32002c6c880f300a223ba176c58f0b122f541768bfa89873a2c0cf80910c820ca407884c31dca4b6c2048519246a1b8c3d786b7018a01a471044c381e20ca40cf80910c8201ac26183ff018a1ac43e586dd081248da261c06b01e20ca40cf86410812146491a86e10f7a1b24722810509850f0e3268651097e0d0c10d8c7117ee0f0c7704c718c9a19441a185f10bca321c74a4bf78c9a19441a18bf7033e0244078806b1d160ffc06286b50f7a1d2c326865106860f0c1ff806b25423d125fbc5f10bca3d542628bf497cb193432883431d16002c3208da31d8639ec77e83c31e162f9402880f308121464477c8ef24152f966ed80e91cc1222e04d865124ee089a1e1c5f10bca321a10dc4bf043609ec44580df0785222e328809b04f6089c11581c704ae00a41168e7f1d16067c0488be51116002c6cd8d91259a01ac194923e97cb002c6d1888b81e63d4210dc21b01be03741e1441b8ca2094c0058d9f1116368a10dc4bf04363bd4177800b1b6e01bc78386510c8219341a18e8d0652088407980510836104428c8423010d23be0378be48837190461d8c47001636dc037864f0c9a3d342848c3d17ca14d2110cef51e0e1944638421b881612fc745819f01221944320864d0686086c75f8ec31cea0bbc19480f111de310c61d83c7098a031477086b10a321f2c28d86dd0375086e3268651097e0d0c2058e8b0122190403582210a32378407b8bf705de070c7138ee900a2373420d8e871de63b5c144821b0df21ef437691bb03ed3bce7388e18883701bc1948c43078a30dc20d80869dd3002c3208d91259a0ca46218c3b078e39c46c34e27897e01ac1108e8b0c9a19441a1840b0c8214645fb82ef1cf637347438e611dae06c499f8e269daf310c1e2841f186d3a1e2f885e5078e310c16a92f09cc339c47134bf78c82102c28c851b0c9a19441a18e8b1dd239e419480f11b9a2fdc62183c71d0d2fde0cf80910be217940dd86e30f5e1adc06283c705aa2fda445c00b1b22222c6bf467d8d6e0312110c06b0c9a194425f83431d16067c0488de104420bbc6ba92ad098a3a5419480f118860f1c06286b70f5e1cbc33e93749b9b17c42f292a49aeb17c42f28f0b190f13149524221813e193432883430be217947748e7904422fd616a8f3897cb128c24f80848cc3040c0b644bf8cc2034406e8193097e397c7328e51012a01ac13485c1167239b49938e33044e08ac1ff8e4d1b9a08b4010804717ca30b40748e4897cb002c6c483dd233a39825f1c06b267d1bde3208be517ba0f145ec44bf8cc212fc0058dab0ca2193c788818b02a637c225fc5e50cc2037c37b85ed0af2037406885f1097e3b6c7a792c517e912fe33080df0dee1794328864f0be20b545f18e250bca17b42bc84bf1aea3b5c75f82ef0b22321a5f1c5e50bda15e4328864f1dca39147a482bb0ad22f8c99d8e259c6606325fac2d51c760aec5f18c2f05de0c1c77a926b17e935d615d8d7505de389225fc4bf0cc70bbc78246618cc6026c137822b0052390c9b342ed85da19848c34e4381fa38de20480e2985b4adc052467d898a19f415d8ee08cc7179400585ef0cc636ac03780f91e224acc041815908f1198e2f285c10bda15e43318b390be20b541778c2d1db638ec7a792c505762f8a616c6630b822ce417785f10bca0b549b38c2d081203e403786410bca17bc28c84790946127c0454d75857638dc72292f51c8530b60058d9b1b0e3c846e146638b822ce42f885e505aa3bbc77a8ebf1c4a0aec25fcefb1aea19042f685e50c6e3bcc2bc92bd17c630746178c2d05da131c26086610b1e16248c342eb8cc60bac25f525fa62e497c9a0533987f63ca2999c329036d4bd697a8e44a6473c1c77485911e19130e15d8136897f130c25f918694eb4dac53a8ee8a5ef024c93c52f58b22389295ecefb0ad63afa958c7470d354ab632885f10bca19341a192a585aa2fc69a68bf09e730ca45f84efd9dfa3c3273fc3f91cfd1a261138eee86230c4479c86889d3f0d3c74f5293a5260312946c26324854a060a681b8a4d70a6c11352638e921d563e68754a4ab026c13780e287ab02741ea524b84de026c1139247853a038a91dc0e3012e0632798c0c50d621ad43e587bd0d361d2c03b8009072d3c5e2968f30878717b42f283c280174d9c0058f172475491607e870aa477190428c85e50bde14b423c522d8c820f6604e83d89e7309841358ec29e6b16b462e4f2185763c162c88be48e1701c413880e28def17b42f28f048dab1b5437b870a9ce3067c0488e709e2f10249b3470b85de09940cf80910b221c2a782c27507853bc607e80e29ddb0aec92c4e8b84be09a47614e878822067c0488e7f1d7e39c47124e7f84f61cb2738c1051cb70aec93c4c878aca321a721c56b190d38ce13793329c3b0adc1924217842e3cd26fcc03d014937b606286b90f061ec42da4dd181de0fec15e4dcb81de10042b482bc80fb01f4062472d813608ac014872c98e337a4129888b8462396a396c6510136089c11580e3038e1b2a37dc22f01111b2e07b82568d8b026c13d822b006e190420783d88d5f102c2f685e501364bdc13d83c38aea16ea03ec6b51da6)) (q (ReplayFast.packedGroup 6 0xbae0058da3259a361c6c881a306520bac6c181010276002c6c38069233d0bae0058d9f1b4635bc32886410c6e05ec0848d7f04a6484411892f3164206ac5958b0f0b1a164c1758dbe878f05ac00583c71b5616be2c786b50cc50f1e0b585f10bca0b543268651035e0d0c005864f0bba17bc1e38db71db63c1c7468e3b0d12163c15d83290cc6382c0ac84671e962fbc225919d1e750f1e0b581af0be2179416a864d0ca20d0c1e3858f0cc605642ee85ae8d631b740db46638d1201bc328864f0ec9163e08481531be248421e3cbf102ce13441e380951d16106c0058da3259a361c6c881a30652031435887cb0dba49fc16f41b1820204ec09841af835e05ac0d88f11001636ac344807101f2020c13881590d661f3c79941b1835e4ca4038816b02ce19442f885e50c9a06c41a082cf26261344435926104aa163c010817b01ea4b8c04385b3877a057a0d8c1af00e205ac0b385e50bde06c42689261004200cc90880cb0356163c94c80828b1f06bc994858e836306bc13881b101f205ac3448071010605642f285ef0d6611da0d8c2b7035e09c4994807102d6002c6db8d911b0e367c04a819900d209942e08dc307fe16443598dbf0cca198c9898cd1045a16cc3d687b10f661ef43c187330d921ae437e80c5043a06c400981308cc716441ff82650016361c0348d910332025416b8663145a031409d80e91b0605ec6bf46b3813206ac72146638d6e1ebc39786b30f9a19fc132800b1b0e01a46c88199012a0adc04c8641064e0c4c3328dbf035605e44338db301fe04246ca834f1b06070402580188c5b002c6d3458f801636dc10bcd9f0b2217046e141af82d606bc796800b1b561a2407c806f0ca2193c04182171c6606440a98f10842f059c2688eef0b22170410b42b98c5a2fc20d7c16b0be2179416a81af0d1203e4037816709a21944327808701060ae471981911bea054c5f8841d0cc50ae60b585f10bca0b542e086510c9a163c1a081af01f201bc344808702ce134420e82b88d13014c34442b985723c6a2c7c1af0b1e1ad60ac920a8d1319443278e6a85732fc497a83c505720aec75f85911dc9198e78d862d878a38ac15c82bb1d950ae615c8bec8b5f18b4170458f81f201bc328864f010649340298190883701a40358e20835f059c2688099001619046cd8db71b22361c0358269012a066415d85c11b860ffc2c88d9f25a64c9c719826f045608b46ca8d7f006603a40238c2d24220f140d58c230cca36fa0b5c1af265205ac7328b391cc60fec1a7841b26523ae472f8e490332398c0368e5504ca395c07880c50d6a1ef43a583290c9a19441a1827f00e2163c0e2924f040d163e72b93291caa1944726824f045e28d220dc16b035e4ca42e08b38844300dc1c8416b835e4ca475c816b04423cb49648f011d0603c40ca800b1b564ca453a827f26723ca4036834f018a1ad43de874b081616ec2b18399074a487479342218c9a19440b58343035e4ca4005841b1b6e3a3411080510b1d106e0d7816b0c9a19441a1841b2566163e07d80710bca17bc2c7441ba652002c3208d9f1b46364420d82ef0652310c61d8db3078a30dc20e83f3186a0e946d7416b835e4ca4038800b0bba17b42f282710b8205ac6d58f2d1dde085c2c88f290ade081c2b28021038a4674753855d1e4e15546b2416b8b8206bc138932900e2002c2ee85ed0bca05ac6db8ef51e9e0bbc7a0856f040e159401081c5233a3acc2ae8f3b0aaa32020b5c5c1035e09c403885ed0bca17bc0b580f90ade081c010858f8786021a0b5d32902d6002c6e18d9f0b221b543e687ab1b660ffc2b285b08987194432784bfa45649320d7c1af1cca12fc72f8e8b1cae194432683431c92397c72884d10be2179426183c717e9130e04a80f1033201ac26144c781364612261c0c50d621f2c381935c8437015c8cc41af843612fc79692c91e023a0c0788ecf04ba01ac0058dab035e104407d84c305da3a9c0df84c701a203742dd856303f21bac3e58703051a08b4117868885db01bc17644c781e2065432085190a363c5c717810502863a42261c5e50bde0f0e1de847885db015404341af9d0606540488f3307fa102c176827b035e1cb2176cf0101e201ac12e80c50d6a1ef43768eef254615a479442b98dee0c1c609421b843612fc745819f012219442f885e50c9a0d0c26180d101ba0ae476d8f071e9e3a34035832901e20b5471d8c3105762f545fd82ef0b5e3bd4972923e8573130c06e80d10c9a194425f8343043617c42f283c30a0e0b54331822711160ae473a8d711d2e386415d938105d90ae611685f10bca0b545f884c1098e3a2c0cf80910c6e23bc19480f118620f1c5f2858f0b122f646b98e2105720bb25f2cee517b301ac91f48ef8be2179416a8bf1098e3b0c6bb8f0d26860bb4978918b11de02bc5ec48ef860e02bc60942ed97e21304263863705da30c2331c5f10bca0b54326865106863a2c4778be51cea39e474b8e190576198a5f2cbf1033e024419480f118620f1c97a8069018a1adc3d7872f17ca16447388ebe97cb067c7728efb05764dd2477d323265649d21e1c64d0ca212fc1a183c31ae9130e25f821b1d16067c048864109863b6c7838f4f1d1a01ac19480f111de3d346f0809f0812146491a86e30f5e1adc96780c491df002c6db806f1d1a) (q (ReplayFast.packedGroup 6 0x360e0ce810525bd35fe02280a09aef0a041914d75a362155a6b9d18d238d35c694a81329adf02cc3a54d65816604ca643c0f707e602c2640c6ab18e34a5496f4c4384b6070494d821c86ab0d541a985f8986301d492b874a985b01d434d80b325bd308e38c870c9827014c9444bfb85fe1eea5fbc7610fa12fd6217836108992fc635480a08ddf1bbc8da813697db05043a542d38c460b52166c2cd0bd60b4a5f2d2a907312f6601e80a097ab041409b4b39880a4d52595c1a11e451bc603586f08db701ac36d4b2180d64a4a56cc639242929d607492ba91df02546e8488b84ba372a346c06d0d1921ae0cb8eae90cf024c98d47df84be4d723edc0951d3d1f661348e708faf0ff494847d58c724b0a3e9c08f26411f3e30291aa8c67181431941b1832e06c2099c19702651f360cb936e8f97023c6fc47c58c7e4b1a3dec63f24b5086600582188f77017c0f347b58c7247c23d9c0cd1d5501e6033807880eb019c03a407b80ce01ea03bc06700ed167631d859c8b3318ec2cc459b8c76166a2cbc63b0b2d165631d8594899b18f426644c98c7a13222abc5ff0aad05b6048816c83ef01ac0fb40a5811e029210ec093043905be048816e82e302440b8439b80da0e6a1ccc06d0731028604780a0879702541e5439780da0e5a1cfc06d073d0e76036839c83ff01ac0ff41f980d607e20fec06b03f904de0348136826b01a409a413180d204c21e4c0950791028e04780a28567180c15942b18c060ac215ac60305691146300845088ab180422a44538c02114a227c601089d0abe30182ae879b02541e646678c72199a179c63f05e5133e31e84ce899718f426547b18c7a45fa17cc63f05f10bde31f82f685eb18fc17a444d8c021132334c6390cd119b631c866c843f024c10f44bf8c0a12fa3d7c7c50f751c763e2871c8f2b1f143ca478f8fa61f3a3aec7d30eb91a0e3de86828ee31ef43b846c18f7a1b023a9c7cb1bcd19ee3e5867a8e7b1f2c3a9473b8e7a1cea395c73d0e551c5e39e87168f1b1e3c3c6477d8f1e1df23b5c78f0ed51d863c787608f4f1ed43d3475f8f6a1d7a3cbc7b50f2d17663ef85d88f431f7c3d047338e661eca3cfc7330f3d1e1639987848e8b1ccc3a247838f061ec23cec7830f391ba63c186e88ee71ebc3b946e38f5e1b8a33fc7cd0cfd1d063e687408dcf1f34373464b8fb6192a3e8c7d90c951f3e3e8864a8f6f1f5c325468b8faa192a2ecc7b70bb1006634580188d0f1a1c00c46838d06006233fc67f003119ee33d80188b5f03b403385ae861f0bbc0cf8265061d1eae13c822a8ecb01ac946474b820a01a490d4593832a164a398c0f300a24a22397c07124c11cb630192ee8e03186c90346fd8136472a37bc09b23810f4604e83d08163025c058455d8c0e1572102c07104090f4e04e83d287af02741eb420d80e20832104c0710411081e0388206841701c4105422b813608aa112c09b0449089e04d82268447026c1114229813608a2233c60908cd137e32084de89c3190427044e38c82138a26ec64109b902160378084811701bc04545618c0e15822afc6070abd11b6304846c88d3182423444658c121192235c60908d5021e03780868c5f181431746318c0a18c205ec3c101791bd604d93068ddb18648fb46eb80aa468a36ac00b1b851b4e0058dbe8d93002c6dd46bf801636da35cc00b1b651ade0058dae8d6b002c6d1469f8016367a344c00b1b35198e0058d948cc3002c6c846378016361a2d9c00b1b0510c60058d7e85e3002c6c44233801636aa046c0f1032a070c048825d00d6040c0a3803f011a1a6c34e869f0f961f343de867b0da61bac37a86bf0dc200642c9816f2546490c10e811d037214fc21882f10c2e08cc27691868b5f3b7c03a4593812219822c7c69f0f7a1c1c148458d8f6a1c02261c0ef0119062617d824e830f062432e8186897f12948d543c781e24cca1a2c19f00d60aec98e433d8a3210ec27142eba53e0ae63c18730842f0d1432b833c835f443c15d90ac817b020c2f885e524be02f46f0808310d209cc192862d00a206b49189229010e0ef470740bd817a17942f882d082f301548df40bd810609cc19a83210196035c328864f017a12fc6f040bd817a020c1398335064206b400582190c822b6205ec6510c9e389405e416b8f961b4a05ec0bd1bc2020c13983350642032c06b84c2817b002c10b4083817a3c6c05e8f1102d606bc05e862d02f21a2403781670be2179416784d10c9a194419f80990c9e0ae499482eb2422037406581ab040a020c0e2824f016206440aa8e0e85d701bc2f685e500660814104827f0add05e60b5868900de02f40bc80cb010e020c175817b0b650bae327919d07ed05e60b5868900de02f404c86510c9e19040bc81090322198c0af80f3077a021a062c08f01d608dc02380a0817b06bc0b5800b078e4ca453a82eb1c5e36ac7968e831e0201a40cb858f012a03c47038101027602f40d5858d24d902f60b58e2f1d0606bc78080f11e5a02540058dab0d12065c034932914ea01c404c86510c9e06440798087233a0e8405e8f271e5203141a6927285d706bc0b5800b05d636dc7838e8d0b1e03c41948e3b1c1604040058db70cc604e40348e8d25da467a175c1af078e4ca43268651068605ac2d782ea8b1b0ff49b240bd80e20fe4071827f0179) (ReplayFast.packedGroup 6 0x13b424191df0f8219ac04b8099031a061c27c8115270222329cfc5a111294e7604b801d013600bc0f68254895712ac232539b8f2e1c4a734c2fb1cd14e6615182b0a67b4cf441e5397812e0264281818f024e0b929cac2fd26814e4e08a818ea723187c23c521b89f6486a9c7d1cf0e594cf69c5933d10e54e368d7872ca70f1f04387872ca68b034c068809d064a020a7a5c4ed0bfa120c3e8868b0ed63d2a4abc5a312ad4cf617e80d501a60344012809701320b949a08187031a02a408a812709ca13e44578d7b0e2a1c5c3b5933d268a252c9c0894ea67b18fc2fe9386915f18fc2fe88b5115222bc45985a926794e2e16e82fd1cf54e261e28594a70f16a43255385878a13229c1c485270310bc227537d889e10bc46d5369813a026427a9368a6eb14ec10a83c50b354dc6227936f85624dae38b876c9cf7025c016801d013239ec0c35369886a138a9b3c097013609529b2c03d00e94d867578254a6bf1e9c3934edb87f63b6a9aec5430bf14d6e12a9359803a00bc0f64e69812e026c734535790f2168c45f53558c7e4c6a9a9c61126a547468e887e28d2f1a5c16053538582477c34bc6970f9123962d188e4a6a30e040f7534f854a47829a6c09d01324d2621d84e2a68f184415482b118460b029a2c9510906252a9a1c8d9090623729a0c097013213fc0c6533f85f60a6c1a3533d890610bc856d0ad0d154cee918844ca673186c25486730c614cce13b81cd040d4cae1d9855515554c8e1389316a6430174058531d95922ad41b18aa4a43318e42d185ad24314c6e2d1821524264b5c17941d383a607542fc5317838a081a989c2ff24810f361fd834f073e498c1e6467b80d606fc33d530787fe0d3c2b5839ea5ff15ac1ce52f587a60f6427b8f40a5e702541fe8752a5e303ac0788f5a828b051409a52ef81ea090405852ed8c2619a2972c05501091f763ee87bea5c714ec2ab4931a5c624c41b28952a5c70d9c1b0893e9d3f3a7c1cb52db85be18c2767cecf07394b6602f812ca59f09cc15052c7885e462a962c6a901454b0e3c687d09b5f01346d752bd813609e407152bb84fa081295bc3b108961252348c3b108961a4403b52b38202041480e46918d2204725f8cbf10d3949b6034926ca55b018c01c52a98a9218842fc513b869a0d2c89d52a784b60704117821ca54b100c2b28398a54706a413c831aa54313b429187890cd60e9422a529b892e127c1c5529981ea02c2949d1cf0e714a46186917722fa1c42946c505015e064293fce2b068d49de292878d0fc949d625b927389fe14d2935c6730cbd499e27d865ea4c313ec232525f8c3a496e337862ea49f471c1ad844ca49b10d423252438c0a490a923c0af04ad0e4e15985d50aad0e261c480230725490e337865ea48303dc058523b80ba0fbc91bc351071548d68e985e70ab948ce1518717055d48c63b587d0a45713d421a84669e1b167c786521b8866125c2335215860e0bda903c38108d516662d192130f421662900c62308f947c61be91cb886611a28e0c2a306120b028dec7b70f4e166a8ddc5f30aba471c0318353071546c62198466a3570e042af51a98e4a469e8e78d7aa34719d432f519f8c460b3a8cec50709bd1d6e3d0875aa3330d6c232518586fa471a8bfc5470071433e2818464899b142426650b78122025477d842f0ef242b63b3844ea12b175c17c50938b46166a7aac60d23bd3d3e13c83209e9b19dc32f478b8f121e2c3358f4b8e42113c2e491de9e9304ac2354f458a8e151401c4f418876137a79dc295248d3bee2748efa9e734be41964f33892e14d2796c12708cd3c9e32585c723bd3c8e3af877a9e430a9417c44b1896247da78bc27b038e0892786c09501263bf2785d20123bd3c1e3bc8f058e42477a780c4090852038a77ec53b0b353bee21784ce9de709e496c4eef80d61d3c955855b255e003c0fc4ee9812a0ffc3a94ee5803e079a054c50501520bf491d4ee180be07b276fcee1033a3b7a770cee1212606948674ee18346067c0d390949dbf06840cf90b69db70d3c1d68ed787323b3e95880789d8701a43eb91b7026d3afe022806901d202840d88eb381661a9a757c60703d93aae02180ef076601e2753c4ff03213a7e95880768a2b145421d84dc9c17028470581b89d2f068c15d81309d2b10ec279850f09b93a4695386cc988708bc6214e8d877a022a745c04100f13a1e01e80a2868b0aec1a2925d03ed06be0d791429d070d541c54e7b825a39e6281818c9ceb10cc2324e71885e1322735c1bf26f649040fb4e61a35e0aca72fc3390cbd395e98f80a28b7f16fc32f4da781f2369a726c3350635369e0298da69c93099c9574e45854238ee070842a9c67140432f4e2f85de067c0b645c38b86197a715c273035a390a713c1ad1be9389624c837988660de2710c34b072d386617f82549c1f06e40518e0b8d521b7a703c75f07c537e6278864a9beb0a048d34df18d821aaa6f3c2a505e537861dd8b2c9bb702cc6c14dd1806e07b2126c24d0cbd373619b82e89acb4ddc6b2869a9b9700dc1c64dc38d421b8c0dc4dbf8f8a046a6ddd2ff25bd36de12e8567237a07e26d9c6f30ea20e6a6d7c44b023936ae3a992669b4f054c9444da3a5be4cf40b74d9f8052079a6cdc2b70635365693782909b23072c0f74d898c0a0b8a6c3c5d90e19))))) (q (q (q (ReplayFast.packedGroup 6 0xecc1da83a101b6032485e9167028210ac1ed83f32852418aa18c821285f15fc40f50df875a437aa16c70f056950661a783fb01b6035c2b18519097a50641cf50df87420cc4015801b20d20ed41d9908d2112437c4309421071e1274838814128572084870c5811031437e2bf886ea15f01c483d85ab0ace15de43085738aee179c2b950a98a0246c282ad05520eb0eb4840505587420cc482a8139091e4fbc1d3907509761184854814121bd41d6857814121c54156198806f20aa058c410848d075a454a82ac3a10662415425d846107660eb48a5505588fe0e8424e90552542213282ac0db019242ac8aa90e1085611c40769075218e041409991b50d4201d401e804320aa0fcc8a5507582fa132c038910d1e2a41d42de857722ae159c4305429807a028c35594279da601d2a12c6070cbd508e84c813d20e1481e2198501240d508630f93eaa83f1834333541d84960a82a0dc15708c212eaa0cd2630791505e1839204a82b0d3c1e444cb81ae009c9074305885e11343b1877525ae132c2c981b7060a0bcaa09c0d901ae50461998322a81f036c06b806f0c821464369540d8f821c3c157540b85764a3a76bc677239937c60518df1023914962768524800f005c0038ed6a81319bc46d479180de1e42a03c4e715b14ff634d8747072d4fc630e82d9121d20ce15d8832a3b7186c8ed4d879b0e0aba8b8d39b055d44869b9828c92c744848338962a243204c403906709022032837c0db01ae3dcc28c4331866241b630d91f6a0cf10cc23c496392c61224242893a92c7258c24789349f6f19cc25f4f73887611e23c8c5850f223ddc0378eab82763e3a3c8c58500de3eaa2c2c5850282051c8334585a0de04f484b4331a80e12947db9121093611c47b98331028e04f48b890988663501c2528fb708e2126c890813923ba3dcc23f862505fa01c49f8907120da0eb449a893b09da149c3c48791123615a42c2866b0e761e7c22a83310d4a3aaa9f8c13927fa4ffa7b9c13923ba01c4037802b00364fc47b98f751ef615a417e93ff074a3de41c793eb124a06cc4c253f185fa036406b807100de00a49f88fa51f623e142b4810105fe08941908fa71f5a098c0e181a305761bbe37781fea7e304e4038806f0056006c9f893ff027604647c48f930ad20e947c8838f27d622f28eec027003604b2890c0db01ae1464238860524b618ac83ac64101b603248ee842a9f6f126c25294070272009c00d812d1f6e502409e814120e93ede0378f9922423edaa04d0bf22e30eb4422512182763e0288ed171223a159489051718ad2159c8b8540789521fc2a02c3090f6a500e19594018e761f9a946c2ff25194ffe49d88070366246a9fec141028e0eb483453fb8a0a0e2a9fcd3eb10314fde3fc872d0ffd4fd627c865ea7e74dac6bd53f1901a258c0d9891ca7df01bc8558ff5028243829f6c017073d4fae038898aa6c3196c9b053e9a4ae04d29f3c25d1ddd4f9612e86f08d1b1a340fc51ed833a067c8f653e3821e042c0c553e189f206429efc34b07460e5a9eec1bf27b709ac0fc53d980a203cc0424de180ae37829ebc0cf019a16ea26bc4d7241d4f560e782048eb30f2c2d887830eb12f560ce8bd4a7a710f41ac85f8a7a3098c0ff53cf834604da9e6c4f7079e14526d1c19d020a04ec6d153cb81e6021a9e4c56b0e6716440e181f90de61ccc2d853c7881e0d641e953c58f421c329e1c16705e9279642d81db1059278e4f2857b13c54f062d483e2a77f10cc9dec6230bf146e633c91b8a777014c596439386ca0e4c22885d30bae155c9cd82b087271da43b687970e2e0e4a9dcc5c90b964dc29dbc43b08f911262e984490aad4ed62a191c6a46f15748e38063246d0f9e3db875f07cd4ece31184728993139c28484c8a7630bfc0578252a75f0dc41bf8038a75b0c2419653a58c064e329a2cfcd2687442c99ec3a72219428e880910f0b2244524c5c5430ae925f673480a8921f19cc31748e5a39e0aba44bd0a3220a0aec89840a9815220f23fec63b121d02a69ca80a9267a4d1404e809b11ca225c3fe936912fa262c4ad93a51341262e280934292db185c29e91868ffb02a4472898b0ffa25b444b89a113524eae276860127530aa41869354a74f19dc2e25375846e4132474c5a126e9239699e88dd8ce6236e30d862e91b3027404c84f909c1222601782048ffb02a499e88e9272a1ff446d887d89f24d323fec6730e0221f446c82fd11ba19cc06a80c7267218d43fe84a5111222be282842a9113180427388e50c7e025c04c818f022a48c49c140a9a68a2224457939511ba4e2c05453a5842a0f1489353978ed61132457c889268a22bc9c5c50326870bf49d248af915e4d0a9bec78d0a5122be28d80a9855217f431f80d501a60344012809701320bf40c681870152139427c8115115e0ac438b864b12af16a44ab53438a3617f431f80970132239417e938b2686236427687d10ed606340c384f9022a4df29c5c2fd1cf3025c04c8e78911321f49c58888911b129c23b48899112184417e9395111a223a9c5c87d012e02649cb850327154e5e28187f70bfa025c04c82fd272a063c4478115232621e43e0870f1af54e2e17e8127031d4cf69c58873267a39a49cb53a58c123d329d1c2b127431c5c3e491dea72f21f430882fd272a4e5c4478889111b) (ReplayFast.packedGroup 6 0x36406b806503721b8494a81b11d2e0adca0890008faf006c014824d03cd15de1ee80a28a1701140748df0848f01bc1238d770fae3dc484090710aee3dec03786b902ae477422f8ed70a1515de038806f08020e947e88f91034a3ebc8488fe90b8215dc80650918ad209740788eef073e004400b93e4a1171404844c43308d542067b887d700de3fcc7fa507d80e241ee30f8574a0d3097483450758a66197a498c3a1126141c603780270036182485d8d80a0d3098c7ed5017883e4c4a7b8c3b31ee114ae076852aa02714142354f7d85761f32295c1410a553dd630f847c814b08dc0524f718fae0eb48a58d772112055c85c90e702821fc2427c57f0b02207c9da88188faf35dc3eb83a10056006c06d80c9253610aa3ebc84f1aee009c00d914f0fad3bb6037819b034a3e1272fc66b08a11f5e1238eed075a1f5a19dc33b1cbd1f5e03783db080201c40328f7507d23df41a785690fae1d243aa83c9097a13142658f709fef08548b94f9f8be6179c23e4eed909e35dc1d08eed0a6201bc35c905b0a66197c015801b083e0e2c25784ad28613bb61d0884f1aee091c28380db019210ac1f883e926a241a484581a507fa3bb422b84dd093a41a40378f7b20e2050440788131ef314244114eed81b60324215935107e640bc7768629276e405a776c06f1ef6023c834807120f6019425d813917f641f42e090af2121213e1d0905b048e01c4037802b003618b47768f7907160fa47cf9081109e05f432f866f0b7a50d4437484fa2a2141c86384e1098a213a7f2c71705693e7e1d08f791dda01bc12383ad1eee01bc015801b07160fa47fb83f307b6416c1a7806f1f1e06940388fcd080218b403285690fae1d243aa83c9098a3e7c0be85c31fca4bc49f34f7980de35dc23090751eed3bb61d0802b003635dc22e93fa9b8717dc2f5847c9aef091c283847a97f703bc12e89818ea649b434d800500e914be1d983b522cd0ce60e186f0848f0ce41d682468a57370c03a424793023de480983390a5e19d400580d700e214ac5fd9153217a446c8768f4301da05040cb865f048e44f412e87cd1dda0adc8b183331aee1712123c029048e43fc0208071223601d434d928b0b8245bc7f5c56727b93f8e13192be848f091c3dd4bfb876a0ce2297c3b522d913f627e838a8673404c03783391fea0ea47fc43399ef22604809847b074201bc015801b27020ce41d483af200a0e34905806f1b6246842978bfb0aba48d4437854328650ce60379011254201bc905852b0a5e0e846dc94291ed600ac00d838d241614ac297943b05fe01bc6dc80d901923f8c19c82a11fd53f8e038806f1fae40442b480d9005250f411882251fc550f6a108892a87701bc6dc865ea853006c989865ea81f10cc9304bfb80522fea7f5c06f1fd50ce603793a123420ce47f5cfeb07523fba9d0c06f12921ad29c0c41f1ef1416e015801b0c12181c1c750139ef22604037905b0a5a3fec8098157074a50a480546fb8df61a7a4b3c02700361824096494981b601c4037802b245a02f605e86be926324c44a4836312cd489e2749380a0b73de44c0905b092e0e9c296922722a9416e7bc89810a5a416a874d3a11af5416e82d90e9281e50a623091dca81f055c872535188c2489a8a7c4612177055c096505ba1760e8424b905b229e489e0ab91dca0b703b4015801b07160f6c1f991dd02ae50a482d50bb804e006c09c92270a5a42ec0a090e89fe70e947f952a1874a40227bccf7910a5423e2808e74a11b1c3c9cc505587423e0606d80c90855261e3e0866b08a926067c08f7900de3dec84783b5211a14b419889870afe26027c0c3ad1f01405e26581869f033e041988fc78c36128433891d29f0301bc0388f751f023de47e39017130e15a44c0c581130a50844c0501780de128c0ae4fc7875201bc7bf852d00de4a847bf4f7980de146c82a8331202e3f1c7c08f7f254201bc7bf80711eea3e047bd83a10056006c24e8471074a15a47bc838f27d650f2950c3a101b6032421583db00de12ec2809207086611ac1f48f7d00de01c47ba8f7b283215a4a1c899a9f8f405c28d940f066241541d0806f1f8e36c47fa901102ae12ec22f8ed705d1405e28d8331202d3f1e1988fc7202f12344374fc7a876415480b94411f8e15de2d580710aca15da7e3c3a1281e0cc40378fc7283612ec22f900d281e0cc4950500d874a4032950c6090b7a50c432f4fc78742036c064806f004e006c0148db91f8e406421592d9074a16f428090090cbe0bfc9a85017a88241541d0833101b60324038806f02ae405c7eb842b074a15a41ed900907d24054a0c899b254250e41c08968a8830e8403790551ff201c47e6802b00360e942b48ff308c20e3ca10943da54225a29fcc82123be15fc305881f0b024fe2a1dd0550662075c1d083a9074a50f4a1d886f0b02216ca1fc5430ab950f6038806f1fae3f34a0d8fd0a87715a443054398afe16044c754378be6179c23c54358ae650ce2bf8860a8630bf4174516985f63d3286fcee90d35418e1348eeca0ab437c82a916920c550ae30f9066a2d30e8419883b507660eb4a1894332836055c8b490b908e205049f5942aa86745b430f906ea0c7437c82a83a1075a0ed41d99063286343b4198941b21cd418e1d983a10662418ca0d815721720504a18506381da)) (q (ReplayFast.packedGroup 6 0xe546b887ed129204e4123810101b201c4037806500520c6c7d98fd5200e3fb40cb834b009a03c47eb86a90cfe40340df8fe11f8a0894116824301423da218dc35d1fde02341ca8d710fda252409c82470202036406b806f00ca0fec1a783370cae196c32e8333126205fc744804d06360adc3eb8fbb0d8e06c43a58f9c9f7701c403780650cfe3f4c7de81c303823eea7dec07100de3f240df8fbc9fa703640148245848a0892744c3fb020201c40378e889ecf065c7b349318cba1fb409c81010742036c064807100de0fdc215852d095e24c4744cfd11fd209747d78d9b832e3a22498c65d07ee006c01489310986132c26e85f305fe14ce0f3855e866f02341ae8fef072a35c43f689490272091c1d080db01920cdc299842b164314141fb45339fde14c429984af0cbe01bc3038dad07ee24c219bc3fb020201c403783370a5a3f7c6de8d8d1b3236841fac1a51ecd0cde1fd83a101b6032421583f501b2035c038806f074a3f4c7e88faf1fd2197c2b4819701e2097419b8d9b16413fbe06c80d725d6020a3f6c0db00de00ac04a87ed245a1afa3f6cfef012a01bc3f683ed0fdf0e9480347ed9f420e8406d80c900de10ac3f684af1fbe1fbc1b08dac9fdf023c03783a51ec93e86047809301b201bc0148fa11ebe0bfc1124fa181220254037801b02fe4c4c1f68fa09faf1b1c96f4dbb8372065c0808dba9f630adc95149499ae20e541ae808d0742036c06489490a6222ba4a4c06f1fa625242e1894900de3f4c17f8fb09fa70e946d64f8f80de0e947d74f6b81b60324015801b085612bc1c544fda0b613f271ac40307f6447a405c66b08990e5604683ad07291fa623d80db01ae48ac28c4395872a0ea404644c3822a061a1cac2470202023408a83a100de38d47da815d032e1fa41ca83fb103e4b7c80a942b0d8e130c40686a920120d84026880b1ef60fb47b547e99c6a01bc123811502ba3ed46dc80711fae1b241ae808d0742036c06480650fd20adc15d9003074a402426184fd202a3dac1a781f507b610aca098ea69ecf0974744c0f124d91fa63f4819700de36e43648101074201947b3928f01d23a247b54f6780e201bc7eb825d04d63fbc2e090189d1313f49504e3580de091c09d8fb486bb091c08a8791011a01bc1ae8d711fe507d6022808f0202065c7bd80e90d561a9c94a86830ea607d4098435d86ba0f6c123806f1ae20e843168da509fa3d8c0228f8f02023eac6bbc19719023dea1aec247022a0e8406d80c90056006c1ae44fd81b6032400d83f308564c4c33a84fd0cbd35c61d6808c8dd31ba40f049e5832e209e08092de8fd7066c0dc467b834a4b7a261c02b00360d7e1f4919724560e2a1aec42b24360e2a125c503211102366bb8247011a0d7c86d835d0cf6092c2618e8900de1ae41d080db01920ed48768fdf085519ee064801b098602c21aed099020201c486b8115284600fc1d080650056006c822808f01ce19ec35580a1014608b41ed8d9f21a64dec0df869d0cfe49441ae811d21ce110c1c5467ba08a039c08a9423007e509a1afc247011a0d7c6bb44c387660fcc873435fa132040408a942300e2435c261869b0d3a494435480ef007e0e84032811d08861fac873836106be028c806904521b24cc4869867b012a1fb41f690ea8fd700ac00d838b07b60fcc0519044811b036406b808d032e066485590b50fd60ccc19047eb811a065c0cd90bf1c6a35dc123806f0d7246840a380ed007e0e8406d80c908560f6c1d990b900ea0fcc34e90390d523dea046cd77048e0e8406d80c91ece10ac04688270fd6279428283db028e03b401f806f0d72019432f85c30b7a0ecc03a869b0d3a1aa47bd905120ca417c12e83e91dd241824f2c1150cb206423f5c0db01920e8421583f307da0fd43f5883987663cda3f5c14701da00fc03786b900ca197c2de87eb04d60ecc8b290df00e9209e06d80c9074210ac6bb824700e2209c82583f307664462413c0712142040406d80c908560f6c01f8f7b1ae21aaa046c08d0742036c0648f6708560f6c6bb8247028e03b401f80750d361a7405986a91ef640e40808132811b036c06483a11ece10ac6bb8247028e03b401f80750d421b8c04681b68fd70ecc8b5408d864e00fc076814700ea1a6c1f983ed022a0364038801b00523f4c3f5928d02fe209c0f3822510723fd40469103045e43c2046c63f105a180c4f290c121ea085404649e58ac227927fac071220e429489c90f9020244ec33d4fd381b20324a0e4f679fa63d9a7efc53120e93f4e6bb8247028e03b401f94270dc1367e00d8d9e9f630364064833b05413d9e28d8d77048e051c07681b89aef01bc35c8247003636c47fa8f93020235dc8088fb10276065c96f92950dc23f4c2988fdf01d23d9c80b90749fbf146c0378f93032e04ec0dc4fd380de3e4c1238fb1032e040409d92df0d8e0e8406d80c908560f6c354806f1f263ec408080711fa6045406c806500524a348008f6707e60fb4802900f009a0d3480682251fbd403604981c30cfd40060228f7b81d2028a6bbc3a11ef6110c015801b00de112c802838b09023e4c09f8505200201bc7b381151f6206440748d76a0030e84015801b07e60e2a7bdc06f1f2604fc23f811502ba20347b8c503236113f6015801b09f613f26bbc06f1f26065c08080711fa6) (q (ReplayFast.packedGroup 6 0x2547328e63012639549948e510d8a39b42f685e51b1537f601480d90456009c06b92111d7201bc31b82f1020a1ae4015864101b60f6435f83fb274201c4344825d033a020c9668dfd064938d62fe919289af06ac26b4e0f8b524e7a3fec63f0ff937d602893ca9be30b7499c4d9f893239d26cbc09101263c826c7c41104f6038a6c5c56b0af2218a6bbc6390f6d35c631c863d12fd3206301863f0f6d29d60ed823c930b07141024949894e11ea498c27104152426019801f03d9224e798800300223a7a427c1c5041120662fa857490270504831480d81de001a346c34b0735001e003868c901710443ffc1ad0a311fbe0e193d08fdb0d9c97147d789f6119a3c4c6210a8615ba3c2c62305a11d661b3836515450f2e01e83ca89af044426b473d80de03cc6fa46fd89e61a0e21a84de8a4f17e41aa84cb8a9600e222bc1cd0df90f2e0738bf100e90f2608884db241d0e5620684d90a310a9e27f82ff2345091e30f856e848b09c410341f58546461a046c56b27b5019604681f500ca0eb403783a91f2d019604683ad054e0e8406d80c90856091c1228065022a0d762828190848b07d4046806f0c6e0e8427e83a51f21019604683a5054e01bc0fa8637011a091c1d080db01b20324038806500520eb47c48f85048a3e4421584fd07b60fa47ac8f95008a0fec1a78f7b0d4e1cf41e484bd09963e0c53a826304563e2a153c08d075a14b403781f50c6e023412383a11b0a3e647768fdf06ba3e841538f5886bb10040378637003613f4989817f1f220f6c1f68f8306963e5408184c5079249c40b742a780de07d431b8d851fbe14b47cc8eed1f0a03a417f806f03ea01c47c4808d0ad210046cf8f87037e0c143788f8d04d617047cd424581b201bc0148093011e3e2c1228f5883eb35c41538247011a07d409d8f8e83eb0a9c0fa8395048e0e841ae845709760cc41e585071f3d115e08a824a87eb140c23543cba0fa207c8e3857d10310d760fa839506ba1284410435d83ea0a9c427433789d210bc22642a7874207d41ca835d011a091c08a80db019201c40378337054e04f41e5849b07ea3e942b4899b28720e0490d842a87eb01c42b985bd027a0e841e5849b08ba0fd482d802b0036197c22b838d27d6188417e82e288af0e8409e83cb08ae045403783db0c3e486c23e83e928323eca1e5c02b00360e3ca1083ca87eb01bc33043cb80e201bc1e585691f490f2e4b4811911790a9e1ca82a709360d741ca82a70c520cdc1ad81f508fe20342508813066213b4283847d085a113433587890a510a9e0fa83a10056006c41082a7071e0f2c9f5942e879707d4410802b00360e84153838f07960e5423f91df0f821c3c2f383f50ab90a9e0fa8337072a11fc123810108ae0a9c40993f90f821f1c391878d0a4e14a428381a50cf6139c23e86c70c464a0c3fd882302de16263de87fe866f07d41ca8247022a0e8409d83370a36162425d88210d06481c8704683866e146c82a4589866e146c123813b07420d6c0fa839508fe0d74015801b0c520cc4283851d09363e7c23e838f101a1574216844d0eda1c5c1fac1d727ed0cde123813b03ea0e5440984a1048e04ec0fa88130742065c1ad839508fe0404046802b00362084153838f101a4b7c367878507960cdc8ef84010a1a1f04274842f10150f2e305860f27d6207a19bc1f5072a091c09d882108fe023403891df0f7e45ec41186670b5615cc2b2881e854f0a9c123431b8cce45f48ef4305837e4f92153c115243507d6046824706ba0e546b881f506360e84015801b054e12741c742a7866e3fbc1d0905b06b604e423f807100de3dac1ed83f107020c142e0841f0b8615cc15383f51b1e362c7d98fb907f60d3c2b4826b12d226143ac84ed0b124b0c29442a780e215cc1ed8045011e040403780651b2e3e947ea8e351fb2065c0748f7b069e15947078df10d561a9c17f84ed0d061cf43a98893117a242415383cb04da4d52182c045011e11fc080807100de01943eb8fa51f963f540cb80e91ef60fec1a78e0f1be21aac35386ad09da1b0494a868302d61cf43a986e3023619ec15383c904b60c123ebc045013e01bc1fa8fa91f664bc41fd834f258a1d242b4839e87eb01140808d76866f3fbc09c8101074201c403784fd1ed23d6c7ae809507f60cdc7b38f60866f0d3c1fd83a11ed60f6c037807109fa3d7406c80290b8215a47b7826b0eb216441158f5e86370e841ca81f507d23daa0facd71072a04e41238101011a0e8406d80c900de252418d8f8f032e07d421583db07da0e947b28c8120010cce2f085db08f907d609c87ed1f1e040428d852d066e0d2c0268333032e01bc1ed83ed03ea02e42008e0f1ed907d6038806f00ca0fd47e581f51ec10fd60cb810100e201bc0788e0f1eba0fd47b64337832e01c40378fd11fd2402c12e80f1080249b2199c0db00560f4a18dc08d072a35c43f689490272091c080807100de019418d833307f60d3c19b8fd11f5e3fa47ff825d032e03c4a054337820201c40378065009a0cdc7d28fa91f5a09740d18e9705764a3c36392f10cfe40340df8fa726623e8a19bc04d020201c40378065032e0cdc7f38fcb1d2e0aec13486c7251e19fc80680e9037e3f6c7b093311f7d0cde080807100de0cdc7e7825f1b350cde0808f66866701bc3f7431b811a) (ReplayFast.packedGroup 6 0x2ea458347b1885e1ec25b5cb3d0afe2daa698c021006e0e2a683c36119f9341668384ef09ce3412683cd0709d634c284cc60721314b1666a84ef19c53c1e1e28f069aab18ec6aa4f279e4e1c5c15785d10b963c2a5afcb5f0b42168c5a04b5f9a3616a45af52c3959615fc55248078f2201940ad8806a5034a0450052bf8906121c24589f8a543151c0f3529b80be063a948c505004602b41c29006a50312142448cf0a4e334f42468ce8a4d730a42408c08a4a70a8c30882bea49313b42748d48997332e465752358c1e2f327accf59173e2f0c2408bb29eb348d47ac848d172948d65cc8487176132e62468c92982b30542438c02942f13b42748cb89403288c5008481142d3e462748f90a4671834308860f185d2ea62d48ba8a3c3180c8f04f278f923c9a918c4ef09ce3032803d00707ed482e08e92530371481e1c091ff86a20f4a696c60d27452dbe5fb93c096972dbc2d085a316952dbe5b785a91a594776248848d23b347a450151d78c0613bc7af51bd892212348f489fea33346642d085a3169146665b685a91a5512ce2818127096611b28b1c5030866458a7b6c1151ed9464e7e98309280545be0b384ce9f3b3e7437f4d558c7218f46aa504b8c22412a86bc63d21ad45b62a1855e9a970d441eb45c79a96171c2e893a29a2713bc2738d12a2d7169c5a3516789361bb28b2c1db147d458e24d8464a2a319bc2dc8573229f09c42e24d159a2a13ac2738d1c9a2b35242778d14a2970b941a0513d984232ec1848d56968f076c5a34f7b83b6291a6a5c5fd1ef5345e6a584e709de345a89dcc2509ce306a89cc5fd1e15352e68f84eb1a95447e88f8ca309d632e288fc4e709de328288dc581151d3dee825868b0b963dea694c60d0c1e34a285cd0b91ca9446630f852694531274514430581e20c12883d17b0f69440e031805f08d52d1e3018b46a1ff16b4832924925d943e669a84eb1a1d43d620383d4969b2d342738b4ea1e3169c3c74799a72e1e62876c1db146943ae3c1874ea1cf16941b39090a183101c86050e189d213c468b50df80c60e3a86dc60f209543662d686130ccd435e2179090976f13a42768bb69a2313a427884ed1a21434e27484ed1a95431e08c8f64a183107c1ea50bf8bd617d42b74455a6de11523cec79d0e9d42f6010872e8c2f15cc2a5872e888f18ec30085950f4a1e9c8e787af0f6e111c15845d98546185c2ec50bb8ac215741c2917ea1734e6c15a50b78c72183482550b58c420b42857c5372157075c2ae47cf89521f3a852d1ff0b8942862fa91c6a133188c9ae50918c024cea844c1db210b40648bb506197a616b45e54b91a0c22e42841c35920a94206241904a9ec3076c3b0c2a3055d0f961b385a10c021f443458f610ec21e541f282350fd93f967f2864aa0fb1edc3d39064a0eb075ca1f507183b60ad2299c59f0a650d6601b802306b1419629e85ad0b292c062d185a1160134862e2827116c703f41504b47a466192a5a1cb430b4e16945a34b4396c616a469045338b4616845a1435986b20d4429942b3a7360aca831c4831ecb4ee47b250618b5a2e2a82fc5a10b3e348a82ac40707a5414638a87170ed6192c2e78452a097180c7855045a462115281cca5d14c6297c2d692eca0330a8ca0650178a86405630f85f8a01f15fc5744f9b9f36477a806c09d087211942338351024600e2805c7951ca9401e20983d89e9314041c18f489e0b1c943068f04a00b0bec7c24fff88fe46625e3c5fd0bfe2f1a7fac3031e713fce0328946928b01944a24fef80ca246a7f6c3091e71250e03289429fd317f430188c09fcf00cc01a822b01c20f627d9c0dd01be3eca7f0d20f27253f6e0d483209fb303ec0434fd7806a008c0964d4d8b5a35327eac11905613bf62cf8efc9fa7185418486689fa304540b3818e9f9f0d641ec4fcba3ca379a7e4c603269d3f168ea8de69f7f476477d4fbd8ed61e627ddc40f04f63eca7dcc3d906b20d448e341d583aa071c2ae4fb3845600dc1ec4f078c1a120c78384c89f5f10fc01c4fada3ce19a27d4c37b27693d968ef87c10e1e19ac7b2444f8bae113a7d3c47f26e13e962a18fa09f4748c42294fa18c3215ba7ced1cf05693e6ea1687c0899310bc2644f99887e17e27c8c42f1f223bea7cac47f08f53e468eb844c9f1f10fc9004f8d887e044a7c5c02303d93e2601480d904553e1e14c82569f0b18149354f219e42479439647dd8fba477a2cec53d0b5a167279ccf3922ed3e0e83f90850cca420a7bdd1cf05613dbe2fe860117653db60eb82b49ed718ec8de4f69860e1f12452c065114933fe240848319fd3d9e22a936b056931fe032893498f331e42d68c7e9ec318ec2cf8f609ecb113c2eb82b09ec314ec8de4f5f8c723d763068f0a9eb70b8478e4f598902120c5cf49dd890612144ee4f319bfa3b5a776c25b27913b0e30a92909c1703a47054eb981da4a0274fc1a51d850d1613483448fdb167c3f6473d812e1cf24b1c47f12c5029602380a49d2f01ac806452f875a14ba744c4e9270539b630493be9ccb100c97f44cd89ce1332433c26510cd1f7e07887de8fb70fec3ed47d3807a1f4a255c4fb09550e560d583948fd3486c3f444fd9bfa13f2731c677267d39562cf92e29ca30c243da4d8b89d242da0d8c06903611f2e07387ca8f6703d43d946c58122)))) (q (q (ReplayFast.packedGroup 6 0x2fee21d9462912f2d842848b58835f06bc91d8807880e481a399c40b085513f6156803883ab102421541af83aa156412481e3014e02bc17f805d012e181c3998377035e13f421c41af9dda140c02e8df5012e47a4174862d035e520c23380d701b611ec0bd833c835f47a4174850303ae01746fa809708fe1184403946309fa10ac205803901c2037c1fc8f8f040e0c847fd8ffd1f0652148658897035e429c8848ff121ba02545fd4ffd94c63ff4a304bfb80d2069409d8bfaa1970c241868a7a908b019442250b384fe081a7fed08515f5201e316809708e217e49f1880700711cce30382ff03aa0924776824303c6029c05791bb0e653bb633a91a30b8a482404147338e6612ec215840908f53b7e76f89f50922338a76fc48b090627e25f1c60d27a11cce09c91c303ae0d6c6fa842b01c2037c1fc840b0812081c19094632402483c170873317c6308476f8eed0cca44c48848ff1224a070c0778db69ddb44dc8ae90cb222a455c7fe80950342222a76fd11322b644ac8b091351dda45525f1d12922b244cc8a991111dda457a399c2e108fe3b7c9388733290a225c0d7809517c619948848ff1199a429a5f1d0cb225a44548a48be321651cce889915b225645842b3826b0e6519b6208833d01ba16ea333c6670cda184c644830719950c6e306831aa28f13b439685a1235d33360358bfa995732ac6668cd298f7151c2ae41d585fe37d4303914703aa468c5fcc2e90c59075663d850305fe181c0ea93050b85075605780a705fe093c0ea948c940331141868bf8891f4a04500848f1a75523671d822aa91705cc0c54cab99a6311c6558cc719a217f431f84ef0b423c2a17bc3070e224c0c17b5147a3d231ee02e80af17230e2c2a2855c971b2e445c64c7998f231ea79acf3518bd42c664585ad1911343e27684ef1a1d342e2d08d0a9ff742c488991351ff6451c7be90e4a9132a2c4d88491150526364b789a509062632a43c623087e0ab42fc547b8cd251ec333548594de142453854838a0610e401c812308cd52062408c52a8ff121c2418c4c970b34145c28cc4a8e72a6c2bf8a8ea4e32bec9619175066e2b728bac76d0ed61c5c3e3917514c5261e8ef898725853086a398c2124e151f640582d2a8f351e4635547b9fa60c1c5ef850917b951e6630836118a54e5e63e8c730a124e5aa3bcbb31e4231aaa3acc8f1e422f4a935d26b182d32e665c8c9b196a12046624cb99972121c2418c96a8e7340c6a284811ac53086243848319e52e166108b84a8e30c1c179489380da224a61cc06102592fbe61c830d17dd51be184830717cd51b66358c7318c231f49cf8c52984332ec2848cc4982330846088c1718124e7c614546b860e23d2a34c10b021a17e2a33c503032151969078186a8c713e426e54619866302c2bf8c2ea8bf1cb41838fca986f30d461d8c37273e30e25f4c76117d15036a068fd2a8bb4d4492184f907a12e166548cbb196a4e7c64d4b81970e2dfc5c28b81170614249cf4ccd8c1e33328d1c4ff2345516e22084dea1f3029c12950e1a1c243e25cecb3d092647a44e949db973a124c4ed54599a02124c8f48a2c93bf2e8424991e913bd361e3088d86a8af10b43dc54558c3e15c2441c0651105514e17482d08b2b14ec2ca545184e60c8aa27c3090655337e1b38cdea89b0b7c317544b83b628ea9b5d36b066d51263f18fd2a88f13fc9214cdf86ca337aa1ec50308cd412e33b83429cab0a8ca1e904a8567076c1598e54a88b14248a55443a77e11f2a20c677053e0d1aa1ec47f287a119a68dc4eb1a3550f608a91e0a877187c2fc84cb8a92132aa1cc48b137950662d39418a29719dc3df917b240a0c048a547dd8c1a1f727ffc4ed1589361e0ed85a70bfe361c21681db0c220a8c15787130e2e1e5c3e485571ffe477a8b8d1711ca950662ff81db0d161e563ca91cf056a0abc08a85d5283211aaa1ac49923611ebe15186150f5d50ce2d3859f16d9441e28491070ec53ef61b387ed1f7a0cdaa18c57b15c1114e9b58452a85f19bca1043e58c760f926c3c2a31b0d434e8698d3c815b02b41ae4fd585463f52524c1db149134d627684e71a6950b60b3818aa853126c8d85277a4ee1c42a13c5390f71508e16d862ea843186c24d91d287cb0f141f2444f890a046434591e10ece113aa0ec4ed02323f92a0cc35b0aad504e2768b4ca8233944a06d1e70ec13e7629d8596847b076c7ce823c975f13b42738baea81747bca01d29305614e5e9cb87b0a7374e6c2ab49dba3d2276a9fdc3c507c52d0e0d989ce897312e48fb45338a662d0a9fcc18b27ef06349f5c05902594f9e08c8f66a7ab09fc9ea53e5823211529edd1c700c6079a9e8d1df22fa19a2247c48f19cd4f2e06f842aa79317f47af53c18cde12fa9dfc40d07a94ede21e85f8a74349443a4539f86c212048f58336a72f1de43b38336a70701740c7538189f2490a9b7c3612121487e9d791c68513018c90f838a850f0a24143867ca6bb07142ba53518a0a490a5d1c4ef09da2e8a9a7c6390c7635b299fc78f0fc219b299dc43b0bf14ce620683d2a5ff046474452f1848e4bae13f8204a5c70a8c8f051c98916431a688c5ab0a0e507a682cd111a09342e21783c5175312041b0844d07c61d7c3b44b51a392477a583cb070b5216845a84b079a16168c59f4b019602) (ReplayFast.packedGroup 6 0x1382835c35907a51ece07087b29c77195428184ff0a0a38ec7cb8fb5a76a0a24a1f4f978e663dfe9eb85c49dcb4664635947921ae31ca74bd2c30906121c5544e459eaa4b0c3e087bf0cd645ec19b8fd314dd37be06e8dee9c771b9427f85051ad524ee49d92ce9ad703f472247b3819e0a82372c1af0c0e0bf433b86e509fe468c0c681910f6620949bc46e58cee0bf40d786070dca140c32f8e3b0cee140c3d941f1880e0d641ec408983e20224118869e8f67181c17e865f0bda2d4c6b5855e8dcb19dc17e81af0c0e1ecc372865f1ad638ee14d927d068535b60e382289ad70bf40c6819128de1eea685c5f503924f6a372c7b30cee0bf40d78d0b0536078c37282529aaf033471d4d538352483a685c5050f66307c68592d9024a079c01b85470716471a6a4c2151e41342e27c85050f6606bc0c38c75983e31b69078c6381964f2a60fc0331dc930363068f550f7e45ec39a866896b3018c8e347b38cee0bf40d786070f66197c2f6855f16a737f40c68191013251bc084882500c2020c59dc351007106ee6a281bb1ac51ece0d78b3b287e4f5c28284f90cee15742b087330a8a470c14b838b0f6616ea59dc1af0cee141427c855d0ac217142a291c301fa10ac1c587b381be0184a3245b38b6641cc7bf814120d51abe14d82568b6716cc7cb8147213516ce09d813d1f690a3e60685a1183d06ee6b68d031a5e342c6ab41af835e19dc17e8df50c0e0a3c281865f0bda19040dd855f2356017487a80830b66198c17e83350d6a1bec12786af25cd16ce73187b3016106ee0d786770c0e0bf414785030cbe37d459d85b316a637d40d786770c0e0bf4281865f0cc2146c998869f01260c9c19a8b570d6a1a2441492cd00d6070c90d817b024e0b9496582b7062e4b9c0dd86e10dba4b843a981ff07f24db25a9c05b0cee398c1a381e7038a48e405e4b3b835e19dc30382fd051e140c32f8df50c5a16cc19a86b50c8217942f792e7101611f22d9c6770c0e0bf4281865f2472020a188d19906221424a368ad90b96184c98d8d6a851f06bc2d9828f0a0a158402e8b90912f19dc14d824f0dcb1eac1a1431196922d645a9889716750a3ea1f867705fa0c9c6fa80970c0e197c2f68dfd0c5a198c2af923b01060cd435a8661259a318c0c582f1032a18dc0828c6d0a3606ec36f86e5250649bc0b782190df608b4053824f051e389c99983108df707c437d4c6d8bca17bca0d847898c748ec041926528de470c05782290df516ce0d782fd1bea181c2d984ff234631b490c421d8b2208722d9c05b035e19dc6fa85b318da14141c5803718c6079a636c67722b6321a2d9c1af0cee0bf46fa86070b66061432f85ef0bca18b463684bb08f131b62f285ef02ae11e22d9c1af0cee37d42d985051aa6318e053829b0e652fd6387866b17ea1cb48958bb517420d845d64bf598da31d462a8bf518c51c1669d8d1d178633c46a48c7d06c24dac39645b3a662016c33b82fd064e181c32f86410d6e18b434f85b3009a51fc0f3822d015e0a6c87a86b501061afc12d8b57069a1a240c592cd24ca0a3c07f8e970e0951fe17e818b28df00dc0198641241e499406f93e3a45a020a89ec35707a1354e02d924097772eec5ac8c732266354a60acc15091a457a608cb851a0a44f41848c290a12304259dd39f16751a4e34982ae9edf180c7b753d1883e4902982c785233e481e13e820692370a042dd48839236220a7fec11f02253106620857f18692c7e7fe8b1ea35f05cc08941afa40e016c8d781af03ce47062a391c6a2ab45545a94c338c2a47025efcc8f060630ca548c5a915212f760d6851901c20c825edc30706591ec6184866517ba2f6c3d88bdea5031f043878a630e5a2a328d7c1af0c0e0bfc8d791a3243317b48e35011874a40428d7c0af235e029c904c5e70be6075423e5207835e1582220c4f9088146be0d791c6888311040bb91af23674ce427151af89f2518c26f83d302ee46ca8bac545238d308e3b08c23238145860ba84dea0c31cb48308bcea2bf2ffc6018483181145767fe8a368e671ccc2e246978c1a1a5c7aa5137952e142454a41af80ba37d404b8607035e50fc89b84ff0cea321c17f80a703c60924126915b0b8a37f494283770b7200e407181232915456e91d80970c0e0bfc05780a70486092412691c30b8a37f435f80830d3e499435a80951c4e4fe417892cd04b61ae431b86d302720fec5955155996a31ac6a18bb322670854a2f4bef8c1a3d543df917b0cd20c0416a913317dd454e8ba844c940351bc5005137990e06bc30f8543015e029c2b785b7085506be0d7822d190d44d61838bd697df18348ef831b0f821efc283866b22f62fec3348bef066e2a52899c60d23be0c6c3df850722f62feca3d512d8e5a293a67ecce91a0233f46798ba109da18ec2d190db1a0544ae5da83371779432e865937f14cd33fe21a946299f7120467f921919f531fe65c830718fe520463e50d3a8fe2b1c2468c4a9a6b42442d18af698ff32d41838c6a928734d4869493b819a032c190491b98fe3fcc7f48065123623d44a0893b128613b4894c307243106be0d78c869ffb3ff452351258c463e627fec57f14852dae5b58b709ff717f49198f0a89fb0aac27e4c8780ba321a7c1cb3b16c212045a94eed8c4611e258ccb190b5a2c6a5cecb9d16e1)) (q (ReplayFast.packedGroup 6 0xa0e0f886e50c0e0a0c9da943f06b60e041c381d7183e342c0f38029005e130c333c641086a4462261c63909862a7c5dd8d1515fa2dbc336866695fb46645848b6d16922c7464083c51c0d130e31c85fd1eaa18343e0870f09862bf4589872d1602296452b84e71e152c4e2fe8b051e162c0e5818c6f09d63162582c5a90b46317a581c4e709de315a57ecf550f7e45ec3e0870f15fa0c1c3969205160a14245814afd96362c4c57e8b150b42475a261cf550f8217f431c911f09862a443c7428383e238ec0d7828307020fdc04e8359200e10d42358f49024621145c2d1c100710a0e372828316d7291c54f8ae50cda2a2a58fcd15171a2a2a57fc35907ad0a0e14181f10dca3d543df917b15fe457458f908319fe141c18d9205060e17f431c8bce963f38ec14181f10dca2bfc21a846b022a3d543e087a316d60f0458f4b6b9eaa1f0438791ab19fd2bfe7aa87bf22f61f04387915d15fe2f2c2b0830703ae2e1257fc5fd223e2daa141c63903e21b941ad8aff148e466454f8bdd05062b94336cb8d09de2b02141cc7d16f63184336860309de0f043c7828319fd2f7631c8d1516de2e365308603054a2cea5b7cc8b18fa318463983c50cd92bfe0f8838706ee18e43728e3b0bfa3d543df917b108a2bfc5b79369086a33fc271850702ee0c6c90280390a8e2e34183915d179f3cd463c85a909de3d725c6c31b1eaa1f043878b8d188242ac3964b6f9eaa1f2439d87bf22f61f04391870f16de45745e58307065640e4396822f1bcd2f2e543857f14f92ea632b8d6b1f2d2e16396903896df17f488f8a3516d72a447af4aff900e07c2336cb7b18c2180c2d484ef16dd130e3e0870f15fd111e1078de68623187c7cc42838a0e47e20f8c28315f607c4141934f0dca25140d78607088e4ed4a1f835b070a075c60f8d0b03ce455401784c30cda0c42261cb1d16c22ca458483070f8a13b42618f66888f07c4141934f0dca38ec0d78a4716d615841fb81d70782111a5b5d34f1ede0d6c5728a9f159e13b469a85d71675111e7b79155088e199c2768b6b16f62f2c8948bce96d72bdc2d192130d161e848e790650e5a322259dca8b15ee1c1618393548ccf31f45e191331ac1111e6678b8f199631142d182a50c2614f42d68446862345549248d35085e2eec65d41f185062bec141934f0dca46647b78b190d16473c3c787e11f6a07c48dd8b3b0ac2075c18894630a0e199c83090b086232c647b78b851dca2eec382830706212cee3728fb51c7606bc144855d0a8a0e2c0308d6b1f2e195c0c84b19963234ec2778d0c963313b42788d1c961f411c87d823121ed130e0b384c2961713b45d483e30b9e2fda537d12326ea43ca4c3cf2114c123666878d3d09e2347a441c09d16750a0e71d81af0c0e0a0c7f988d9276a50fc7da835b070a075c60f8d0b1106261c585842d087629ba585c1e7005e307c88c4a6f9286454c56849878ca24a1c0414883a87e3ed49da838503ce00bc6858c1f1fe6220a46cc28316d507c60f883592672261a141c6e505064ed4a1f85431f6a0e1468581e7038a2364a2a85ab06b6187c5f748d9a87e3ed49da838503ce00bc0148d0b183e220e30381f10cdb190498842838dca3d543df917b0c1a2c2c71d81af110619b446c850706361c442d583010b8a195c2048a6f161e10841fb8385163235b40f3802f038a0a0c071817503192c661fb83750aba17cc271934d02ee42ea587d1bb18c62c646554a6f813a0d6499c839507d2063c2b091c700be307c8bf48d98cda2fec585866d130e38ec8ad88d90dca220c7aa87c10f460f041ac83cf163e42ec6b6843b240229bc2d5842119f929be7aa87bf22f62f8c7e9937e930f46ec84194628cdb183458586e51c7606bc0f88987082629bc5ee85190356020c3364a6f9c7606bc58581f10c1a261c1fb835b0dca3d5420992910f7e45ec7cf855d183e342c0f381c514de16ac48d831b161e44da537d2c31eaa1f0433585c50cae29bc9008623085a0b542288d53272529be7aa87c10cd64b0c19b8723031a059c54087bd14dd19b6336818d0cae17124c3cb0b1c7606bc7cb8d050cae318c4c38561238e307c2a3920f2536079a4c3c35b23863f844c3507389da2b4267ec8d908763d049008175063a213c14180e297d30c1c17a4bd18d6a020c37d8662961f0b4ca3d4aff961e1cb457f4bcd818e034c1504b0b99fa4cc45b586e519fa38ec0d78b0b01fa0a8413880d312760fdc1c2837511064b3c1428f550f921cec195944f060e41cc5324b0ba6da2c2c8ef8b7d8c1e2bd2585c6e526da0f0467e893b0f821c3c3d1936b03ae4c8c6858b0b0e5a0b4c5f44b0b96fa2f345e88b0b0a7a0854849536d8dca4b3c67e893b050a3d543e4873b26d64c8c685944f06560c1c1698a64a6d70fa42b052cf99fa4b3c998d3b5287e150c1c281e7038a4c6e2e09454a62310ec88c52cf8dca51ca58fcc41163e2a7454d82150b3944b68968c40a597181c2e14cfd8dca35aa58cc18d0322042408a920f28c6141c58c8b6b96d633f42bf8af4963318e47aa860d06361efc961917b0e220c1c79a8b1918f216a47a552198a0e2fea655ccab1eaa1f04387818d0322042408a920f28c646ae283831b171a35ec620515b82ee516a895c26f044d426e21d93bca0e713f416944e18cbe4c440c6433d867a) (q (ReplayFast.packedGroup 6 0x1bac30389628377181c0d7802905fe276c30781bb04ae094c0e389ea93b706ec27f83cb8caa3e5a0ddc35300520bfc11686e5035e181c14a8a6f13be15840f281e30dd64c8c30791c70bea15144a2813913b61e140dd934d088200e20ddcb19079606ea4efca6f06a604e4014822d0dca06bc27284f909fe2c7c37581bb238e0f2c2fa81e313be4c1258fc56114df0d4c4a2802905fe181c8e18a6f03ca078c3759323110602f42e1835300520bfc3038a6f26461bac4a281e32386079444180bd23462c6437291bb053a04e411681af09f206ec0ea920107970b8418e8c1107952bfe5ef8cd28f630bfc529435386a600a417f81af14de07940f18aff04a6026c7c4822b01c21ec459091c70be617d42a28fcf007205dc7fe47b186a629bc01481e3035e0bfc57f82530456033417682791f124ccc04d841f03ca075c2828139045a1b941ad83750072047c21f818f0dfa0b340b381770f620f2a57fc3530a0a00a417f860715fe2c6e8e385ed0b852bfe0d786e500520d4c5378607083e4c8c3758963852a141417f89630c5a170a3d8ce972466477c3e0870f225a1ddc9388e45060e1ec24b1c9db0bee1bf2307c67523463a9c0c684e10c82047c6a9855981be0f54041435386a600a417f81af0c0e156433a84a30a6a144c2704559835e1b94014835305fe294c0f181e503ae04e41168559238e17d42f385451636094c14a86eb2646276c168831d0796183c9a6844100723fcc7f7806528d5183e682860f15fe258a4edc2e113b6063258dc22b019a48222acc1af00520d4c17f8a5303c6181c2ac923713d6094c3759323017a170a37ec2e10c4611e4a0d819086a70d4c37284ff09f2139401482ff045a06bc53781d703c6183c4b189f1053a1bac09c91bb0dfa0c741e58aff86124dfa537c02905fe06bc529cc7b08610f2e82983cb1fe1183e6108bf50f82477c694860f24e2341c96149f184a627ae6ab822a86a71b940d7802905fe0d4c2af82e1238e277e27f86550be617d47768f9702ae0a54991818713b73f6c169496399722e047aa87c10e1e1cb461e8c3b0a1230da2afc25504ae157c14a85470455166631193b686a71b9417084ff0caa00a42cc83531f2e0a7437ec1d52401166601482ff035e0e2c01081e50863095412b8295045507c609384af0a6a061c26b8466805310c49da81f1287e018c71d81af0c0e307c0f38d0b005200bc59d8b53163507c621893b5287e150c0f886e500c6075c14481e7038a107c610859922aa2ac42408ae48b333d6465c8c2128aa183486985ab08e70c1c7d6872c886310c420f847315f610c433a81f108fe38ec14186e50b3211ce218841f0dca07c437e8473035e38ec23f84310c0e258c328940f13b651644ef8b9d1fe611fc1bb8387243a27c417489eb042a294c2a385590452520c5e68a6e94a7486c08a8d7b0e1a4b5c8b994610aba342c73649eb98aa124c4f549f1824e05724edcc9d092647a44f846fd8862107c21881f108fe38ec0d7860708e6258c4ed8435245649340be837723661bf24edc6e51c7607c423f843108e619d457f94731796106429a83070cea141c90287e10fce1c3c39d832b050a171448d921b23d204541748d7b2286276c52b83c514a508ee10a823a962b141c29a4963a3462d4c2f7926088e710c433a81f108fe38ec1418963086207c423f81af238e46ec2b085e70a8e307c0f3805f08e6144ca324afd8a1e3d024b1c28903e211fc4b192c30916121c4da4963a43a05740308b90900f13a42758c9e886310c40f8847f1c76201c71d81f10862258c5588ae509022b3a4b1c47f1d2e201e1c08e74886307c42188c2115f6477457344318dca07c423f8e3b15fa201c9268cb91d2e3e0c2188ae4900f1b944038b6a88633d647b78b1918fe10c467d8c6a900f2bf437281f108fe38ec74b9369086a48ac1bb8387024e201c67f84e30a0e059c58a847f0bce151c4b19482962b11fc91581270c1a15740eb8b1522ba52247b482f7042a276a58aca97091a12444f64afd8dca07c423f8e3b162a39d457e4b15962a1b945d44b158dca07c471d81af15fa0e1c1bb847f031a026458a85f30bce151c2339483024e258a58acc750ab92bf665c8e97163e291a0f8c1f1083e2bf4a1f93b500c6181c0f88e3b035e0a2460f81e71a1600a40178b151677194458d45858b0a3eac7558f76963710cc88c4b1596a6468a57ec1f1083e07c457e866d1696420c57d8e951586298c58a84eb15b92c5686d8af48b3346642cc8a4695fb1b940f8908315fa46645238e950b312c4e9e285968b331664545830715822bcc57b8adb078a43fa2ccc639199e2e3c6658c45195232ec10a86030b5a0f14275859895fb1b940f886751eaa1f2439d8afd28e510c61528acf158213c459d40898d6a02242184afd97960c1c5f187c30655199e1528be8898708bc195435989460a0e287853483e307c41ac93b505063fcca1f81d7070e0e043038c1f1a16079c017866715f62d2c2fe8d171e4e298a1acc2831fe607c471d81af15fa130c1fb809d06b2401c21a846b1e92048c5c244c395f62d2c261843508d6471c2b0812b25412bf614181f11fe638ec57d838116960e1c1bb8607098619049b48435100e138c0bb80390a8e15740eb81cb0c164a048ef466d8c7e18ec64644c38bfa355468b8b7d1e15) (ReplayFast.packedGroup 6 0x11ec4a2899b093223fa197c61b12510196015802700361894197850700ca16244028fef0c4611ec24c82e3025a1e422c4c02b00ca0cbc28389491fdd0196197885300ca1624305880f0a0e233c4a488de901f3de4407460b8c46182c42991df0f921cec312802b00e204e40d991ef05c6435441990968b1313e430588531136477c3e0872300ca0cbc28385e909be059c46381b311a6162446a894911e9235618187e88b13162441148d38a0e019431188d312921fea463c85300ca231c27684ef11c6188c46a88d71c4a234a471c32f10a6231c27680650a0e3fb423d8947093225ba467c949128d231e305885323be4df43e3489b865e18940158623114a226c46348cb85524f0a44dc89b0a0e214c06c80d706120c8c4a487f905c606cc86e432f8056188c19788cf125a1f7418688f0865f188c06c80d70056238c191860b23be1efc8bd832f122e23ac18388ca922f39441818916865f477c3e4873b0f7e1c64032813900de1f744a388eb118e129c15182c120064e8c080832d065e3592471c62310a600ac47180650c4a01c4013801b05c64fbc3c8812d0c3e24d40d993ff124a12642b49110926b439423890e291c7238c01588050fba0c2431187fa91c71894015862305c6238c3c8882291c7045430591df0f821c3c4638d7b122d22462818f2c903f0c043ee47e9854a0bd206dc503239900ae30d881f0056230430d862311ce0a8c42989a50c72036c06b89450932389423d87e912b2146408a84ef17ee0df44c885a523c100ae40f861b0c3e188c2f4885301b6035c49a80650056267447189410c721264712847b12aa14642778bf709ea0df44c785a51ca900ae2f486230c3e186c40f893500ca182c44888d3054600ac49b908b0a020454232847f274524de40f861b0c46187c49a88911f01237e28489368057224430d88df0056006c49fc0290719237e03283810af624fa448c8530c46036c06b84991c4a11ec28c8bf706fa237c448857b12a5224627a85db0bd237f4277857b132a18e472a85a922d2224246fc57b11bd24d642980db01ae231c45e8935093a11ec28c8bf7116f22941be857b116d24d644d87f91c6a229424c847b0a0e0bf48a5481f81b6035c40f847b12d2146240fc61f0c46186c40f899b11ff23044b58027003625142538821025a046447389a501b2035c0388911064a35ec186870d20f2421c8bd856b25d9207e416885308fe188c032881f11a6235c25384ed218e1fea40fc60b08fe214c8ef87c100ca186c7f4861f0c460a8c40f82fd12d223fc31e895d094e24d4014842f284e24fa4aec7c10cd651144b792ff104523fe305847f23be1f04387806512ba24dc253880f023235ec47f496985fa176c6fe84f91e99207e23f91df0f821c3c03289691282129c7ea881e98bf17d42f382d0865f03bc076832e98b30aa418182be98af19dc14d85c48e6b19dc14d873498830df49da4c3d83a608aa4f2c13b13c92c860578b208b2b167c2ca4c3b8b3e3e7239ec1ad0e79029607580a4986f19c493a4c1581d235fa57ec4f315f9304627c915a8cdb18e43364bf789ea49325e3c603178d18c630e867105b618c20fac60303e925b631d896c827f04fc6384b3984da2ce25fac069251d2fbe0ca91ec965702445954be58ad62f940464bdf883e0f4a5eec05523e92f3e2ff90f0979718048224bbb85320a4c0714ba989d61a2a5cec053010918c625b8630972301841c547d7895e1f5a5c6c4af0a692e16a018bda970314243da4b7d814e3e1a1fbc097013a0fda297c52f202240225b7c4fd22490b2616485f896db026404b818696d717dc8cf4b3b854a0c1c3494b1f8b6e091a58dc27f0b8929be2f485eb0225294e07980b093e315141bb91c6900f201c65084f1195927ae27484f1129d277e5c88560902f13a486b4809902e12342488808902f205c249893c93b717d42f382ce930f0bf47534963835a0c8237ed2c509da13c466c455f880e10aa0ddc6210ae906be60a926a8053211401481af05fe1bf42af81e3037639e40f28503087211ac091917500711e2609394668dfb00a417f81bb1cf2211401481af05fe140c1bb86e5070e00e409181908dcb151c0f1855c86a74ca43078570837700a417f81af037650fc2a181e306a6094c307932928a9183e2dc822a86a706ec9da8353005206bc303850505fe2d4c2e14353805206eca1f81e50dca181c8dd835305fe2cb4174862d234612ec9c8435383764ed4014943f2376078c17f86e5035e181c1a9860f13d6094c37586fd0c5a4b2a1a9c1bb0a8600a4a1f81e305fe06bc27f89f120f64c642e08788837700a417f81af03760d4c282896286a706ec01482ff035e0d4c4b1ca530f6306440c6810925b10d4e37281bb05d200a40d784f909fe12ec3d881e5165a258c1a989871d2e123a4c3d15920b23fe48a683dd07662a8a1a9c3d707aa00d496c835292c71ec40f182ff238630e41a989f1053a10aa1a9c0df28c906ee0dd841f035e00a41a9894503761ec40f181e50a0a0bfc4b18253013608ac07089871642471c2a28fcf007205dc08f818e930f00a40d782ff12c6094c1a9894503761ec40f1822b01c2037404d820f03ca075c282835b06ea00e408f818f02ce05dca3a94770a323e544c3939692c700a40dd850505fe181c58d81bb035e1b9401487b12646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x961c78037113500760f78025121615fc0f5822d003a00bc4f54025870215fc11681eb03de0074017802513d6249a012c3810afe00941fb80d301a2027404d809910da168c10a887706420c1c89790c5098213143ea457f804a07ac0f7838107ee18f425e862510da21944158843287e075c43b88310c1a20f4183945f0e5a1c348bd802905fe4d04334841d129e162c68743819cd207ac0f7801d005e079ca1f886483df009443683f70afe211c20e8849078a16841c087f70c7a17f490987a120ca21da0f5c803105607ac1c083f710be1fdc40188090c7a007404d802f1062076c0f7884310da2074655883c903b0b5c5a3883683d720c4012885f013621b406380d310060c9c150802f003a07ac4158581108e0fdc04e809703b62c3c1e2841d10911fde25e8097013213a427387f7024e061a3fbc7f7129520262cf85a71129200e00e802f03da33f22e3c54f230d0fde43e88508703025c04c818719a60fdc2e380250c4a17f404e802d003a026c4598ccb1cf604b431e887905fa228445f9357042a1edc3d3880311760e0445483c505d2449a401c8bf004a160447488a7083a22a23fed17723aa45ca2e3cccf1166341c273841f11690fde1fb85c7199e1074211894e8fef107c4b245c787ee025c04c85c70fee336449c47f789d6139c499841f1279171e1fb80250c4a00c4016801d0b022db40968cd30b8e253c2198497127e49822e3c41f0702260c273897687ef2e1404b8099030e332c08a87fd07ee1fdc40182a523c2169c4b0838110390fde01283f70ffa025c04c8187022a332c24884930b8e2024481888f083a0a944ab91e08b8f1ff420f842312c23f2447c43f7812e02640c38b850b8e0e04012811519960fda2e3c025012e02640c38ccb022a171c48382a51a5a26622e3c581110a169c2e34885804a221420e83f792c2171a1c0c50107020fda4a7c97512a2139c4a7497589d613bc4ba4d0f8bfa4e3441e4d07916613ac4544cfd812e026c70c49eb83ce50fa4b0c9571c1e28e24a5c9eb12c213ac4a54cfb85d20b3a49ac9351ca133660c38cd3a6d200b400e812c999f4da45c2c02d003a04b45b6488986fa367a19ec64101aa034404e8099067921ce01e8587128a1e7c3524857827a41fa3ddc2a51709009643980250c3a496c41e863f0c3a00b400e82db1062180c1528b6d022a04b41589369125a39e438b885110ae195c17f84e723a620ac32587bb0b4e217a012cccf16da045441b8843004a034406a80c701a6222441882a305621c348bd871910ee3f4c8e285ab0ace15cc4324ccfa7e225f23ddc097005a00740178099030e332c3dd812d08c21582665c2ff1cf51b6636c816e903317ac40c4cbba04215548164cab842a43ca650c5c10ae5327e12a82571f124952646cd131a36351a3e5d31f0f9502a632d809b012e094c0544c8b80c637441c74c89a2ca2b7a2eac5d5055d320613a8e4298ff181c02a81ed038e07a432d8df50dd6094a63dc7470edd31e632c865b1bea064263ad2b10c1531ce354900098e30fbc1c84a159a72124450a4a218906122c5104c23a8622b7a5f2c47f16dd2f462dc85c496df176c2f0847894a7188416a42f9854a085417c49a58c120bfc8f1435786ae13541ec499d8042372a4cdcb6f007126460338990932b19441278bd08c5718ac6e6499180d201b47c9498f838a3b82145c28b26f526362198eec92df182432084f50cbd25ae284941e92d304040cb920a92bb01445294959a7c60d440414955a43613ec24b806108c9254e18682a905e5251e8a08569221125160738078928309ec1154937a2e60c0c8f94935a8024eb2496c671095a474a494d02d204640bc20181bf06960e8c5f2492595da3dec53048899112038a48ec04100ed1c2637187088597082c10382cb039d245e082816e92230bf40c6428ba6e60a2a47fc03d00ed23d620391fe91d7007c47542f585520bd2478c093012240ea475c0350719239e09d902891c7096c1484047808e028a46fc0fb1d19235e02a91c703d923560e682770409234e029812c919f159c9ee86f30f3e160a463ceef0732230600888bd802e1bc245bc351267116c687585b0915709fc10548a581de448403c489b80c607ba42dc61f0a864ed4a1f837f241a15d2419c5490ae9208e32093808f0310341e8450d8a1a05bc9418780842f0c6410b482185f60a6c825481f8c2a308a406c25d1019203e30a91d10f69201682f8d670ff7169469547f9869a013c343407d80ce01f23c8c1a5104d1a4620093de8d07026c13b80e28c170fec1a783968b13147c0cd8eb88aa700fc3484521834a04da238c3bd01f614b40ea433189ea1a0a197c0ef00f10c8e276906281af42343f04065903e0b52015c61b10a6019406b8491090600ac191891d23d22012191c85300ca035c248848308fe179c311861f08f6141c1918331061239443f3873b08e20cbc290832c88e3229445e88ab0ff222dc259433191ae47a43fd432f861250443ea81d70aa6157442d4323931a47a441140d780ca11fc015885300de0cbc46080d70a3e06cc410815d134a045431188e71222394406cd1e71af5035e015832f134a1624283862311ce2444728940117b501960158065065e182c19880d901ae1624238862311ce2694191830905c24512305c0650a0e186c2c4c6230c3e) (ReplayFast.packedGroup 6 0x5b65008afe80fb145c03e416581da4b720a2c4fd233d01f627c916080a701f40298d8d00a60a6c0b2814517ca3a3a0b2c0531cf904c650380bf82322e9a029c07d068a182414d8053056e20f405f88d302aa2dba083c34b254902fe14d860500a60adc1708e01045a02fc6ee8e29182a1aac94a89e4817f0a6c02982b700fa20f414e805117ca21b4432825480a717045b7805300e201f42ef85db0bc6196c2f0829d052a0a6c2b7932310924ccc103820b012e00840de8255017e0b3c715847c817f05640ab8d851b6226446c98d9d1b02012c049810103621b1c33f834b069e36b43fc8db480a701f414d80531b3202fc5f28edc817f05147634053868a182414d822d017e014c5b78107028a38a475f813102aa234a0a2c60502b20ba2098c85f02b23802083c85102b23772029c07d0536210c6c28db10272065c09a86cf0ea217040298e651b8102fe2e080530492090403e829b017e0f0c6fa40bf817e176c2ef85750c0a364c6c28d9d1b8236c40df81970126100c2b58847119e2a6c57986f1084606d4a1840bf84c609ac77c407d826203b4083829b0c0a0b8403e82c7056e0ba409c887704821d5c029891d0d3602cc94581451cd602fc3b281351c45051670f81b117da37ec0bd8e4e8263041c14d860505c201f416382b705d204e443b82410eae010473b8e730eca4a2c34d888e80fb0a6c302810705c20adc17481390eae01040a2815700fa3a046f98e170346040409891b50d42223a03ec165020e181414d82e902da38b4132819901da1d5c0e080930bc6176c17082d500e204e443b8041045a014c48e869b0d3a01f497486e707f2219c0f086d91c2615540d58e311c821fe41fe8e3882db03b43ab829b0c0a041c17082e9056e04e40cb805327d224720b2c29b0c0a041c17082e9028a055c15b813910ee09043ab80411c4637fc73b81b101da077a0a2c29b0c0a041c17082b705d204e443b82410eae0104039815d02f6221443b80730c0a0a6c08382e90eae0b840ae817b056e04e411681c102ca03b40a241659d02385c0b28e46828b21dc03986050536041c174875705c205740bd82b7027201040a28e2d186239720a2c757038221dc03986050536041c174815d02f60b8415b8139045a051471e8e6702cb05943a541458eae070443b80730c0a0a6c08382e902ba05ec09c8041045a051470988670df23b4c0b6414583321d5c14d8605020e0b8415b82e9027201040a281dfa36a1a840b6c05300ed059636392c110cd041e43b8757068a182414d810727d6217c5f28878820f04e473e80ed0eae21dc1208eeb03820104142822d00ea1a6c34e92e902d61b9c0f081df112a059408a817b1cb2219c0ca85af06561cdc3878d7b0562041c0b6416580e6059444d85551e25226e3038609076e0e2244ac55507e63c4a447c05300f522167298e231cee03b4618487d832e04d243bc0530eae010414d822d10ee04e442880e717e2251243bc053053608b443b87d310a121de0298757052a0a6c11688370082196432d8605031a1f4c6e780ed00ee1a6c0598fdb1bbe06646ee82e102ae0adc6f581451b91214630282e91bb91fe602e86070c121fe23abc29505361d5c07680e71cde4bf46e747f986a231c23abc5c10bbe176c2b780530b82019c14a87f900e24c8c10393331d7600dc0de8e9b0eae3ab42b28aac8eaf170475d8267012608b420e841720aa1b6475881930b220ffc3ab47f980a617043fc884790a22ab23fcc5c10846107442886090bf62b2c52e8af115c22af4543863b228d088630386090042088236cc6070cb60a7479d9255012e4d6a1a2c605053621dc1a2811f05d1137e55284c589062aa21a2c4c510ee38a40848e59108e181c4848ea100660a5414d8e7d02820c841a244c5908e38a426281411cf9131606f88771c52042472c819d0c0e2424750884700ce03fc01a801f006619642f08295068a06b478f84df1cb2024432c86070cb618240c68241015e3bac1c883d103823c4c78c87f9098a1b621a2ce290bb6178c1678f0f040a3b1c0df834490f33c7414d860505d2014c43c813d1c5121e630389bf136a15541db8f1290ef21dc2f185e1235d21de14a8027005a176c2f08e4308f921b63028f5a90bf18141748e00908f0a7442f884690cb129c043485f803e021c1e1c5db0bc20f0a428c8510ace15a47a348519dc6159476a484785360a7400f82550272181c48480ff00660a546c9883d056e36142e08dc11b1a065c09886cd0ab6211c1038feb1b31211e2ef85db0add20f630282e11b490956944884280a70a6c02988470742177c2ed85e30cb617042b782551e6e0ea41d68f3d1b5a07bc6fa884905a109562ef85db0b8215bc14d8053108e0e84303865b0c12416c1c483f31092095404d85db0bc6178416a8e2b24010956303865b0c12095441e90de90934ccc9918254908f18141708f151e260eb490e8da480a70ecc302829b108e0b840298da4908f0ebc1d283a10bbe176c2f1865b1b623d0c2e0881d18fe37d42b782d126660952421c60505d2369241ec03700464d82029c3a1053a021c0298c78906f196432d8190906300541cb482b8a320cf4071481d82b2237a404c20705a9200e18491348fef293c8768a988aff2e646bd8c4c87ef1874a11438183661eea0f7c0f902b2022a0f5c0f90115)) (q (ReplayFast.packedGroup 6 0x40bc80d8027005a0024432827f0d1a204c1fc80e3073a03f407d901f0d36409c7ab80b317da050415b82229027059c432827f0d1a406c0ce809100d204d433e91b510262f52432ca6f217e15bc2f98112909309cc13c9027204a1fe4185483da036009c01680091c5603f4815870b0576408a40ec197203d1fbe92e87ee902700cc44d479d826a03fc01992790ddf0adc10446eb855a3e320e1c6d725c2070c0fbc2bb03ed02369f6808c82e305c41fd84bd07b240c2346c027005a00240728f508b0708ac812439d81f6407c7ab8141075a4dda09ac39d04b200cc102839d0b0640dc13681348b07102c1ce8259004e00b4019800901c608ac8128265205621b4432439da046098c8128259006608aa176c26b206e0024205884885170a040048e4c843b09d47a8414d81da053403b41fd84ce08720c9c193073907be40e9028832703ec204902f203e01bc004801d0752038c0c9902701e207bc41e827f04f640ac8119025065215a47f192e10e0e238a0f7c0fb205e40dc90e82ed0ddd064e037840901f6002400e80e3205e1c2c13a90230ad215cc55640c38ab61fba004d01f018640cc0c986cf2036050c004902310fa0a2c3ce40c38186409c0fe8f57077a07ba0c9c1fd1eae0024811921d108e07f47ab80c3204e1d440c986eb0f3e40b465d83af0b05064e0fe8f570012408c1d083b9205e40b42b4868c818707f47ab901f0012408c0c9825d01e2204c1d083b9205e40b42b4834b118e36cc06148478ad240ba409c1fd1eae032c90e82ed205a32ec2b08aab074a40ba1cec39d205107f60fe856d81da407a0fec1fd0012408c0c9902f0ad20eb4463826920560c4c145925726ed07f605c81fd206a100481741fd8012408c0c981ad0ad9030e0618009204615a420081fd206a06b480d879d857640aa2b6d02b2036204c80f428b832606a4145901a826b0ce48154009a03604d4004856d05d63d5a2b6d01b203e050c473839d903a40ca09ac0cb00420e74944884702690e7680f8f57203605042b6428ba5664b7a09ac15f0272406c09a82b7203e21f4363928308f604d416380dd03564acc145839b839a08aa145c1ab203a40ac7179024826b04d40d58186826b037410280cb00424a244a4808680130374103902f040a0adc2b18193019621ac00481351eae0eb414590350802406c3ce839c851706b480d828b203d04d69448de100aa45b465d89be80130374102901b056e081c2b18193026a1b3c8da87510d42211c7ab83ad00f600241cd486b81ba081c8178205056e158c0c990330752406c09a86cf236a1d44350839b0d1a0024816807b243a3d5a2b6cf570326071481080410ada40ac0d4901f20364acc0768c2c8adb407c180828b20350d5e201902e8627406c175c141203d0af60089025073e158c999428b85160af481b8f5701da40ac0c980df01ba019c6e38dc505d60adc98c9021008222ac10288d500ea158c2b690251da6073c81788511db61004818835720690bae7ab80ed205640bc1d688a926ee40d434d81ab01662fb480e428b9eae03b4815819301ba409c12f832904460adc6ca929e84473d5c815832904be03b44c29021051608b4117822320490af67ab80ed2056064c06e88a1057a40740d590350cca0c4c81382eb0fbe0adc38389851da64dec81043139eae03b415e901d0356228481a840506260adc98c902110d61e0e46a809320490c4e81590350cca10140768193253e1e0c59c8563264621d4435902085d703b419482eb062522a60768193075a1004449826d04be40dc453c5c1204d0af645081931eae0244817856508060af2450c0dd1eae02dc133826d04c240948159027039a06a480f901b203a05049939021008230c444dc2b70409225620b870a911f096c442c0fd204d16d600e88852056223c2da9024910b097c1368884911f096c1338885a04e40dc07e840b0e1521e646a90248f3b1d348da81348ddf40b41a5879c83ff068c03482bb001e4abc93c92e1002607fa007c00d001e1bba18ac563074240bc036831490ef09641388273204640ac0e182bb03fe49745ea486d90da03ec7ab486da05e039402083ad00f21a8c07e926f204e096c117828c90cf39348144865a0522d5c810485f8332097c3a9485181260994957484984ba098c813924b20490d561aa92ac83df07bc8144251a04a40848138251045e29023d6c27b081e0f4c01b822a8f3b15948168cbb074a4a943ce85828de342f404345b591aa0ce616390288617024c19c41bda04a4a8c80e401781f6005c1d082ec802f1fe413584030ad6005c3d685b50e0e03ec0378285118e0a440c9830b20561bc481a8409257a06f200bc56b08064aac9708399002e0232423c159205107e61f488f4837b409c8128263038615ac0fc92e10e0e06f481588438fbe407a0dec757037920f603780fb003a389a0dec5690126100c0de87f981e2407a3abc6f9203d1bc620286f10e97069480d46f18ace06f4049800f204a36dc13c822d044d06f612e806b0de248f40de81c3045a1bdc81246f9832e406a373c403206e389c21093c68db315ac1a58403073d16be8d487e889270bfc0538190891f123c76f92bf0926123450843458916124469b425595a20c1c53f424199620c1c63441e1985633241818c8483bf06c45f9830d187d06c6184830717c1) (q (ReplayFast.packedGroup 6 0x23ba016c02d204d01e663a8078805b005c7ab801d005a158c061902301fe4c8c0879021008240bc2b283ad206e01e4207869b016a40c2061c847005b00b4430802d00e23282016c02d018615cc00e80090e160fe48178407081216d48189035002e3d5c04a83ad0e9615b434240c3803a030c81180ff26464084087902f002e3d5c1d6804107f23b3a061c02d206e005c7ab826b018640bc2018007875a001a087c017018500b600e80090059005e07d8137002e40dc00e806f0012043c0169026821f408c00b9037003a01bc0048f51205e15a400b9037203e09ec14090252056043c7f14137802e40dc00e806f001209fc07d8f5082230154997410fa5c21c1c3ef4017802e15948174017a43a07bc8198111002e24a48104017a05e100c90e902d074a0d2c1cc874f0ab6043c088902301f601bc0048017204e04dc7f19024826f105c92a41118222218c087902f0806487481683a506960e643a880fb00da007480f80092666409413386f90d761fe444a9026822316ac00e806f001e15cc0888055038a00e409ac549048d04462d58573021e487407d806f001245b408884170d05044690e8cbb021e03ec00e8009112a0942087c1ef032611ea07fc0092489030e2b68f56816b1d1c305408d875a4a92016c0fd0439004680f8f57005a0044453402d803a0024640808c802300440048071005a408a046d01f1eae409c0088009011a408c05a902b01fe3c0415b901f06523d5c00880c107f200246e38dc50a32030c311843b203a4d2c0e786cd05720c3c2c140ff9eae00440a08222816b407c7ab808d016a408a061c39520620fec81740b58012004419c8324811b0044004802d8f9a3df415b83252055004613f828120463df4815400f806a40bc046901d001e0fe420083fb206a40c426c83d8801f023480e901b026a03fc013802d0012003c81a80b5002240dc313841101c61acc07d901f204e3d5c0a08d9a802340bc08790230ad6003c81a80b50022406c09a881d02e102d60879023205e406c09a8111016a070c81b856b03fe40ac13c90251fc61bcc3a893070db240c48cb902c816b03840879023001e40d4817901b01fe02d43fc9027107a09d41378137206e4094366856b0185070e0879023203604d407f828104f640ac81281a305764bda088c10f2046003c81a808d203a406c09a80ff09b240c404a8111038640dc140902b0346396a0e1c111011a4074007903509b240c425e810f204640bc80d81350ad607fc1e6902b0b2209e4812411181c2003c81a901b01fe02d43fc9027107a09d41378137206e409436387550385043e80f810f022209dc8128093026a09c481387f9203601a413e902b03464abc94a80ff003e49b409981391eae0c5459641c3811a407481784bd09b21f6c8184111821e09c481387f9203609f481581a304ee4094049879c821f003c81a80112036009c01680090812407c071819701f63d5c0a0800f206a023480e902f203604d407f926d112602541d39031205a13648cb4011804e00b400480e51c6d003e019800f2046004413e889b001e408c008827d2036069409a80ff021e49e404993292049043e019810e8023003c8118033038600443fc902704e2043e3778563040d00468158111205e03fc80d81c30a421b3c3a89295001e408c0d2808d203a043c0348135006649e44288011204a0e7c13b8563233e0832088d02f01fe406c0e185210d9e1d4494a800f204606940348135022249e442882bc8223023480e81111b8e37143fc902704e20b2c2b186ee8387003c81182b70a0e023480e811100663dd4104400fa036003c15d86e72055003e0e19027205e0a2c81b856b0d1a406c0d2813501fe1bbc00792788dcf070c813902f051640dc2b5868d00120adc433468da03603fc1378273204a40ac15d87ef0a410a2e0e1902704ea189c145901e8c4f00cc04985828517070c81382750d1a406c0d2813501fe49b493c88e7056e0aec145902a873b15ac0b841c38ff2406c0d2902f026a15a40b8ceef11820e7a046d02f203601a409a8091033a0e74811808d204e189c3fc856302e240d420086bb0ea222f41cf4171838640ac016808d004e189c1ce816714de40bc0b883fb20621b9c2ba4171838640ac046902702e2002470e80912036067404690270ff2204a0e1c08d0386409a046c08d206e009c016800904ea3bc4046840b206d189e0469037081600240469037204e05c4016802727ae038a0e1c1710ff20e74811901b0fb2406c013802d00120fe407180fb1eae3df480f41718ff2023481b839d2046406c0ce902f026a03fc01a80e1050209ec815902505760bbc0e1817110c902361ce90232036067481781350ad6100c0468627204e1fe443582bb109240aa313c08d205e0e74811856b203609bc43b9024811b40bc1ce90230ad6406c004886d011a1fe437790270576219c815408da05e100c1ce90230ad6406c0ce809100d204d431386bb0ab61d44046486b90d640ba436d02f08060e74811856b20360674048813501fe0adc93c86efa05e406c07f8027005a002407280e30812101c81a8e9f20610e76019839d0dde1fe412290268ddf059c1ce886d00661bbc432486da05e00cc201903704fe1bac106439d80660e7413e8339040921ae2018865a03602440ce881381fe04d493c439d82ce) (ReplayFast.packedGroup 6 0xe7c728426984ba3a42132c26904ca4402015c02b20cd036606c941690cf075c7b44865876e50da0f0c3070fb9077e0ef81e090c300ac83748518bd6178c2f885f71879212617a82f31b0649747f14129861a1ed2090c121025200e2380c1950e011b360d986cc908f187c1284843832e4d2a11dc5a30475011e0748046907b03bc9bb44418066110241ac2fd16f90a0e27f82828ee318e43b8483387f650522b6c4fb0ad914ae33c852a904b19e493942638cee098a378c0f90de1022693e8088903b039c47f418985360622409c61f1065085e16b8216901b12648f8480b877a08723fcc08f11e11fbe21989548fb701bc5ee47d98c022c2a09fc101027d1f3633792da87cb13a41f247af8c0241423cec5b717bd110600f84408f0719445a941f189fe07c2141c65705051dc630187ae8edf169c53a423d8b4e08f23acc4ed273d1d5e281900c8eab190484d46af85f61aba3a7c51b28251d2e2c0900e8e17017c8fa470181d206e237cc15327751bde1188bd88ddf01741a883ef07191b9e0d492bc820f0e9408341a7834e19946f646d98256048c265427d84fa082a366cbdb25f20f3235dc42d0be6493a347c3370a1247aa346c62500511a160e389408d070a6c99b86ae8c4f140c6cf45b58c323e944c5943f04fe26122c7c2ff248508fe17e823e8b070bfc923452583661214292456d895a119a0b2c67905fa49fc0b2456b895e22422adc1152859154e278936e8a5713ec5c641f78c1207da290d2f917b504de17d8677026d009603180248a3b140423244d38c824fd224ac66f0f9d124e18e9144889f435484f81411f99104624d91fc881f180485643d98c7e0aa43dc43a7860e4f247aa87dd0f9214741d343cd89223d521d3c73b17b50e7e40787e10fce1c3c391873b1af62f6c6d18be8873b180ca0e4399a70e3d521c7c4ed21010e0e2768603089d088e036822286e70a7c19cc67700110c8617087cf05bd05a61dd838880e30a040d68339064202640388f0108220a0419c81ad06420dcc17e819100e205a41c184210132510430386050c12042419282d71872109c25d848f05d63cf21c1c281035a0ce4190837305fa06444128f4c80e30a040d6833906e60bf40c883251e6201c42f1896705ae1e121b9c28112c50d5e208891a86ab065c0dc432192220c8219cc4f909fe202a0b4c1ad0502389c04c832112224e5427c8168829305246d742ed8bea0ab4155921e834710340d142eb85d60bb455d431580c23f5c1c74313832e14aa187c033006e34c485d838e86172e6c5c9836717290bb698e82eb06c22aaa175c759263908fe16b8340822308fc08840b9892a1dbc3b887470dc20e5c06080b903710af6200851f072e31ec24a42bb989a06cc61a42b986060c3464e42a18206154a03cc3a700f10a2e0c68059031509e62cb935f05e509de337870084d716942d08d6884c70bec4b74251894e11e2111c10708061a3a10ec1552775083602a8b2c83ff19d48c041f78cea499a0f7c603232907366a88d4d1a9d070e1c19012837b0bfc0c541a386a20f620c9c40707da0f520b8ca211429059633c82fd068104de14d833e805b01c4016410f84c60c2a07fc16705de138c1e090fe819312748d840c3842a254a05dc7bd061a059c8ce87dc816b0c045f1401786e60fd2008ced70541003e1f78d4a80130bf41a1400787da49040119054800b0174441400380120adc00290230006001c447887880130014811901b002e3d5c80f81410006001c072800f001202d4813825b04be4094815902f039a0eb49bb800d0d3635bc80e400d8dee483c27c8492800b001c00180c905d9000e001902f2036005c2018401002240da001d01b002e3d5c1758757001a000c81180bb2036001c07280171eae019c599800500822fd481082b701fd02ee003800f0012024c04a8091204a40c480e81cd0dee483c26984928007406c00b8f5705d6001c07280c3204e02ec193858f000e039400b8f5700ea1d5c001810e8177003480d80bb103a043e06190272036005c6668f568177406c00380e5002e3d5c04980910176409480e8fb124b1030e006901b000e039400b8f57203e065c92c9029056e0cd40618093012206f2061d01b000e407c0cb80e5002e3d5c0338980816b03f4003400d800e039400b8f5700ce406c81581a3016a4abc9709295001a408c15d81f700264f3a006c00d002e3d5c0618041204203fe0e28007019a0812061d01b2056068c00b8f5700ce001c07280b506262cca05ac00d203640ac05a9023057620d205ac783001b40ac0038885016a003415b901b002e3d5c80f8329260102d680d81a3000e039400b8f5700ce1d4c36e901b0346001c00b8f5701fa407c813832902c900b60e28354800f40bc00380c10185001e00b8f57005a1fe405a902304ba15a400340c3805a02d4811825d002e3d5c3fc901b0186158c07f9037000e100400840ff805a02d4811825d0ff203fa061c02d016a408c12e87f9018640dc07fc4030739030e80d802d016a408c00b8f570ad20eb4431880d111600460089034816b02d40168277204a09f481580c301fe1c0c42140ff81261fe400b8f5700ce217c80f40c384fe0d5c81b40b580e2002494b9031205e01c400480b5206a102400e80e2816b01c401680171eae002400e80e3081640dc2b282610e96)))) (q (q (ReplayFast.packedGroup 6 0xae42e381f50c2217f433a84ff04d207746498b7f004e27b4171847f0a6a143c20f8507100e32442d28ad885c719d4761850725f5077627f86750a360aa41cf8b9505c604e4245847f0a6a141c4079405126a0364a0880f103ba25a2171cb9505c627d47878f11054e2cbc0ed9089103e050c349439f89fe19d41548611073e04e4245847f0a6a141c388880f0af61f843f187230e3a212462c448b855245dc76188e90a424d4c3e087c9080a1c8c39d895317d24c2412d8b10873f0aa42fe863b073e11fc24588770af627f438d84f1083e27ca1cfc2a90c2218ec8bb87c10e46107c5f4897702ce2bf44c0913884d313fc33a8ce519322e6c134839f08fe14d428380d9110a5044a02811502ce08e447c8b34873f18448bb886d210a43a43e087c902ce0454391873b11f2130c59a42698cea18ec134880308fe14d4283839e9007184431d913909e2107c66d4269855217f4274864b274a1e3c8f0873b0e56130c13443238572171c0fa8c4f1896200c4298c4d22ee13b43e0884d16ee42dc19185a5022a23c2426c63b10dd200e42684ff0cea200c23f85350a0e143c20f89810fa9200e308863b227213c420f8c4883eb184431d8c5519f233a40fa8c2119e645dc27687c122721c8c5e785a505ea2cf467081670a9f0bfc1acc0af0a0a06320fac675174207d42cf8d0083eb18440138a0309fe18ec0fa835919d907d6308842f09d24e942a781f4804f122c01345c7981630145eb8beb0b8e200c60186cd116747a44f0480398162f5c2e38beb16e610cc90d8497022a11d428380d88b8f2fac59684ff16e62cac30688030cea0d642e3480397fe22cc01389e08b8f0a945ff860d0bfa18ec6008803085e171c9d24b2da2be300c1d38b2b8b3e301a198c30d22f64b5c3da850706620bd2590c509280d0cc60b38330962303c459548f1a51a312215fc6790011043e18682a90c1a23a48bb8ff50f821efc3e48ec303361c8c38c873b080a254c15f930901e2043a459cbff091627820b2d39502ca20920c7c505031d1c6e30a878f15b21c6c3f08507057e19a40f985ab11e1200e5ff84e918010ae640182b917d50c4e02083128573200c15c8c34900722cc18188031815074e0e9822881b7182406d4b0f9806139c60047898a76361a2b5c2151df911b6281846708da10dc1c6805d0321135e6a98008895f402c392445b824e140c23582ff251a1e2402e838c83e3140c0f8856b024e12bc8e5853500ba0fcc26b89568037006c22d409b8036026a089c01b0225166600d859891ff006c47f470b80361c2a090c01b0241226e00d889a8593006c164488f8036223a44ac01b11291b6600d86d88dcf006c373416580360592176c01b05d90c3e00d830e9617006ca1d437380360dca57fc01b252d001600d8004828b006c0a24aad80363d12415c01b105529d600d8bba9107006c44144fd803613f2524c01b2881288600d90ba8eaf006c3ab45278036149a50ac01b275d284600d92bc9403006c79d49ff80363c024f5c01b1c4d266e00d8e2a8d67006c35949998036390a14fc01b053d038e00d80e28073006c01c4439803610e24c8c01b22f1260e1b389f2930313a42788cd692ef16942cf8cdc92eb0cac1078285276125b61e08e9490df2f3c588486185fa4d42429d0d318a5063e17f80af1642063c1e0916e909b167c62848458af62ab2416cce719be33da31dc63f0c7631423f8c63d231100ae16388d48037006c9e0884480372184422886f105a1fc400d8499109a046424f832310a5006e3f8842310a61244015801a92cf19e417e834680df19dc4d24027823243a200dc13900de009c00d812d0b6525962d0938892c7050409d8d8092c350dc2ba44c38606130c8b9495783164c4c0c34861908a108c43049558c7a2ea24a8c5a312d9218625388611291253e030938292972ac4576857d15e525162fa85eb0be217dc2ba93d5217d24fe624858118b51ebe3d782b10ba2175c7d1493d8c923d9a22dc60928d2116c38549398a8e07142ae4933854a1c3c39690af0f7124a66ad821518ed249e6448a58923b0bfc127490b85fe195a41bc153106d235e02a88d71fb1241e0478095207d16662cc899a91af0ef490e81c5286e235a481c2ef18890db6225804d06d923fe423843d1f5d23e627f81bc822717cc08948f580b607b242bc8571fe1195e32b8d2091e34694a2a409b8136363a000c25d01de000445248ef8c1238ca474d17722fa3f4a473ca4914c50b2627e82c891c7061c0c884f91aa5233e01f80ed028e01d2463ca7114ee120c53648339066498c305489b91361b949d748c1835610349088035245922fe2f585f50ae122f6a198b650b46359a3acc5090eb122ee30985090e2122d68e9847f09950296052929d256922ce4018c54915711fc8d8848e85830b840af426986060aa4308871b0e6e0afc160832d0656279407882689153184418182a9268e0ac4386870f0e324b5c39b925305ea0cb4195825d17de04140a180f11d224b7a453cad115f6121c559489b9136471a450d11b1531226e7a281e50ac12256372921e912744f423c488f81a613f43118f530289222e073936489974fcc91341138226132a442d4172606199a43ec301059d21e63e7944c90ef27ec2cf89fe90db3c14333486b950a167c54445218a423d521cfc3030552) (ReplayFast.packedGroup 6 0x742b988190b7215fc0b9438f8a6644e20f0c533279104d631081350bee11f209ac1350402009c089871d0c1e11ec23f85ab0c4a0ba420e83bd0b8248048cf843b06022f8c0f0824185fe02d20f0cd050cda189417485fd0a661f443c68ae70a5207842c281b3022a293c65b8cbd0996311a0f0ca19145628b450e89d307ca28320b9c42701c504d640c862505d242d2089c423004d02d612788f504a501962c08a84804f009c21986970c4201942d584a3063602b6283847c80cb009c0568065094502b624e942a80cb009c09a8625003a0ba434c80ad09fa10cc03240ad8c4a0ba434b8621015a141c43e87dc815b009c09a8699040210cc00e8f8f00720196281812b08d601744858190804f0e3c2838697004e16ac18d84a2804f128c85f8697071e141c3ee83010c420f640138065016a0074167939102ae091c2f685df015a2c2c089817302ee466a056c5070fba22840f080ad0482144423a893e815b4a3432b80ac88eb13c428643d98be615ba013c38f0a0e02d434b88a1094618343ee81e10482144431d83d908ea009a032c38f0d2e188445f806509450e3e2518639016a1a5c38e85ab114218345f1830704821444435838f1505143643590b6898b13a42768c6e8987014c6f744a39566160457740b58d2614b434984a30c4a0ba438885ab0d2e188423e843d16d602d428684c509851a4e38885b90d2a007434947118e2214b438ec621048e1c6e2f9847c8e2319d423d85130e3a080c917871a8d2f11fc34b942b09bd1a6645f878489bf121c26f469788fe188483388a1003a1a5c28986990b7227fa34cc5130a0e1c4438e82030e360c0434c92048e3b00744ff471b917e0b4a388c625114d1a6618086750fce1cec852469788fe1a5633a9272890f16042438ac88d27144c4ff42698c1a139c13446558caa1712120c2410b02312a31dc9e70b0227a2262c4c50fde125c20f838d281d131626291c9083e1e7474a90e080cb141c03245c78e1611aa2bfc5130a2e51f2288cb770b022de2286cba10b022f22262cce90b023502261ca2b0b02280a013ca1f004e31da245c1ad01c511d608c91df1f364e8c3e085550bae397a236c72d25264c22229c20103750f6627690c6873f048c01c432389de13b4684430b8c72485a171cbc9079a275a15dc31901c50ac621e8b0a815702ac1c641dd827625a20d2c0bb156104be274842f08a635ea06cc497281d02ee06c82fd0cee04bc05d81a508fe077415d8aa909220b8c158830b024e224423685ef11dd0c2e28191bd0a76167c18684910c1a17f431d89d51b0e2c844e6826313ed0b8e8f489e68577300c24888b283bb0b8c67941a585fa06947aa87bf22f60c2c53e830d03ba2aa45c08331061a3d543e08723172e0e648448de703ae0aec598430b9eaa1f0433b863b180a300c185864104c623bc5868bfd09de2f3a185cc030c1a300458782698a122d420d2c5030bfa18ec62a8cf9181633cc68086110b3e14ec8ef87c107b210b45d090891caa2cf4273826319d902ee09784df025e06945598f550f7e45ec53e830d15522e0455384f91eaa1efc8bd830d15522e0455387c10e4610ec05d41dd9d86141c1868f550f7e45ec3e0872319de2e0467584f91e82059c3f48b9a834b04bc06c863b181630145eb8bff22be300c7aa84ed0f8206941808bcf10422c320d2cc0b22be3d543e0872318061f742838509180213e47a081670fd22dca097c0d90cee04bc0f88a6903ba07d40d2847f05ca05920fac30d14f9077633b81f118aa33e41548d01140619dc5d0921b092e503c08a835b04360acc71f89a5167906963ee8507092e2092097c0d912fa29a45598a7d061a077409781f508fe2094283841f154a2a8c2d284f10fa904be33b812f08fe2094288851308520dcc14f89eb0b8904be0ee830d0552146c2fe8ec31eaa2f8c34b87c10e4210140d2841f0e4609a44fa8cd5172a04bc2d287e912aa1432134cf550f8219ac3ae8723061a18441348027073242246f381d7139a0aee107818884d30c2c5c983370b4a13c45cb896d07c507762fe8ce503ba11fc41285070a1e107c6758cdb258e33d20eec1dd03eb3b0c28384a31049077630889fb004e2e6a06cc2b90b8e07740fa82bb04d2036464b91e913da12441e68ec30f7e14241988c9481b30c8c8f4847f0a0646c408a839f13f2275406c851f0f750e7e3668b99268e050c3dd4323855245dc290848b26a61f0409d86cd0e1e15fa158d1e913f509a62e382bb05520ae40ee81f50c2219d40f882690866486c24b8b7f022a0ac423a42698552140c134847f0866486c08a84750a0e203c49a80d902862752134c67504d23b0a15dc2b90b8e07740fa8c35064631348f489e70576124479c43238c220c8c23f843324362ddc08a847505460ac615885070d321c32191c6750a061f74134c5071e6507d662a8cf9193a07d4679826905c712448ec42698a0645dc7fa87c103661c8c50182f5024e059c0de8b3d21122e820facc55055219d40f88a0303ea486c5d08115268e22a40a181db0d2507d6154861126a63fd409d93a3174107762e38611057207d419181dd04d232e464b8ec323be141c28487c1192a1c8c27c88cb1e8109a655284c5055218448bb8ec311d214849a9848b0f8210140cd813b0d9a04bc39186950a1a2fa20eec323063a)) (q (ReplayFast.packedGroup 6 0x2bc455e8ad715c23c1c565402d806a008c01642c3840e09c4127429f95c213b456540118022108c14f412182421f5a125c01f070e0ce44f88607003a471c2f985ed0bce171a016c01d142a2ab48e340118c4a004414f802d08d20074176862304960ba4161431588ba4f245808b070732046458289c88497004414f802d0c46007418d824b0c4600741768c570dca42cc16a424b80220a7c016845924420c520b1c163049511a614f84a70c46004400e8469113610fc23c446988b2307c008801d053e0bb425386230c0e105c23491c70eaa28544a489390a3206b41694469a442307c00e85f30bda1f6c385815c8497092c563445d8c1a4f247cd8b0088b3004403f829e8833081c859914e874f0e9c563849113710e9e2419438862b007418d831480ff1584432855c805b01fc008829f276a1884a1f83a7003a0bb4312802d276a0dfc20b943f003a0bb42138513063220840f3893914a500b6174862d005901fe03f829e874f235c4c5438f96be120c583432389fa39b218ac677003a0c548e3806309fa0c8c16a43158bea0c521a2c67706020cd46064339803a15842ae838715590b2e2fa82ca864724e48598c5703cd0c562a382d521664c8c2e2431386ea471a167c01d0ac20dd451042cb9a161572161c2d105860b3a164c27105950b0e49c9206853f18940148010805b150c3108607003a521c016945283e319d40f842978b420f1483e41b59eaa1f2439d87c10e460c1c1cc83a70a424c246f38be3036a162c621408989e6197a008c011004e108c044428b853e26fc56f8a850d9a2a62044c011004e1074044812505160a5c14f89bf15be2aec1e684ef0f8e1e3429481b315310a7e2bd9431150e27043668a9a852f0a5c2bd94310922270214bc9bf09222b7a145c01105160492120c21704810a2e3068011004e10748f482171292141c120c241286208945a8424195be2d4411fc4831591080e10182258af650c42418aca842f05c40b9c32315bd022604480110846009a092c12515dd022600e8089002205ca044c0890b820ce2101c57b286204941348ad683c310cc23e40898112004400e81738636009a0b8c57b286213bc55e416389de13b455a41258af62bd2044c6770022007404482d7004e105c2348027083a315c33b8124826b0bf427c8175051602c4488412585fa04944b780db21ea020a092c12509f2080c23a41258cda3414092853327922b9c56889c71e9604d408c923480fb10ec03e4145806e0892092c1710af60d144df408980224e9c14b801d059a081c01080370289009e3a588450e962aaa008c02700220b5c00e80890816170410b82fd14910226310802700220b5c00e8089063215bc2f982fd14921024900406580ca29f2089c15f02c604940434089804e19dc11f80118112146c089802702e6107c2118429083207849dd83890afe037418c82bf09fe3f5c0f493e300220bac7548dad1d0a0c4c71841738c42009c0448113003a078418c86d902e60afa0f0c4290832144a044c113004e19dc3128089083a104c21093bb0a26037418c81e109be12ec364850d03d20c54282800900223cf46dc932b1d69078601380890826108428983190c42044c33b801d0db211720b9c5c10add022631080270226045433b80890632318c22c817305fa00242e082031a0a15bca1b871b08fe141c0f08ad115ce1e2c29142039fae13e4220817527ed05ce044826b18c50226013866d022619dc00e8173094609040448fd709be144482a843b09f2137428a8507053e0e3a044c02702e6090408993bb0cee188400e860908660bf436c812b2616490414f8009068e0b0c04492a90591044e013820308261084289841d0946022c20f81130c4a12ec26f85f70a2e16cc4dd8269137917de33b918f2765144e33b801d053e2f440714469853e1712101c113004e19dc00e8203084610a420c84a30afe17dc289846913fd17de41281e9084610a404583890a3619dc29882fd130e062c9e88007003e3a546a98009010617042e185f705d63c943328f3e8bef39046de8eb706263a4a2bfc01d18ae16e4297c0e30a1b0c64410435d98ae16ac5f183011041080e08982030a1a009c33684a30482144426f835c8a23183426f81348a1b080c01386210cee007418d943708b90d76299838906ba37d49e4852f0df9090633b824088eb05d40c54173882e19dc00e817308d30a7c5e84459803a0c6c41042038226009c31285fd003a11fc25d831b040605cc22c8d051aaa11a428388210a66078423a44698cee188438d845d8ade170400444598876145c9004203840616e42b943e5885a518a1aec2fd27c1092e27684f115710906120829b05f6008434180f70e65044e125802702260fcc17e835c87b30bec341438f8fba0c0400441138c42044c8d8845908f1044e089899d004e11741208c8705fa0642120c29b18ae183c1204113871e10cc089438f876e50aa18dc319062e05ca089c49908d1009e089802704d710cc24c939082e7105c0b94113804e01fc08941bb84d6349209acd05071d01fe00e84a7286e06ec10088ff00fe04940ae4113804e105c1ec8201026a044c01383e50bee42fc9c8860f08fe141c2d5831b083a170412088d90cda17f42998475a3f62b9a1f2c02707b2080c09a86210c4a007421380e3035a33ea1ecc135004e) (q (ReplayFast.packedGroup 6 0x14345688a8d0c22477c3e087930e1e1cb452f8bc90fda2eb209ac0bb0022398c410830118ae16ac10788d508520d142868a8d0c22477c3e087230f46379c52f8c3b1791000600d8417084602ec00e800102ba2804611801124660494120850900fa04d20aec01b084600040b1822502e216ac0ae41718036108c0008c23044a004420b80bb05fe1954919812504821424283817103ae4c340f6803707a62fec10181cd037505c600882252466477c3e08723024a0bfc127820f05c6254c0da413584062b52000c0110002187c2794001817604d417f80010c3e05c42a5935c82e3250405a415d80220c74243866d0c4a0b8400d815d17c60edc286913f0c2205c2000c0bb05fe004412788d50852189400882e101760bfc12788d50036158c11683a1090e0c740ae913122120ef40008ff0826b0bfc00881348377004491991df0f7e45ec0ef821714be06ec4748b890af62e2a10bc7bf22f640640efc011052e13044b58c1d0af6306a0ddcbbd176a2eb47de8bc882e344e42a881ba82bb00442438492826b091c2b9854b11aa02d2090c11f094e0b02087ccbf09da32c205dc01b0846006c087845d0176128c5a588d90cda04d400881df1ff502ee00d842302ba0e9c087801b017605742518011026a48cc0b1831527920ce48ef81d7160e2c0429487c10ac2431c27c866b06b60cdc4dd40bb821e128c00881352466006c0b191df279205c43df8469017645ec38c812082bb128c0878135003600440b1848d02ba085c0eb94370ab9085e10b85fd02c619b41c7868b239e1d84202421780221894463415da46605c49e48b07160214447b281d7022a158490e815c82e3105c83591df0f8219ac9e48b0716be1aec5a882690a0e518c147410f826a049400d8423042e04d4145801b042e05c423f83790a66140c09a8011003a0bf41b984b309be13ec08a835d0a5600440878523079a2efc6bd82f906621c321e6c49109de281a087c5330c7217f4087868b177e469c63b435d8af60d744e8849116b90d7631c835d079a357c3c48bc0879b12442778a0886bb18e42fe878f22d61f045e083cd13b10a2e8f4828a82e304d400d841d06ba14cc61182e3061a0aa40b88abb09de4f220b8c5fd0af605c4521935515e10d7600892330a6618e41ae913889eb10bc9c244c180221302171ca850af62a1a125c1f9077d085e00d8423026a089420e821704950a5e0088c2b0af630ba087c5fd0a6618e43c787c109220b8c5038a27139e0a5c08784f5143514ae6ac8491144913ee00889e309221306613857b184904861848fd30b5a159c9298a5e8177048405d423f8bda18b490e91c6844b089411f8c22867317b48e3921d0bda1b241db91c6826b006c135813485f32c0c6468d7b0e261c343d392d70672030c10a82f9246244ec77e84c11831137e8e5932128cd12ce17e85030966049c990819086bb00441ae84ef14e104d600d8423026a006c9da83711f52137c00e8d05088213ec50a45298c0e3b5a28acba3176213c45d241358036108c00d81350c3e11fc26f841d1ee6341209ac01b084604d20f9ccc709da32da09ac4df0036004409a831d090e144c20e80110c4a07a41708be31eaa43f42d587bf0ae6249c38c81f31746494c0da4513a0e62b9a09ac4a3003a00441b984df1a0a04d400d84170a25137e26f8423003514360088a78849719b4299824a89bf006c42d84de89f724e418244f38b82185c2b74373819a032c067832506e5137e2fe84a30a6619b4909917b049611fc26f81df83be2b9a26fd3910be611ec68882468947107400d448d894e006a202c50d14a9069e20281a6890f004421c8aa1151a0c0c53c445b8b4635a221cc011219510a623f861f12c10d760088a6a860b187c4c5424b80224f2489c861114f1077e2418ad0824316a42d08b688177349c05d8c0e821f0a8c2fe8951085a395205dcb45194a13cc62e401b80361a340134065a1f21cca00dc68d0036004431280ba8037121c0088625003a137c18284fb00ca1b944f8824b087204841728e630035019624384df060a16042b1835d0b0200440ef831d0a2a128c03288a1021e0ea479482ff03ed0d7633a848709f6182400e82630536315c8dc85b708524304289808313d649f40d485350a564f6410c847f06ba3542182c68d08b6158c2c0851511422b7c251848d0609116e00884df1cc6315c2dc8625090e14a44c284331026116c172452998ae16dc17d86770d5e03dc21588ef07e617bc28e849d05c9006e9da89f1287e00742a1861f24364c2c00d831d12b106d65258a7114ca06d453344df8d1a121c26f847f2855148e63b84ef18b5137e26f84a28a4329e48428a62890f1a342434511a10a2c02286ca5f145e298c52693ab14b113ce10a87fc890f128c27980110c4a121a279c4f305fe158c286851111421454182cf550f7e45ec72888e9080a0c243e4873b0e321f043878a5b10ba1d8461992531fda0cac0cb83048a2b004453945119cc60a6c33b83450685143631280110b0202ea279c4a30c4a004426f8487890e02ea26fc0110c4a02ec2c0806509be296c5758a41061a08547e28f5489bf0044534858114e511d63a78b4d09d22d52161d333058511a65488a390b422c9a22ec5031111116613f82d4873328549da4339947213bc2758b54805b00dc016431b95ea) (ReplayFast.packedGroup 6 0x154653684ed14e113162c186852761062630284e50cde1e0423a858f0c82154426281888aa313942c786410aa213942c786411286156c18386551a0911d626984748f030bfc249468d82ee1a323b0c61d0c0a19049da854306ea4cea3aecb8309da2e1a3a7c3110cc11bd630380af0dea46442f68269238d1bd632682a08d67141435984dc8543141417f924305411b567d992108d5b180c0f7864b050a1c5c9468f6d0b05083e301863f0c961cac0dd81d703de379c142820f1239195694681151af61c3438792d70e6e25d46f344d1860e02bc26887370e1e1c8c6bd8fd10fd11346984828506b2160c0b3886689171724590445b8c021eba1f0c615061a2c821efc6030d150e4e27f82fd0d5e4c341ec424d92124c34126865503d90bbe08c893d0725093612681e8850f00040b6421189b21e020ecc6ad07be0f841fe809501d2305433e81b703b20844143918285731024245420981263922038c9eb012e01c20d3d30d03cd00c622d8b668017008c01a8031006e19040058fd90572069c344806b0412020c35f80bd063a48a43d58d53012a1ad41939069132a488411692c913d61b4c93492cd07fa48fa104c023006a00dc44186b9074a1ada0d3c6412652082495d872f040a1a7c2b1823301061ad420380dd04fe024c87a92d50daa1ae420f806d0a32069c36942b980463f643168a7d00463f6401b874f0d1217b42f2875d10d21bd4119869f0d720ae417785750ad20a6c2688215166d1d760118fd90ca219043268035006200dc2e289410d3e29a45578ab3154e08541868a370466094c9148d5313d648e410c474f8c9a1cbc58d82048e973f2c6bd472185460c24a05471f861a09e238ec5a3042a2c4c6bd41e58cee14320f1c1e503c600e238dc2df0c3a0ba238cca9f15160c1c57d471180da02541fd92ae8e1706440c6810911a51bf6031805d08611bee2db85788def305c2768c2886f70dec01446d9863a020a366c1d703751b2e3018fe48d9302cc3a38401106219ea35dd3d307a11a6639884df01151a5e5928b4316b51a4e886840122251a0e1bf83710d062852006c00d030d1a3627b83e926911a0e2e6888f040d19d628491eb244d195e32084f72009173631185cc87cb0f0428383e489570df42554599a38e157403185988cab51bc9fc463b8c06296a2a2c5450cc50dd61ba838509f918966a184ed1ac1188657284ed159d0e760ed839c8c2f185c56384e915a5185e2738ffe8c230bfc411460f952613b454b43f18bfe0fc22fec54d124e13b42fe84928c1b0c1c53e45f78bfe17da2fec1db14a917de1b283f08bcf297c0ed8a448bb326dc1b389b88b0316044d545cd855a0b422e3c5030256253c1fa45b39ac613b46a2431985fa0c641a0458b978613b45d9448d996a13b466243f187e217342e787990aad0b8e24682e3169d16060ed89ac8ab7285c2ad457f978a13b45da457b996613b4661455f81ba037c2dd45218e1e1c8c290455b995a139c657415782ae4a322a8cbb7175e2ec2279c08509e5151637d86b48a6b148c385452b8cee4632291c0371f1514866bd855b0fd100164ce88eb0009093612687b0886f281c509836113f5068e0d184368883153422041a784da069a111c3a504450c960c881091aa503360668325068514460ed8a428a1b0bf4269431585fe0c5227dc0e10e3d0e1e17e82d7068d0c4e1c38377062513ce172862c89bf03e412b44c18f96222a259c1ab01c5128e12a8a92811319e40444493947e13b451d44918e6205e4129448d89de13b459f44879262002208fc05b023d11a607e842a87d70fac41644498bfe35d2220d05f0ff510e627890e6886f27d44c189fa885342c464744058ace159488b43f18f6e2f2c848879708910fae1f58d3f06c20d9469143eb86c60d9468640898c8202221e6c31b0ffe11f21d3c857214d0c960658324871f27dc501850913f10c460cb863685630c44158803886f30de42b3856922ad0de6886856522290d764a08c56868b1cbc95d834286730fc4741433187d6157a191d0ef209208d4880431b81c24b4218ac64109f25092189caad064505c69138337022a05c2187cdf51f990c1667e8a010d96038a17cc89b00510b8e2788b40854310740144297a7b24eec0c8428f819a0a74428824e804f009c4a5420381ce1bda017c02f04050a2e01a844084d3193c3c142478a8a0c4a120c091120d005e21b8016847f019c599400d83520032112c3610fb1085e17d889680f3010c03c420380420c3a0a5c14b0541077e078885e839b180c2ec41bb8c7e4e920dad22d28b9068e1b283631409063e04181a308f9062663284e718cd05c61ad818e824b140c0de411f84924a6205dc6e50037150c97883048003047c00080bb0036107420b812504c6315c33b80db21ea04d2092c11f0036000422e8423051604920aec37d0ac104d648d808282430974452411f803609ac000c4a30176006c0088625003a105c000889b0dca048462b8e6305ca047c410891b05020c940d4820514de262a090c0bb00021b94008801b003a226c01a8441084618941708135041205740eb817102420e9a0b8c011063a1894170831b128e10e4290415d80fe006a09ac23f0dca181c0088543128a264480a40018036105c05d80110002315c731882112360a0419281350312075c7088429068a))))) (q (q (q (ReplayFast.packedGroup 6 0x18604c80e70a3603ec062910d0756207434e86a10d521b8c0dc85890332444c88484090dce266c88082032209012686a80471f9a005428d80fb0e021b847699295103a01241da91108093005407d852d2226427c082867a808f0054023910b02260314072851b01f60ee410d909f024e43541aa86e1252a0a640f94047822600540249111213e202c28d80fb1f9a43541aa80470dc1012684f801500c21d34024910c80c3005428d80fb0dc60d5486a404986960e8c024851b01f60e5c30580c10806443c88a90d506aa382c36f86a90b82028c88283db04621eb4880401581f600541d080612216042408683db07da4124024910d213e04cc05186ab0d4e4a543648d8322260e548614133821a04241f69049022703a486a410f903a039c72b410d821a4352059c69b016608fa086c10d209201848858015074203ec886834b022644444058fcd103a1f4c34d822d0e8e4a9488a85c1021e4412089c10901f611fc84f819708f60e548618d830d8e4a0c48b84bd277d0436030910b1d8e3b2c0c2818302f6435432f85c3218606542de910501224454078826104464432084d09f221e01848858015074203ec886860b0e921d3435491b51b06430c0bd90d520920124074857680c300541d080fb07723f34886909f03f2443c0c4860b20921d348da817b03e50056a048014808f3b4c9b1401580c2011c885817301f612ec0aa90d51f9a427c0768043002a042403b869b0166210c15b81a4821301840b984bb02aa3f340239342802b01840b984bb213e05547e690d5008e442c2a6933d008603b407d80c500ee1a6c34e874701661d04099801506d60f6c0ea910d0d263882030c1730c66444424780c50225011e0b9806101ca04241c48047095200a2023c173008e30e2084d10d1f9a03ec1f9904907d2443c1d6818880c3443488880611f9a042407d83f307d241240f2910e821344341d58173018a2e441a8910f0c161d3437190d50b120754889406180c20314043404782e603ec08681092386427c86183db033a17346c186c7252a1aa4370829f222211ec23c85070c3606bc6108f5921aa0fcc824804701d250440db429fa13e042486180fb1b061b1c354817323860f6c886829f0976055486a8fcd01da0fcc7439048853f03ec06284a9173a3f341d689b4853301840848113025908fe6c1909e82e703ec0628173047e0a6414f81d5222633fc23d880b268a12741c7429f847e0a6488783a122160d342218d9f030a412402483dd06d21cfc3a3860b22190a660b980c5080e10ac14c849922210a660b98407047e11fc5fb83d1006e008c3ab423f83f208fc1dc8fcd074205cc88684612222118c030910f01f63b1c765860b03ca1d4482486a5262620f42e19104847f05cc06284610856102c319857306f208760008af282e744340b9908f07d2443c86a817322220f6c221909f07520d3c07d82bd0c1620cc889874d097a102428c91b5035607ce6c190c282e70f6c0b990d483cb0eac0c4c34f07f64ff440e41738886202c2308fcd22164cf4076804301f601dc34d869d01661d041b480150266427a0b1c5c12209043e1188237220235b487740fb81f6435207ed3590a6903ee09c80c501f63f3484f813b182641da07dc073089d03961dd821c818b03dc07d90491f9a058c445869d0d52043c88a80fb1f9a03dc824803d01fa441407280a1018a080c877822d1e2e44020b1c0fb089d043e86a810f026f065c84f410fa21a100c07e910504c203ec7e680f7209200f404780e5089e08fa07fc93925d501f603e818902c604dc0f28ff701fe085449b810f0e561f9c142866f0b8a16ac7e9857e82c703fc171410f8002188207fc0ff031201f40b98137053207cc0b1810f018647947b0429983ca03fc0c4807d026e3fdc39291cf05321cb207fc1730c1e04dc0c4861703ca144c07f913320ea0a7a03ec07d0aa1058e0b9857a80fb185c28984e5067a0cfc0b1807d0ec20c640eb82cf0d1a158203ec137045a0cfc14c84e5067a05cc03e8b6322a20c6614f81e50b5a0c6203ec29902c619bc2e28413084216ac03e831901c616e414f433f8022188218cc1370c9206240f282150a7a165c3d291cf0e5a29542768a5885c705cc3ae4299826e08b42fe892709da2b220b9c00102e6162c0b982e30a2905ce27286170c8214a414c84d102e60b8e30b864110c10a6609b81db09ca0bf430b86411f0a19dc2698137045a156c312821505c61714895829885c704dc116855b0c4a0854263829983d23a6a0f2cae309da2b320c4ca8309da29fa0bac23b271e1bfa09bc617026e0624171849309ca0cf40f285e10ca60c6416b81750527131462b4175815e0bf414c829306b21ec40ba86b3079e327a18cc0af05fa0c6419f93cd14e90cfe93d833e83cb07940c44137826e11d400085b288eb124c09b818900021bdc30a855b061a11d40b387bd0e561f9c39a866888eb0b8c249818905fa0d6209bc137031219cc30282fd08e904de171818909ca4014057848d010604dc20e841305b2002c916448d853649f2171c2e309ca3414320858f00022c620c4c189091a124a268cd3f09da3572246c001091a2c6417f84e50b16156c26885b28ab731ac2768c7c84f33ea401440ff854a0c1c27286430c92191c30985ad0a7a4bb413c87e10e461ee4333842d01fd) (ReplayFast.packedGroup 6 0x41dc00989e5008e3f3405990491bea005483b8101000a443c1fe80fb074201d48864047a36a1a8405b8045221603ec9b14045802a41dc84f89e5236a1a8490e88cf1f99004e002910f00260fec8864013808e444400983b51f9a0014887805101824122009c013222a023488480472222005483b80451f9a00fc0a686a10dc60122022c013222a023488480472222444c002910f002a41dc062805700b2011412f8265220a026c08881ab21de430c0af81030436442c2aa834d02920db43a286c280af03c40b140458026445404691090332001488780950ea61b7402240498332011607d83c702c5004e04691090332011c8888005221e025400a907704da004c885806d2092011407480570092019c0514057802a41dc036904901d20234884826d0332011c8888005221e025402b8fcd00ce4abc09f909e80af0e8400a80132216011c062805702be0212036c0132216444c0628ec71d9602841d08409190e0fcc03640a1811a44241368199008e4444002910f012a005483b80a11f9a019c01f80ed01471a040a640a18026442c88980c51d8e3b2c2048c8707e60ee4036c2ff234210aa009c01300b301b48864013800a443c04a804722220234884819904da01647e6801520ee004c028904901d20f74639932c80a30e846fa4013808e44440469109002603a40789049220a014439f8747020e4432028c005221e0d3400a9077089601341b683690aaa0f6c08f90ee802700148878095033209b402c8fcd069a005483b844b009a03ec957932d1dd21b043a192c10dba0da41ed83dd209201444ae822d078e36bc882801325de07f4880405980ce0ec4076868100b10236023911122260014887801520ee03140d6840914224404046910b009a112c1a680a11f9a019c1d880ed00b21a74769874106d20f74824809713d6445409b82088143005483b804722220234885844b2226001488780fb018a028488a873d13d6412404c83dd0a16040c86140a1811a444c0d680c5081228448808267000a443c2c8910b221a041c2b285b0811b01240239111076a03b400a9077007e444c0d680c5081228440239111029a1a7435480a320920284046832281471a74928869b25d23b4c076801520ee00fc03381ad018a102450891010602001488780fb012e321c4f582b9133608b488a90a304b244140fe8209043e4a9c00981951b7d01863ef81df0e05011e023910d00c20e948854061a2261024030852d018a10ac0238005221e44341f9904901820eb47e64047a21a00148878015008e41da030d10d000a443c00a90770742011e30580a3213d001686a800500c2011a051d1b713c901d633d86cf0ea23882002c0b922264444886801520ee028c861810300ea412407d80b1000a442a05cc07520920fb405c910b081a005483b80a32186040c88880fb1b5e1af40b583d5097a05bc0ce909e817301d40029048814701d482480a322260fb4203911121aa0f4c28f801520ee03ec1a483512216443422583a30171028e26c819280eb444400a9077008a435407480752226028c86184d9232e442c225909f03ba146c1ca40a3a1aa04248884075878201d400a911101f603a40cd851f0372044c370910b2556039203acfcd01ce443c888801520ee3f3401f80fb018a101c03a80a308560e8403b869b0e8e07e4888910b01cb1a4488640a3802a41dc01f80fb07b60fb41f4904922160ec408740758a36444400a90771f9a00fc07d80750d421dcc0fc92b72215023602480fb103a1f4c34d8747014644142e0911503f2443c886834f0119028e116806304624cbc880409d8d564a54007c01520ee03ec0514005800a00547b880c500ba0fbc1a88391013a4c84072800f1822078c556855c81cb0fbc45b400587de0edc91d8005093600a2060d09f0167065c00a9077020201a40748045012a03ec0628ec51d9227946dd86c7252a46d428d86a924a21b84800811d02360f6c1ee84432216015c1dc838b03aa0d2488981d90d0d018609986ab252a005483b89e5213d011e20380c51d8e3b2c0238fcd077a11c4215911301ca41240288060808f02cc88680ed01821a6c35087470dc603ec062810d2216041c88a85c1026e049c8828aff078e011a086c40701f603141a883b7042210ac889851b0fd50306076801520ee00fc88680fb075a01da059d10d002a41dc07d90c3020606540608fcd007e03b405986e10dbe3b4c941807702de04349a240b3a21a03047e680ed002a41dc01f90c3032a101c07d80c50372146c21583a1016601da060d0c3080e005406283bd08e210ac88985310182412402889568267005483b83db07da4004824412781f609d41409105078e4422089c35100ae0ee41af4109832a005483b8103213e04247e680ed027e052c36b910b02de043625e91968213005423f815f213e41dc08180fb0436442c6d78ddb0d79039628d90d5002a41dc07d819b01d206e43709295104e427a060c01520ee0114047840100da146c07d81030342435407487011c1636ac36f822d04b24a0c0b78593097a084c1eb8145220102c634893a11b5d028e3c8909e80b3010c0a640478352442200acecb1d8e00540239049018a01640308047209200540c18ec71d9607fa030c2a70161012690e8fcc808f0124861817d21aa011c7e680151d8e3b2c0308fdf2221)) (q (ReplayFast.packedGroup 6 0x197c0828c5f0c46025c17f8198820b0bfc02780971cda152401b82c2809f0bfc0c2819b01b20adc33186b70c6e013c034819d006e0d24218817b0d8a0bc45ea81050d8e19fc0df81c10d124ca434f419d8c8206748d6808308121ffa0cec62303c1066e311843308c211e20ccc2c30c560b520cbc45d0052062624d862301fa19348e940fd85fe140c921409781fa025c85040fd81fa025c8b140fd802210cc04b83f5055a18242f8862301fa0bfc28191e9055617d40cc828f03122bcc161819706f10666155821705d1065e21981970599025e076819905560ab40cd8097007217c4189852306de17d431182ff0c12140c013818986a606242b7419b83360aac17f8431033207b20cdc2ad0be20074189419985560bfc37e41978c4601c423e41898b7e093a076c62301d906169ec84df010905ce8f082a5151505c61bf837109fa181c2a18107056105be992834682d73804701865e82cb1cc4385416384fa121a0afc90925b10556272846500f905362ff863a829727ac1a1400b80164f8a0a4c36505dd051632584490e2e175209fc11908b504de258866f0bca2692099d1d30e3618d2093c60303de06ec325828503ae1cac223824e823b139c284933e816f1b9403380b68227271c088942f013b270c4d680ad137213c44db809d0222181403e867113620a9427489bb0c82464402482af0e1a4b5c4d59133018626cc9f889ae815b0444056809d137e044c2ec89b9136e16944d6845b013a26fc05689b70b4a047423f89c70c7217fc9098113137226b4222866f0dda474c4e0861d0a7207344d7411d823a19bc7e393c1284226f405889b9138e18e405689b7013a26fc2d285ff0eb208942a991fb07ca26ea08ec9c5015a02744df89b70b4a4f244e3411b860e1952056c09d137e02b42cf89c2815b271c05689b3013a26c431c89ad060e06ec3568048815b26b404e89bf1386167c0568049037626c2056c09d015e02b41c989bc815b02744df89c30b3e17fc00089c527e2195c4d789c713760f844d8409d80ce271c4e1811d015a0444337809d276a046c25f91c71382270c2d686130ac2075c058811311b611fc03e89b9089a0d844db8127231a0c82093c2d9135a26cc23989b0815b044404e93b5238e17cc4e189c10c3602b204ec1110236186c089847f00fa26e41ad809d0be6150c4e089c3024e1134056c76322f602b486c41279386047608989b9085e26ec2eb81110cde180403e86070a1a0c544d889b30e0a26aa04ec1110236186c337847f022601f44dc86070aba01d404e844d066e10b44dd864103960c540f3409d8aba075c3b68717013a26c208dd06d0221044ea17811180022712087c4eb09e9043632086d481d313ac074410989d239c2083c54b08a5040e2ee86510c9e1934a3781a7049213840d48641261e07b437a8558820318fc49940fb887a11e2075c2ff060903a62d093fa81cf031c1b940d785ba12dc0b240b181ae2a3c058860d1565035e06b93f101cd035e5348ab303ea02c607380b1092a26d2058c0e91552039c52880d701622a94281849b0866119c2088115151e502c1528a7c8163035c52880e91552039c08c84ed090a03ac55384f90162141c55993f1151e06cc9dc927681d7294407392ff0eda4fc439d91ef151d02c60588a5081af29440748aa914d2035c55980fb154a04640758aa709f202c67a080b114f903ee073861b093610cc23b40d794a229a407d8aa50232141c5288ab301ae1ed207dd42f01cd03b624d906681d7441c97f40e99f8e039e0008ab081cb02bc1c940c58b5a11ca05bc6f5016d030605d8c57081602e648d8820816f19dc1ae8064816714f44b240458cd61ddc022404d83b614ec2d182a5042a1cb479091710e261c34026858d0f4e4b5c3b7823b0b2e166c6f380eb07ba09b41ff819f257102c60b385ae80cb0bec14d8064814713bca0c40a1a5c630a204ec72d1359026ea178028811b164452f407b91aa488c1274077886a46ea03acb590ab901b652f85ad17a5019e2118fc70051017e2d4868a80b7181c80b4059949628c40ed8a7280af239c5774051924a3a82024c581137d011e9ec870a808b10bc0b8403b841a1a62016ca4715ee2a2c4928d4914c1006e2d1821505521c7a001c01b00fe003c9e083a1056e1734002801d008a0044016805114c201248268f630eca011c94580390d3600ec02f807b101a000c08c8ace80a3006c2e6807f003a00b40f18d6c8093006c0078011000a0adc2a683a100923f743b286f30f3e161a024c0110a9a0e8443940478c4607241684045803601fc00e85cd0c46016c5568895244213f4168401b803a181c022854300fe071400d800f0c5a521c1cc404580fe213c98b80d3038a1a0c8e3807f109e48944ed400f801e15842ae83bb286d0056000801385c22bcc0b68946801f0ee400784a7286e471a007c0551d79001686a801303360014887801520ee03ec022910b009a011c024800f07420ef47e6910d01da01dc7698710801f01148858013000a443c00a9077001e41241ee809d2001003e0238005221e004c1fe819b012a003c84f91b500d219f4076830e80930114885801520ee4444225804923960ebc00991110a3e141c34a8ce28093001488780452216004c00a907708960d3407d83a1057a4432023d09f000a443c022910b002a) (q (ReplayFast.packedGroup 6 0x28604e8875006e141c04880930142227c082889c814300e401b850710ea0274050883b0122024c17b8f210c2618540eb81db10c650fc47040a18122024c086887e813b210442a88750072028401b83950d8a03f439b85070122024c337883b05ee2f6c30981b310c6459c1fb809c81fb18743028091012a024c3918777242a133448084d503a5028601b8395014100de01b81230302044407e817f2485048e01b811110ea023c0498123209e0c740d483c92401048e42083071075044601b80390c0a4b4c08884db0c36074a01bc0390142089c11480e1006e4bd2050c039000e1fe201cc1230c22028401c8241024a186c23d847d094a10fc6364123812a00e404780a11bd204da01cc039024504de17f93508247023c0508093024a1fe46eb861105fe4d4409140398c223eec0a18f4f0222049430880a1012202540479041208640f43328039026d050e3088fb2824b184405082ff0c36049406580df035609042a7818d1126129419841258c22466a050c2ff10460284362866f134a024404a8125026f24644bf89711df61dfc3958d971191049617f88231ae20284362866f134a01f40578137024a1e1c0a1894d12be180490985a112f1050e0488095099a1dfc395814311e6365c451414381220254266877d0fca1dfc39585090126485472888fb11fa23343ac85250c3a23dc25c8800826f024404a8093124625cc5418ac71f7e4852095c1ad10550496048809325ae049448f897f242a2402092d2d70eea024404a8093099a133c84a89188247181430d8dc308fa1aec06f83c88143060405040fb89fe03ec050c0a10b1d04467d98fe7241d028604a808f0126190436281111bae02846f441118d8a51bc32080af01fa1eac115808301c20f5207ec6c5012a024c77a8e1511823bda07dc095011e024c07d86c525a607ec6eb40fb813e20bc250944701f630dc28386310122024c07e888110fe2264086c87b020b185417b40fd8122024c086883a81f70414088811901f621fc03380fc822302440498111110e043447e4111850613fca1480d9030605f48cb8240821b3c840ed806710b9041604780930fea20046cb87270b1a1dbc033881a81fb023c0498119047a03ec48240a19fce043204fc09f014202ae25091da8143267c46180a113263c3407e87a88143019c04fc09f014202ac4d3809f014202ac461897b01220254266877f01fb1cac6cb8912815737c407e8105015602540488111099a476c24d89708223476c3bf872b1b2e126c47e4105a3b611fc048809501263bec7c8877b06b61e9c0828a5f1e1a232445c859d276a218a082c09501223bec3bf872b0ef21d9c97f8d97100103f66f891db1162204424d895f0232240407dd1a91b2d028604f898912e6476c23f849b1be2296456388150232362a04fc0a1013d033e6f889ac8157476c24d88ac81430bf4339860509a5027e32084f91186267c4898d970e4e1e9c78685291325025e24d91da810b0c5c15d406f8142296201ac06f006a0492037c43301560bfc02e850323d200d42e38085012e045401c804f00de07dc1738001013e0c740b69145076a3fc2055c097009e02ac037831c8157025c037846105fe017428191e9006a10cc2e380850072013c1738029034a0a1c89f83b31fe1027e0898c9b1a0633c46048721173d021604280f30319025e01a804f08660c7c24b86410bca0f34041854f288500e607e864d284100d601a812323d2017402782ff015600e414e8b9d05be09dc31681f7000204540888a9f15f62b94530872114ed00e601a817b05fe095c0958123013202f401c82530156013c95180970cde01740148522812f26940868082806b025c04f80350157098c33b829b09ad025e027805d05fe025c04fc0ab251a027a055c50328520174014409f8a0610cc02e82ff0156064204bc503285200049a791e905ce486c21983f506b650f400b8377100a064404f93d90b0a282c5148a2309de17fc1f3405d812e017403740bda66a095a04bc137093200048f4804f05ce0c740b690dd214e45140a1811280bb12640278e250c82193c6cf8d4b01060c7418d84332722246c62b404f8866013c24c8eec809f065c07d850300ba1824311804f0866072c0cb910303d901768f4804f032e188c21985ed0c9e017437d80cf131e11aa02ec04f23d210cc3278197041a18b402e898f058e2564235405d809e47a404b819700ba00dc32085ed0c4615e4770921b28fa078202ec433017a033c02e84971dd9033e32085ed0c46033c972862d0df60b1c0c740bd8c9e17b4311843301b211ac02e898f0df50176320862327c61ffc0f0404fa3d2013c24c898c809f10cc02783f5017a041402e8201042d017608280bd032e013c219881300ba070c1f983d880bb0e3402e86ae817b013c21983f50a060bfc0828097032e06242198609017a095c9ec805d030a19349548583071906165fc865e817b0bfc0cb8609030a4f6437781990cbe18b405e82c701050666082819700ba025c21986090c9a4aa4057838c830b10cc08286230c1238641378c3d1c3217b4994931a815702ac1fa4105832e03ee0c48026809f04ac17f93670c4610cc304804f01f604140e7839e820b188c04b82d5009e39b462f82ff0866182423c845f0c56197a07dc097009e39b417f86230c1200dc2a480fb08be) (ReplayFast.packedGroup 6 0x10240128423084e014413f802f0c0e196c329860500e6093c00e8011014224940b78e6f1c963a7474d8ea50652240a028c281025501261708f0e804b2f940588049004a181c30483f307110096304860707120f6c0128c8b1afa00bc6d0865b1b26095c052825d04b6366422b8d9c804b009405886070c120e240284025816201441ed8333005e181c302860901963d0c781852d07e612ec6f28139098208b411b80251d59032e1d680b0818f108c0584073805e181c32d81c500e5031601781111bb2374c1178dd480df182403e86050bf635e407d91fb022a01ba043c56915e501ce05a81e880c7018c01786070cb618240f485231d5e0e441f980bc80b300bc32d8653068d014e78983f31bb901460398049809220e46d84049874a0eb46d640338c0a0a1c787402f805e00cc02c82d70c0e1814008811300a607a44928e6f1c36050409d8d931b4e37da019c02f0022014c303860503d20142017c60700a607a43028049006618142f082e5108e0004058860700a607a42ef85db0c0a182449285c10ae21cbc378802f1b260ecc7544059810e014c261860505c2181c0f48ea10fee0164a28805706123c3a043c5e3010e09cc13882d2810f014c5b14049820a3a82019c0330c0e014c0f486050b82000457989251d32159c75d403380a6021c5b7932304e2181c304820b040e008401980c5094e04b40638d93009236144b18d8c818f129c00880530c0e181449281131bee051c09e8e16818b181c3028026810f176c2f0824501f200840438251237d023e23687c308e501162848044811b0c1c284864b0fe22c8408e872b0b96023417940778b4e0e7203ac2fd115e3e1202dc2fd01b6140c14b8662807313c409f40238a12480a00cca591bce2a0a00ac5410a7e1ba400c401385fa0c94488400f801e19bc00993f1002a008c06e811f00ea157a011c01500b6004c9f8800f0596019c30380d509ee0cf43b087550a8e031a00ac01327e219bc30e91d32782003c16580670196008c06a87b30c8201dc84c80c4802719bc25f861b0026016c0078015059619bc30391db281218a42da8097011e035406f81ad0abe4f8c06285c501a60cec1c2803881ab016c033919a81a719bc6b9408f8cde023a062c66f00ce10ac2348f7e80b74f04062805b0cde034c19a88da81a719bc46d80d308260314069800f002a4f8c43040d3818a476c314849b237611f2068c07d0d95031602d800f0f6619bc0bf861d23a6129400a8bcd24be0b2c062893b05a903163038939058e3e7c9f1859880b719bc24a805b23b604ca02dc66f097e003c165866f0b8a5024314805b004601d4205891b08b216ea03ac00f276a50fc1c2810703cd008e0078023276a50fc24d828880b7016c2da802280b7502433785c501fe18a44c5866f092a502416f85c5001e0054205886105fa06d409a40398c9e0ce2011c66f0b8a102c0338d570b750056011922113e2091c4ef40138cde21e2007d42f0dea19bc25f861b237611f4002c6e5016e181c007801301a2037406f81ad0a2e3ee40418015007200040b682e1040a001402d854300ea0ac202dc55f15e6159c8a440398c0e16641698543040d0056337861b20da236c237832100b62022009c00f00ce004c2a18b1f0a3219040ad4013801e1b9405b80c7002a0bfc37280b70072000418e82c3002500e602782ff0dca00542b086fd086201fc1f989de802b003c37280b703ae031c00a80010189005603380b7001e1b9406380150072146200ac0e109f64c5c1698014818f19bc30d862f08320c8416a931506ae1712007c2ff00ce003c06380d101a6035428c84f91055003e05b8183092a003c17082ed0051003e0c184950052129c44d800f021605820c1c0b703060ba4014889b0006003c0858001063a05b41d38112830717d403a91c70bd617c405b80670cde490c25f862f05be13f41ba82c510260f2c14e81d4818b2bcc48a89a91342231449580c18c26031205bc0c11cd2315c20580b7084e0214410418184ba05f201cc641054200e20bfc66f0f9e19bc16f88da80770bfc01d4171a3c2175c207411f96c61712065c0cb1bde1cca07ac11f01ea4c842b0406182e24ed201bc03700c1006601b801882fb00dc91f40fb8b0a03ea0adc43b00b505262be8ad68287476c3e6413789124f92094c489029104960ed83f082470a8c1594111822208d411b8ee682233a6c1188e9c821b194c32d83431b110416000892481fb0ecc058405f8c06239402f40fb82b6044a050c4090965027e0338804813b01f40dd409580ce07a2026c0370099024e08a86ca812318046fc4045808a47e2047c6070a1900de000803710e100e614582f8806f027c07d8841007200dc04880931076023c16d8875242a0c1c391873710aa47bc3f9408f812202540478f1b20ae02848644039806e00e40488095011e1b6418e809d01fa2a0c48c88cd0612433482e8f2b02fe060404a80930cde50949a889050a6623ec486853b09de3daa07ec037013a0c7436c8091012a023c07e88ed06060bd4866905d0e4e05fc0c087a70cde50944cb8f0d134503f601b809d063a1b640488095011e0c1c866905d014305fc0c09242813b024404a88f3125e248c468830d0f7a1ca4395877d0fce13343da9219123d00de04880370a0e21d404e80a111e623443de93030251)))) (q (q (ReplayFast.packedGroup 6 0x47bd41438002201209ec001088104ee00088bc82730004214413780024d3a09ac001233104ce000895a825b0004462412b80023112094c001198904860008d0c823f00045a4411d80022eaa088c001195104360008d1c821700045c7410780022dea081c00116e903fe0008bb281f7000457240f980022bea079c00116c103be0008b2881cb00045b840e1800234ba06fc001191d03760008d4481b7000463040d780022c7206ac00117cd034e0008c6a81a3000448a40cb80022f4a063c001151503160008ac0816b000458440ad8002291a054c00114c1029e0008a9e814b000453b40a180022b3a04cc00115ed025e2be80b08113304400540879906168c58b40858782020626e800a80d70d84058401380820bf432686410c9e002c009829b0b06093c035838706860d1c18d8ef30ffe0f540c58153043101ae00982fd0536095c398801305fa0a6c1279329045a0c9c35a86630d1201ac12e81bf0e9e4b34973817d0db639fa039c64f086251bc0c640138c9e0bf4040864d00e604e4327864100820bf4193838706860c6c91180130ffe02bc12183d5010a19843a786b50d121b4c35f92cd105201ac97986b0810b01cc327864105fa19341a18041070e0c6c3ff930d0bca17bc4468fd880e701cc0bc864f0c82193417e83430e62004a039c62d0c8202dc03980830326021417e864f017a3b840c840858c9e0bf4040c24902060632039c64f0c8208b41938013066a2d5c3a780a7015e090c35a841b10524b9c96680710da643d40be83fd0d7d010605b80410536020403982bf12ce4e542128415010a0b92040c4b523b5010605584ff00e60bf414b83930102029c9ca8679045a0c9c172829b057e05bc04283f90082198418886b50d12106c0788180810313fc316804080e7035c0f88423016e0394039807980020faa039c0b7084607c4072838900aa0e4c6fa86b680df19dc01e40638c06484a008c01104990166008808880ab0044153405380220b22028c0112321011e0088526808300448dc403f8022170a01ec0110cbd00ce00885f8805f512c56440218022440c6c8400b805e2a540058041016200cc01e91db093601f4023803f001e0144699802117720d84151813680a300f48ed849b0016011c02885a515ba18e40298ac514ae0e7451e40538082002c01e83db006619cc01f829b01ce1cca028c033007a476c24d807d008e002c23f8041007e02c460c8a59158e0a8c08c836108a9011e01e8df1008e00f48ed849b141d011e00584f1015a37c401e4033815600f2005c047007a37c455b8011008200f4007867305fa00fc2828861052e18b40289285001621a4019824d0a89014601e800f008202c40a48ad4808f025c01e403f807a4fc454a802f94ae00bc01e84a920da00f2017c03f022600bc0d9804715ba076c59d8a80805f00fc5698113008e076c0178ac50252031a017c03d0ce213fc02381db0b4e2b74256802f00a218744964051807a12b43768143183a17a429c856d219e04541ad939b056900be0178f608093110c08c80d0808f011c5698a3d006a044c0d98add158a04643dd8a80808f3f1c01e4043860e049a020d3c1007900fe01e800f15a900f60008ada80670a6c149402f8e1a45ec58a8e50805717dc058402586ca02c2010c00f183500761228021237d004601980110cb6009430381e900aa3abc0e38491007e17842ed888d0022007432d80250c0e07a402a8eaf038e12440a9802f017a03cc9ac88d7007e176c2f189eb05aa0102012c03f00220ef40128001003a00bc303865b0c0a18245f28eb5008e2b3c53089250232093c08988d500560b5c0218a9e804b00745f280250079011e76e85df0bb618147a18575010d00960088159004900fe0088df50022007441b803e808700bc7978f0906523a3a020c011010200740ac802f0cb6194c30282c10152052a01fc0110cb2196c3048046807b004432c865b0c120592012c1531c19007600883c30162004432c86070cb6194c3048f1507520e9478e8f13101605a40b58e7d1c520f6c02989e51d664002008c011004a0ccc01786590ca617142048423084e0142008c01d0022178c302803d05a6012201ec02f003a3bfc0088ecd04ba36a407780250742181c304832705221c1c769832f1d164ddc01f8ea50272057c702401d8bc600f401285db0022196430285e10082138c12584a705aa00741728058808300bc01284230ca617142f1865b00220ccca3e8343003900f62ed85e108f20ccc01e8025093e0e5201ec03d01320094199802f0ca61714213827b014100f62ef85db002215d4302803d1b6201cc6cc403d808602641998025084e028412c841d04420edc21183a1005e181c32d86050c12018c05a803d190e03144528a3f1476291c2418f08807b00fc01e80411ba605ec6fb40438666178c01285df0bb600442ba803306ae010c04c802f0c0a109c050825905aa01bc7818ec100e715a410e406f804a0efc00880ef00de3b5476880791db1010e01f8043007a38240bd8de280df03bc01284230666129c23f841d0742141c3038121065e08b4351853324de0a441938d89000201ba019c02f0ca61712008c0110bb6178423c80250846109c1998409005e196432d8653094e17140288343021a00ca00ec605050d004601786530b8a09fc1cd86590666) (ReplayFast.packedGroup 6 0x262015c0ff00323d64015400581520014063803300fa00640dd803d83ae01fc0824033818e0064053800500fa04dc17f8149024d001605080a9000a3dbc00c803d0e2e031c03380010c7e024432584e901aa0154019805c807b03e405380c71ede006403380010c7e146c6bd872d0232076c020864b09d2035402a803c80830a9439d872b17b64c24333947101e2065412d828d0e1206e201ec09100b9001605380a1000a02a2014c0290001001609b8019007a0bfc027807d00c61e84020805b06b60d9c00093b50ac20874366809902720344059800480831bd420e804080b704dc070804301b5013e03380010846009201ec019007a013c00080250846016a02ec41f023d016e00c807d00c9013e03380fa807b13b41ad803d0376031a01ec1d70ac2041200cc03d026a00f400c8099028616840998005800a022417c4019801200f400c814101b5006601e80190282038200cc019007a05040904019807a00640a0809f0219006605b814300320c1c0a08110803310bc3228101043a50fc9da81d706b600643e2812f02ce04540de403d807a00042cf8098807b00f4023c37b0a56471a01ec0b7009e011c01e86f500f60392027c6f500f603ba023c6f500f6035a01ec37b04f202642b0821d03ae030201bc3c501d21d6c2ca4035802e01f2013c2fd02b600f2010c16d0ed1007e0358165066d006e1e280b8802f013c280942f003e127401b801b004e187c00b8433006a3d2402d82e7063a0a1c7888021008d016e9c580e709e5013ea17801b006e00d40278001020a0562027c0810001007e01a942f006e000400d8017015a029404c80f9009e03140388105003e031a027d42f002e00dc04c8001014a00d405684332152147408a835b024602a2023c10521f900de04d801ba85e005c2198e2500ba126401b84ab06fa20348c2815d1882055408a853703ae087409a81370106006a01bc26b285e087402e8105285e017400085390932005c2198627287a0d6c08a80992172006e04c8103016a032c083806d0035005e00b800f002e00dc1be8028806f005c31380bc802f140c0768017022a013c04c803701b20d6c04240378002005c08a805b0132013c09d8e25008e47a40898433015202340ed907121721e5438a80fd02d21c943d286d1029e05440348037150606cc095403783b614ec38e821502ea379c2b583ff006d023607980ef01ae0e04072408580020414030d0b90151016e02391e90c46013c219810503d20ba4751805b092e11e202dc001015202b406280a301f5011e0238627002e0bf402780610df2016a030c0470c4e0bf48f4806105fa0a5a030c62d00dd016e08281e90cc601ba023c19b002f0184a14843308d60d6c90d801700022964541803383b6034a00bd429026e000403085a7086611ac1ad94352436032445581130c46013c0428f49002e016c0238b6d03b6506427e879509ce1ce406a80330a6e155c3cd87170e5a04ac0d981490659011e5e38623025a032c08384fd0216023406a8027008e054c375405b8cee04140f4805a810b04dc00085a7178e0374065811d09de35dc8fd875f0a0e142404283e281bb04dc00081db283213bc06d80d3854a45c404c4061a852013c05a80d7054a10cc235835b000202640a39170803300640a085050032044407080b701be141406d830702b6140c090842f09fe043409986450c9e00a4080821d00c204d200cc13d02b618f427285031ede484c3ba801901a6043c04c40d3827a140c7b7801902b6034c54980dd060e04a209ec4e502b618f42818f6f0c961cec90992d70a0a047406d811101c213940dd82a50cba51c49848043045e047a094c4e515b2172409e401989fe056c31e850301f21424563860109ca14140868a830282484c96b8129060e197452c801903de049c0dd822f01e505062d08098827b462c04c40df8a0a000409e850502b6031406f83c50131037e27f8137000217fc27292130eea140c06f814101fe032c2648a5881bf037c54184c901a5050627281bb020a052410780a680ff01fc0144109a1a23f040a0909c818729644ee80fe808b139c0b28044817301ac0848f2301d1020e301800d1cc1020603880c480830094000402d817210da00fc4af0185001e08a84ff05fa062c0b3804100ce001c29691db0059001e27f811505fa062c020898727a2001c00f8081007e4994041408189fe04544c3804127a2007c00382fd03160afc0d48161010105b63af80e8828b17fc0a24159815202648b882a5018d02060ac808081630e94058416b891202c20b4c3af0161059624080b082c312f4907400b8a1e002a0adc4f90015056621d800a81ab1904005407385fe01ca05ec00f005101662218058817713a433a40b98a9a068a046c3070c7202dc273848b0119018603080ba816f02642d185a10b3e02d408e86f5000101ee2d1809880b301f427482fd00b2002a038c3630161019652c8a83124e06ea006c2a505460352004c04100e20bec14d80b70cee004c028800900ca1ccc07b8835017a2424770800c80e3315c0388417017101c617d829b0cee056462b8427001201c430f847d0be601ec2ba4159884e315c2dc8e69082e14ba0a9c1770015040630988bb02021f82000c00115d9027e000809e829700040b9406d800201b2016c001005905260008718828f)) (q (ReplayFast.packedGroup 6 0x7c03d8113005a009401f800502d6046401e800100820a946bd84550e261c5432487970ed611442e985110aad01060028a86807b00fc08c816b000a132c543402d800a2ba200bc017005900e600b944a806f005c0af401180c2005c0084033802e0202017c06100fd00ae03080508043005c55a401f802e2b2a00ec0171591006e00b8a3a8033005c425401580c2005402d803f0036018c034847f0072016400c82a5003a0454026928d0065007600b80570116009c03e84548037001401b4015801a009c00b805b00ae0094002801500be013c038847f007a006c0008021066d006e00b803d00ba01f402b803f0056076c7b3804d1505005600b805b00ae009400a801700c201f402b803f008e167c03b813f0081005602d8015002e015c0128001002e015c0b2807d003e1da43af80e90d1e006a00ac01700b6169402b807d004a19b403d801700ae00fc09f802e80270114000400580ca023c01f8005000e008c00a8a7300ce01bc08980130232008c00084cb15090056011885900b600741168fd3281a1f8438793990096045c0008015085e01d2032c007002e023c01f86030c260074002802300b629040488a7300ca464ca068239061601f4278841f15750246011806f0226046404886690fc21c3c6bd8a848123008c02d83071509001600b8005011f003404b4075803a1dc4a2440498c720f7a01fc027002e00fc0118a5b14b201ec08981b300ea28bc2d3804880eb005c52a800d14b2059403e80070046296c012868f0003035400040658362016a017c02f03b60512007c1710b9e17449b8400b8016003a029c01714fd010e00b8acc803b16b430985ab012200745448a5f00462bac03080430bce023a021c30100462bac030863905fe19542e28abf050a169419580430e6e1394290401d8b5616b40488075003a2a241838404803b297c011806f029a018403285c50ac6008c5758539003a2a2414286130ac618e418382a5261208cc39b945700a502462d68038811b005c013807c8117005c006802500ad01d6030807480f301842e2400982ae002203ac0790011014e029800880df01bc0044065858e0022024c0070c72053403e80650f1e1cdc024832d04aa2f6c1c18a4c805300a40384049807e015c03a8048811303dc0c3400b801601c2016c02d004a01ac05f400182b60002042c5a70249020e00b83888007000c34b40818006128a000c58f000101fe45a800080f71254000407980060c8203bc7cf000101d600187f680e31bb4000406f85b60002036c4b7000101a68e9800080cf187400040638c320002030c66f0001017e0018cc080bb000c490405b80062a6202cc003107d015e0018a92809f000c65140478006329a020c00313dd00fe0018a4e807b000c661403980062a7201bc003153500ce0018a34805f000c4e5402b80062c8a00dc00319a100660018a7a802711fc8fb8000801f000c16f8008801712a40004009a8120002003c0090002002c0038ae709da003c9e08aef02ca009400c881707e203542c78056801700040038ae70a0a056c561863d085e00340b28439001e2bba003c42300462bbc20f8a63000e2b448f480130225001e000841f15862be40038113186e141c00d800a800f008c577841f000e2b0a014c4a10001001e0038a62804f3f1c00040198b3e2be2009cac3000e002600b8ad0800f01c42d28038800b00040078ac880070004009800705ba000c00b8113001e00644308abb156a04640148005157201dc0048a388033002400080270006004c16e8113023200a427883db001e476c23f8018804f005c013800500f9009e00080170026003c568863900060b6453682a30056000400b8acd001e2b241ed80070ce6315c2d580271f6e0bac01b402b8056017c51d402b8006005c01740298002190c2e885cf00063e9c8ed4023801e000200cc53302e1004e46e8000800b02ac0004003800600049f880e6800700049f8800705fa3edc8ed84a10ce6000c1a2816303a23e8420580748007000c00080071f6e476c250867310c21cca001c00123b612847db85c10032001c17e8a59019e005c2b9800f0536218401f81e9000607540ad80050026015a00cc0011be2237c8ed40138a12447452e400da7820002003c0011f6e00042f2890f05ba19449f8800700261ae405886b7190e09a2003c0010ce607ac066808a800b042407e80b11f85000e000800f0711000600b80a10046001c08c811300460004001800505ae003409b807d1ede002400c868b239e00f41574023800204dc002807d00063dbc00c80cb14b21f443c6802b02060b5c0618023000a0bf4014402b8002041c52c80ff000a002405a80330195001e0008003000a002400380cb016a03fc52c810700560b5c0818033a7560262015cf6f0032000403e8137000e1f443b58a5901fe001417e81131d1200a606a815b00dd001e09b800100fa00640a54001883e02642118067000a00240828001000e01e403040038052000c01981d7000a19dc004801905fa07a460f8047026e0d041a380f50126238a014c033000a002404a807c8007001407f80590066001400480950066000c0eb802b0051000e0838005001202d40198f6f013207a406580032752040a019c07f000a002406380a90032041404e8005001204140548009015a259c14280c702ea) (q (ReplayFast.packedGroup 3 0x1ca005c07b05fe4e7400280130b6e16e40058c6301d5004e03c829508d2318c4cc8f9f163d002e63180050b7216dc01b81d70032000427482ff273a001c038847f007e038c0448167001601ac9f38f91078a289a005cd251a3204c405d4007807e0064012800500e211fc0058001066e1d9c21784e90cda009c00380490872167c0038ae300262afa005c019004a0014038847f007e002c046808480170234002807108fe0064012803f001601bc51982a508aa04640894019800e007400a803f00860064029801b0002046c2758020803700e4899801a8033167c00c8049239e014c0198d7b009a083c00d4005800a) (ReplayFast.packedGroup 2 0xd004600fc00a8005003201c423f80070002002403d8035022604640078031010e0a9418387bb0e96502c4948002801300a40024001800e0014038801900c600fc00080090106002c036805500761adc0358017005e316a004c2ff0a0a00ac05780090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34855 : (runProg 6 (evenMask 217) (s34855,get4 s34855 0) p34855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h78 h80 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3995 u93 93),(R Z6849 u99 99),(R u1 Z3 1)⟩,⟨Z958,Z4847,Z958,Z958⟩,⟨(R u7 Z1995 7),Z5446,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6130 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z185,Z4203,(R (R Z7130 u28 28) u99 99),Z185⟩,⟨(R u71 Z1175 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,(R Z5572 u93 93),Z2253,Z2253⟩,⟨Z3320,(R Z6314 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z389 1),(R Z4391 u93 93),(R Z7568 u28 28),(R u1 Z389 1)⟩,⟨Z1553,(R Z5197 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R (R Z5704 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z6500,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z687 78),Z4650,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1755,(R Z5341 u90 90),Z1755,Z1755⟩,⟨(R u52 Z2680 52),Z5958,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3752,Z6745,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4042,Z6887,(R u65 Z22 65)⟩,⟨Z1049,Z4884,Z1049,Z1049⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5486,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3059 121),(R Z6184 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4260 u90 90) u93 93),(R (R Z7220 u75 75) u99 99),(R Z268 u14 14)⟩,⟨(R Z1229 u84 84),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2274 107),Z5600,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3355,(R Z6362 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z470,Z4441,Z7631,Z470⟩,⟨(R (R Z1603 u93 93) u127 127),Z5239,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2467,(R Z5739 u117 117),Z2467,Z2467⟩,⟨Z3589,(R Z6560 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z4716 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R (R Z5362 u90 90) u127 127),Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z5986,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3801,Z6773,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4139 u20 20) u84 84),Z6929,(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5067 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z5516 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6222 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4306 u90 90),(R Z7313 u99 99),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5146 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z5633,Z2304,Z2304⟩,⟨Z3415,Z6406,Z3415,Z3415⟩⟩,⟨⟨Z551,Z4494,(R (R Z7734 u28 28) u99 99),Z551⟩,⟨(R Z1655 u80 80),Z5261,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2522 57),(R Z5778 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3633,(R Z6632 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4763 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5398 u90 90),Z1871,Z1871⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6026,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3859,Z6798,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4170 u20 20) u84 84),(R Z7016 u99 99),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z5540 u93 93),Z2177,Z2177⟩,⟨Z3229,Z6264,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z332 71),Z4347,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5173 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2345,(R Z5662 u127 127),Z2345,Z2345⟩,⟨Z3471,Z6440,Z3471,Z3471⟩⟩,⟨⟨(R Z596 u75 75),Z4560,(R Z7767 u28 28),(R Z596 u75 75)⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5848 u117 117),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3677,Z6720,Z3677,Z3677⟩⟩,⟨⟨(R Z887 u20 20),Z4801,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1934,(R Z5425 u93 93),Z1934,Z1934⟩,⟨(R u121 Z2952 121),Z6068,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z6823,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4004,Z6859,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z4854,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5452,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6138,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4216,(R Z7145 u99 99),(R Z191 u84 84)⟩,⟨Z1196,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1196,Z1196⟩,⟨Z2257,(R Z5579 u93 93),Z2257,Z2257⟩,⟨Z3324,(R (R Z6322 u80 80) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z418 65),(R Z4402 u93 93),(R Z7588 u28 28),(R u65 Z418 65)⟩,⟨Z1560,(R Z5206 u90 90),Z1560,Z1560⟩,⟨Z2404,Z5711,Z2404,Z2404⟩,⟨Z3548,Z6518,Z3548,Z3548⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4667,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1759,(R Z5346 u90 90),Z1759,Z1759⟩,⟨Z2722,Z5968,Z2722,Z2722⟩,⟨Z3759,(R Z6751 u75 75),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4123 u20 20) u84 84),(R Z6891 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4892,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5492,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3107,(R (R Z6194 u28 28) u75 75),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z288 78),(R Z4272 u90 90),(R (R Z7249 u28 28) u75 75),(R u78 Z288 78)⟩,⟨(R u57 Z1248 57),(R (R Z5131 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2278 107),Z5606,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3373,Z6370,Z3373,Z3373⟩⟩,⟨⟨Z481,Z4462,(R Z7648 u28 28),Z481⟩,⟨Z1614,Z5245,Z1614,Z1614⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5746 u127 127),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3595,(R Z6576 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R Z4732 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1826 52),(R (R Z5369 u90 90) u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 Z2792 62),Z5994,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3809,(R Z6782 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4148 u20 20) u84 84),(R Z6961 u28 28),(R u1 Z42 1)⟩,⟨Z1114,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨Z2145,(R Z5521 u93 93),Z2145,Z2145⟩,⟨(R u62 Z3191 62),(R Z6236 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4311 u90 90) u127 127),(R Z7356 u28 28),(R u71 Z319 71)⟩,⟨Z1374,(R (R Z5151 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2316,(R Z5642 u127 127),Z2316,Z2316⟩,⟨Z3425,(R Z6411 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z559,Z4514,(R Z7740 u28 28),Z559⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z5821,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z6652 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R Z4770 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R (R Z5407 u90 90) u127 127),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6034 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,Z6806,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7046 u75 75) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5090 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R Z5545 u93 93),Z2186,Z2186⟩,⟨(R Z3233 u64 64),Z6280,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4364,(R Z7465 u80 80),(R u7 Z336 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z5671 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3495,Z6452,Z3495,Z3495⟩⟩,⟨⟨Z615,Z4570,(R Z7800 u99 99),Z615⟩,⟨Z1734,(R Z5303 u117 117),Z1734,Z1734⟩,⟨(R u52 Z2623 52),(R (R Z5859 u117 117) u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3712,Z6725,Z3712,Z3712⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4820 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),(R (R Z5430 u93 93) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2956 121),Z6080,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3895,Z6831,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4019,(R Z6865 u99 99),(R u1 Z14 1)⟩,⟨Z1024,Z4861,Z1024,Z1024⟩,⟨(R u71 Z2023 71),Z5462,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6168,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4230,(R Z7157 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5116 u20 20) u84 84),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2261,Z5587,Z2261,Z2261⟩,⟨Z3331,(R Z6336 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),(R Z7593 u28 28),(R u65 Z431 65)⟩,⟨Z1577,(R Z5223 u93 93),Z1577,Z1577⟩,⟨(R u107 Z2432 107),Z5725,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,(R Z6536 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4686,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1763,(R (R Z5351 u90 90) u127 127),Z1763,Z1763⟩,⟨Z2735,(R Z5972 u80 80),Z2735,Z2735⟩,⟨Z3764,(R Z6756 u75 75),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4128 u20 20) u84 84) u90 90),Z6895,(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5058 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R (R Z5505 u117 117) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3120,(R Z6202 u75 75),Z3120,Z3120⟩⟩,⟨⟨Z296,(R Z4283 u90 90),(R (R Z7254 u28 28) u75 75),Z296⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5136 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2282,Z5611,Z2282,Z2282⟩,⟨Z3382,Z6378,Z3382,Z3382⟩⟩,⟨⟨Z514,Z4470,(R Z7688 u28 28),Z514⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5250,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2491 104),Z5761,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3611,Z6588,Z3611,Z3611⟩⟩,⟨⟨Z775,(R (R (R Z4754 u20 20) u84 84) u93 93),Z775,Z775⟩,⟨Z1833,(R Z5375 u90 90),Z1833,Z1833⟩,⟨(R Z2848 u56 56),(R Z6002 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,(R (R Z6786 u80 80) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4160 u20 20) u84 84),(R Z6985 u99 99),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2160,(R (R Z5528 u93 93) u117 117),Z2160,Z2160⟩,⟨(R u126 Z3199 126),Z6244,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R Z7403 u80 80),(R u71 Z324 71)⟩,⟨(R Z1391 u75 75),(R (R (R Z5156 u20 20) u84 84) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2321,(R (R Z5649 u117 117) u127 127),Z2321,Z2321⟩,⟨Z3437,Z6418,Z3437,Z3437⟩⟩,⟨⟨(R Z572 u28 28),Z4528,(R (R Z7748 u28 28) u99 99),(R Z572 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5273 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2572 52),(R Z5827 u127 127),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3651,Z6692,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z853 65),Z4779,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1919,Z1919⟩,⟨(R u57 Z2944 57),(R Z6044 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3874,Z6810,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4183 u20 20) u84 84),(R (R Z7075 u80 80) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5095 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2221 107),(R (R Z5562 u93 93) u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3302 126),(R Z6296 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4370 u93 93),(R Z7494 u99 99),(R u7 Z342 7)⟩,⟨Z1464,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z5691,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,Z6464,Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4587 u127 127),(R Z7831 u99 99),Z625⟩,⟨Z1741,(R Z5312 u127 127),Z1741,Z1741⟩,⟨(R Z2661 u116 116),(R Z5894 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3727,Z6732,Z3727,Z3727⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4837 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1961 104),Z5435,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2960 121),(R Z6104 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z6839 u28 28),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4026,Z6880,(R u1 Z18 1)⟩,⟨Z1041,(R Z4867 u127 127),Z1041,Z1041⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5481,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z3046 121),(R (R Z6176 u75 75) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4251 u127 127),(R (R (R Z7195 u75 75) u80 80) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R Z5121 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u107 Z2270 107),Z5592,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3341,Z6350,Z3341,Z3341⟩⟩,⟨⟨Z456,(R (R Z4419 u93 93) u127 127),(R Z7605 u99 99),Z456⟩,⟨Z1585,(R Z5230 u93 93),Z1585,Z1585⟩,⟨(R Z2451 u127 127),Z5732,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z6546 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R Z4692 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5356 u90 90),Z1788,Z1788⟩,⟨Z2743,Z5978,Z2743,Z2743⟩,⟨Z3782,(R Z6761 u75 75),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R (R Z6910 u75 75) u99 99),(R u65 Z34 65)⟩,⟨Z1089,(R (R Z5062 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u121 Z2119 121),(R Z5511 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6210 u75 75),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4291 u90 90),(R (R Z7265 u75 75) u99 99),(R u7 Z306 7)⟩,⟨Z1353,(R (R Z5141 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2288,Z5625,Z2288,Z2288⟩,⟨Z3388,Z6392,Z3388,Z3388⟩⟩,⟨⟨Z546,Z4484,(R Z7705 u99 99),Z546⟩,⟨Z1643,(R Z5254 u117 117),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z5769,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z6604 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4758 u20 20) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u104 Z1857 104),(R Z5391 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2858 120),Z6014,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3835,(R Z6792 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4165 u20 20) u84 84),(R Z6997 u28 28),(R u65 Z66 65)⟩,⟨Z1129,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨Z2167,(R Z5535 u93 93),Z2167,Z2167⟩,⟨(R u126 Z3205 126),(R Z6254 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4332,(R (R Z7427 u80 80) u99 99),(R u71 Z328 71)⟩,⟨Z1427,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1427,Z1427⟩,⟨Z2336,Z5656,Z2336,Z2336⟩,⟨Z3446,Z6426,Z3446,Z3446⟩⟩,⟨⟨Z592,Z4546,(R Z7755 u28 28),Z592⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z5838,Z2596,Z2596⟩,⟨Z3668,(R Z6714 u75 75),Z3668,Z3668⟩⟩,⟨⟨Z869,(R Z4794 u90 90),Z869,Z869⟩,⟨(R Z1923 u117 117),(R Z5420 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2948 57),Z6058,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3878,Z6817,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4192 u90 90),Z7098,(R Z164 u20 20)⟩,⟨(R u71 Z1169 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R (R Z2239 u75 75) u99 99) 107),(R Z5567 u93 93),(R u107 (R (R Z2239 u75 75) u99 99) 107),(R u107 (R (R Z2239 u75 75) u99 99) 107)⟩,⟨(R u126 Z3306 126),(R Z6304 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4376 u93 93),(R Z7515 u99 99),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5697 u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3521,Z6490,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),(R Z4635 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1749,(R (R Z5334 u90 90) u93 93),Z1749,Z1749⟩,⟨(R Z2665 u99 99),(R Z5915 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3737,Z6740,Z3737,Z3737⟩⟩,⟨⟨(R Z940 u20 20),Z4842,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6116,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z3986 u90 90),(R Z6844 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u93 93),Z6852,(R u1 Z4 1)⟩,⟨Z961,(R Z4848 u127 127),Z961,Z961⟩,⟨(R u7 Z1996 7),Z5447,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6132 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z188 u84 84),Z4206,(R Z7134 u28 28),(R Z188 u84 84)⟩,⟨Z1177,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1177,Z1177⟩,⟨Z2254,(R (R Z5573 u93 93) u117 117),Z2254,Z2254⟩,⟨Z3321,(R Z6316 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u93 93),(R Z7571 u99 99),(R u1 Z392 1)⟩,⟨Z1554,(R Z5200 u90 90),Z1554,Z1554⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5707 u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3545,(R Z6506 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z695 78),Z4652,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1756,(R Z5342 u90 90),Z1756,Z1756⟩,⟨(R (R u52 (R Z2689 u20 20) 52) u56 56),Z5960,(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R u52 (R Z2689 u20 20) 52) u56 56)⟩,⟨Z3756,(R Z6748 u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4046 u127 127),Z6888,(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),Z4887,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5487 u127 127),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6186 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4263 u90 90),(R (R Z7238 u28 28) u75 75),(R Z269 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5127 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2275 107),Z5601,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3357,(R Z6363 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z473 78),Z4443,(R Z7633 u28 28),(R u78 Z473 78)⟩,⟨(R Z1604 u127 127),Z5240,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5741,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3591,(R Z6568 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4719 u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z5363 u90 90),Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z5988,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z6779 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4140 u20 20) u84 84),Z6931,(R u1 Z39 1)⟩,⟨Z1108,(R (R Z5068 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2136,(R (R Z5517 u93 93) u117 117),Z2136,Z2136⟩,⟨(R u62 Z3182 62),(R Z6224 u75 75),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4307 u90 90),(R Z7322 u28 28),(R u7 Z316 7)⟩,⟨Z1368,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1368,Z1368⟩,⟨Z2306,(R Z5634 u117 117),Z2306,Z2306⟩,⟨Z3420,Z6408,Z3420,Z3420⟩⟩,⟨⟨Z553,(R Z4498 u117 117),(R Z7735 u28 28),Z553⟩,⟨(R Z1656 u80 80),Z5262,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2535 121),(R Z5784 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,(R Z6638 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z5401 u90 90),Z1876,Z1876⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6028,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3860,(R Z6799 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4171 u20 20) u84 84),(R Z7018 u99 99),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R (R Z5541 u93 93) u127 127),Z2180,Z2180⟩,⟨Z3230,(R Z6268 u99 99),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z333 71),Z4350,(R (R Z7449 u28 28) u80 80),(R u71 Z333 71)⟩,⟨(R Z1443 u90 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2346,Z5665,Z2346,Z2346⟩,⟨Z3472,Z6446,Z3472,Z3472⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),Z4562,(R Z7778 u99 99),(R (R Z597 u75 75) u80 80)⟩,⟨Z1724,(R Z5299 u117 117),Z1724,Z1724⟩,⟨Z2613,(R Z5852 u127 127),Z2613,Z2613⟩,⟨Z3707,(R Z6721 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z897,Z4807,Z897,Z897⟩,⟨(R Z1945 u40 40),(R Z5426 u93 93),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2953 121),Z6070,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,Z6825,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4006,Z6860,(R u1 Z11 1)⟩,⟨(R Z968 u84 84),Z4857,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5453 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3018,Z6148,Z3018,Z3018⟩⟩,⟨⟨(R Z192 u84 84),Z4221,(R Z7152 u99 99),(R Z192 u84 84)⟩,⟨(R Z1203 u20 20),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2258,(R (R Z5582 u93 93) u117 117),Z2258,Z2258⟩,⟨Z3325,(R (R Z6324 u80 80) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4404 u93 93),(R Z7589 u28 28),(R u65 Z421 65)⟩,⟨Z1563,(R (R Z5207 u90 90) u127 127),Z1563,Z1563⟩,⟨Z2415,(R Z5713 u117 117),Z2415,Z2415⟩,⟨Z3550,Z6524,Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4668,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1760,(R Z5347 u90 90),Z1760,Z1760⟩,⟨Z2723,(R Z5969 u80 80),Z2723,Z2723⟩,⟨Z3760,(R Z6752 u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4124 u20 20) u84 84),Z6892,(R u65 Z27 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4893 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2078 104),(R Z5498 u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3116,(R (R Z6196 u28 28) u75 75),Z3116,Z3116⟩⟩,⟨⟨(R u78 Z290 78),(R Z4274 u90 90),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u78 Z290 78)⟩,⟨(R u121 Z1276 121),(R (R Z5132 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2279,(R Z5607 u127 127),Z2279,Z2279⟩,⟨Z3375,Z6372,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z484 78),Z4464,(R Z7649 u28 28),(R u78 Z484 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5246 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2482 104),(R Z5748 u117 117),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3596,Z6577,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4751 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5371 u90 90),Z1827,Z1827⟩,⟨Z2825,Z5996,Z2825,Z2825⟩,⟨Z3820,(R (R Z6783 u28 28) u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4149 u20 20) u84 84),(R Z6964 u99 99),(R u1 Z43 1)⟩,⟨Z1116,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1116,Z1116⟩,⟨Z2151,(R Z5522 u93 93),Z2151,Z2151⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6238,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4314 u93 93),(R Z7361 u28 28),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5152 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2318,Z5645,Z2318,Z2318⟩,⟨Z3427,(R Z6412 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z561,Z4516,(R (R Z7741 u28 28) u99 99),Z561⟩,⟨(R u1 Z1663 1),(R Z5267 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z5822 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z6660,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),Z4771,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5410 u90 90),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z6036 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,Z6807,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7049 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z5549 u93 93),Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z6284,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4366 u127 127),(R (R Z7468 u80 80) u99 99),(R u7 Z337 7)⟩,⟨Z1458,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1458,Z1458⟩,⟨(R u62 Z2356 62),Z5681,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R Z6454 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z618,Z4582,(R Z7802 u99 99),Z618⟩,⟨Z1735,(R Z5306 u127 127),Z1735,Z1735⟩,⟨Z2632,(R Z5864 u117 117),Z2632,Z2632⟩,⟨Z3713,Z6727,Z3713,Z3713⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4825 u93 93) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1952 104),Z5431,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2957 121),Z6086,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z6832 u99 99),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R Z6866 u99 99),(R u1 Z15 1)⟩,⟨Z1025,Z4862,Z1025,Z1025⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5463 u127 127),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3029 57),(R Z6170 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4234,(R Z7179 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R (R Z5117 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2262,Z5588,Z2262,Z2262⟩,⟨Z3333,(R Z6338 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z436 u75 75),(R Z4415 u93 93),(R Z7594 u28 28),(R Z436 u75 75)⟩,⟨Z1578,(R Z5224 u93 93),Z1578,Z1578⟩,⟨(R u107 Z2434 107),(R Z5728 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,(R Z6538 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨Z1764,(R Z5352 u90 90),Z1764,Z1764⟩,⟨Z2738,Z5974,Z2738,Z2738⟩,⟨Z3776,(R (R Z6757 u75 75) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4130 u20 20) u84 84),Z6897,(R u65 Z31 65)⟩,⟨Z1080,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5508 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3121 u116 116),(R Z6204 u75 75),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4284 u90 90),(R (R Z7256 u28 28) u75 75),(R u7 Z303 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2283,(R Z5613 u117 117),Z2283,Z2283⟩,⟨Z3384,Z6380,Z3384,Z3384⟩⟩,⟨⟨(R Z515 u43 43),Z4472,(R Z7693 u28 28),(R Z515 u43 43)⟩,⟨Z1633,Z5251,Z1633,Z1633⟩,⟨(R u104 Z2497 104),Z5762,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3613,Z6592,Z3613,Z3613⟩⟩,⟨⟨Z777,(R (R Z4755 u20 20) u84 84),Z777,Z777⟩,⟨(R u52 Z1834 52),(R Z5380 u90 90),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2849 u56 56),(R Z6004 u99 99),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3825,(R Z6787 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4162 u20 20) u84 84),(R Z6992 u28 28),(R u65 Z63 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2161,(R Z5530 u93 93),Z2161,Z2161⟩,⟨(R u126 Z3200 126),Z6246,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4322,(R (R Z7404 u80 80) u99 99),(R u71 Z325 71)⟩,⟨(R Z1392 u75 75),(R (R Z5165 u20 20) u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2330,(R Z5652 u127 127),Z2330,Z2330⟩,⟨Z3441,Z6420,Z3441,Z3441⟩⟩,⟨⟨Z586,Z4530,(R (R Z7750 u28 28) u99 99),Z586⟩,⟨(R u65 Z1694 65),Z5275,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2573 52),(R Z5833 u117 117),(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3661,Z6700,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),(R Z4783 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R (R Z5417 u90 90) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6046,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,(R Z6811 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4184 u20 20) u84 84),(R Z7078 u80 80),Z141⟩,⟨(R u71 Z1163 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5564 u93 93),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3303 126),(R Z6298 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4371 u93 93),(R Z7502 u28 28),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),(R (R Z5185 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2377 126),(R Z5692 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,(R Z6468 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z626 78),Z4623,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1743,(R Z5315 u90 90),Z1743,Z1743⟩,⟨(R (R Z2662 u99 99) u116 116),Z5902,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3729,(R Z6733 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z917,Z4838,Z917,Z917⟩,⟨(R u104 Z1963 104),Z5437,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2961 121),(R Z6110 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z6840 u28 28),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R Z6884 u75 75),(R u65 Z19 65)⟩,⟨Z1044,Z4877,Z1044,Z1044⟩,⟨(R u104 Z2067 104),Z5482,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6178 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4254 u90 90),(R (R Z7198 u75 75) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5122 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2271 107),Z5596,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,Z6354,Z3351,Z3351⟩⟩,⟨⟨(R Z461 u14 14),Z4422,(R Z7614 u99 99),(R Z461 u14 14)⟩,⟨(R Z1600 u93 93),(R (R Z5231 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2454,(R Z5734 u117 117),Z2454,Z2454⟩,⟨Z3574,(R Z6548 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u43 43),(R Z5357 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2744,Z5980,Z2744,Z2744⟩,⟨Z3783,(R Z6763 u75 75),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4135 u20 20) u84 84) u93 93),Z6920,Z35⟩,⟨(R Z1098 u30 30),(R (R Z5063 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5513 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6212 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4292 u90 90),(R Z7269 u75 75),(R u7 Z308 7)⟩,⟨Z1358,(R (R Z5142 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2294,Z5630,Z2294,Z2294⟩,⟨Z3390,Z6398,Z3390,Z3390⟩⟩,⟨⟨Z547,Z4486,(R Z7712 u99 99),Z547⟩,⟨Z1650,Z5256,Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z5772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,Z6608,Z3619,Z3619⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4760 u20 20) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1859,(R Z5395 u90 90),Z1859,Z1859⟩,⟨(R (R Z2877 u117 117) u127 127),Z6016,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3837,Z6793,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4166 u20 20) u84 84),(R Z6998 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5536 u93 93),Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R Z6256 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4340,(R (R Z7437 u80 80) u99 99),(R u71 Z329 71)⟩,⟨Z1430,(R (R Z5170 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2339,Z5657,Z2339,Z2339⟩,⟨Z3447,Z6428,Z3447,Z3447⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4548,(R Z7756 u28 28),(R (R Z593 u75 75) u80 80)⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5839 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3671,(R Z6716 u80 80),Z3671,Z3671⟩⟩,⟨⟨Z882,(R (R Z4795 u90 90) u117 117),Z882,Z882⟩,⟨Z1924,(R Z5421 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6060,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,Z6818,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4195,(R Z7100 u99 99),(R Z165 u20 20)⟩,⟨(R u71 Z1171 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R (R Z2240 u75 75) u99 99) 107),(R (R Z5568 u93 93) u117 117),(R u107 (R (R Z2240 u75 75) u99 99) 107),(R u107 (R (R Z2240 u75 75) u99 99) 107)⟩,⟨Z3317,(R Z6308 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4379 u93 93),Z7516,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u126 Z1541 126),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),Z5700,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z6492,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z683 78),Z4643,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1750,(R (R Z5338 u90 90) u93 93),Z1750,Z1750⟩,⟨(R u52 Z2668 52),Z5918,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3738,(R Z6741 u99 99),Z3738,Z3738⟩⟩,⟨⟨(R Z941 u20 20),Z4843,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5442 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,Z6118,Z2965,Z2965⟩,⟨Z3990,(R Z6845 u28 28),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R Z6856 u99 99),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z4849,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z5448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6134,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z189,Z4208,(R Z7136 u28 28),Z189⟩,⟨Z1182,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨Z2255,(R (R Z5576 u93 93) u127 127),Z2255,Z2255⟩,⟨Z3322,(R Z6318 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R Z4399 u93 93),(R Z7578 u28 28),(R u1 Z398 1)⟩,⟨Z1555,(R Z5201 u90 90),Z1555,Z1555⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5709,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3546,(R Z6508 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z696 78),Z4654,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1757,(R Z5344 u90 90),Z1757,Z1757⟩,⟨(R (R u52 (R Z2691 u20 20) 52) u56 56),(R Z5962 u75 75),(R (R u52 (R Z2691 u20 20) 52) u56 56),(R (R u52 (R Z2691 u20 20) 52) u56 56)⟩,⟨Z3757,(R (R Z6749 u75 75) u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4121 u20 20) u84 84),Z6889,(R u65 Z24 65)⟩,⟨(R Z1072 u117 117),Z4889,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2074 104),Z5488,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3071,(R Z6188 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z270,(R Z4266 u90 90),(R (R Z7241 u75 75) u99 99),Z270⟩,⟨(R u57 Z1242 57),(R (R Z5128 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2276 107),Z5603,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3359,Z6366,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z477 78),Z4450,(R Z7643 u28 28),(R u78 Z477 78)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5241,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2477 u64 64),(R Z5742 u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3593,Z6570,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4730 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1821 52),(R Z5366 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2789 62),(R Z5990 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3805,(R Z6780 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4142 u20 20) u84 84),(R (R Z6939 u80 80) u99 99),(R u1 Z40 1)⟩,⟨Z1110,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1110,Z1110⟩,⟨Z2140,(R Z5519 u93 93),Z2140,Z2140⟩,⟨(R u62 Z3188 62),(R Z6232 u75 75),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4308 u90 90),Z7334,(R u7 Z317 7)⟩,⟨Z1369,(R (R Z5149 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2310,Z5636,Z2310,Z2310⟩,⟨Z3422,(R Z6409 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z555,Z4506,(R Z7737 u28 28),Z555⟩,⟨(R Z1657 u80 80),Z5263,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2541 121),(R Z5788 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z6644 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4766 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R (R Z5402 u90 90) u127 127),Z1879,Z1879⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6030,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3861,Z6800,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4172 u20 20) u84 84),(R Z7021 u99 99),Z88⟩,⟨(R u7 Z1143 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z5543 u93 93),Z2183,Z2183⟩,⟨Z3231,Z6272,Z3231,Z3231⟩⟩,⟨⟨Z334,(R Z4356 u117 117),(R (R Z7450 u28 28) u80 80),Z334⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2348,Z5666,Z2348,Z2348⟩,⟨Z3473,Z6448,Z3473,Z3473⟩⟩,⟨⟨(R Z598 u80 80),Z4564,(R Z7797 u99 99),(R Z598 u80 80)⟩,⟨Z1726,Z5301,Z1726,Z1726⟩,⟨(R u52 Z2619 52),(R Z5853 u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3708,Z6723,Z3708,Z3708⟩⟩,⟨⟨Z909,Z4808,Z909,Z909⟩,⟨Z1949,(R (R Z5427 u93 93) u117 117),Z1949,Z1949⟩,⟨(R u121 Z2954 121),(R Z6074 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3885,(R Z6829 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4010,Z6862,(R u1 Z12 1)⟩,⟨Z969,(R Z4858 u127 127),Z969,Z969⟩,⟨(R u71 Z2018 71),Z5456,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6154,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z194,Z4224,(R Z7154 u99 99),Z194⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2259,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2259,Z2259⟩,⟨Z3326,(R Z6328 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4407 u93 93) u117 117),(R (R Z7590 u28 28) u99 99),(R u65 Z422 65)⟩,⟨Z1566,Z5210,Z1566,Z1566⟩,⟨(R Z2423 u43 43),Z5715,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,Z6532,Z3563,Z3563⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4670 u127 127),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1761,(R (R Z5348 u90 90) u117 117),Z1761,Z1761⟩,⟨Z2729,(R Z5970 u80 80),Z2729,Z2729⟩,⟨Z3762,(R Z6753 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6893,(R u65 Z28 65)⟩,⟨Z1076,(R (R Z4900 u117 117) u127 127),Z1076,Z1076⟩,⟨Z2083,(R Z5499 u117 117),Z2083,Z2083⟩,⟨(R Z3118 u116 116),(R Z6198 u75 75),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4275 u90 90),(R (R Z7251 u28 28) u75 75),(R u78 Z291 78)⟩,⟨(R u121 Z1277 121),(R (R Z5133 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z5609,Z2280,Z2280⟩,⟨Z3376,(R Z6374 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z490 u90 90),(R Z4466 u127 127),(R Z7651 u28 28),(R Z490 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5247,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2485 104),(R (R Z5749 u117 117) u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3609,Z6580,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1828 52),(R (R Z5372 u90 90) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2836,Z5998,Z2836,Z2836⟩,⟨Z3821,(R Z6784 u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4150 u20 20) u84 84),(R Z6972 u28 28),(R u1 Z44 1)⟩,⟨Z1119,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1119,Z1119⟩,⟨Z2157,(R Z5525 u93 93),Z2157,Z2157⟩,⟨(R u126 Z3195 126),Z6240,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4315 u93 93),Z7364,(R u71 Z321 71)⟩,⟨(R Z1388 u75 75),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2319,(R Z5646 u127 127),Z2319,Z2319⟩,⟨Z3428,Z6414,Z3428,Z3428⟩⟩,⟨⟨Z564,Z4523,(R Z7744 u28 28),Z564⟩,⟨(R u1 Z1666 1),Z5269,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z5823,Z2560,Z2560⟩,⟨Z3647,Z6664,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),Z4772,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R Z5411 u90 90) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2942 57),Z6040,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3868,(R Z6808 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7069 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R (R Z5550 u93 93) u127 127),Z2188,Z2188⟩,⟨(R Z3235 u64 64),Z6292,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4367 u127 127),(R (R Z7470 u80 80) u99 99),(R u7 Z339 7)⟩,⟨Z1459,(R (R Z5181 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u62 Z2360 62),(R Z5686 u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R Z6456 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z620 u14 14),Z4584,(R Z7827 u99 99),(R Z620 u14 14)⟩,⟨Z1736,(R Z5308 u117 117),Z1736,Z1736⟩,⟨Z2657,(R (R Z5871 u117 117) u127 127),Z2657,Z2657⟩,⟨Z3715,Z6728,Z3715,Z3715⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4826,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z5432,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2958 121),Z6092,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3931,Z6833,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4023,Z6870,(R u1 Z16 1)⟩,⟨Z1032,Z4863,Z1032,Z1032⟩,⟨(R u104 Z2061 104),Z5466,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3031 57),(R Z6172 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R Z7185 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5119 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2264 u43 43),Z5590,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3337,(R Z6340 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z440,(R Z4416 u93 93),(R Z7596 u28 28),Z440⟩,⟨Z1579,(R Z5228 u93 93),Z1579,Z1579⟩,⟨(R u107 Z2438 107),Z5730,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R (R Z6542 u28 28) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R Z4690 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z5353 u90 90),Z1771,Z1771⟩,⟨Z2740,Z5976,Z2740,Z2740⟩,⟨Z3778,(R Z6758 u75 75),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4131 u20 20) u84 84),Z6898,(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5060 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z5509 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3123 u116 116),(R (R Z6206 u75 75) u99 99),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4288 u90 90),(R (R Z7258 u75 75) u99 99),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5138 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2285,Z5615,Z2285,Z2285⟩,⟨Z3385,Z6386,Z3385,Z3385⟩⟩,⟨⟨(R Z518 u43 43),Z4474,(R Z7694 u28 28),(R Z518 u43 43)⟩,⟨Z1637,Z5252,Z1637,Z1637⟩,⟨(R Z2503 u80 80),(R Z5767 u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3614,Z6600,Z3614,Z3614⟩⟩,⟨⟨Z778,(R (R Z4756 u20 20) u84 84),Z778,Z778⟩,⟨(R u52 Z1838 52),(R (R Z5381 u90 90) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2850 u56 56),Z6006,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,(R Z6789 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4163 u20 20) u84 84),(R (R Z6994 u28 28) u99 99),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2162,(R (R Z5531 u93 93) u127 127),Z2162,Z2162⟩,⟨(R u126 Z3202 126),Z6248,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4326,(R (R Z7413 u28 28) u80 80),(R u71 Z326 71)⟩,⟨(R Z1393 u75 75),(R (R Z5166 u20 20) u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2332,Z5653,Z2332,Z2332⟩,⟨Z3443,(R Z6422 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z587,Z4534,(R (R Z7751 u28 28) u99 99),Z587⟩,⟨(R u65 Z1695 65),Z5285,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2576 52),(R (R Z5834 u117 117) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3663,Z6708,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R Z4787 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R Z5418 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6054,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,Z6812,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7079 u80 80),(R Z162 u20 20)⟩,⟨(R u71 Z1165 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R (R Z2237 u75 75) u99 99) 107),(R (R Z5565 u93 93) u127 127),(R u107 (R (R Z2237 u75 75) u99 99) 107),(R u107 (R (R Z2237 u75 75) u99 99) 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6300 u80 80),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4374 u93 93),(R Z7505 u99 99),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2380 126),(R Z5694 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z6472,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z629 78),Z4624,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1744,(R Z5325 u90 90),Z1744,Z1744⟩,⟨(R (R Z2663 u99 99) u116 116),Z5906,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3733,Z6735,Z3733,Z3733⟩⟩,⟨⟨Z928,Z4839,Z928,Z928⟩,⟨(R u104 Z1965 104),Z5438,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2962 121),(R Z6112 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3983,(R (R Z6841 u28 28) u99 99),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4028,Z6885,(R u65 Z20 65)⟩,⟨Z1046,(R Z4882 u127 127),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5483,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z3048 121),(R Z6180 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4255 u90 90),(R Z7207 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2272 107),(R Z5597 u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,Z6358,Z3352,Z3352⟩⟩,⟨⟨(R Z462 u14 14),Z4430,(R Z7615 u99 99),(R Z462 u14 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5233 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2458,Z5736,Z2458,Z2458⟩,⟨Z3575,(R Z6554 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R Z4706 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),(R (R Z5359 u90 90) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2745,Z5982,Z2745,Z2745⟩,⟨Z3799,(R Z6764 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4136 u20 20) u84 84) u93 93),Z6923,(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5514 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6218 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4294 u90 90),(R (R Z7274 u75 75) u99 99),(R u7 Z311 7)⟩,⟨Z1360,(R (R Z5143 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2295,(R Z5631 u127 127),Z2295,Z2295⟩,⟨Z3412,Z6400,Z3412,Z3412⟩⟩,⟨⟨Z548,Z4488,(R Z7714 u99 99),Z548⟩,⟨(R Z1653 u80 80),(R Z5257 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2518 57),(R Z5773 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z6614,Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z4761 u20 20) u84 84),Z811,Z811⟩,⟨(R u104 Z1862 104),(R (R Z5396 u90 90) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6018,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3854,Z6794,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4167 u20 20) u84 84),Z7003,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z5537 u93 93),Z2173,Z2173⟩,⟨(R u126 Z3209 126),Z6258,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4344,(R (R Z7444 u28 28) u80 80),(R u71 Z330 71)⟩,⟨Z1439,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1439,Z1439⟩,⟨Z2342,(R Z5659 u117 117),Z2342,Z2342⟩,⟨Z3469,Z6434,Z3469,Z3469⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),Z4558,(R Z7758 u28 28),(R (R Z594 u75 75) u80 80)⟩,⟨Z1713,Z5293,Z1713,Z1713⟩,⟨(R (R Z2608 u116 116) u118 118),Z5841,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3672,Z6718,Z3672,Z3672⟩⟩,⟨⟨Z884,(R Z4797 u90 90),Z884,Z884⟩,⟨Z1931,(R Z5423 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z6062 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,(R Z6819 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4196,(R Z7121 u99 99),(R Z166 u20 20)⟩,⟨(R u71 Z1172 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R (R Z2241 u75 75) u99 99) 107),(R Z5570 u93 93),(R u107 (R (R Z2241 u75 75) u99 99) 107),(R u107 (R (R Z2241 u75 75) u99 99) 107)⟩,⟨Z3318,(R (R Z6310 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4383 u93 93),(R Z7522 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5194 u90 90) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2388 126),(R Z5701 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,(R Z6496 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z684 78),Z4644,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1752,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1752,Z1752⟩,⟨(R u52 Z2669 52),Z5954,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3739,Z6742,Z3739,Z3739⟩⟩,⟨⟨(R Z942 u20 20),Z4844,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),Z5443,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6120,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3992,(R Z6847 u28 28),Z3992,Z3992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,Z6857,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z4853,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5450 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6136,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4215,(R Z7138 u99 99),(R Z190 u84 84)⟩,⟨Z1184,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1184,Z1184⟩,⟨Z2256,(R (R Z5577 u93 93) u117 117),Z2256,Z2256⟩,⟨Z3323,(R Z6320 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z404 1),(R Z4400 u93 93),(R Z7581 u99 99),(R u1 Z404 1)⟩,⟨Z1557,(R (R Z5204 u90 90) u117 117),Z1557,Z1557⟩,⟨Z2401,Z5710,Z2401,Z2401⟩,⟨Z3547,Z6512,Z3547,Z3547⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4666,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1758,(R Z5345 u90 90),Z1758,Z1758⟩,⟨(R (R u52 (R Z2692 u20 20) 52) u56 56),(R Z5964 u75 75),(R (R u52 (R Z2692 u20 20) 52) u56 56),(R (R u52 (R Z2692 u20 20) 52) u56 56)⟩,⟨Z3758,(R Z6750 u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4122 u20 20) u84 84),Z6890,(R u65 Z25 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4890 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5489,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6192 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4268 u90 90),(R (R Z7248 u28 28) u75 75),(R u78 Z287 78)⟩,⟨(R u57 Z1244 57),(R (R Z5130 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2277 107),(R Z5604 u117 117),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3372,Z6368,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z479 78),Z4452,(R Z7646 u28 28),(R u78 Z479 78)⟩,⟨Z1606,(R Z5243 u117 117),Z1606,Z1606⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5743 u117 117),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3594,Z6572,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R Z4731 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5367 u90 90),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z5992 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R Z6781 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4144 u20 20) u84 84),Z6953,(R u1 Z41 1)⟩,⟨Z1113,(R (R Z5071 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2143,(R (R Z5520 u93 93) u127 127),Z2143,Z2143⟩,⟨(R u62 Z3189 62),(R Z6234 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4310 u90 90) u127 127),(R (R Z7355 u28 28) u99 99),(R u71 Z318 71)⟩,⟨Z1372,(R (R Z5150 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2313,(R Z5637 u127 127),Z2313,Z2313⟩,⟨Z3424,(R Z6410 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z557,(R Z4510 u127 127),(R Z7738 u28 28),Z557⟩,⟨(R Z1658 u80 80),(R Z5264 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2542 121),(R Z5819 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z6650 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5406 u90 90),Z1885,Z1885⟩,⟨(R u57 Z2938 57),Z6032,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3863,Z6802,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R Z7043 u28 28) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z5544 u93 93),Z2185,Z2185⟩,⟨(R Z3232 u64 64),Z6278,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,(R (R Z7461 u80 80) u99 99),(R u7 Z335 7)⟩,⟨(R Z1445 u84 84),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2351 62),Z5670,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,Z6450,Z3489,Z3489⟩⟩,⟨⟨Z599,Z4566,(R Z7799 u99 99),Z599⟩,⟨Z1729,(R Z5302 u127 127),Z1729,Z1729⟩,⟨(R u52 Z2620 52),(R Z5858 u117 117),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3710,(R Z6724 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4814 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),(R Z5429 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2955 121),(R Z6076 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3886,Z6830,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4018,(R Z6863 u99 99),(R u1 Z13 1)⟩,⟨Z1023,Z4860,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6156,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4228,(R Z7155 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R (R Z5115 u20 20) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2260,(R (R Z5586 u93 93) u127 127),Z2260,Z2260⟩,⟨Z3328,(R Z6334 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4408 u93 93) u117 117),(R Z7591 u28 28),(R u65 Z430 65)⟩,⟨Z1574,(R Z5222 u93 93),Z1574,Z1574⟩,⟨(R u107 Z2428 107),(R Z5716 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,(R Z6534 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z703 78),Z4674,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1762,(R Z5350 u90 90),Z1762,Z1762⟩,⟨Z2731,(R Z5971 u80 80),Z2731,Z2731⟩,⟨Z3763,(R (R Z6754 u28 28) u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z6894 u99 99),(R u65 Z29 65)⟩,⟨Z1077,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5502 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u116 116),(R Z6200 u75 75),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4276 u90 90),(R (R Z7253 u28 28) u75 75),(R u78 Z293 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2281,Z5610,Z2281,Z2281⟩,⟨Z3378,(R Z6376 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z496,(R Z4467 u127 127),Z7654,Z496⟩,⟨(R (R Z1631 u28 28) u64 64),Z5248,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2488 104),(R Z5752 u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3610,Z6586,Z3610,Z3610⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z4753 u20 20) u84 84),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u52 Z1832 52),(R Z5374 u90 90),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2839,Z6000,Z2839,Z2839⟩,⟨Z3823,(R Z6785 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4158 u20 20) u84 84),Z6973,(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,(R Z5526 u93 93),Z2159,Z2159⟩,⟨(R u126 Z3198 126),Z6242,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4318,Z7367,(R u71 Z322 71)⟩,⟨(R Z1390 u75 75),(R (R Z5155 u20 20) u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2320,(R Z5648 u117 117),Z2320,Z2320⟩,⟨Z3430,Z6416,Z3430,Z3430⟩⟩,⟨⟨(R Z570 u28 28),Z4524,(R Z7745 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1672 1),Z5270,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2564 52),(R Z5824 u117 117),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3649,Z6672,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),Z4778,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R (R Z5413 u90 90) u117 117),Z1899,Z1899⟩,⟨(R u57 Z2943 57),(R Z6042 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3873,Z6809,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4182 u20 20) u84 84),(R (R Z7072 u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5094 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2216 107),(R Z5559 u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6294 u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4369 u93 93),(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨Z1461,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z5687,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,Z6460,Z3503,Z3503⟩⟩,⟨⟨(R Z621 u14 14),(R Z4586 u127 127),(R Z7829 u99 99),(R Z621 u14 14)⟩,⟨Z1740,(R (R Z5309 u117 117) u127 127),Z1740,Z1740⟩,⟨(R (R Z2660 u99 99) u116 116),Z5874,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3725,Z6730,Z3725,Z3725⟩⟩,⟨⟨(R Z915 u90 90),Z4827,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z5433,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6100,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3935,Z6835,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4024,Z6878,(R u1 Z17 1)⟩,⟨Z1038,Z4866,Z1038,Z1038⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5471,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3033 57),(R (R Z6174 u75 75) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),(R (R Z5120 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2269 107),Z5591,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,(R Z6348 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z450,(R (R Z4418 u93 93) u127 127),(R Z7598 u99 99),Z450⟩,⟨Z1584,(R Z5229 u93 93),Z1584,Z1584⟩,⟨(R u107 Z2440 107),(R Z5731 u127 127),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R (R Z6544 u28 28) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R Z4691 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R Z5355 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2741,Z5977,Z2741,Z2741⟩,⟨Z3780,(R Z6760 u75 75),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4132 u20 20) u84 84),Z6900,(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5061 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z5510 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,(R (R Z6208 u75 75) u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z305 7),(R Z4290 u90 90),(R Z7262 u75 75),(R u7 Z305 7)⟩,⟨Z1341,(R (R Z5140 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2287,(R Z5616 u127 127),Z2287,Z2287⟩,⟨Z3386,Z6390,Z3386,Z3386⟩⟩,⟨⟨(R Z519 u43 43),Z4482,(R Z7696 u28 28),(R Z519 u43 43)⟩,⟨Z1639,Z5253,Z1639,Z1639⟩,⟨Z2507,Z5768,Z2507,Z2507⟩,⟨Z3615,(R Z6602 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4757 u20 20) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u104 Z1855 104),(R Z5390 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 Z2857 120),Z6008,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3833,(R Z6790 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4164 u20 20) u84 84),(R Z6995 u28 28),(R u65 Z65 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2164,(R Z5534 u93 93),Z2164,Z2164⟩,⟨(R u126 Z3203 126),Z6252,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R (R Z7416 u80 80) u99 99),(R u71 Z327 71)⟩,⟨Z1426,(R (R Z5167 u20 20) u84 84),Z1426,Z1426⟩,⟨Z2334,Z5655,Z2334,Z2334⟩,⟨Z3445,(R Z6424 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z588,(R Z4540 u117 117),(R (R Z7753 u28 28) u99 99),Z588⟩,⟨(R u65 Z1703 65),(R Z5288 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z5837 u127 127),Z2585,Z2585⟩,⟨Z3666,Z6713,Z3666,Z3666⟩⟩,⟨⟨Z864,(R Z4793 u90 90),Z864,Z864⟩,⟨(R Z1922 u117 117),(R Z5419 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z6056,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,Z6814,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7097 u28 28),Z163⟩,⟨(R u71 Z1167 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z5566 u93 93),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6302 u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4375 u93 93),Z7506,(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1471 u30 30),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2382 126),Z5696,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z6484,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z632 78),Z4628,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1746,(R (R Z5328 u90 90) u93 93),Z1746,Z1746⟩,⟨(R (R Z2664 u99 99) u116 116),Z5910,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3735,(R Z6738 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z938 u20 20),Z4841,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u118 118),(R Z5439 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),Z6114,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3984,(R Z6842 u28 28),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R Z6886 u80 80),(R u65 Z21 65)⟩,⟨Z1047,Z4883,Z1047,Z1047⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5484 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6182 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z247,(R (R Z4259 u90 90) u93 93),(R (R Z7217 u28 28) u75 75),Z247⟩,⟨(R u120 Z1228 120),(R (R Z5125 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2273 107),Z5598,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,Z6360,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z467 78),Z4439,Z7622,(R u78 Z467 78)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5235,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2461,(R Z5737 u127 127),Z2461,Z2461⟩,⟨Z3579,(R Z6558 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R Z4715 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z5361 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2777 62),Z5984,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3800,(R Z6769 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4137 u20 20) u84 84),Z6926,(R u1 Z37 1)⟩,⟨Z1103,(R (R Z5066 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5515 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6220 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4300 u90 90) u117 117),(R (R Z7275 u75 75) u99 99),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,Z5632,Z2297,Z2297⟩,⟨Z3413,Z6404,Z3413,Z3413⟩⟩,⟨⟨Z550,Z4490,(R Z7733 u28 28),Z550⟩,⟨Z1654,Z5258,Z1654,Z1654⟩,⟨(R u57 Z2521 57),Z5777,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3632,Z6626,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4762 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5397 u90 90),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u120 Z2913 120),Z6020,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3858,Z6795,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4168 u20 20) u84 84),(R Z7009 u99 99),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,(R (R Z5538 u93 93) u117 117),Z2175,Z2175⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6260,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4346,(R (R Z7445 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5172 u20 20) u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2344,Z5661,Z2344,Z2344⟩,⟨Z3470,Z6436,Z3470,Z3470⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),Z4559,(R Z7765 u28 28),(R (R Z595 u75 75) u80 80)⟩,⟨Z1714,(R Z5294 u117 117),Z1714,Z1714⟩,⟨(R Z2611 u118 118),(R Z5843 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3675,Z6719,Z3675,Z3675⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4798 u90 90) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1933,(R Z5424 u93 93),Z1933,Z1933⟩,⟨(R u121 Z2951 121),Z6066,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,(R Z6822 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z182,(R Z4199 u93 93),(R Z7128 u28 28),Z182⟩,⟨(R u71 Z1174 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,(R (R Z5571 u93 93) u127 127),Z2242,Z2242⟩,⟨Z3319,(R (R Z6312 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z387,(R Z4390 u93 93),(R Z7548 u99 99),Z387⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5195 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5703 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3530,Z6498,Z3530,Z3530⟩⟩,⟨⟨(R u78 Z686 78),(R Z4647 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1754,(R Z5340 u90 90),Z1754,Z1754⟩,⟨(R u52 Z2674 52),Z5956,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3741,Z6744,Z3741,Z3741⟩⟩,⟨⟨Z943,(R Z4845 u117 117),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5444,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6122,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z3994 u93 93),Z6848,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34855 ok34855)
