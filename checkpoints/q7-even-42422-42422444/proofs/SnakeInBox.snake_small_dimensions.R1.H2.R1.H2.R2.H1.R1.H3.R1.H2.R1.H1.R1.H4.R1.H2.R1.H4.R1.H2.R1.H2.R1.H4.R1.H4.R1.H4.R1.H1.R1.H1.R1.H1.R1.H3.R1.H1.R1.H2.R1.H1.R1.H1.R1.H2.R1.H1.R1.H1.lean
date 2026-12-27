import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874315) (lf 57349) (lf 57349)) (node (lf 6778363941) (lf 16107044922) (lf 6778363941) (lf 6778363941)) (node (lf 99740291179273090748661770) (lf 16443179016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007267) (lf 972886377069330440) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 737304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 15033417824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1130522263792844822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 6272631656766815633428) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 1117018059967332376) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669479) (lf 123151745499194) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 1130511270018580522) (lf 15101305045) (lf 15101305045)) (node (lf 3424585) (lf 7305793443383040573466) (lf 3424585) (lf 3424585))) (node (node (lf 990879889489035404) (lf 1116978477548781596) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6644359235) (lf 1008918475173527628) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 738667307118723080) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 118758665027626) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 9060565050) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 14227767368) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758980237) (lf 1130488178260787212) (lf 13758980237) (lf 13758980237)) (node (lf 2007253) (lf 6493929530858903093260) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 6040272920) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 100061598400566) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1130522264061280282) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 108861583835156) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419851398) (lf 100066027552796) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959775259) (lf 105561572573248) (lf 3959775259) (lf 3959775259)) (node (lf 69825364451407) (lf 16443113520) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408215) (lf 8781505950983259668512) (lf 3408215) (lf 3408215))) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 117654858448982) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 9932275720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9328607256) (lf 909834889216999492) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 4630814725) (lf 1080981567373705302) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 16174915729) (lf 1130488178797658132) (lf 16174915729) (lf 16174915729)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 131948912115736) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 918834387998048310) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 16442982432) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089))) (node (node (lf 50029859676187) (lf 819740902544556060) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216672815) (lf 963882476215304264) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520556769312) (lf 16845881406) (lf 193520556769312) (lf 193520556769312)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 8265060173910305767468) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839556) (lf 126450951569498) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929871) (lf 101165807435784) (lf 62129856929871) (lf 62129856929871)) (node (lf 10470121500) (lf 118760409858116) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1677860873) (lf 1035913683047514136) (lf 1677860873) (lf 1677860873)) (node (lf 24741897609229) (lf 14362165334) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1103512760522489876) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 6051225691885624573972) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 1008923970718318616) (lf 10403094675) (lf 10403094675)) (node (lf 100067571941522) (lf 1080969471201902650) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426767385) (lf 1130496976098770982) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391803) (lf 111060741341206) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 8456454216) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1130522267282505802) (lf 15369789603) (lf 15369789603)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 9150666050922397696102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 792726996127137800) (lf 1974385) (lf 1974385)) (lf 12885426187)))) (node (node (node (node (lf 548871) (lf 16107044871) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 112163071557696) (lf 94569074278532) (lf 94569074278532)) (node (lf 13691871370) (lf 138001863180296) (lf 13691871370) (lf 13691871370)) (node (lf 2023651) (lf 14496235528) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 868376) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 15301853284) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 6494001592850987663380) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 126452293746712) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 1035951066443415610) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1130525563669954602) (lf 14832803997) (lf 14832803997)) (node (lf 3260747) (lf 90170691190816) (lf 3260747) (lf 3260747))) (node (node (lf 4228128799) (lf 11543199788) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 9395339272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3383707) (lf 7305793455477668479024) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 8456192011) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 15301640264) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738445) (lf 1130496974353940492) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 7231817308207136849932) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 105559156588568) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 100064014319670) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 1130493677161185312) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 122055723565076) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 112160655638556) (lf 48929945346069) (lf 48929945346069)) (node (lf 532539) (lf 1008911876090445888) (lf 532539) (lf 532539)) (node (lf 105785658223678075989245982) (lf 138001998348358) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391835) (lf 8191327234213792120864) (lf 3391835) (lf 3391835))) (node (node (lf 14966579351) (lf 94562832302124) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1008923971389489238) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 792716001010696200) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 116557292929048) (lf 999907981276201030) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 11074183301) (lf 9329000538) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 14227816532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16107798672) (lf 1130496974890811412) (lf 16107798672) (lf 16107798672)) (node (lf 25233924214) (lf 7305793435686459179020) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 963882476215304216) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 100064014581814) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 1130496975964553252) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 7305703369191469744150) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 1080949679992553500) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608588390430) (lf 116555346772040) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025179297) (lf 1103500669115629636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424613) (lf 7969786163542802956324) (lf 3424613) (lf 3424613))) (node (node (lf 123708011454623) (lf 1035922479141044268) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630151028807) (lf 131949851967578) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833871) (lf 765702099425329160) (lf 61030076833871) (lf 61030076833871)) (node (lf 85769020735495) (lf 118760544075846) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 79791760533807327459983364) (lf 94562832187416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288702989) (lf 15033172058) (lf 3288702989) (lf 3288702989)) (node (lf 1531272257522515988) (lf 1130493676490096662) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640382) (lf 7305604288900155785236) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 1080981565829988376) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 123151745351738) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 1130511269750145062) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309887) (lf 130851950936086) (lf 3309887) (lf 3309887))) (node (node (lf 18143888187405) (lf 9150548916650155622428) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 123153758814280) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1130525566756962392) (lf 1876069) (lf 1876069)) (node (lf 3441009) (lf 7969876236634862157862) (lf 3441009) (lf 3441009))) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (node (lf 12101460469257547055112) (lf 1117024657439916144) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175194349) (lf 11811553288) (lf 16175194349) (lf 16175194349)) (lf 13690830855)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 123158187999296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 134704670638088) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 100059450884120) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 16107044970) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1130496975293464602) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 999900282278887444) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 136347898544152) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136902151184567) (lf 126452293746746) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1130507971886301232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457357) (lf 96767761055776) (lf 3457357) (lf 3457357))) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 738671705165299720) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506559) (lf 8191246178216592326704) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 16643981384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1130511268005314572) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 7010483400919983849484) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 105561572507672) (lf 1302667) (lf 1302667)) (node (lf 4362477613) (lf 8265006136212335362102) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061571222) (lf 134702523744288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424537) (lf 87970996813846) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (node (lf 532509) (lf 8486511185782886891584) (lf 532509) (lf 532509)) (node (lf 15034212510) (lf 2007224) (lf 15034212510) (lf 15034212510)) (node (lf 3277151) (lf 6272640672762163413028) (lf 3277151) (lf 3277151))) (node (node (lf 53328528793629) (lf 94565114003500) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 1026938371241181270) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 972859988789870600) (lf 16175177933) (lf 16175177933)) (node (lf 123154631229464) (lf 14899675230) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 14227947604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1130507970007253012) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 118756651761676) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11879587985) (lf 963886874261880856) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880044) (lf 100064014712886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 1130511269615927332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 909828289865531414) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 7822284264148849655836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 117653784674376) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101272225) (lf 16845930564) (lf 15101272225) (lf 15101272225)) (node (lf 3424615) (lf 107763145932836) (lf 3424615) (lf 3424615))) (node (node (lf 864779649745649808) (lf 1116987274044571692) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 1080987063388291168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291535) (lf 891802890870751240) (lf 69826438291535) (lf 69826438291535)) (node (lf 11543863340) (lf 122059347443786) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 352267) (lf 94566456066072) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 16107044954) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 134702523662358) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 7114276888) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 131948912115770) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007638) (lf 1130522264866586662) (lf 136354476007638) (lf 136354476007638)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1116978477548650524) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 8855392030659290234956) (lf 106115624272032) (lf 106115624272032)) (node (lf 130307497681093) (lf 16443490398) (lf 130307497681093) (lf 130307497681093)) (node (lf 3252619) (lf 8191246172719034187814) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 13690830906) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 137998775795720) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507124990128) (lf 111063023042568) (lf 132507124990128) (lf 132507124990128)) (lf 14228217940)))) (node (node (node (node (lf 1335429) (lf 112159514787898) (lf 1335429) (lf 1335429)) (node (lf 3691307043) (lf 131954281152576) (lf 3691307043) (lf 3691307043)) (node (lf 182524098150412) (lf 2056200) (lf 182524098150412) (lf 182524098150412)) (node (lf 1728691) (lf 81373255860236) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 1008906378532012056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 16107159664) (lf 7449600047) (lf 7449600047)) (node (lf 122610110882003) (lf 1130511268944838682) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 774704903854850076) (lf 118209782210711) (lf 118209782210711)) (node (lf 16644513974) (lf 136347898544186) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701911) (lf 1130512369932877872) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424597) (lf 972878685319921696) (lf 3424597) (lf 3424597))) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 1080980466318524500) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365720846502) (lf 855765297221763080) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85771235328024) (lf 122057602613296) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 2483101701) (lf 117656804606038) (lf 2483101701) (lf 2483101701)) (node (lf 3288637449) (lf 13690945612) (lf 3288637449) (lf 3288637449)) (node (lf 7449731143) (lf 1130525561656688652) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7969732107153134878732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 6040387608) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 100061598515254) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 1130512368859136032) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 828752501456273430) (lf 3277083) (lf 3277083))) (node (node (lf 10330573011789929414664) (lf 131951865233436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 1080969471202246720) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 1130512370872401982) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408225) (lf 7969741127546529169444) (lf 3408225) (lf 3408225))) (node (node (lf 53330676293661) (lf 8486367059599694495788) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 1035951066443415642) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906480301) (lf 10334978056) (lf 15906480301) (lf 15906480301)) (node (lf 136348770959384) (lf 108864402407486) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 1237127) (lf 8456585227) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 14362034262) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1103503964429336596) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 7010438369321756573716) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 1080980466318344216) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564863632) (lf 954868679756480570) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865689) (lf 1130525563267301412) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873))) (node (node (lf 85772310036618) (lf 1008892084880998428) (lf 85772310036618) (lf 85772310036618)) (node (lf 105015575691422) (lf 1117010363385823304) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1130525565549002822) (lf 7181475939) (lf 7181475939)) (node (lf 3441003) (lf 828759099599880230) (lf 3441003) (lf 3441003))) (node (node (lf 1008911880453079184) (lf 112162400469046) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 126457193447558) (lf 1035953267077333092) (lf 126457193447558) (lf 126457193447558)) (node (lf 16108085478) (lf 882796790993436680) (lf 16108085478) (lf 16108085478)) (lf 12214951990))) (node (node (node (lf 1400971) (lf 589848) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 126458870415456) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 1130511268676403222) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260675) (lf 7969714097152671875092) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670533) (lf 1035951066443415576) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 116554273030202) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1130534359494672422) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 6493992588950267789338) (lf 3227975) (lf 3227975))) (node (node (lf 720662262378037388) (lf 1008892086894460956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 963882478899740748) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 16846274670) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3449251) (lf 122056931524646) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 15033172026) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 137999715434504) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 972881979022753800) (lf 811059) (lf 811059)) (lf 1138778))))) (node (node (node (node (node (lf 155653) (lf 1106026) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 16643981370) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 16845832200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007251) (lf 13288128520) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 15301689444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1130525562327777302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023))) (node (node (lf 954848892909928580) (lf 125352782102552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 126450683035706) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 1130512369530224682) (lf 15101305037) (lf 15101305037)) (node (lf 3457353) (lf 6125057710773940551712) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 85770363551772) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 765688905285599240) (lf 61029808136231) (lf 61029808136231)) (node (lf 3219847) (lf 855785096081817648) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 9329000506) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 14362001480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832738501) (lf 1130491476795719692) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 7114014744) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 1008906378532044854) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 1130525562596212762) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 111060607123476) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551422750854) (lf 10469457948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576115755) (lf 8412634137495366893632) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 16845766704) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 107762877497376) (lf 3424599) (lf 3424599))) (node (node (lf 12819095707) (lf 11543756844) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1117010363385856086) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 720658405899026440) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060286488) (lf 999906881764573252) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 10000375941) (lf 1117010364392734806) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 136353133035596) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079569) (lf 1130491477332590612) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 7969786150348663422988) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 136347495497752) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 963870384271835190) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348809) (lf 16845635616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293473) (lf 7969741119849947774998) (lf 3293473) (lf 3293473))) (node (node (lf 32437539397651) (lf 85766739279900) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216672799) (lf 1117004865827602504) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321437) (lf 1130534361105285182) (lf 15101321437) (lf 15101321437)) (node (lf 3539297) (lf 7010555471708161441828) (lf 3539297) (lf 3539297))) (node (node (lf 87046201075363972919787536) (lf 8265096202707324796972) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 1080990361923141722) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 909815090625380360) (lf 69826572574823) (lf 69826572574823)) (node (lf 954848891969896476) (lf 122058944790596) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 40133852274697) (lf 1116978477548142616) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251149) (lf 131955757547606) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 1130534358286712852) (lf 1744981) (lf 1744981)) (node (lf 137455329968348) (lf 6125012668180596998164) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013707411) (lf 1026938369496236056) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1116998268757737530) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 1130500274633703462) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309885) (lf 8191327228716233981974) (lf 3309885) (lf 3309885))) (node (node (lf 2214830107) (lf 954848888949997596) (lf 2214830107) (lf 2214830107)) (node (lf 1441187619047604256) (lf 1035951066443415624) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 1130525565817438282) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 12349390886) (lf 3309935) (lf 3309935))) (node (node (lf 3422871587) (lf 125356540198966) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 1117019159881777254) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696987758) (lf 101166881308680) (lf 24696987758) (lf 24696987758)) (lf 1105992)))) (node (node (node (node (lf 286739) (lf 16107044875) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 116561118134336) (lf 125355869642914) (lf 125355869642914)) (node (lf 112163810721930) (lf 134703462531080) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023635) (lf 1071975465952673800) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 16107044888) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 15435907174) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 1130491477735243802) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 136347495776280) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 123152416636986) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 16845717546) (lf 14832738461) (lf 14832738461)) (node (lf 3375437) (lf 6494001599448057430048) (lf 3375437) (lf 3375437))) (node (node (lf 6375612447) (lf 105564659515436) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 675621309442588680) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408255) (lf 7969876242132420296752) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335443) (lf 9329164346) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 15435874376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906480269) (lf 1130500272888872972) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 7305604284502109274124) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 1035933474257109016) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 864791188845625398) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 1130494776672829472) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 6051252714582900473878) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 483373) (lf 105560230543424) (lf 483373) (lf 483373)) (node (lf 123710025162911) (lf 138002266783818) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440987) (lf 118757993938976) (lf 3440987) (lf 3440987))) (node (node (lf 14966841503) (lf 94564040261676) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 9150593984532266614870) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 101165136265224) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 117656804573208) (lf 13289062470) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 13221666949) (lf 9060728922) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 123159530176596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429389968) (lf 1130500273425743892) (lf 131956429389968) (lf 131956429389968)) (node (lf 206716307161176) (lf 107761535320076) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715085) (lf 112156226453528) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 1008906380545622070) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106505241) (lf 1130500274499485732) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 8191147084731138834454) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 1116978477548388380) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251522628260181950494) (lf 1080980466318344264) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321377) (lf 1130522266879852612) (lf 15101321377) (lf 15101321377)) (node (lf 3457381) (lf 96768029491236) (lf 3457381) (lf 3457381))) (node (node (lf 106113677893777) (lf 94565114265644) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 136347898544218) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833839) (lf 792723697592205320) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770362912775) (lf 122059079008326) (lf 85770362912775) (lf 85770362912775)))) (node (node (node (lf 1138699) (lf 954857684640038936) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 15301640282) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544182333624451366932) (lf 1130494776001740822) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563509310) (lf 8781343814799604269076) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 1117010363385823256) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 125351037042746) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454570708) (lf 1103490771497566246) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3350935) (lf 6051252716781923729434) (lf 3350935) (lf 3350935))) (node (node (lf 2214830093) (lf 963856090620674076) (lf 2214830093) (lf 2214830093)) (node (lf 106115288670369) (lf 1117018059967332424) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542276) (lf 16443441240) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457393) (lf 8191237165519779430438) (lf 3457393) (lf 3457393))) (node (node (lf 11476967587) (lf 12214845494) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061188665352) (lf 137998104625160) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 132507192107185) (lf 104465953177608) (lf 132507192107185) (lf 132507192107185)) (lf 13690830859)))) (node (node (node (node (lf 1106053) (lf 1138814) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 125357211287616) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098199620) (lf 138003205521416) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371))) (node (node (lf 112711552966797) (lf 864791188308672536) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 16643981418) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 1130500273828397082) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 12349243412) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279848181766) (lf 94568469331996) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 131948912394298) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034767) (lf 1103489672657010736) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490125) (lf 855785095008075808) (lf 3490125) (lf 3490125))) (node (node (lf 4228112407) (lf 117659287601196) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1035944469642133588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 747678904554258440) (lf 131407143297191) (lf 131407143297191)) (node (lf 9059893259) (lf 108863462883376) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1089541) (lf 123154631229512) (lf 1089541) (lf 1089541)) (node (lf 3288653861) (lf 1032264) (lf 3288653861) (lf 3288653861)) (node (lf 6375989323) (lf 1103490769752735756) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7231844329804901122060) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 112155286896664) (lf 1433739) (lf 1433739)) (node (lf 3288702993) (lf 864791191127326774) (lf 3288702993) (lf 3288702993)) (node (lf 9076770979996205891734) (lf 138001058627616) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490073) (lf 6125057705276382412822) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233365) (lf 125354795368476) (lf 48930482233365) (lf 48930482233365)) (node (lf 368669) (lf 9150593972437638709312) (lf 368669) (lf 368669)) (node (lf 123160269340830) (lf 2056376) (lf 123160269340830) (lf 123160269340830)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732825) (lf 94566456180780) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311429) (lf 1035945570495938646) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 10066509832) (lf 16175177901) (lf 16175177901)) (node (lf 125353386082328) (lf 1071978769453793374) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 188423) (lf 1117015860944044043) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 131955623329876) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 1103489670777962516) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 5903633724897170210836) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1319057) (lf 1008922871206674456) (lf 1319057) (lf 1319057)) (node (lf 1080961229026328720) (lf 1080963974583681078) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 1103490771363348516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260715) (lf 972878684648833046) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 8486367050803601473564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 1008923970718318664) (lf 105565935550638) (lf 105565935550638)) (node (lf 1013431976714764448) (lf 1130534361507938372) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457383) (lf 108862657576996) (lf 3457383) (lf 3457383))) (node (node (lf 1008894837821505680) (lf 12214288438) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 123153758896224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 972867685371379720) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 94567060275244) (lf 122060286967896) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 614411) (lf 12214255640) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 16643981402) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 138001058545686) (lf 119311307530389) (lf 119311307530389)) (node (lf 3219847) (lf 7010483405318030360596) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 136347495645208) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091763) (lf 8456306746) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354476007636) (lf 1130525563401519142) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178821) (lf 7305631313796454940698) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 85770363420700) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 9150539935839179931724) (lf 106115624206496) (lf 106115624206496)) (node (lf 125909316706469) (lf 16846143582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375481) (lf 108862791794726) (lf 3375481) (lf 3375481))) (node (node (lf 12013854883) (lf 14227767354) (lf 12013854883) (lf 12013854883)) (node (lf 58829174317131) (lf 137999044263944) (lf 58829174317131) (lf 58829174317131)) (node (lf 974947) (lf 118759604551688) (lf 974947) (lf 974947)) (lf 14362001419)))) (node (node (node (node (lf 1597573) (lf 6040272907) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 136352327729216) (lf 3691372583) (lf 3691372583)) (node (lf 13758980293) (lf 138004682096648) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056518695862450) (lf 8781316788803793485836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980976582794) (lf 1116992771199516696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 16644030584) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748167) (lf 1103490770692259866) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 7969876226739257507860) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 8855211860285916020764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1008911876090298432) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 1130514568956166192) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473749) (lf 999900283084193824) (lf 3473749) (lf 3473749))) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 116556689129556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 882786895388639240) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 94567060045848) (lf 972881985465417790) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 4630585349) (lf 1008923973335646294) (lf 4630585349) (lf 4630585349)) (node (lf 162730271342600) (lf 123158993305676) (lf 162730271342600) (lf 162730271342600)) (node (lf 7449862223) (lf 16845471756) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 828753600296828940) (lf 16712130775) (lf 16712130775))) (node (node (lf 783713206245867654) (lf 123151745351704) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 7583834161) (lf 1008906378532159542) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 1130514567882424352) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 7969732112650693017622) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421454856) (lf 136349911810076) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 69823350956091) (lf 105561572851776) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315872) (lf 1130514569895690302) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440993) (lf 91270471270436) (lf 3440993) (lf 3440993))) (node (node (lf 53330676293657) (lf 864785693569187884) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026932878448541828) (lf 1117015860944044122) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 738678302235164680) (lf 1957999) (lf 1957999)) (node (lf 9060728856) (lf 122058542137406) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 1368199) (lf 10469212184) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 123159664394326) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130525562193559572) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 7305586274501646270484) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 1117009263874179096) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 963875879145439290) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 16443015204) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359031) (lf 7305793441184017317910) (lf 3359031) (lf 3359031))) (node (node (lf 86871821664394) (lf 85770363273244) (lf 86871821664394) (lf 86871821664394)) (node (lf 1581121) (lf 117656200593480) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 16443293766) (lf 7181492323) (lf 7181492323)) (node (lf 3457387) (lf 7305703377987562766374) (lf 3457387) (lf 3457387))) (node (node (lf 1008911880453062800) (lf 116560447045686) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 126458200121478) (lf 1080990361923174502) (lf 126458200121478) (lf 126458200121478)) (node (lf 16108085422) (lf 891803990382395400) (lf 16108085422) (lf 16108085422)) (lf 475147))) (node (node (node (lf 1663115) (lf 13690830872) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 15033253984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 1103490770423824406) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 87970862596116) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 123152416636952) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 117653784674362) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1130500274902138922) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 882806692369694746) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084564) (lf 1026906485403975708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 1008918473160212556) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 666609712007053320) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473785) (lf 7453277332776530870314) (lf 3473785) (lf 3473785))) (node (node (lf 8338730055520019054755) (lf 15301640250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 137999849668616) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 12751192072) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15033524320))))) (node (node (node (node (node (lf 548869) (lf 868363) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1032250) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 138001460477960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007219) (lf 13556596744) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 15301640216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 16442900502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))) (node (node (lf 116558702747780) (lf 126450951569432) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 7114276922) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1130514568553513002) (lf 15101304989) (lf 15101304989)) (node (lf 3490121) (lf 6493992592248802672672) (lf 3490121) (lf 3490121))) (node (node (lf 2214846491) (lf 1116978477951549468) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1117004866230616140) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 792710503452475400) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3416479) (lf 12349472816) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 131948912001035) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 737352) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480325) (lf 1130493675819008012) (lf 15906480325) (lf 15906480325)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 8456192024) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 100062672142390) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 16845586458) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 8191327227616722354196) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 105563585773596) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 954868680159297600) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130534360165761072) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490135) (lf 108862389141536) (lf 3490135) (lf 3490135))) (node (node (lf 14966579355) (lf 819749698637578284) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 117656200626262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098570) (lf 738672804676943880) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 9328721944) (lf 13154844740) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 11074117765) (lf 126452897726554) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 13691240524) (lf 58827831877675) (lf 58827831877675)) (node (lf 16107962572) (lf 1130493676355878932) (lf 16107962572) (lf 16107962572)) (node (lf 2039929) (lf 96766418878476) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 8456306712) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 100062672404534) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 1130534359092019232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 91269531746326) (lf 3227941) (lf 3227941))) (node (node (lf 50029725442067) (lf 954848888547131420) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 963886874261880904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212065) (lf 1103490773510832196) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375461) (lf 7231916400593078714404) (lf 3375461) (lf 3375461))) (node (node (lf 106113677910173) (lf 9150548925446248644652) (lf 106113677910173) (lf 106113677910173)) (node (lf 56629748359235) (lf 126452293746778) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826572574799) (lf 972865486348091400) (lf 69826572574799) (lf 69826572574799)) (node (lf 85771235835932) (lf 130855037943876) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 4899086345) (lf 85770362912792) (lf 4899086345) (lf 4899086345)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 1130488178931875862) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438225983) (lf 7010456383720266088468) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 1035945568885194776) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 105561572507706) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043093) (lf 138001058676774) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244351) (lf 118757322850326) (lf 3244351) (lf 3244351))) (node (node (lf 15944730714125) (lf 963856088204754972) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1080987063388209224) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 16845979722) (lf 15504007331) (lf 15504007331)) (node (lf 3375473) (lf 104464745218086) (lf 3375473) (lf 3375473))) (node (node (lf 6644097059) (lf 126456051843126) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 1117024657037197418) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 891809487940616200) (lf 202317723713584) (lf 202317723713584)) (lf 589835)))) (node (node (node (node (lf 548883) (lf 16107266160) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 117660629778496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624688778) (lf 138001997414408) (lf 13624688778) (lf 13624688778)) (node (lf 2023603) (lf 14898937864) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 16643981336) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1130493676758532122) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 6494019607249497178132) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 8456585240) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 123153758814266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927826794610844) (lf 1130534359763107882) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391821) (lf 7969741125347505913888) (lf 3391821) (lf 3391821))) (node (node (lf 2080595991) (lf 11543314476) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 693635708220506120) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441023) (lf 107763951239216) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1597587) (lf 105562176553024) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 868424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 138001058463756) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800679) (lf 6051252709085342334988) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 105560230330392) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 7896071254737473241142) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 1130496975696117792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 828750302432985110) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 117658213859356) (lf 48930482233367) (lf 48930482233367)) (node (lf 483357) (lf 1080969471202115648) (lf 483357) (lf 483357)) (node (lf 15034212566) (lf 134704671424600) (lf 15034212566) (lf 15034212566)) (node (lf 3473755) (lf 122056528871456) (lf 3473755) (lf 3473755))) (node (node (lf 8191210140627843104918) (lf 1008900880973905964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 1008923972731666518) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164155175485482) (lf 855766396733407240) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 117653515730955) (lf 13557497930) (lf 117653515730955) (lf 117653515730955)))) (node (node (node (lf 13221798021) (lf 9329164378) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 125358553464916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16107962512) (lf 134702523645972) (lf 16107962512) (lf 16107962512)) (node (lf 25233924184) (lf 108861046964236) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879456909) (lf 1035940071326973976) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 8855473083357955145782) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 138001058660388) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457321) (lf 855785094336987158) (lf 3457321) (lf 3457321))) (node (node (lf 85231410240267290920763402) (lf 85770363158556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 1117009263874179144) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305049) (lf 1130525565414785092) (lf 15101305049) (lf 15101305049)) (node (lf 3506533) (lf 855785095276511268) (lf 3506533) (lf 3506533))) (node (node (lf 123705863938193) (lf 1116987273641672748) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 1026943868799320160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324303) (lf 101166075904008) (lf 69826438324303) (lf 69826438324303)) (node (lf 85770362912779) (lf 130855172161606) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 106507) (lf 94564040146968) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 15435874394) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 1130496975025029142) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 6051252713483388846100) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 117656200593432) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 126450682888250) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687700) (lf 1130512369261789222) (lf 123159866687700) (lf 123159866687700)) (node (lf 3506497) (lf 6125039693076896153626) (lf 3506497) (lf 3506497))) (node (node (lf 88521223397525) (lf 1008892084881145884) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 126452293746760) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848542244) (lf 16846094424) (lf 195719848542244) (lf 195719848542244)) (node (lf 3482023) (lf 107763280150566) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 12885426234) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061188648968) (lf 134700106678280) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16175194289) (lf 107764488110088) (lf 16175194289) (lf 16175194289)) (lf 13691347020)))) (node (node (node (node (lf 1138821) (lf 100064886734902) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 138003608223752) (lf 182524098199564) (lf 182524098199564)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 918834384642424856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 1032298) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 138001058578458) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7969849205141493235732) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 774704901707366428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 8456585274) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1130511270421233712) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375445) (lf 882806692772347936) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 11543461932) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8855473099850629562452) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 792714901499052040) (lf 135805189808295) (lf 135805189808295)) (node (lf 85770966892555) (lf 8191327243009885143088) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 872488965) (lf 963882479503720524) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 116561923440716) (lf 2617548809) (lf 2617548809)) (node (lf 7449731147) (lf 1130512367516958732) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 116553870278680) (lf 1302663) (lf 1302663)) (node (lf 7583703085) (lf 9150449851752004452406) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061472918) (lf 1130507970812559392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195163) (lf 6272631657866327261206) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 126454307012636) (lf 48929945329673) (lf 48929945329673)) (node (lf 1423172670513840156) (lf 1026926275271098432) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 14967029918) (lf 138004682702958) (lf 14967029918) (lf 14967029918)) (node (lf 3342687) (lf 7010510435711887654948) (lf 3342687) (lf 3342687))) (node (node (lf 53328528777241) (lf 864785692495446060) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 117656200757334) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 720660604922314760) (lf 15906676941) (lf 15906676941)) (node (lf 126452897726488) (lf 15973417070) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 319495) (lf 126452897923174) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 136353669906516) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 1130512368053829652) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521802424) (lf 6124994653782087483412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1450129) (lf 1026937269984591896) (lf 1450129) (lf 1450129)) (node (lf 8855301943827497320592) (lf 1116992771602710582) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 999900282413105174) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 9150449837458353291292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 1026938369496236104) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859683) (lf 1130514570432561222) (lf 1859683) (lf 1859683)) (node (lf 3359083) (lf 8191327236412815376420) (lf 3359083) (lf 3359083))) (node (node (lf 1008911880453079196) (lf 105565330604086) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023044291) (lf 1117015861346893920) (lf 127008023044291) (lf 127008023044291)) (node (lf 110621361578709332299202606) (lf 11006148616) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 94567328989228) (lf 130856380121176) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1155211) (lf 475160) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 1032282) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 1130507970141470742) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7231844334202947633172) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 8456454168) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 112156226453562) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 16443031590) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162439) (lf 87971265249306) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 8486511165991677591580) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115221553312) (lf 963882476483821644) (lf 106115221553312) (lf 106115221553312)) (node (lf 130307497435301) (lf 1130534363252768862) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408249) (lf 8191327237512327004198) (lf 3408249) (lf 3408249))) (node (node (lf 15235080355) (lf 14362001466) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 134700912082952) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 122058139484168) (lf 974931) (lf 974931)) (lf 14362435670)))) (node (node (node (node (lf 1138823) (lf 9328869434) (lf 1138823) (lf 1138823)) (node (lf 6912663591) (lf 12885934144) (lf 6912663591) (lf 6912663591)) (node (lf 14832738507) (lf 1130484879725854732) (lf 14832738507) (lf 14832738507)) (node (lf 2040053) (lf 6051207673089068548108) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980775231620) (lf 100064014286872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 100060390441014) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 1130512368456482842) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303))) (node (node (lf 963857191810515078) (lf 9150359765465805717532) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16644571321) (lf 1035933474257174592) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701855) (lf 1130522265537675312) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490133) (lf 12349341728) (lf 3490133) (lf 3490133))) (node (node (lf 12819112095) (lf 11543593004) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1080980467258097748) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 891794094777597960) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1105944) (lf 999903583229689918) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1409392645) (lf 1026938371845161046) (lf 1409392645) (lf 1409392645)) (node (lf 162730942447624) (lf 125358016593996) (lf 162730942447624) (lf 162730942447624)) (node (lf 16175079629) (lf 1130534357749841932) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 91268860657676) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 125351037042712) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 100064014434358) (lf 7583703057) (lf 7583703057)) (node (lf 48934106603593) (lf 1130522264463933472) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 90170020102166) (lf 3211553) (lf 3211553))) (node (node (lf 10330573015638421438472) (lf 10470015004) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823350956087) (lf 1080969472141819968) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818464) (lf 1130522266477199422) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473761) (lf 7010528450110397169700) (lf 3473761) (lf 3473761))) (node (node (lf 87045020344130017658339344) (lf 954857684640268332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276495052932) (lf 123153758814298) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929895) (lf 747685501624123400) (lf 62129856929895) (lf 62129856929895)) (node (lf 9329164312) (lf 108864805060676) (lf 9329164312) (lf 9329164312)))) (node (node (node (lf 1630343) (lf 85765799510040) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 125358687682646) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 16442884116) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 7969669061156398088212) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 116556688949272) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 105559156588602) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 16845668388) (lf 53332287234073) (lf 53332287234073)) (node (lf 3424567) (lf 107762206408726) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 123151745499208) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 16845946950) (lf 15504023779) (lf 15504023779)) (node (lf 3506539) (lf 7969786164642314584102) (lf 3506539) (lf 3506539))) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 1117019159479009382) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957436235950) (lf 972868784883023880) (lf 131957436235950) (lf 131957436235950)) (lf 1138746))) (node (node (node (lf 1155085) (lf 14227767320) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 131956428636256) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 1130512368188047382) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 8781370836397368541204) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 1117015860944044056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 117654858416186) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224209946) (lf 138001058709546) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293511) (lf 891813891624452122) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084556) (lf 1035913683316555804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 1080976068271882316) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 693631310173929480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506553) (lf 7969786166841337839658) (lf 3506553) (lf 3506553))) (node (node (lf 1351717) (lf 15435874362) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 138000118136840) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 972885277557686280) (lf 2023669) (lf 2023669)) (lf 15301640203))))) (node (node (node (node (node (lf 286727) (lf 1138794) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 12885491776) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 134703328296968) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056439) (lf 999917870841004040) (lf 2056439) (lf 2056439))) (node (node (lf 95117487743109) (lf 15435874328) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 16845553686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 7969732111551181389844) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1117019159478976536) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8456454202) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1130522265135022122) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 7969732118148251156512) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 100067101294636) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8265105231896812109908) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 855760899175186440) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359103) (lf 104465416306736) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335435) (lf 9060728890) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 15033172040) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931085) (lf 1130494775330652172) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 105557948629016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1116992771199549494) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 1130534358689366042) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 118757188632596) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 10469572636) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834533905444192282) (lf 963875881829974080) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105785658228184424395685918) (lf 138001461477438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359067) (lf 111061412429856) (lf 3359067) (lf 3359067))) (node (node (lf 12819095703) (lf 864785690750566444) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 8486511197877514797142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 747680004065902600) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 112159246352408) (lf 909835988728627270) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 13221601413) (lf 126453166162010) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488291) (lf 117661971955796) (lf 32438747488291) (lf 32438747488291)) (node (lf 15034056848) (lf 1130494775867523092) (lf 15034056848) (lf 15034056848)) (node (lf 206716307161176) (lf 12349177868) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 954875276826345496) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1080963973643976758) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 1130494776941264932) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 6494019608349008805910) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 85769020981276) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1008922871206674504) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321433) (lf 1130512371275055172) (lf 15101321433) (lf 15101321433)) (node (lf 3391845) (lf 7305703376888051138596) (lf 3391845) (lf 3391845))) (node (node (lf 123705863954589) (lf 1008900880974168108) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 8456585306) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324327) (lf 10737680392) (lf 69826438324327) (lf 69826438324327)) (node (lf 1026906486007955484) (lf 111063962566726) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 4899151881) (lf 11543085080) (lf 4899151881) (lf 4899151881)) (node (lf 26941055082509) (lf 14362329174) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 1130491477466808342) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563640414) (lf 7231817312605183361044) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 117654858416152) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 6040387642) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1130507971215212582) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277119) (lf 122055857782806) (lf 3277119) (lf 3277119))) (node (node (lf 1946378253) (lf 8265105201110486532124) (lf 1946378253) (lf 1946378253)) (node (lf 106115691389089) (lf 1117015860944044104) (lf 106115691389089) (lf 106115691389089)) (node (lf 1035953273856082082) (lf 1130534361910591562) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408241) (lf 7305793449980110340134) (lf 3408241) (lf 3408241))) (node (node (lf 3422904355) (lf 12214681654) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061188665412) (lf 136347898544234) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 24696987696) (lf 972874282441244680) (lf 24696987696) (lf 24696987696)) (lf 1138760)))) (node (node (node (node (lf 548899) (lf 16643981323) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 12885639232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 138002265882632) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 15972810760) (lf 2056419) (lf 2056419))) (node (node (lf 112710479093893) (lf 1032216) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 15436071014) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 1130494776270176282) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 96766955749396) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 1117024657037197336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 126450951569466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 138001058758704) (lf 1826911) (lf 1826911)) (node (lf 3440973) (lf 91270202834976) (lf 3440973) (lf 3440973))) (node (node (lf 4228112411) (lf 112161729380396) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 720657306387382280) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473791) (lf 7969885249331675054128) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597603) (lf 117656804573256) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 16107044936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 1130507969470382092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800663) (lf 6125039685380314759180) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 1116998268757737496) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 864791190053584950) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1130500274231050272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326231) (lf 7969714098252183502870) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 10469720092) (lf 48929945346057) (lf 48929945346057)) (node (lf 532525) (lf 105561572720704) (lf 532525) (lf 532525)) (node (lf 123160269340830) (lf 138003608961118) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490139) (lf 130852622024736) (lf 3490139) (lf 3490139))) (node (node (lf 1318945) (lf 1035922479140782124) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 9150611998930776129622) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 882787994900283400) (lf 16175177957) (lf 16175177957)) (node (lf 123154362794008) (lf 14497022040) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1105927) (lf 1080987064931844192) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 126458065109076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1103486372243030036) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 111060070252556) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187981) (lf 1117004865827602456) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 1035927978309894198) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195179) (lf 882806692101259286) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 864776895194464284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 116556688949320) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 16443277380) (lf 15101304993) (lf 15101304993)) (node (lf 3359079) (lf 12349374500) (lf 3359079) (lf 3359079))) (node (node (lf 123708011454621) (lf 1035922480751755308) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1035951068054077536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 855774093314916360) (lf 69826438324271) (lf 69826438324271)) (node (lf 11543085067) (lf 118760812511306) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 221195) (lf 1116987273641295896) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 868442) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 1130500273559961622) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 6125039689778361270292) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 126450683035672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 7114129466) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006221012) (lf 1130514568285077542) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522881) (lf 7010483408616565243930) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397517) (lf 85769021243420) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272048) (lf 136347898544200) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848296484) (lf 1130534362850115672) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359091) (lf 7969885243834116915238) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 589882) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 137998641561608) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 108863999754248) (lf 16175177905) (lf 16175177905)) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 100064014286859) (lf 1204357) (lf 1204357)) (node (lf 3154436131) (lf 12885770304) (lf 3154436131) (lf 3154436131)) (node (lf 1495237412451287052) (lf 2007048) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 7526974222789667537028) (lf 954863182198259736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1130507970409906202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 104463537258516) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 774704902646890524) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328261814) (lf 131949851967546) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034719) (lf 1103490772168654896) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391829) (lf 891813892027105312) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 1035944470984310868) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365720846534) (lf 101165002031112) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85770966892568) (lf 118759067680816) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1409359877) (lf 963886877550231636) (lf 1409359877) (lf 1409359877)) (node (lf 3288653833) (lf 117661435084876) (lf 3288653833) (lf 3288653833)) (node (lf 6375989319) (lf 1130514566540247052) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 87970325725196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 117653516124184) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 864791192469504054) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 1130511269347491872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244315) (lf 6493992586751244533782) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 10469851164) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 8855464081656258527296) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130511271360757822) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 7305658340891777351716) (lf 3375457) (lf 3375457))) (node (node (lf 53328528777233) (lf 8265006130714777223212) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026937276964839618) (lf 1117010363788755030) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676909) (lf 101165404733448) (lf 15906676909) (lf 15906676909)) (node (lf 136348502523928) (lf 7305793463174249873470) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 581639) (lf 126452293746699) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 14228111444) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1130514567077117972) (lf 6107619411) (lf 6107619411)) (node (lf 136905573990584) (lf 828744804740546580) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1204243) (lf 116555346771992) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880016) (lf 105557948629050) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972287513) (lf 1130514568150859812) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522861) (lf 12349259798) (lf 3522861) (lf 3522861))) (node (node (lf 86871888846986) (lf 85767947354140) (lf 86871888846986) (lf 86871888846986)) (node (lf 105565935485086) (lf 1080981565829988424) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 1130522267014070342) (lf 6913040483) (lf 6913040483)) (node (lf 3391851) (lf 118758262374436) (lf 3391851) (lf 3391851))) (node (node (lf 8265006124671624773776) (lf 12214403126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117661100425350) (lf 8855473108646722584676) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507192058031) (lf 101166210138120) (lf 132507192058031) (lf 132507192058031)) (node (lf 12214255627) (lf 130856782774366) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1269899) (lf 12885426200) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 125359358771296) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 1103489670912180246) (lf 121510599237829) (lf 121510599237829)) (node (lf 3252619) (lf 7305631310497920057364) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 1026943867054456856) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 112157300195386) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 16845684774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 6272631660065350516762) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682637) (lf 9150593952646429409308) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 9150548943038434689100) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 16443621486) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424633) (lf 118758396592166) (lf 3424633) (lf 3424633))) (node (node (lf 12013887651) (lf 737338) (lf 12013887651) (lf 12013887651)) (node (lf 58829040083011) (lf 137999446966280) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 1507336) (lf 811091) (lf 811091)) (lf 737291)))) (node (node (node (node (lf 1204359) (lf 126452897726522) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 13690830920) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906480331) (lf 1130485979237498892) (lf 15906480331) (lf 15906480331)) (node (lf 2007269) (lf 6272568601973985820684) (lf 2007269) (lf 2007269))) (node (node (lf 385041) (lf 105557411708952) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 963870381587251254) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 1130514567479771162) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260687) (lf 7969885233938512265236) (lf 3260687) (lf 3260687))) (node (node (lf 963870385950048390) (lf 774704906270769180) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341787) (lf 1080969471201968192) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451415) (lf 1130525564072607792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359063) (lf 104464342564896) (lf 3359063) (lf 3359063))) (node (node (lf 14966595743) (lf 131952938975276) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181701) (lf 1035945568885227606) (lf 42336097181701) (lf 42336097181701)) (node (lf 1108016365720617126) (lf 972858889278226440) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1138712) (lf 12752191550) (lf 1138712) (lf 1138712)))) (node (node (node (lf 4630683653) (lf 1035945568885194763) (lf 4630683653) (lf 4630683653)) (node (lf 162730942431240) (lf 13691076684) (lf 162730942431240) (lf 162730942431240)) (node (lf 15101173905) (lf 1130485979774369812) (lf 15101173905) (lf 15101173905)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 7114129432) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 918834385582129206) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 1130525562998865952) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 6494001593950499291158) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1116998269160849472) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 1130525565012131902) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 7969759141945038684196) (lf 3490145) (lf 3490145))) (node (node (lf 87046200935750735069642768) (lf 1008900880974020652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 125352782102618) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574827) (lf 792721498568917000) (lf 69826572574827) (lf 69826572574827)) (node (lf 10469212171) (lf 8191327254005001420868) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 4899020805) (lf 864776894657298456) (lf 4899020805) (lf 4899020805)) (node (lf 26941055131661) (lf 126458199326806) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 16845537300) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 82473304375316) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 117653784674328) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 105560230330426) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1130534359360454692) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522871) (lf 108861718052886) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 918820094346887196) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 7114276936) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 1130534361642156102) (lf 15369789635) (lf 15369789635)) (node (lf 3539307) (lf 96768163708966) (lf 3539307) (lf 3539307))) (node (node (lf 2885984291) (lf 12214550582) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 126452293779558) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902830) (lf 11140382728) (lf 16040902830) (lf 16040902830)) (lf 12885426183))) (node (node (node (lf 42334217805837) (lf 14362001432) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 136354475212896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 1130514567211335702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 6125057704176870785044) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747794) (lf 123153758814232) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107859607) (lf 117656200593466) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1130507971483648042) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408201) (lf 12349292570) (lf 3408201) (lf 3408201))) (node (node (lf 990878240020267148) (lf 1035913684658733084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570617411) (lf 1117004865827717196) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820014244) (lf 720652908340805640) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539321) (lf 12349423658) (lf 3539321) (lf 3539321))) (node (node (lf 6778298403) (lf 868410) (lf 6778298403) (lf 6778298403)) (node (lf 99739700883462732043010058) (lf 138000520839176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 13153894408) (lf 2056437) (lf 2056437)) (lf 15301959780))))))
set_option maxRecDepth 524288 in
private def p32581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a643c0868ea1b72c442df8b0ea1b310d421c8d54a1af19dc86ac69d014d434e05383cf0d3a43463b886f8a0fb01d483e50cf8c26181c186837506a543361be849107a5432e82b82a5219300ac12b50c1854a095a85bd09b195d42d62558534a15f10d421c90ad9a36406468c47d58b460df427b84048db340646ac400980121c241098d790db21f5467e50ab8d56043248cc0d701ba420c64847d59af2002436c82a900e224643ea837506a60d5c1718307030606ac0d190ae8fab24646bc80090db21c24154819d0faa30b215fc2bf014d1f5602d825f0faa343e06980ba8fab01ec3ea85a31a5524666bc80091a1e1b6638482130552016c32d82f921160d6411480b1030606ac0d1802f03ba07a40be840d0db242ac6578c931856332c67d8d1f1a36058427b8261123142ae02990ab215a42d412d825f184942b602990b719ad42ae32d817d185233246488cad1a0a3424133816109ee246236cc1a70162084c8568c6c80130aa402d800903d242ac1548d790db2060c0d581a7034606741ba835305c64302863d0c3014d418683080a6a18b1dc435550c180ea42a48608d0ea1871aac3b8869ca18342f4857cc731806014c14680c719663254857812b01ba418634f901302191b66154906100ea016c05d42bf8d420afc33f86d8a17f168c63f50bd80de01c464850bb83d242e6022820880130aa403a805b00120d6417c9061017542c62e3899aa12b32440c68c6c82e701d40b9906e8013002432c82a900ea42a413e805b1af202b40c181ab034e068c0ce909500e20a4c85c822905f242c285ccccb18d232346548cd9019210ec85c908902562fe285cc07502ba057c04a8043188942260299088a167124408a50af98e634bc029843b014d42ae17c8228a12b0aa402d822905f233f2004c659055201d4854827d1af20064015802f210642cc05681830356067404c8095081a103c0ae8009034e42aa004c02b2106077432c82a9215209f40388293215e014c00490b71926347c68d80dd087613dc2d18403212a053a85bc23904b6303c85ac29300e210d42d189cb04961b3c339869b014e032464584f7197d00266658c8d1952336466b80dd01920022859c2a906b20be466690b19a1e08e460150af8cb20aa4854827d215a0d6417c830718e542b60159083005e06ac0d3840d18de31a46328c7f1906096c2d184f7139542ae8558c6ca0c302b4065906099a333445fc83e119a942ae6568cfb1922342468280c9051a01bc06e8009887613dc00450a983e2095a020c1df00e2109c2108d531ace01041bd8010a14f16041e950a586b606f2851c36505f20d4a850c365213f423c05d509d86b60b8c1a9509b82de424a84cc2371a491c2632c86b984fe0a0c03c82a50cf707ac12b4009829e1ad435c86730cf61a6c38480a700120ffa84bc19d053e0da41ab50958d721d84384508781ba014c843509380ee055a838d07102c201d461e509186a60d6414f8374a11f184c303805900b60c34834508d815a0b3a845c19d06ce0d5a844c0dd014e421e34c869b0d3a19bc33986770d761ad435581bf029e14440875085846e33e2841c1a320ad420606f811a8d471e0c351507f8f121dba109c079042541f62108408a0f710840be5079a03212da83bc78b0eaf1e143ab4213854a094a105c20b0032084a83ac2fb06ce0d4a839c07701ce056a838c15d02be05846318c3d20df010c04a506d886e10cc835cd5f2032359a834c0b5016e0d62833d06319bd419605680af06b1418e0f482288ed711ec08046838d061daa830c37506ad417e31286890cd1417628a8538a0b7006c82cc02f0411415e03b815a9fd306ac29a43558c4a3fa21a9c35501720d4a82ac2ad0bbd1b7e26d90248d0f1a1c36f41f58c42139432a41f383e607d430d505388d21c7432586858d0a1df2344c6890f0d41460da853aa09f189433546898d121dcc32544958c660f2c24a504d8c7a187418886548ca31874328504b8c4a192a824c1ef00611c6638c8468a08f18c433546db8f121b6a822c53920871c5c3c28738a083115c27d503f88a611a281ec10b05e11c663bc87188d671a14359503b80ce132c6d850398e2a1c9e3c487268d031a0436e82f0a06f125481ac7150e3f1e2438f503386e640c616682c5017540be015802d0acd40b631b84c70216125a815c60f0c023fe2128c2a304a140a633390278bc61e1c3c48764a04b191c29c90238eee1de439d50218c3e15dc330847ea03f12f480ec45108cd406e00b802d0771038e07180faa03301ec1c5840ca02f037c07d501581f600ac10750138ec21ab2808c19f0a6107be0f681ef0c35403e02e83d8a01b01741eb500b80f61032804c63b0a5914be0cf852e8a7b145429e41db9ffa40020eac1db015a075232bc5b90cc512d630e8656880f01ec20344af896a182c25750078a9e198a802c5430cc5400e0568530a003303c27b8c148a8b067c0e985450cc53fee03d83851ff53ffe02e838307b13ff60cf854b0a613fee20d84068c0716e430886031ff3142c3314ff7854e094a7fac3f90b513fce324856d1fe31dd43a3c7850e8d3fbe28186629fdb0fe427f4feb81ca03b40bd4fe98c9219a47f3c7731fcb1e243c34fe389b619327f0c62b0c953f7e22d845d00613f760f882a304613f6e288845709f13f6626183cb07cd) (ReplayFast.packedGroup 6 0x4ac5f94c05821244a464b8c411a220dac65a912d180a0c62896c07702b644b40ab4c05820e069469f88f102563012896c65b0056005c07087290411310603b8659055e0dcc0cc815b213600ac00b820904fe301412b82370546339a394c273030101ae0358ce282130ca40848a168bff1e143944109952a04245498803100e17fc3038ca51a82194c83780a11111042631882db0cb219243ba87850dc20c9c195832d0482267449b828104fa033404982c908910286839865b06ce0d940d1815706b20604156807d1882042460e80a117fd31066338c4102622fc2478c50f0c0e184448688f10a2a147c47d88e709ce12c23bbc7790eed44ae35080a6a253325c8398c74a24f425c3844c41a24e069c83982fb0236037c620512798ca41bc61f5125a0e63252392c7250e821e4238bc7850e2d448e2068d3aa23f095c67f4ab386b62acc88f8b14a2432acc56f4ad186ca3252559cab306720cfc59d4ab395a20cec559511f867a2a9288ec1cf06e5446e31785190cd5446687d8d3aa22f34ec21a8d42a20f01dc883511583460d62883c25504a600ac05c9056a0e7068483950f780ee43da881c077006a00dc6178c5121ef03840b8815882e7032c0b94c1d8256049c621909b1839432e21380988f0f1e243c3904ea00332442d18c9e939b40045f946778cee34ca4e2c9cd0a3e2712859c2870512338248cc0531a12340c48c8195216519de33b90cb05f233da865c677055e01ac86582ad2116438c3398213217a41a41a9835906b606ac2ed85e121ee31ac670910319e6014c14382bf220b10dc2199106a1ef08a40f48c1921eb08e466e50e3834e0bec1ac50cb855e01ac15681a321060d64015801705f22fec10490758472331a837c0e12105273e05680b120dd1f263e489cf183a057c61049cf82d2058462047c99886322c0b28c228cff32ec0c38c7e8cef08dc60c4673a1ee31940c28c668cdf060c6568185030e32448398c6c8ba70abc05045d180aa1a7c36480a70ba2088a15cd07521ea30a20edc5350a62030e2a384b2814335e40358237014210d421c87c8814335e403580a1046e032402a828d0012030c5fe8071014e1a6c35086730cfe1b3c38387630572174c12f8beb00ea076a2e9c0551af20a3403880a70d3a19dc363869b0ce61b3c0f0860f0c0e092c2d18c0f0f9240642c185a1139e088c2df82e3057e0d6c1a941dba22201c4146804503b60ad483e8c0f0b46174c2c08583181a0174067809907b2103c1bb840083b7078403881da85730784038828d04b21c240edc24b0b4641f460740c380f20a94129870904e24442051cd052032340a050c06b1af244144b7828d033a422c1b380af01660a941a981d105c6057405080c30e12024c84d8409014619bc0638bfd17e6076c2d182b9165519be85e9114814742f464f8c7f181e037406390e2814302840518435087610e43e490cb0cde1a3c87f8ffd1ac543fe20490fb081e425601a808281870d9c1a982e321160a940598055051a030c1f7840d21fe00b484190bd014e1a7433b86c7046e2ff43e482b383c2160c11140c3818608dc60740c382ba0d9c1a982e321160a940ce896f00aa0a3403980c3213642542d182b3222b08dc5f88bf301ba438a159c0c717e6076c15989caa1c7015405381150d3608dc244867317e614d435a9001029d4256636891921c64252061c07302ba067402a828d0186029c34d869d0ce619dc36786ab222e31b448c909502da445288bc073051a07842d182370496097c5f5511598da31245fe9113824e0432061c0c701862faa888c233046e2fe283ac26704be33224b7c1a705f641d41a9835906b602cc15290f920e642f44b7823717f9443635f910b8ee21a324b7c96f20e643f611b8bf292df41cc02c865b0236048401680df081a05ec865866f0d7644144b7823717dd25be4b790fca20b08dc5fb496f82be04c40998c0f1826168c250900112dd43f611b8bf702be06f2865c055051a1a640538435087208dc3e4cc0f20323032035cd79051a0024881806b219601640d382fb20ea0d4c1ac835b01660a94670811b20e6323c65581852212196c01680df081a311c0bd8cef02be168c3e4896f014e13dc34c8cf30cde14c435d85370381432e004806b220631ac87e8187032a4414655406b80d601bc0388c8f19c2068c86550fd801231ac87e80531af2442414680a70d321a7433786770d761aac8868ce1221632ac0ce908b06ce02bc1a982e3022a122429a81d919e612342a88cf0a217442c87e8053021a043c171848906a60d6c0e185370a5a33cc24885110a3233b45e39019221f168c677510d80f20a9412b81eb198e08e45fd510b82562fea884c4350872441e677901919d944167fe8cf2822b014c05390c30229440e0638bfaa1fb035c06e90fca2031224248853519e543fe06380c320fa2faa87ed083191d43ee03d90190812108461a50f98192031c5fb509580e6425464880a70d361a7433986770d6a1aac0a7811509ee122429a8d08a1c7084c87150f7830e063464550f584b63092879c6130c0e0674845830d06b143c667785831aa943be3c18690a1db41f461350eb991e327c2c19019193943a67f2874483b7076c5fb507f8ada17ec83f8744a1cf033c872c0450129438e0638bfca1c3073c1ba50df830a0584053808321bb)) (q (ReplayFast.packedGroup 6 0x35640168385087205646a68d7502ba00ec1f0907d0bb630e42f6914704be347a8c3c0b9086210d46ac8d75230b164c2ef50a7a14e06946b951838b46358a853d0a70429460611c8ce2842b085467b517f806a00dc61390f7188d429e05c90a722f710ec21b906d18d331a42ef50a7834635048a790a71a1545a614c8d0ca14f429c37c87710d3a04fc0508199030602e402880710522029c06290f9195e45a48bbc5a322ed3346058805119ae40642068cd506ee0e142488cd1079945968a790631991429e8b29168846302e405a80b11a7640642068d39005e0ddc24890a7046145a617180b9016a02c4114802f081a35928b3c49115fd45968a7813f014245942d18d0aa0c702e405a9062a2cb0b8c8b283f6a0cf0b8c05c80b520cd459605c80b500a208bc2c090cd1af231a62c98d5c987f0f841e747298b0208aa1fbd073190d085609f80a1033206940d19073030602e405880510c26181c10a830f187e45946338c751906031414a916722f645a439480a7183e1a6434d869d006a1e043c187710d1e19c4363823518d2452c63681e107ee088c0ac858102ba177c0408c89048a1994554517ba0e6459411b8c6ea2cb06648b2917b22fb031487c8caea2f7459461f90730346184c3038215061e04fc0508199034a060c05c8051046e08d46888d1f195e332c8b087610d5a1b048b8917520d145e621d906ca2ef414c6625165834635048b280b9033208d48b58c3f20e6068c3098607042a0c3c09f80a1034a060c0288cdd22c21d848ba8199034a330c8b88d72a2eb2b2419d8aa0a2e732ec80c8cb8a2e31b04356818301620144095810d0226035c288815902ba06fa8b2c199046a45ac8b28cdd99ba452c685516f8ec21b9a8b6ccad229632a28b5c0c51985459661f813f014206640d28183017201448b087610d5a1b046619069830602c4028812b021a06f406b9164987f068c61f82e91a8130fe0d19073187e08dc8524c3fa0e606946419167034631d414a819918ce031409f80a1030602e4058805122d2029c34c87810d1e1ca460f803522d644fc61f80e102b205740418081081e0964204910718fe31b42d19068a2d741cc3948c1f006a06946419167034631d414a819918ce03140c18051017245a4053869b0f0619c434c87810d761a3c09f80a1015a02c410c83f702b205740de808106b6096416743f7a0e6066463380b1005a035c070840d002230fc63f83f702d2020a394d073034a320c8b381a318ea0a540cc8c67018a060c02880b922d2029c34c87810d7643dc61f8131046a31a43949134a2d301c40368c6d04de307a8b3c433086e31fc80c8c7ca2cb05740ac50a59a220ba4637472982ba0664839818318d2319c8528728a2c7060c05680b90cb20a0465490a5059d458614781e100e21a7c36480a7044616042e485df20da35d28afc29f2229457606e818d00e20c94174814d228a431435b46d58e661b52665cccb19f619ee03c867aa2af455c653514b83d6452a8adc40d19ad456602c81a9094204728abc3251a1945560f5827ea2a70a6c670426f80ea09bc12950dda1ba029a8a8ccfb064a34428a7c079226145360ae8161226a30b28a5c07904da095289fc127227d320665e8c80a2930c940a6514780a202fc040806922161a4a8a2c0dd0219450e22b851109f5449e0d190a9853e0d5a0e0c45308cd055e03882488143028465281572152070287ec32913fd42a683980770c26181c32c819920ae426c00f9127061e44c413f80d1188b0a7405d415782ae0702374d05701c206020abcca520e61ba48548c6900ee06640ab816d188a049c44450a9994a0284456820920e6184c303802b03d2420c18748ad80ee196c00b8049008a05640ad819903011ba637481c08d2f1a5c4ff46e98dd2216619589fe8dd3329403b81fd0332426c82b802b133a196414182810d870a6c12b46978652285a0e0c051194a41cc03b80a105c6184c30388ad06b6450c05c81830346069418790a91112018487e8bc710b21a5c098812b187e44a46418c6d01c20a440ac834902ba1ba439986a10d86029c28981c08d2f0144839807718ce32d465f8cad024e0a44621834901c21ba40ac873302ba1a8434b80a7086610dc87f8cbaa1fb068c0d29145196a32fc33290fd1989451683981a3034a04ac8948c830cca43f46445143994a307444446e18f0a1b828a0c051018a061c0de810d218a1afa60ec07702ae196c82b80e1030201f48398c1d187e44fe0988c66915b329489f88a391460ca4456513fa0e644f6661812b190d44ee1648208a273323489bc0cd04e60b3a89ac075019a09cc8725133a12e324a898c1f10546095a897c88914a203cc49b467d8daa0044399867ca25b0a7411446cd8eda1b3265eccbd18ce04dc5f84cbd825e04b45fb4c81990232f40958c128143279c4ff80a1067e2a5287ec37321230a8482950699912414e2f685da9883114c26c90528d0b1a1438e4c0584723232050c0a113fd1ca632d80b9015a066439482ce91e30d941a940a18142279a084c6250c9102861948a170212028469388f1192a067484b9083213600ac00b8709041123c684881a3192902863078607180a41a41b288f106b202cc15482ad00d60874620906f014216644824c41a1fa324a478cc0506ce068c0d381ab19163194651831911e2) (ReplayFast.packedGroup 6 0xa3c36080a70ec210cc21b869521fe34aa2e4c215046e1a346498c9506ca1722346c183046e04ac062805100de03748a291410d5a05740b087610b921a7c3648235214e0d94616913519990f1e87c812b018a08540c18051078e1a3411b8ac7192e344406e914522821a9c0ae81610f024254617868b00d244d401c8cce958f060c1e3868d21f204ac0d780b90162014414a8235158e094c56680dd228a4504355815d02c21dc42e486e506e60d141928c29226a3322566c21519492b1e34683c7046a08dc08386130c0e0c3c87c82150172183c56380a1192632348a58c910b920b242ed8ca72002168c80c90eb0b422b3c2df8acc958f060c09580c5052a08d40d780b900a201bc06e914522821ab435587610ee2172434f86e506e60b2405383450bb60c940a390c7158a1704563468d878e06bc0838215035a43e40958183017201446478ce701ba451434691410d56309c0ae815f0ee2311c37289cf20d23384148832506890f1e0d78107042a06b487c83c7191e339c0b190caa0d309bc1389068a1971a346138215191e04ac0628183017202c4028866d064a338412b826f03d641a683a8ce28d1b0854647806f21f204ac0628183017202c40288161037a19b436083250ec2338434a825304b200d4040466d81ba01bc8a3814c878f06bc10a812b018a060c05c80b500a2196c1748c97223e01bc06e866d02ba05ec0be9069037a010c1b986bf0d8209bc3b8876119fe19d434686ab0d3e0a3c08780a70912432c0348011078e0ddc8ae50cb815a02c401c803b199e34dc13990ca8cdb0ba433650f986b643e4171835322720ba4834866da23e19b28aec3d71a7119b684a8215192e037403781af020e06b409580c5030602c4028916300d21a2c3c0866d0d4e00440878377091210342968d3b0a6e45728b1c0ad016200cc01a803b185e458469b515d842a325c03780c503060144034868b0d1a1e043b8866d0d7e00440df837b22c634da88fc0b9016207740f0911ea12b06bc0838215035a425469b83e107ca34e469e849f0a8e14b284ac215192e037403781af020e06b409580c5030602b4028915d021e1a9c3c0868f0d76458c0df8537088e103c2139095185d458e05680b102be05846288c2f008645862138096a2bb02d4244852d0a8e34f424791611a7141a610a82e306a60ba464b80dd035e041c0d6812b018a060c05a805102ba45740df86bf0ee21a343559069021e122429685471a7a123c1f28d391a6e45861c183d6a2bb196c0d7821502fa0b8c1a982e9192e037408381ad0256060c05680510a6e14b4244810f0d4e1e04345906922c234f424f8d3907c245728b0c537015a0f948aec447084e34da834c65b035e08540be815d05c60d4c1748c97020e06b4287812b018a01440348039046e41a485251478d6e1ad43b887830d561af4087913f837e122429b852ca2730d6c87c82e306a604ac6738339067a229287cc35b0b9233da66ec03521f1172610a8ca5030608dc09580c500a201bc8a286ad0ec21a7c36485c9046a429a2e4c5c919b9440e2c085de99bb08d466e50f982c20202863cd0d2296337a2e4c0510256060c8a286ad0ec21b4c364869f00de031405680b903c20a3c05382230b020b3c2ef8259049609248b085c9064a06ac6a150a7830602e466581e1051e029c11190af0b02177c6925069817209bc89b8cd9199206ac8ae8cce8487085405c8237046a44e46494215842a02e48a7914720d245ec121506980e201b40398c29115b41f46824243a29e429c1fb81990346060c028824319fe32b4062812b20d2029c34e88ad0ee2000c8555069a29e02e414c828b1a1a310e8298cfa915b0fdc0cc914f195a04ac06281a319fe451c8538183015a02e405880510d321a743c087710d1e1aec355810d20d2035c1ad836102b233ec0ae82cf22e20964040424387ee06640d19073030602c402890f9048644fc0958cb522ee310c148803501c2029c0ac869902ba1e04347808104b209844568ca8848743e485383f70346060c02882430006440c0868291218d090e87c9147214e0fdc0d18183017202d4058805104860564015802d01ae103408686ad0ec21a7c37d80a705220a4c1158d3b1a8616042c990cd1a7143e60cc80c521f202fc8b18cae84870664121917d0346090c8c5815d228e429c1fb813f014206640c18051014e1a6434e869f22e21e043b8876123121aec35586e704be09140898caf1a2206fc28c834aa3170a441438d10848705748a381a3030602e4028824322c645c405382910526414c6a15171a14e0fdc0cc818300a21a6434e869f0f021dc43b086bb0d56043408980d922ee45c483481bf0a320ca45835177984643dc6215163827e02840cc80b9018a308c83e91771975090e0ae914f027e02840cc818300a201f405f918904b2090c13080a70d321e0435d9163115b07a44568208a31302fc8a390a707ee068c0c180b500a2020434986910ee21e0c355869b0226029c244849105220a4c69c8d430b260f6a8a3d14f214e0fdc0cc81a50346060c05680b90162014469f8cbf1a12031409580710522451c05386990d3a1e043b8868f0d761aac834810d06b60d8406b800301b2347c0ac8c5b059e057487b8259010230e28a3d14f034a342403883f7033232fc09580b90162461c6b19019081a))) (q (q (ReplayFast.packedGroup 6 0x34ea66ec0031997453c6854ac18006453c68586590006453c665827f20fa02e42ef85930bc206bc10a90bd030601441438ac10356350466e8361193a327c21882be99bb0a1c32c8003229e332c13f907d0bc206bc10a90bd030601441b98d4106c20c9415f8add15be0fec6b24ccb800606bc8a782150cee0dcc6a08ca51a16269e1b08325134d32866678d2705fe418a61fd18b051633fa560c003042a43d4699906305fe0be40d64003800633da2e8c0c70bda32ba001c003046e24fc6914243886610dc69d90191a71000e12181a700060f1e1e382970532339a1e3ccf9052a350a001cac10486066c0d383c7017202c42e88cf9198a350c6ba80031a1a095c0f5823519bd000e10a8ca700de060c028906d014e1a6c3c186cf0d6a02b4058832503c2092412c9071029a054400184f71ace102420790df165f41f461e45d19582090c0d383c7042a17446798d3f19462cbc6848325187e10d421c86d98db2358a61fcb2f1a12078410a8ca300de060c0588051014e1a6c34e87830ee21b3c37c824f0b46358c80c840d1ab20ddc1c28583184b30fc6a64b2f817202c412b81eb046a33622e8cac10486066c0d3818300a210ec61283730ba2337403780a70d3a1dc437c8ca1199632ac6738cef19c619945974ccb817208dc11a8cca965f0d8427b8b2ea10f13dc68d4cdd842a33322e8cc25042a1744666cc8f046e324a612c43b158208540c180b100a230940508c8f199a42f46489001014e168c80c840d0d3a43ac64e8377070a1dc464c86f9187d333610a8c8da29608d46464c258486066c2e88c25195608d48b64c2588762b040c1805100de029c34e87710df21744650869f0ec21cc434c87810d1e090c0cd81a7042a02e40588ccd210e432c3328c2509ee3414129826f04b2337461b50cb80de02e40588cff04a609bc12c8cdd185d3096121819b030602d430786070a5212246128d03214f16641ed4c25842a02e432d826f229605f44b98161046a3092843c65b19ce33bc670866509ee09bc0be8c2702c225ca666c43b1582060c028806f014e1a743b886f90ba2328412181a70c1e181c1e185a1199a339c67790798cca13dc834c31f160d333621d818300a201bc05386990f021a3c05c80b10b063334129826f2296096411a8cdd1849333667f8d050cca13dc5e24ca1817202c402883ef081a00bc1bb838504ae34046708c2d0145174621d8ac10306014403780a70d3e1d84373869d0ee21be434c87810d1e090c0cd81a70162174480c8409081a103c1bb838520fa32848348ccd186a058487f506980de33a4613803b02c2020a666c06f00a2160c1e7805f07c2437c6184ca180a232ac65c8cb7185b160c61f45d183062adc61685d11a7530b6332832506be0d1a55bcab719692b1e2d18b049583090c0cd81a7078e085405c80c5018e02fc6458cb5197e33146578c2304de41f46568ab799760c942d184f71609090e1218c869563031c2f68c6e8ba313dc2e4c5a306422c121e3c2430352321a121c6130c0e041c1e385c904862b0419b830f0ba12a8621a843922e524fe05c90528ba308546528235046e0ba414a818301720144037893f195e45ac8b681e1064a2aa41a286e50dce1dc43b086c70ba2088c8818cc4927f08d411b82e9052a067c6b980b915420c946658ac706d62abc55b81470a2a24fc0e38ab0958f33f48a58ccc95432b1c5504acd8b4633fa565c19f035632d2121c24315830f1c08380b91a8243cc66149418662053a121c5c9078e041c3098607066e0c3c12189411ae52a8e12c82489283067c66148179946067c645424395660ba48ba8295066e0d6c08382150c0e184428781ad1282090c19d85150a3e2a8c54f85510961090e10a8243091a144465085511595090e40b850f020e08540c180510cb6181c32c8611158612c425b9019193e10cc1fc8ac1159a029c08a869d00161dc43638223048616047ff842e959b406410a80ad0172031c05f8c93184209bc2a89001089a17b46534941866e041c10a850f035a45d40c1806f01ba2b1c19d81471282071c44e8acb0a22144c08a806315792b1e06e806f03062aa4290851f022a22440318a9c8b930f1c0838215017202c430986070c22323c65590f3033e0c3c6738cf30b9223c427b8cef2032103467684b7005e124412b8ce1064a2a7c19e8afe91e345d419c833d160d17261e38cab033e33cc88280b9020e43cc67386130c0e0c3c10a8c8f00de060c05880510b9233e42ed85e111e2338412b8253005e09642068cef09ee2abc1648ce3018e0a2c15f4aaf955e2cbc19f8adc91e30f1c655819f19e602e408390f319ce085464786070c220c944788ae515ba13dc28f8cef20f22b6a478c0b9020e0f1c65590f319ce0a442e48cf90bb617840cf8cf3220a07144788ce306d63392478c215191e01bc0c180ad0162014406382bf04b2097c12d8c2721ca331a2e4c3c71956067c67980b9020e43cc67386130c0e0c3c10a8c8f0c2219942e48ce1064a2aa458384f7114a33bc0859019096e2bfa2e4c3c71956067c67980b9020e43cc6738665042a323c0588257005e07ac2068cc719de13dc5978ce506d646021e3c3c721f233dc2e4868d846e348a2e4c5c905c606ac4788d2f0d1a08d4666468d842a3254037812b018a060c05880512296453467e81bd210e) (ReplayFast.packedGroup 6 0x34242488ba10b9e2e92667cac1034e0ac400190a3190e08548a790bd03060144053869d0ee21aac6598c73186212446974ac182ba1f24643893f05620854001914f217a060c0288cff1a8632d4149815f02c2029c6288c2f0d3644d44e78783199e096433886cf1581334610a8003229e42f4124824d03be337c66c85a319a141e6643893f0006085405c80b5016241b42068729070a326269ac47b09e5332620784089987049c0874aa383be2a8a618c0510256043a3e4c2150006453c85e8c870306014449f8b2d014e1a7c3b087310d3a1dc435586990f021aec3e4906d21f234346828c31195a330c664866d20f23422664c37d0d361e0c38386710d321e043798c8705620854001914f217a02b4058805102ba057c89a8c491992010c01c8d35012e340420783e107fe0e9c0a281ff002143e649f87c920da0854001914f217a321c0c18051165a029c34d87830d9e0c94881824904b243e2881c93f00060f0c05c80b503ba183c3038597045543e649f87c920da0c9410a8003229e42f4643818300a22cb4053869f0ec21b9c1e182b1015a02e405a860f0c0e165c11782cf05c60d6c1a250cd86b60b3a855c6110a1e181c1e184b7160e2bfc27b849118fd41b6001914f042a418e0509001194d10162d184049a6b02b405891608cdb0854001914f1922060c028866c9987000c8a78cad042a32440c180510cb630a40be816119863424336c1a918da04ac8a2866d067206f2661c66509ee25ca618c1830336067c6368d090922199427b8528965b0a448b447c9990e24fc10a8003229e42f40c180b9016a02c402883ef0812103420d907d081e1f246868d0105321ca405347c986ee006c016802f190e24fc10a8003229e42f40c180b9016a014414880a70f921ca46a98c99186219941928035165a437c0cd8cb6965b143c1e186070c2212dc8b38c788e531a743b886f906ee00bc02883e10e520f3a3e4c2150006453c85e8c870306014414880a70d3a1dc437c80b9016a1f240cf872916591f2610a8003229e42f4643818300a20a4405386990f021bcc347865b02fa330c65b8c2300760f841d2808308c603f43e44cc38522321c10a8003229e42f40288cc30352328c6a68d351871330e1488c87042a000c8a790bd00a2330c63c8c1f18ca34d601d90de99870854001914f217a321c0c180510522029c34e87710d561a643c0868b017202d40958cc3193200ec1f0806899874514650c2e30451321e49f84391af13096095866c927f24fc1584c05881a341259ecacb1a7e067465f4b3ba14634ba59cd0a318e52cae0b0894295cb168c127824d00160ccc0a643fd85220c94006800f02a60ff412742b18562348a4a0c02f04510d26248866515fd0ac610a8003229e42f40c180b9016201441a485df0b02164c4a0828b0562066c0cf8ae5014e1a743b886f91aba35cc64390cd092235941e9837708192b966ae84371ae50ac61588cc292830ac4661819d1a810d2615882150006453c85e818300a2002461f8349159632d464b8d4319fe34fc0cd881718ea029c06e869b04621e0c27b86b50642054a1a4c9410006453c0048c3f0562085485e818300a22cec40b80a706921a746458cad06e61dc41928ae515be1be42d18b38902f10d45954349833e0ac40018009229e30fc4a08b3b042a42f40c18051014e1a7c3b086e70692199440b8d09064a0d141719063047233621a4c2150006453c85e8009187e060c02880a70d3e1d84373894106920b8c1a38b3d0472459259ec21500060c948318c0496770854001914f217a060c0288cc522ae067c6ba906d014e1a7c3b086e7068a08e4833494180a2085400182b10012453c61f835d12812ce659580b100a219942e38b2d033e32ec80c840d19720ddc1c283cf07c232da596c0b100a2358c80c840d1ab20ddc1c28c2496572a8421d8439033e1b62570d0191ac525068a790bd03062b2c65a8c971a7e066c1218c75014e037434d87830d6a08c427b89408463060c12180a70d3a1dc437c8d3b046240641718d3909220452560c003229e33fc10a90bd0162014401c81df0022092c1bb891b8b46448a158c00301722b042ed800905620d846a042b19582000c05c85db001206bc1b982b1056a453c61f82150cb22b8448d8ca71a1a269c13e81e90006453c10a9157194e060c05c80b500a208a469a82e305fe0d1464486e5025603743b890aa9237000c05c80b5016208e448d822922ca448401781e90b46456a48dc2150006453c85e818300a2246c053869f0ec21b9c34c87810d7606bc1718349068a16fc6528b2b064a051c67e81bd05fe44f2570c2150006453c85e818300a2325c6a18ca1123717042e28b3a856306bc00180b91582176c0048373229e085448d82b1167a2cb45708b39048a34346488cff0cca052c0a3833f1a1206a463690f58256450248dc003229e02e456085db001230fc0d78373042a060c028865b0cb243e41b090f5192e01f40b0817d04fe246a87cd0bd057e2cf45708b390b9a455c6a150f586c2350c87a84350872446287ac361042a325c001914f217a060c0288ca1814e08e434e8ccf19421dc48318c750d560b8c8724ac18cb22b042f850e58256451286cd0d91abe10c46b350cb9a7e06a463a50bb8d32029a560cac119ba097c12c800321ea42ec61d4d0ba0fa)) (q (ReplayFast.packedGroup 6 0x1e0c38380a518e630c424483d7080a34aa1ebc0b506ee0f5a667c1431a51321e001914f19f906b634f87610e621a6c3c187070d9e1ad485e8183015a06b40a8814f001a321c1928d391a8640642028d3a990f1a7c3b087310d361e0c3838cff0146342468683ff0cca103c2928537088d06b60c180ad016205740d686d1190e34e465a901902be058469d8c51185e168c0218403081e025a643c3250faa2c1c5829019159719948c146d1998a350c838832504b2054c0058248835b33fc6568d091a1a199429281b511e902960a182b1042a000c8a790bd030602e405a80b100a202940cd819d033e1f244e786fb16720c94053869b0d3e1e0c3b086b50d9e1b9c49f81ad20321b4440b8acb01ba0532565c3251282358c3328331068d250619285a30666093240bcc8309ee31fa368cd7509ee41aa0d6d14f0df60c946af8d5909ee19946aa834b081a0b8c4a040a58286000c0c180b9035a06ac0d480a5139e205c56584012032461488b832518b630943684c5b991210d463f4c2580a23092200c1a90356050c10a8003229e42f40c18051197231f420080dd0256451a565d14f1a06461456049cf939e0a441498d39230a350a4e7d14f19fe340c8c28b2c902f02940d681a90356050c10a8003229e42f40c180b900a2029c34d87830d6a1b3c2009019230a19b440b814d0016037412790bf1911205e0d680a50cda1a743b886ab0d321e0435d81ab0a1e060c0a58325219632d2336c69d0ee21aac34c87810d7606ac001914f19fe19b4656440198fa340c69c80dd229102960d681a9080224fc05286d1902e3312052c003229e050c56080a5028a051c0ae82b1042a42f40c180ad016a01440af8161159610d487d8c7f18ae30dc6aa9135139e335c12c803903be092436887710cea1aac0088c3106ee315624483d6959705840528145028e41ac8388c3d07f60fc412c827315ee093466f80410da21dc433a4ac1814610d46864401835a06ac001914f127e1004551cb2d223110060d6893f028e05740a182b1042a000c8a790bd030602b40588051014e1a6c3c186b50d9e1c1c66e87d52032058c6628acb19760ff42d18401049a103c03f82590136308a3eac15d1972057c0b08c55186a44d44e78aa319a906b60a182b1042a000c8a790bd0306014437d8b390faa06b462d8d790526029c34c869d0f021dc435d86ab1582321c641909d197d321e5608003229e050c37d82150faa316c6bc829305622ce485e818309ee333c80c8cbb190e31fa667c143042a000c8a790bd030632e463e8c8782564222560c2150006453c85e82b102862ce40c180510df61f5462d8d790526029c34d87830d9e05740a38c8715823562643c14702ba0854001914f217a0ac40a18b390306014437d87d518b635e414980a70d3a1dc437c869b0f061b3c27b8c87203232ec63f815f02c2315c61b9135139e09646684c8789ee32e46aa8c7982c243ea62dc2b1000608540d690a3028602e48c28d288fab000c15881431672453c37d8215217a060c02881a70f920c9414880a70faa1a6c3c186b50d9e24fc0a6800b0492093c12c8c5b1ab235d480c918298b70854001914f217a060c02880a70d3e1d843738143056202b405c84f720d619948668346967302e482991791ab2461c57047d582ba000c8a781430df6069c3e48291064a085485e818300a2029c34d869f0f061d8436786e7127e1f546ac8d75158332fc80c815f02c2358c62d8c390b46273c12c824c8fab1f24148832509ee41ac33283470faa32e480c8ab68fab06cc45247c99a7234fc80c84f71a751bee05184f71a11050e10a8003229e42f40c18051127e321c0a18ca7192241e414980a68463168c69d41438462050c37d8b05160e24fc1e1860f0c0e35e42e3859716051bee11881430faa1f240c1805115821bec0d58acb184a31d237dc2310faa321c49f82150006453c85e818300a235e459c80a705261bec59ec0dd18d92ce6560823118f12b0611887d5190e24fc0a28ac103561bec66742318faa1f2449f83c30006453c3038611035e06740cf8b3d19fe350c1188c75096e124469d85a309ee2e820a1c1430faa1f24643893f042a000c8a790bd030601448818b39014e447c1e186070c2212dc87c8d7896731f543e482b1042a000c8a790bd03061a6c3c186b5029e037459c8c74a207050c3ea87c9190e24fc10a8003229e42f40c180510296440c05386fb223f06ac88cccff0526350a37dc003229e060c05880511af20a4c6568c6d1a12124427b8c311a0a1ab4206876106ee0e1437d83cd07c23402881c7c903061a6434e87810ee21aec3558c790a1e06ac56590cba19604ac89f8c3098f31a743b886ab0d321e0435d87d50562000c10a818300a206b48518cb318f2427609581bd213a451263cc7d5190e000c05c80b50162320c27b8c7f081a1ca41c28c788fab1f24643893f042a000c8a790bd0306014408381a7219633fc6a18293014e1a6c3c1870704621f5469d4231842a000c8a790bd190e060c02887c9127e350c67f8293014e02e405a80b1081a1ca41c28d3682871f2449f83c3042a000c8a790bd00a2181c30881470286440c0d7819b033a067c59e8c75096e33fc6a1849105262e842d18230a2072b040d5893f158235e40d383c30006453c3038611096e333c87cc29318da) (q (ReplayFast.packedGroup 6 0x310e1839097102e439465d49a7800633bc6218d3b134e0d5a621ccef03c20a4c0c8806f064a1994612c249065e0d1a60fc0792262095c67781eb046a335a4d3c2371a560d9468d421580f6103401182150bb50f5e11b8cf2803b00746b9424786ca34ba00ec3d705560a8414280b309ee064400e806f134e4064204907d083610341bb8afb183e10f41238d5d07c2354260fc5d90b022ce4602cced167b08dc68c4b3980a210dc86b8ae895f7031c05f8c2a95d3014437c83cf07c233a411b8d14956f33ec558c23719c1269e15582a1127f346c1bdc23719dd091e579851515d1090e84b8d1a829701e412b8021029508c668d8d05066e196406980cf19760dcc61b827f04be269a10ac07b06f610220a5c65900f2094c12b80bb03d6085204fc3cd0912047200ec1470296091c04f801d016e0ab41188d3e803b320c001801d1a7e0d641ab82e306b643d465f908b1a5d007619282311a12008400e8256813f051c0a4806f00a2027c1eb828505420ab4153840119fe090c68880bf006a097c86e808087af000c2ed83d7115b01ec204840d08821a4601180ba87af13dc6b2409f89ee0c9404f8021003a008c05b82571809091e02c8247046234fc15690e31a5d08c60018659064a08c4684424780b2000c27b809f048e1f2433690191ac9091e02c809f09ee052c0a3814900de000c02883c3086e0f5c33684011a7602fc01a807b08121034207837701061a4c34887710f0619d434d8011048e029a336c60f0c0e0ab41ac85df060e16721ebc0590006018c6828cff00f6102415685db06f7110405d409f80061964192809f0df608c603c82a704a6095c0f585db017617b410ac0cf0505050e03c82a7014b095c017840c813f0c9427b8147029201bc0018051078610dc04f80d300c63414158807b081202fc01a80bb081e020c14290dc813f10dc1e184f700de01440318d05195a0ac403d8409018a00d420790df050a0a2c62140638c1e181c03c9131054e01062ce85de800702e410a8041018e02fc0018c93184241f4829906c8007010405f80c7000602e4052819d033e027c87d814304e633740318d3f1ac635d41928ac680c733740a18041017e027c87d80a5033a0dec5828b0700c61994118406382860dec58380b900060104063809f04e602940cd8c8900c62bec24685191ade1544580406383060854001914f217a050c052819b033a337405c8041018e027c13983d70d6e1dc43558c8901ba0144244810f00c62b9a1bdc0a5033a33741a4c3251a8109ce2ed91850bda34620a1c09f008202fc87d8d65014a13dc0cf8d72813f02940cf819d0336010405f8003229e181c30883c3096e09cc04f837b0cda0c945828afb160e19f42d1866502860d24641467d9aea1244644466d8c22181c1e184b71a7e31d46a18c2f092241f41188ba086f7184430383c3096e33fc6368d091a1a12443328ba4813f09cc30880a5033e181c0cd83c3096e067402080bf018e000c8a782b106f610041928349028613dc04f8d1e86932cbc1a485d1a0fa30e20a1cd671ac61994855409f8006453c02080bf014a067c158819d08020c940cd837b01ba09cc04f8215217a02e41be84f71aea30e42d1814319b244d40e29136880334fc61784f71a150dee40b907d183d0ac66848c2909ee22b2139c611014a067c303819b078612dc0ce8041018e000c8a780b90bb62ac413985ed22a2347c2488afa84e7010406380b90bb602940cf80bf0bda30ac68f907d210d077e2f68cfa814b010406380c5000632bc05290a31965029602080c5017e308c83e8cbb0006453c65680a5198a168c65a81df064a0dec5828cb707ea109c57b41df8082031405f8c2320fa32ec001914f195a029466285a3018e32bc04f8215217a32d455b8325197e06a463380dd028632a40f482732171050e028803903be19f412740a58082031405c85d10bb5010600182150172050c0208c9d20324614836404182860ac410a8003229e42f40c180b900a20294020819b033a067c4e78b39014e1a6c3c186b50d9e1c1c2009185127e053c3368b3c927f100480c8c2507ae24fc3ea43d799120f5c6a14c2598da24fe06e832d02a5100663e8d031a720f5e06e81ad864a054a020c0a502860854001914f217a060c05c8051035a06ac0d489cf127e0104200901907ae19b435a87830d36029c62d9117064a2c1c5828c250b9a3312336c14f02a203741928c7487af02e400181430356273c10a914f217a060c0288ac10cda029a020c93f035a06a40d580a502860854001914f217a060c0288cdd07ae1b4480c8c5b222e03741928b07160a054c2e686b7198a41ac3b8816102560fcc33a86ab187a451457a804120cd1b4665c8c7921b10f5e0ae8cdd127e02e40018143035a06ac4e781a9014a0ac410a914f217a060c0568051014e1a6434d87810f061a2c35a86cf0e0e1b441eb90190faa03740a98325196a34ec84a812b080a001403447d598ea31fc1fe840487af34e419287d4835b000c8a781ad127e02e40a189cf1af20a4c15890a319f906b649f80030562050c59c80a5042a453c85e818300a2029c0d690a3034e35e410a8003229e42f40c18051014e1a6c3c18707014a321c667901907ae003406e840518fd0f5e6678c871966406410a8003229e42f40c18051014e1a743b886ab0d36) (ReplayFast.packedGroup 6 0x77a2e8c0032122100455b406383a2018c68141d1878610c40e8440b85160a546714401854e052a0eec0030a6a1224298805103ba0df41e983cd0b020f8c2ef82a7068f151c68341dd878607460318d04807303741748114803b007401c81d103ba0fd469f820d841a0d1a1fac40100de063c19283f4880302fc2e843f59aea0a4c80c8d59087201ec02880a70d321e0434783f51a3e41f41908c3887eb40642008d751ab210e41498051014e1a743b886f90d8e1a446ba82931ab210e400180510c1e181c67985a103c2160c111881f07a20b8c17484890242320a0eec03903a2342403d913119e60fd40ee4401a03235641f08ffb1a990fd6001829b0561074600e80391aea358c0e880c5018e02fc65f8d1f1872425c69f82471a12168c192806515dd09be2c18b0e848f0a6c13741d1803a00e46b181d11a7e091c1a3ccf316760022123c039041b0774001829f048e0d5a0e8c01d007235d421a806f00a2063c14c80a70d361e0c35a86cf03a2453c68485a3064a2504127800b0299074600e80391aea10d4037818f00a20a64053869b0f061b3c67981d11a12168c19281e1049d074601c8cf3003a35d421a806f031e014414c80a703a2077611b8d1e83a301e434d87830ce21a643c0868f007201bc028829b04de094c12b8c3904b2077401a840b01020fd40a280108073007400181d1007208341a386e7017e100415482b100111b9e01c801d03a208341a38d79052601ec8bc819100de014405386990f021a3c37380091a220c8420046e783a20834348c00306970a741584347832201bc1928691053a269c03d8691081a0e141bb802f053a0a44120901922f2014432c80a70df61a7434f86a10cca1dc43b087330df21b9c3b1834b068e41f413f89b3102e17543e482b71a31205e171805b0b0208b23e4c0510baa0f3c15b83e11a291a4634880bf165e199441346918522090480c91790006014432c80a70d3e1d8437386910df619941a3907d1ff622b413f8b1713660adc68a8af307c2346237dd1790522014405386990f021a3c692807b165e0c8612f8cc90815083601c81d1003a0c8410686fb017e100414f89a68df700740e88039064208346bc807b081a0e141bb8285203245e40c8806f00a2029c34e87710df21bec14f8c051672160c48c46fb803a35e402887c919ce30b469b420d80f610341c28377050a181c80c860f0b4245e40c8806f00a20c9410680a7017e43ec59786651622160c876420d850a181c30785a103221a7c3b086e7041a19941a58b11043a33da106c69f0ec21b9c34e87710df2181c30785a122f2014467c8d5f1aa608341f0851f07990c860e8800306420ac44d343218072007437d8d790526181c0e890190c1e16848bc819100de0144053869d0ee2205c602882b1af225f42c18321162125f6673891980d63392415c07b000614547fd88ad08121034011837701762ba421f85c70b862f4240bc69103a10ac603d82b08df7007430381d12032183c2d0803900060c9437d866516222c542de88ad162d1bee394869180f6000c158c0d50d221032106cb11043a0d2a01cc1d1203200748bc819100de000c3038611007235e4106914f0df633fc154835906ae002440b82e3060e0d6c84b8c6d096e32b406e849121ea04540a38afd0b9e2bfa106c039041a0ac4152829b19ce08dc68842b1841a0744052c07b014908c62df85c321b6051c4be420d8072074480c801d22f2064403780511a1a338467f82970462205c86b820c846300e467f829f156d0836355800306b20b8c48c8c6d21c633f201cc1d100f600748bc819100de014432c8039050a1024206840f005e006c1bb83850462453c14e86fb1a0233ec01d83e1018e0ac4053807d0d3209fc3c0868f0de602141d382b90ad20832118c1d100720a1405b8231053620ac4d3d07d15f520ae00e860703a2406430785a100f61034016840922f20644037800300a21844053869f0ec21b9c3948665063e2c541a58b1105c616f458b843d161a144457f811b096d1ca684c8cf8846300741188d0c8073074403d801d22f206440378051102e00e402d914f0df62cb40538ffb1a021ca4206481780f6000c05e80bf0562095c01080ba8073007419b83c703a201ec8bc819100de014405386990f021a3c01c80a50461102e01a80848463199400e860703a2406430785a10df633842c1831f162100e603d806f1a1a094c12b8259005e07ac2058cdf081e108401c80851879074627b823103a234ec154829f127d074627b81d11a0a08c4142801d1ace45e40c8806f00a20c943328817053a346c06380a70d3e1d84373835d068d205e00e84f71ace19940e88d05064a08c41429179032201bc0288817014e209e03088a4902f13dc67781e10cca0c940c8806f0d361a7c3c187610d9e1b9c61241d184620a1405780b70166007427b8d6722f20644037800300a20a94898829b1a7633bc68d8665018e029c34d869f0f061d8435a86e7104e0d2c1a382e305d20d6c1b088171976074408d815d01ae0532413c23109ee0a9418f8d3a8463007427b8d6722f20644037800300a2307c6828293046234ec1ac82e30486029c34d869d0d3e1e0c3b887610d9e1aac3738c43134d090e06280c7048632ea118cd05064a19944158827017603541184c439886002260fc4f7183d))))) (q (q (q (ReplayFast.packedGroup 6 0x9be1e1860f0c0e044c2d08ffd1976331465585a304dd08c67fe8cae829b3ff465682471845051668682471879044e3078607103d021600e80030cb2044c1208325029a0fbc03d9019081214c4042814504620d2c68c90fb12fa269c03e825f20d6173413f89b2846301ec00e840d2032000c2988023048204fc32d8659046220ac68c90fb00fa097c7fe827f197205f40b08914846301ec204901907de04fc32d860f0c0e41ac2d090fb00fa3ff421e86d102fa2524118894c828b021400e814d02260c9421c824d02890ade1558214849b01ec20683850046000c2988409064a090419b8659105641f47fe8547087a09fc1b9824d07e22bc44d482b715ad0fc61f183e11a95093632d813f02fa34546158caf07c22caa0a2c07b003a10341c28409027e196c6a98421165e0f847fe8cc502fa2caa042c01d000605342988535091201ec206838506ee1024207901902260a440c7806f00a2029c34c869d0f021dc434786f90d5609346a3803b028a205c1a58d1921f6097c0424145829a01ec00e840d070a4064001853106ee14d42448113052201bc0c78051014e1a643c0869d0ee21be41268d4700761a6c3c186710d1e0784008814521fd093602883cd07c60f842a38d4a829b044c192818f003a01bc00180510df614d429884890a6e1ca41268d5500ba42d424f8c7f1ac20374097810f0d4e1ab435587810ec21dc435d86d30d6e05341f88ffd1976070c0b08361186e346c03a829d0dcd2056155918487e331fc14883370006184c3038cef061e0784174824f102a2aa42e682371ace20ac68d424d803a044c37d8729000614c429b8535064a0a440c7806f086a0fc41fd8af71042208c4a0897d21b2253c85a849f0d4e1ab47fe843d087e1e043b08cc519022c4c05d86bb0da60a740e1824d056e34924bec2ab12f92506411882100060cdc309860715be20ac86c894119f242d4174830f15492b7e19b80030c26181c4d390b5061e2acc56f8ffd06e5269e19b8d191ffa32e41b9836115bd25f621e85da90570a8437347298862359237dc1130522063c00e806f00060144053869b0d3a1e0c3b886b50d9e1aac37d882b0e52355485a8c7f0a6a0374244849f021e04bc6b0482b8df6044c148806f031e0144053869d0ee21aac00e894f10560aac634494f800614d424480511abe250424f80dd021e04bc6b7482b803a000c29a848902260a44037818f00a2029c34e87710d560c9440b803912821a34150882a9283357c85a8c888073063c037803890570cdc00186130c0e414c6af805d216a1b9c1878c8905d2205237dc113052201bc0c78051014e1a743b886f90d361e0c36786b5064a007400186fb0e5214d42988489115a20ac1e648ad87c6151c6b0482b8d9e1ad4037800d001e0534413c33304911ca61928291031e01bc57246fb8e523594089829100de063c02880a70d3a1dc437c869b0f061b3c35a801d00060ff441382ab0a6a1bec29847298e5224fc089829100de063c02880a70d3a1dc437c869b0f061b3c35a801d00060ff429a853109120f341f185471ad91ca6394829d1aca209e089829100de063c02880a70d3a1dc437c869b0f061b3c35a801d07fa0a2a394c3c30c1e181c3948d67103f0a84020472982260a44037818f00a2029c34e87710df21a6c3c186cf0d6a007400183fd051614d429882a10df712241e685470d8f0f8c6b7428b8006014429a853109120f341e983e30b02177c2a38d6e8227063c00e806f022601ec80c840d005e0a2c1a391310286095c14d8c0508721ca21a3c07b081a0e1400183ef066e04fc32d80a31a0210e41f08d0d20fa08547fe8c2902fa0a84656837302c233ec1b0894e8517000c29a848900f610341c28377005e406419b8051051644c40a18257078e0a6c053869d0ee21be43948c0500a20f341e983e10b0633a2145c00300f610341bb83ef00a2028c1a386f90ee21a740538285042a2cb2089c01d0006018c14581130872436421a8ac100ba01e48989109046e346c14d86e682270a2c14c818f003a01bc0018051014e1a743b886f90d56044c8a78d050ba2340c85a8c6d0a6a0374244849f021e04bc68345d1a29e0df41a3c00300a214d42988489079a0f8c1a34113851600742e886fb0d8e00740c7829900de0144053869d0ee21aac08988178006014467690b518d614d406e8489093e043c0978cf082270a6402880a70d3a1dc43558337000614d42448b3d216a127c11b811287b316041ec411380a2429468e8c6f025e044a363c299031e24fc0378051014e1a743b886f900060df436385350a6212241e683e30f93151c67846c786fa0144053869d0ee21be400186c68df701e4001829b04ae0084373c0d50175174614c806f031e0144053869d0ee21be40018d0519c21b9c68190b50ba231b2373c00300a20df4363c5830d23077c1e9428b803a018c19b80030c26181c6868d6700f244c467c828b21b20fec85a830f19123ff455980dd05d23314552814721e90a2e6868079226233e419b83c7031e01bc0018051014e1a743b886f90516357c85a8c890ba314d406e82e909120452145c00306fa0a2c1f18d6f0a8e14c2145c00300a20f340efc4890a6907766868079226233e411a90c680c7063c03780510ba2453c15591850bb6340c03181dd0df21dc434e80a70516) (ReplayFast.packedGroup 6 0x33f2089c039053e000c1ab8365211e001430786070786044c6bc85a10b06211c373406b80060a7c1ab8365212e32ca01cc03901aa001400190911af201ac69c805d203234ec12780bb0536172467f424f80f22b34424406b9af2339c30786070786160c2d08845108e2f045818bc5017616fc14d8bc319fe0b0c12289c88073001400186130c0e063c01c806b0a6a14c48488537049e0ff480c90b5093e0c3c62d88f10ce644241748ac90b9a2b12339c94f1ade3ff43538cbd198a1e044a043fd800614c4002813f0cb6436483e8ffb1ffa151c0be8d470da2355c1f28956849f000c2988005027e0f0c21c90d905623fec2a3829b07e2455c573406ba12245e46ba8439086a2b841e84039831e01bc028824f21220f1c053869d0ee21be4355806b0f92205c127818f00de0144001800521220f1c053869d0ee21be4355806b0f921a643c086bb0a6214dc29a84890c26181c01c8ffd0a8e0ff485a830f18ce320447881c287fb32e46ab8137037e08d40ae816119aa44d461a406b800614d4244853100a2253c2a386c700d5093e00280032122093c6798cf90cca0354583884b109a02ec1929152849f063c037805121220f1c053869f0ec21cc4002824f078640641fe8673064a2c145658b068ce7017400186730df73424294c0d50a5119ce02e818f2122001430786070282122485343fd831e01bc02880a70d361e0c38386cf0d6a00140ee906b01aa0c940f083fd07fe20740a88249081e01fc0ae8259013630f2127c3c7000a000c30786070b420f443398583108a2f045818bc5064a19942df8d09049e2f0a339c69b0f061b3c35a818f000a01bc33946b78cca05045e283cb16c119ce0ee832503c2209c0a8466d8f061c1a294c079053602ea210c07b08110f4630786071ab2357c2d08665178a2c1c5e3884b0b7a0c945e48d03049f0a6c03c8253048f0b2c05d418d8cca41a20a0c6650a5102166708247184d01ae1e183cd07a20ddc1be900b21e2359a00ecc2f048e33fa002c003003a021400280bd018a031c05f826f0462108414f835700ea4282002c01d000601ac0c6800505520d5c1ac82f91ffa0dd2002c18d00d6453c00280851a72344480c8815187e445c0a0418d80d600740018531027e196c14e8ffd031a0d64183854701aa320435b80750f4205f40a38798831b0abc002806b053a09cc001834b010a445c336406b800a007400185310a6a122409f824f0b7606343de86fb1ffa151c41590b50ce6433c0358917046e42ba4a0c6bb0385245e0378051014e1a743b886ab046e08c463780dd186120ae303861119da32e468c84b3030a25bc69447bd831a001400e80030a6214d409f865b0c26181c7fe829f0a8e03541ab835906ca423c18680bb095601d465c8d57186a05f409b81610f31063612785bb000a021469c818d2032445a127c01d010a35e4848824f0f7335e415685df0bb6000c1ac83570a62183c3038ffd0a8e110c1ba904d0b3a438c02e8c8101761ef41aa87b8849f007404280030a6a14c484880050a6e12240378ce71a7234444a0826f203242d42008ffd216632f40c28d3b18ea33fc0a083fb01ba078461886a70d5a1e043b086bb0da606fc0a3824e8cdb273c0a0418d878e0506002801d000614d4244808500de014469c90b5093e31d469e80dd031a04bc020c0a72186043a002c01d000614d42448531010a01bc0288141008219b46bc8009087234444a0826f051a0f8c0c28137014e1a6434e87810ee21a2c37c8069000a0f32336c3c3003a000c2988535010a181c3088547096619b46a04041828200740378051008235e421c87c90df61be43b8869d014e06141188ffd046e32aa020c3c3003a000c2988085008220ac218891707c622b44a082ad0429245e1e18141008220ac218801d010a04fc32d865902920ab41538d111a7633fc83e8ffd185e09fc0be8cb502c2097c48b414987860522020c60f0c0e0a14020482b878600740018531010a183c303882b07c6250415680409283151c69e482b82820f0c00e80030a6a122403780511056029c34e87710df20f341bb837d201624fa415c085003a06140a482ad04df3ff465a41498c1e181c02041418786007400185310a6a021403780510c0e18440a0834b053a3ff40a48d7921b2207c1498915014e20ac1378d3a922b04fc0c28673196a0c1c1ac482b86fa0a7402d84890006014434e87710df20f4c2c0822b004e035435b482189c60ee240fd14f0a6214d4303861119fe09be2a38359060e12ca0a4c29d20a505061e18085003a01bc0018051022635e421c881f0f921be43b8869d014e06140a08ffd197632d414f82b082830f0c0898d79087201bc001881f00a200743e486f90ee21a7405381410292061437a87810d1e04fc32d83ef04de053403e803501060fe44a38ffd02f91f2621c83c3000614d4244853100a21f241bb837d201643c445683d0903f0a141498297078e0d5c670836500f2035484f47c98872000c29a84890a6201441e683d307c6160c3e446fb851a0a5c6714085803a000c3098607066e021405e80c5018e02fc118814d064a108403a86fb0d6e43ec7fe8cbb197232ac02e90b510560c3c6338cc505d2168c55246fb803a021406280bf084201d40638231029a0c9405e80030d6e41f413746b780b63112210cffd1845)) (q (ReplayFast.packedGroup 6 0x18c67d4039855a422c84f401d801e002c062806a801f003c00e80391af2001400580bf185e41f469d80638b4601945af400f801e007600580c70072031400e82311a2234940a78d1e803b001400580bf007203140a2814d003a018c8a78d090cca036a031c00b017e0214062814d00720514001800500c60f4402e86fb029f1994005800501b701945b040638c1e181c1e185830b4221145e286650df500e6848800b018e000c06d8d11001f0c94005800500c22282005c0390016018c0078d790012044c0a5c2372211003e0078063801600e40028063029645e4089814f064a2c1458385cd1aea3ff41b98cc506c22b720a7c00b029645e488b8d791a7e406421c83fc8297018c00580030296016c40a82ab042a053c69c84311a75053e2ed8003042a00141928d65160a20741f980bb08822bd20a5c14b03ba05440a580630072001400186130c0e0c940a98ffd06e6053c56e830f06c242d465c415382a60f5c0a541538016052c11b910482a3052c031800b000a04fc001865b086210dc0a88d3f1a7614c41378ffd20fa3fec2a3817d185e0fc40b0895682a3002c21b8431007200141928151049a1ca20a8c2410cb2358c83e827f1872097c4d5414b801600e4001814b055609cc10a84311a35052e01c8d1100c6002c00280030c26181c0a58d19215a10cc68f8ffd216a0dcc187814f91e22aba0a5c00b007210c421b8d1b049a347a031c00b0072001400186130c0e018c8bc8113028210e421a8ac100f244c436c8ffd07fa0dcc5509019216a0c3c69d8361155d0506686807922624212089d0af1a49018e00580390006100467f811301460fbc21980631a11044e21b81d1068e342206dc40119f5002e01c828b0016036c004820c81b7002c007c003055a0d6400782f91a65003e1838cf680170a2c01c800500de000c02881130282453c61f80a70d361e0c35a86cf0e0e052c0c78321001635e469c90191a76093c2d1840508060034007840f029e092c0ae825904be30bc067809a801730fc089806f064a2c1440e815302a2002c06d80dd02ba092412c825f04b643ec14787d50322168c2e890b51aa90c860c7814b022601bc028828b007205048a78c3f014e1a6c3c187070d321e043478005069635e42e48d3b00f641f41908c2e8697063c0a5811300de014414580390282453c61f80a70d3a1dc437c869b0f061c1c36786b5000a000c1928b05160e20740a98151001a002c06d815d0492096412f825b051e06442e3869107e90a3e6318c3d19be01242e7418f999605020a5c11300de014414580390282453c61f80a70d361e0c36786b519963504155805b000a01bc0018325103a054c005824904be02ec0678c3a8283044c145806f00a2063c1e380a70d361e0c35a86cf069605040ee8005078e044c0378325160a054c005824904be43ec11b910f19f1050614581dd0696044c0378051031e0f1c05386a10e661d8c34f87610e621a743b886ab00720014001830719f233b4670881700ba33cc0a581410cca149405784890a6e0a3a2e7c0cf01290d2e14581dd000a063c303860f07861684089806f00a20f1c053869f0ec21cc434e87710df20c1c67c87c90d6e33ca183c2370515063e089828b0072063c8c5830683bb08dc673418f851600e40ee8ab08227063c0c2826f02250c1e002806f00a2029c34d87830d6a1b3c11b8ce7064a20740a9815100160574124825904be096c61390e7198d0a4e152814a851f11342f085d50b020f6a145c0391a45083611b891883bb000c20041ad9a3e1244637418da1660a3c6714039800a000c157803900b60a740c681ad04e635e406a80bb109a173442441ad853a0f0c158909121b1063601c829d000606340c78915212e3ff4089418d80720a748a7805b055e001409f80030cb606340d6909706ae0d641ad82e3060e09cc6bc81dd01aa0ac405d8075109205f42d187c51976058461b41dd800632b463680d50256037405d914100ea058461441ad831a00e414e914f00b60abc002806f0006014413989cf014e1a743b886ab03ba19cc35381ac83bb35e406a82b10d8e02ea0d6cd0d19fe199406a884d017506461928665160d063601c829d000a01bc00183c3031a0cdc1ac82e3060e42446bc81ad01ba06441068535103e1224149811483230f0c30386110a1e12dc0c841ad831a00e4001829d06b20c1c8a7800500de014463682b1052631fc05385c90cda1a6a0c8c06f01ba12445d08ba50b9e04520c6c039053a453c002806f000601448488aa3014e1a6c34e87830ee21c1c37c81dd031a06b41fa853106960644456837d0b920a2a0c6c039053a424402d800500061a9c0c641dd99fe35e415885c91a750636002818d03b91b1e1278d3a8ce70a748a7805b000a000c2e885350ce61a9e192881d0dcd19ce24480511a0612ac24f8c6d1a0e0374097810e8ba335646848d7520320c945638d62835b1a743b886f90d361e0c38386b50072453c002806f000601441fa853509120d2c1e68191001a06b21fac00500de35d468483f51ac617261be840483231a743b886f9229e17446824113831e064469f403980720a7c001835706ca423c002811301aa0ac484880bb19de35e403c88490b463382089c039000a42446bc829f00060d5c1b2908f022634a480c80d51a5602ec03c88490b46) (ReplayFast.packedGroup 6 0x1aac650810c8017003c002800300724064042805b229e00ec15b806b0312002c298814f20e6152c645406ba03201ec002800300d601ec001809f017a001400180511926319485e8ca7018e10e4053869d0ee21be48058377070a32641f083cd0912124429a8ca2813f0014001805120e6324c85e8ca7018e10e4053869d0ee21be4805802d06ee0e1464c83e1013d02160078085007102f60ad802d081902160028003201600b482b8ccc8073001405080c3010a453c0a99073028a030c042914f02a601dc001815b01c2035c016800f029a41cc00280a102922cb401c8051017e41ac6aa8c7f18ae34140938071017a029c8bc85cd1ac63ff41b98aa106c222c205ec05b00a21a743b886ab017902fe0618085229e054c03b800302b6038406b802d001e0534839800501420524596803900a201cc06d80bf014e10cc21a83fb18c635d40938ffd06e633141b088a8817f0014050914f01b6016c028869d0ee21aac6bc85a31a06312409380bd98aa043a042c00f000a018c83981dd001e00e4042837b2159021606183c7001e00e40318085048202f40898435028102f6883825900e601dc001815b01c2035c849815d029a41cc02880a70d321a743c087710d1e1aac05e823722fe0204613827120e902f60288c6f189602f4671408580ee000c0ad80e101ae00b400f9073010a02fa01cc0c3001e00140508111229e054c839814d028a054c03b800302b603848398b2d078643640288039035a341463f8c5700e200dc09380a70d321e043458069115a14c20d6c0770006056c06b9073165a0f0c00280a100a2181c308807301b6029c34e87710d5614d429884890966152460e810e8073054c03b800302b6038406b90730786436400280a100a206b403980a70d3a1dc435580db0072168c33e8cc318c500e60288c490072342206dc0db191106b60288d0518fe315c6b18071024e124402041499a3633ec2d18d2482230f0c007806320e6053c00780630006181c83983c30c22076c06183c7001e018c03b9073029a000c0ad80d701c20f0c86c8051035a029c34e87710d560444061800f078e018c83980770006056c06b814d0786436411b8148835b184430383c3096e183c2d080731ace31fc6b190f1092220fa0a4cd1b214a31bc0d680730229030e00280030186074402d82ab102a327403b909302b602ec070814883bb064c0c4800b1ffa319a0e8ccf70323003c346418f8176052632d81488187000c32d80a300ee424c0ad801f01c2030c15580bb0293034c067818081870f0c0519073029e003c0a68149054e030c49f414f800a000c3038611032606240058c670a6a14c42a484b2829b000c06280c7216e2bea061c37d086201cc20580770006056c07080d720e60144053869b0d3a1e0c3b886710d562adc061811198d6311c8808cc2818701dc001815b01c2035c02881e1002200dc11b8c4a814700146524063800a333201dd18b187e33ea007c0050142000c848803b192e35e403b815b005a246c01d800f053633fa01dd091000600ec8a7829d003a053a01dc005000600ec031807b203201ae2068c9d005a056a031c03b21220f1c00280a100060144309860700c601dc839815b003a0c3c00f802d01ae038414d806b0a6a122405f80c30b4633bc6aa8c7f18ae0784174812701460442061d0731a0a31b40c98084817f01446448d0d19f2357c0c982e903c20534051c6ad0ec21b241ec822280d70a6c03b800302b6038406b9073000a0284028800b00d6021405186d919de31fc62b81e10cca0ba40938aa9021a091435689a50ec20b0c3648ad30b7a088a042c0770006056c07080d720e60014050805100e610d42d18ce1189231b409382e9021a1ab43b0869f014e031405f8cad213630a2035c005001601dc001815b01c2035c83980511a1a35d40a6807122f21ab43b0869f010a029a031c005000632740a9805d0a5100ee84883c7000a000c02880630a6a122403583ef00f61024206840f005e00b41bb838520ae32646538c8f21d600ec1f0843907a61bd437b86fd0f021e0c39986f30ce21b2c1d383a50d860014050855900a242f464881e10566004411a82eb05ca115483f406b8006018c29a853107864244303861100d641cc061406b800a323c646815280c7181c848860f078616841e3800500060144005806307de01ec206802d06ee0e1482b8c99194e328c87583e1087219941e788570df21dc434e80a7017e41f461040638c0e424430783c30b420f1c00280a10006184c30890d9031e41cc00e830f096e0a6c03180710322168c8788d6318fe1994035419180ee000c0ad80d720e600140058c890cfa33e41748115010b031405f8084831f181c30783c30b4200140018ca7191e328c0a980d50cca160c03c829b10aa02ea00ec65b0039054e002906282a331b487a8cac829f00140508003194e0ac4800406b89222eca031c6070c1e0f0c2d08d0900d6018a0a6c0511912318c05e8cf8828b064c6448c7f01b7168c63640bd85d2444a042ccc5213630f2035cd0d0b063382031cd0d19c231b433282e9159d00e62488cc2803b01dc849815b003e038405d80cd01a20602007c0050006325c67f80772192056a005c193032e320c8398ca2800b000c002800b017a0314063800f003a2bec657807520fa090c01c8d790526))) (q (q (ReplayFast.packedGroup 6 0x145429d47038e2e1d1c2b585f708cd1c06228871708cd1bf630f86628df70ebc10646f98c8612da37ac45904450e1e30a826f049a01341c383b88de7116412746f1875e090a2d4c5bf0b511bbe0e7837085cb0b9438546eb8e2e1464373c7390a711b8e2b0803089fb145427e46dd80de01cc36284530e321caa36cc2a506ad1b5e0dd85408da715842af8030848f0b0c12341c7839a071c05d46d185920dca367c3210e591b2e03980710d8d1b263bb87588d8f15642d5432785b60cfc19346c588a613fa361c2a522291b0600b82088d7b0e0c806466f837a19bc04046bb808e025a35bc049041d1ad60cf8d0e8d63187c10746ad8a0a0602355c6ab1f1e0f947c446ab87c20f8c7c546a78342039c0aa46a58b7210ba351c0af0bb51a86040866f037d1a7e0d0811a8d3b064c174810c8b1f153433145898b12163c30d4671894a19c234dc5670c351a6628386958c42198a348c5090cc51a361c7838d0c351a2e24183b886a309dc1a8467f8092405a150c2a1059d19f62f786628cf3034422384490bde401a33bc5b10cc519d62d982808ce70a7c0d586e6822706ac0894671823a00b4806466fa1de1af21ebc3d70d25195635180f48a4b442c1eb90c50a4a01a2329c507049d17ee1dd802f041d17560f7820e8ba3043c80980108b9f0e0c1dc45c9805e0eea2bfc61d0cc515f61c180a684f309e4331457b8a0e198a1a8c42b01310ace214866281bb03740c286930d2a4314159810d037a0b8c1ad83508af30e0c1dd4577819e109c04c452987060ef2292c0f5097a043a243c0d303a5121628181d689070e241c3861a89030f1c29c447f820214240be443581a6111a206c4530736119a205c6d322de0d12204c0492029028e0c380a2880b0174373440380062732200c049041101a60288068810301b404043d380ae0f4a087c053021d0436029810c87ff01cc1ff408380da020a1fec7790ea10fee3bc872287eb1de438043f38ef21b721f8c7790d610f763bc874887b71e14386428f8ee20a3a1ecc7710d890f5e3b886a487a31e0485d43cf8de21bba1e6c6f10dad0f1e3a0873e874f1d0439743a58e821c721bdc7410e250d2e3a08704868f1db43ad43358eda1d4a190c76d0e210c1e3b6870285d71db43a542b18f120ac2172c7890ea90ae63c4874e856f1bac39a42938e660a4a159c7610d810a2e3c1828a85631dbc2fd42938dc60cd2008c67900210a3e33a8010851719c40084273854a095a138c05b225907d631d81f484a301e412840e38092038a04ec0750139026603a809884df187c2bc422980b608a2116c05b045908ae02d822a845f016c117425780f2095a129c07904a5095603c8254849f1884240411b80b2046a090c0590241048e02c8122812f01d404b409580ea025204dc0750135047e02c811e823b016408e424d8c3e15da125c61f0afd092630f857a8487187c2be42318c42121a111c62109050856310847e841b188424241dd8c3a194a0edc61d0ca9055603b815482b301dc0ac41d180ba0f6a0d6c0790d85064631c8650831f0e2c806418d80b63f720adc0031829054e0018c1282a3000c606414f800630220a6c00317f5052e0018bf88293000c5f8414580062fba0a0c00317d5044e15680ba8223066c06dc0592101035e2da86628187152c29740bf8aa2075205ec19f0a92074a053c05d07b9028e06c8125021902860018c02813f07a4107408580063062035c0791fed018e0018bf68077000c60d4039803a000c8888bfa803b000c5ff400f8d3e029a005c00317e500260018c0e800b2ff4001c0050016002400180a300ee0aa402d909306ae0d6417c809e8013028c005800500060072002c003000a01ec03540058016000c01c807702b600ac860803900ee000c0ad8017005641cc007800b000a028401d8d790292002484d87090cee082415c400980120014050866f0b4619fa01dc00b000641cc00783370b760ab41ab835921e60d6c17187b900ee000c0ad80d7212605748398009007643d40ca8cbe8077319c0c58c828013002c001803b017a018c15b800880c702f404280030016018c05ec03b00f6000c035c0bd007100ee005803b00060aa41ac82f906ae016c03580772126021404fc375039602ea042c00300160076154801c80d7002c01d800300c70aa41ac82f9000a325201dc00b0c26181c01d806320e60534893915f06ca0c32031c0c7018a002c0029133191500ee00580030c26181c01d828506ae0d641ad82e300c601dc839909302b643cc186815d0056035c1b28257031a0542031c00b00060a141ab8005191e0a245688c928077002c001803900ee056c01590c10076003c00280a100c635e40a5814880c700e403b800302b6007c849800b20de0ab40c7403b800a0284007800b007200ec15282ad029235e455b85a306f500ee03b800302b6035c015909302ba41cc005805106ae0d64879825706b60b8c60e815100e2029c34c869d0f021dc435d86ab037a0434633403980c6003e00580050006184c303829f06ae0d641b291250619002e00280030016325c03b815b005a448c002800b2252325c03b800302b60384628812701ae007c015800f029a0284039819119ce453c67f803b0b4635e4155806b007206540c3826f1a7d00e60288039014d01ae21888151a7100e6028869d0ee2) (ReplayFast.packedGroup 6 0x4c310810085cf078c17383e100ba151c7e542e783c60bb42a382e68b3f008c00983bd0b6a0ee2173cad908f63f0a0f1c1e305da1e7459c41e385ce2b4c0f18e088af7141c22342e785ce0e0602e8e0283c715ec3ce81e286ff02ac22342e78af60b9a176c59f028a02ac6d083e107c62f247538e9d1d52151c5f542e780ce1eba0f2c63b09ce19420f1c7af09c2214208ac1e503c60ac2006c583052e435486883d3001a0e041bf811505da0b9c32382b10ee52c4e096848f0f5515ee29b8b2f0f3a2c4c5fc8bf11b3e02ac2238acb17da15ea5f8c53717e12fe629b879d016a017402c84b909b6130c4218531095d2ce6279847916712fde32687b697e32cbc5f84bf38aba09ba5f8cacb0156111c5898bef182e198a5f7c01f0026141c285810297a3185430484b2956f2adc6ef4b3996262b2c34a4ad387c62b4c7e94b2f97a22cbc59c4beb888e2b2c5574b398f3a2ce402e8acb1ab62c4c3ce8fc9159e13ca597cb130f3a02ac1f083e3165e3f046a78447159615ee2bd84f2965f0f8c3ce8bd11a6a02ac2238423159635ac5974bd18156167c1f08bc91d3a111c5658423165d167e02e8ea08b37167c304859a9793008c00986210c3e0ef46294bc39f5e0f8c7d54ba19f4a0f847d540f582d203d25afcb5f1de6059471a4b5f82d2057c71546fb88b2141c37d4b3d8c4a199a59dc5550ad52ce626d84dd0f6d2cbe5898662965b008c00985b10b5e0eea595c33b209d0ffe1be83fe962f02d400f8ff902a92c4e05a853102b52c461eb8d8f1af605846c643d787ae35fc0b28db487af05a40af8d7c81eb020c1eb80f4961f16bc1264b078aae15aa582c2c906e92b7e02c8ade960718f418881dc95fb123c7594afb9e6e08e47ad4af7846608d46f34af19d76374c0958f0695d308dc09a8e82906336a40948d94905f3b0c0958f0c8f471e8c418883b09ba20ba418c4c7099620c23d1c7af0f46130c3d54ae7825e1eaa572cdf3025a36aa3cecad30f392b7e56e8adf1b2e0164570c1251b552b7e02c8dc115bb2b7409581311cad2b7673881271d592b6600f801302012b4e05a853095a32b2c3314acf88f2198a3cec79d02b618740558447159615ea566c12b1e352b2e055844d0b62111a3cec79d003e004c0808e0d1596049c7544acb80b23b9a564cdf51daa049c7484ac79ef23f2c2c18fd68e831d0439b4ac5890219aa560c667090312043c84ab7846637a2108c013004216d42dc82108e3f1c7c8164ab1934e0ef2557c4230cc52aa611b8f78954b0f1c29f4aa380ce3702550c7b50f460f2c3d549cf846e08d47a049cd8b6e092a4d3c05d00b626962ae859c92fb215c373496f88a2125429c871f8e3e1cda4a7c5b10af5252608080fb128f142410a49459e2208dc787494183e608a249fc04b077510fe21f80ba923705f435680e120ad2466442893301e6293248bc059023a009405d491588b2190c30d48f18c7a1942456c3a1115315642b548a1873a15aa2fbc19d0e9d0b6628a82d90bee17d42d290770ccd0b6628a82d91091215e26783a10e052156330817d02f6010c04c484d88260dec3a6484b8c8612b2424c51509f1211e2de855b0b4921162dc809304fd0276023809c8fbb0f743b447d18fa21f7241fc2010add20ae31c81dc8f73139c3dc47d186561f4240bcfe50cd11ffe1d284668ff316bc331417782ee0c623f6c07500f209fc13d85b70efd1f6603a807905921e62122c07500ee09123eac50109c61bca3e4ce6d02c238423dec201089715642b642458a0a073c0be41778f7a02cc03d8075002a01e4013861d0452205c23f836b06ce073c04287d90fba05dc10487d10f9208043ff8807048a112c331850b0fda1fe41fc8e3f04ce3dea225c0a90b6a16bc22547c980f21f520bbc36706d601e40bb8015004e1f24413c5b7041d1f563ea8827064a3cd46e782371e85209e79e8eb505d23cc240fc3f909f11f063e0879f01e61fc240bc7c1065a1f7231bc6372079205631b810b098203cc24b903508d111fe03a8025002a01dc23f81788fab01d403c80771c463bdc12f8ef88f9301d403c807704f60a041b587a18cc205f23ccc5b304fd1dfe00a8027041d1a1e34387991ce6059471846818d021e32343c7a11ddd09d613a82d285e30bc4343877e8f8b145427d47bd804a02c408d47b98c76076a3d0ce6502d2389a3ccc15f02c238523c0c29d0f011e2602380988f0f07dc0fc861a8f0b17fc39c853a8f0701c4143912a8f0307a4115477981a20dac16747718c5a19a23b7c19d01751db63c387728ec73fc4324475580b21d523b0c5e50eb71a0c3bd475580ba12ba3a9c04902011d4614f82ce8e9f01e415280ba8b9b0aa4114404180a601021d3c5630693190430d41238342039c09142d9874e1e4439683470b7e16942f9866684ef09dc066809885a30b6405782d082ef09f413f817702de09e400583490009148629085cd0ccd1d2e285809303011d2614f83588ce719cc1ba47338e66146438a87419fca199a39fc94506622b6239ac5570ad91cce22884bb08d11cc615c87448e5f140433147298a020852082c63d03b903fe082801701fd1c8e2df86688e3b187432887198c0e198a389c61504990f061ee875885cb0b9420b43b7876e006c1e047118d06179a386c60f0cc51c2606780988e0f1944304826e8e0b)) (q (ReplayFast.packedGroup 6 0x3eb420d8447089220842f6859b1541078606e800d00b63d8c11b8f85046a3d3c02c8ed701b201745e180370142013c039843106fa0784354869d1f3e085c78e80a3030e1f1c10d90d4842f02ac2a88369088e11341cc867c83c3016476b805b1ec602dc055804f0516078410c82171efe4184136818703260b3c78e83691f3d0e0624887aa84eb0654248810e81bb01741c080dd174219e41c0805d1786037606e838100ba09d47c9838100ba016c355c2371ee519e659780dd00ba0544242c0b50156213c2a881d31ff2111a13ac67904ea121233cc84f00ba3022242c05d02a219e41b58b13073302d4055850b090909d602e8d5a81bb037402e8f2481eb0cec60340dd81ba061c02c805d1dbd03761c0800d0262031401b80b50156017400f8275088e2b2c20786ab106a03d458985070a16108c0aa8b5f0f2a1f0c06e839910721a4c33b8e4c907300dc02e8059009e3b7c3e3d0c501b2028c10c828e81bb02dc05a805d00b2392476d8f010cee036406e86931f6e431434e40f581e2017402c861f0cbe2cbc63d8d451866060406c816901ea0e843e3483581562b2c223805d0852356c58946ab80ba016c7b94525846a3d1a13ac381001a210435f883d107204c4062803700ba054402d80590d563b0467580d90a4a09d47b746ab907204c402e815101e202ac11b8235108609d43cb86ab0a0a20d2355c0b7015601743a5843d084e0b4c35542758a9a09d2421c05d002600843588cd2907b0e04006813101e21ab441e8796908314dc1c0800d026203140df883d816a057400f805d001a20e40aa8b5e9073057c0ae80b50156007c00980970a06055402e8151193609d233bc1690ced078603881e1051519de060808283c7008c0098501180505d628186768207093406bc6150419003602e81e3020605d40068acb01ae20e46ce805d02a22fba41cc14501ae2b2c5f78da0906f141c22c820c801b05d4081800d0aa2371a006c17500ba00347014275906e198a006c10302ea035c2a681e3028a09d441b818b00b236cc6c480c1001920de055842b106b2fe4224427583c605140ba80d70cc5051628780b500ba0164011801f0c22181c0a4900b20ae12dc24884031071035e00f80130c4204045f6400d80da040c0a2817503c6124406b843704ea14dc25c804f182e36840428bff0cc62b642718843001a383c2f488410c9a03f63ad85e281af007c009861d09ce13a46d08dff010a20dc07e83a10736141441e80d71069214602c8db284eb05d402d8dde82eb017402d81751ee609d40ba810300ba3a84001885117dd2ffe00f801308f203f428284f297df007c0098acf020109d60ba80b70156017411b82351f263d4c2f78274909f1544565476b8b5e149e2ae824c88ab1dec326417587c20514293810307c205140ba855108aa04ac791417588aa0f84001814500b23a740ba846b82563b720bac85115963c8c0ba866288ab05141f0845500ba016c7b682371f1a17b42cd8bff1f8911560f18103028a0f842938491086e02ac22687ab032a12e429b84e709c61edc3d4864d0eea1c5c235845508a6043c29182b70d5d149e02c8edc828b040c0f180ab00b2008c0098527028a0ee423d876b1cbe124422388210aa21eac0958e7a8ed7008c00983b908f636820a2c103003e004c3b5814517dd210642784e310812ff602e80590c2a182425b452782062ff42a6805d02a2149a5fec05d02a202ac2238bef8846149a3d1c0a10cc5149e5968b2f0cc5084635782b70a4d040e1088023003e004c3d185030a0a14041dc8bef02062ff2342c68508cd2fbe00f8013020601745f78d9d07ca3a625f7c3e307be366a3d1c21103c6143c3aa80ab088e108c5f787a317fb01746cf8e9f07c23a6a5f7c21101562fbc2234175816a02ac0ba81d2842308445fe8c0b07c6303411b8f96981b016c7bb4c0b80ba016c7b9821117fa000c02e8c0d0d56345c6054c0d846e2ff2604cb2d05cd30160a9866297fb38245fe8b2f165a2f26042866296270174573c1510cc50bb63ad810884230174042821105da36745f68d9f07be302c6cd42ed8422021417683e107c62f246058e9a85db078c287875500ba016472d82ed1d3d084604281e30a1e1d54055805d00b208445738def1b5637cc60083df0cfa37b42268b2d200e2c4c6e04ae780ba2f0a176c48d15cd084610881e285cf3ef41f28fc88423214410842d587c20f8c7e04211810a143c33182110aa62b2a108c0850cc602dc055836b0cf219f42dc82d483c70bb40f182e7042230241f083e3181a30142a18fbe981b084460482e707c20f8c6068c0f965e3522606c3e307c2000c3318b2d1f813026173805d1f9208441f281e31812150c001805d1f7a356c605c663165b02ac2128b2d0891302602e8fca980f1db40844c058046004c23e8c038a060ee25ffc5830f6908460f182e71c1a08447048bfd0a6a2cbc0558449165a40125fec05d17f72fac7014bf980261c2459cc5b30cc508460f182e71c1a2ce4108805d1822302c1ef8c0684233824108843d0a6a2fac802805d1ba2016c6ed80b7015616e41698bf1846637925f5c3df1bfd084629a80130042084435890049673078c1738e0d0a6a109459790048a6b02d402e80590c22181c2598534965f008c00986210c3e0ef2173c1e305ce151c7064851803e) (q (ReplayFast.packedGroup 6 0x50c653860f0c0e160c2d08800878b127c35e42e5855e0dca15bc7770c9109ae0f4822880db0adc405826b078a1f94039806d0b6e16e43fe88050fd60e7417286ca878b0ad43e743819096044215bc07300da16c42d788050fd61ff4365875d06f60e0420b426b80da01c415b880b0b6616bc3e788050ffa1b2c3af83cd040209aa1bfc60b0ca10ade40288110b7e0adc1bf87ce87030e743f2437f80e601b4038837f0ebe1d741e6837b04d608043fe85b5082a1faa1bfc07300e216a440842b78b6e16cc3fe880b100a1b2c3ab87670bc90a5e100873485170a7411742518056005c107421f83d208b210cc6c90c95078e2f3875b0c99078630c830c837f033c04d4193835614c20aac32910ed053639f8329065a25420a2cfad1f6a168c7bf411586662682086c501049d037631986290c5e2f8a05bc6410aba165a05ac067122102ae30d848300cb1594018405d8c4a10c202dc1f104a1016657d82370a49013e4898201126500fe2828b388047037c17b811a8027170c334878d07e60ff417785f90b09004626084c7099a2e3a006c05901ba0034008885107c63b92008c023001a037400883e100260dfc01f805902922b4201fc05908463b72011c00d01ba00441f080130a9a01640a48663165a3b72009c059165e31da008c851001b0044001810d001a12142a886210c3a13ca006c00d0022049c3c980dd07c2008c08680d901e202ac02d8013007e11342238489106e13cc3ce8f231eda065421b80c5046e01047c682970bda3f1200fc5070419004e0068011024e03741f08023021a036402d85370a8e15347918187018a004c7b58237016e06fa009c537001a004409380dd07c2043425c80d901e210dc24882750f56086435784e70f520adc3db821f0a450046011810d001a00440928085002615445fa81928027004c27880f10156004c27984590af60832009c0850c3a064a008c023021a03740068011007e004c279879d009e143c5fe401381e202d4055801f0026116410685090a0e074c3cb8155012e0f5a027c4e50f522b2c12687b3074237fa01fc06509e1004608680dd00221edc27387ab0a8e124470640118046043425c80dd001a03c402e805b0c8a00443d58aa109de12442498501041a191c30586150ee616847f285bb0ca9004608684b90c9a1dec1838773001a03c43ea87a90f26036406e805b009e0fb41bc803f073611941d087a70f66187c2da87bb0c4a00440a6858e80233f9408a8011202609d434e866a8047043400681450046049c0428b2f032712146e34023821a03740c9802309d21394032c3810f39008e032810d0326193c0a283950972037402e80590046004c1de87a9134e2a8427387af0f3a143c25b844f08ce1c5c39c854083271e4c0a28395021a12e400680d901ba008c00987b703c20ef41dc84ef09e619e4325877b0ee60c1c3dd81e3134e1ed41e283c907da00dc14581950326301a145c0850a6e1224597805b009e043c35486af056e0a2c242841b0a8e3c3c7968f27022a13d429141e383c2043459784f30b3e078c38c41e18f6e051408684b90a6a1ebc5fb83990ef905161ca810d09720034078812503c214dc0a284f109e62fdc23b87750e8e19bc37d87b3010a20fc3cd85b90d2919be0f0853706fd05160f08537001a0494597810d01ba008c009879d028a12443d584e50772167c55741e1801a0494086806501ba008c00987af03c2193c27384e915622a820f0c00d024a1ebc0c38395021a12e406c80dd0046004c3db8535077a13bc3d48489021e1abc15b86790cde192c21b81e10a4519e63118627134e1ed2337c10d001a04943db853509de12243c98187072a12e406c80dd0c961dec3b983071fca1eec335866708720a6402080c507d914d608684b901ba0034078805d00b61f5410c85351541195633387ba8a6b1244249859b0b761eec218c6890ccd0df61048242842f055c36a87828387030433741bf830e03641be90c50d7e06fc0b48e4a816f14dc0c380c5000602dc0558013042e0df486286bf037e070c11a815d06b6025c04a843d05ae344c13c8f4486fb09d47e14217965e085a10fc64d03c3114c342410d843e03741f083e31f820374086800d043e049c1be81e107c60f846078003165a40120f0c0dd07c60f8460780031f7e2cb40f0410d801a087c09380dd021a0df628784910eaa1eaa086c10d043e0034093879d0f6d043606e810d06fa2b4c10f437d8a1e12443aa883a821b02ac223840f01ba087c1f183e1181e0034093800300b6013c326877d078e0b547bb8ffb042e3f3c728843106fa04342a04399878e1502147c6550d51087e0068e0902520374247821f00ba01643d584af0a1e152c147421f8252123c078805d00b21eac257850f0a6a0a3c3ea8beb0046004c5978217165a087c58b83b8851f1ebc3ce84db0f6d087e07883d702f21e5a10dc3c70dd9019600680650436087c09381291be5087e10d80dd00b236ac1f18ed284370034078806515be028406e8059043e36ac63883e104363b3a10fc00d00ca049c6fb421b8156213c2a88aaf088d08663ea87aa80cb01946fb410d807a01b406c81870cee0304349868f218a0a3c1e8821f0219085e59680ab084e111c0f0c1e30cc50196032805d17422cbc06e80ab00ba016c011801317863d8c11b8f8503c2) (ReplayFast.packedGroup 6 0x2ae31f80aa995b08046574c098ab23022325c6250c95115622a856c84bb16fc12e445585d61152143ccad0c99085e1438216996b16c42174caf8c8e32b67f8844a902f205c3b24cab80ce08fa4bec97d111132560338c95107d32a61a5874c92fb134c4be8a2c84bb080422587dd04b9329e27286f2994b08044d14ca38a1630923c2c4c707831e147ed42658a1230d212ec5590bca097413283c1193d1d0631785bf0e8214ea650c5bf0ccd26e62e389b8993f15642d34c9d8f86326e2de8a8e90af215c4104c99843a1612236c46d10a222a264bc4e503211ffe22887fe8e071c0c37f83ec992b1d341a583ec9927133c5c94c9182f605f4021810092830aac4a04c8f849a01341044c8399062d1426388b4990f321c5a984c11175211e26b8a26856f189c15b884683c70aec0f14ab181d6047a38fc71f0a7113e655884f8991b117c30d4c8b856a078a644c5bf186d1e3651a8a4914a20fe43c64c87897a135c4704c838986137446846eb899e1bac80f46e7899e1b9a63fc1dd096a18ec2764c7d803200ac0804c7b8736133c63cd045038131de0269059077131d61cd901e98e316bc5f94c6d8b5e092a373c453073631b40e083f90e2e31843734c6f88a60fe42678c6d873631ae233841306421c6a3ddca43153628c45398a9307f20e6c3dd86cf8d9e104a634c5bf0bc5319e00c802f07710d2630f855d06911f1622987c498cb14544da4c5389a2135426c88ba971f0ad461b40138c62004a5b3c627151d12162428693946229fc2678a54890b1a4c24284db14411a4e51384d5149500465b3869318a6236c0088b8896cf2e3c5d58b66971f2e1c5c784c9168d2eae25f84d516a5166e806859a96cf2d9c25e8baa97ff0fe45ff4c6389b621e2630ca950a2a29ba532cc4f14fe2994263888c98b7316c43c84c71445316e26e84c310fd316662c8a750a22299a62cc5190a2a296262bc4f10429313e6298c4e98ab267c1978a1898a7137c26284db116d314605480b103b211fa627cc4f099a13845a94c4f917613244704c4b83b205f2624c8e707f22322623c17b02fe032c0ec4c45a01610ba621c5bb10711fe630f87f8988316fc59e42d987f20b6261fc51115623f6a07ec0fd209530f62d7857e9877182c23886509873113c10a4c378ec2042261ac45909ca0852619c5c30bc530c6806859c985f147c333413f827e13fa616c5b50a4d30ae2da8ff898530e142034c2787f61caa612c5b10afd308e2dd85f098430cf488d4c039806286a60fc6410aca186a60ec51f0a2a2eaa5f7cbef1335306e033813c9833185430582250b4130567f88646907b20f45b24c138c7e186a3acc64101550ff63ac83fd0b093046026804904190df62d7837c8ec71d8c4544b97972e26723ffc7ff11512e4e1d088ad0fff1ffc3a6439187222e4a607ca15065e266a606c5c70c5a199a605c3a30e0530261008ff298070cbc4d04bff941e0cbc4ca4bfd93460cbc50e4bf981e6223a495c991066624aa5fbc33312412fd628c866697df0ccc49a4bed866624ca5f5c2b90ee52f0e2ab86271fe51b8e125826f07661b8a5d3c3c70a3214e25d0c4ed0ca12e6631d8650972f0cbc50b4b13962628725cad0b113452e4e489832f12490df6017801b06f92d962ad85c70b492cbe06a82ce87230cc4199898a86fb0e441c2837c965b0ee41214b17808a025a589c5c714292c2606780968d931c0c3644afb9cd639f40b08e1a95bf24a41988a0887030e042574ad9865a249a569d0230c8d20b6006882c95a300b48054acb839e10c2052c0b901492ac62ff86e6955f0ca44fe4aa193f20ca450849eb93ee0ca450749a788be00c2334c631067a19a24a8c02d0036040248dc5030afd2456196892e90a30e943a6480587220e1412641f983f207ac137478d9492201452842198c4e0864423473f8e7e1e32427c4d109aa2d92425ca7b0a2a212636f8a2c9087034c226484192760cc450d4805900a295a41ec625056f0adc3ac483b8eea193241cc55d0fd520d63ab88218ece178a40ac62d0b86199a402ca5305b2292a3f2c7e517311fae31c85968fcb170c5c947e3821640ea3e3c5bf0b8e2e52344c4d30d111f0e2df85c715191eee22988488f6f118430d47b588a61b1481c84668f67147c5d347af88c2045c37c47ab87421c0c3ba47a98a2a301a39bc7270e6d1e9e0798c408f3b006c107479b865227ea3cbc2c705051e564f9832914151e4e05c81d88f070ca4502476d8b7a2e5a325c76d0c9516b62ad85c70b591d7e1d0901e8ebb16fc82f4755840e090a39fc77702111cce62c8c4f0cca3182376c5c30ee11b560cc80ba8d931dd482546bf801a1f8a1e0c3c10ad91abe3128ff28d5319ec14145a98d9216a2350c9370662285a34fc1bb10b51a76500832d12711a4e26784d109762d62344c4cf097622da342cb090b8e2c3233cc9f90cef0cb4498466f92560cb44f946558c4a18ac4f545f993f60cb449945a38a4a167e1988329124515ee4ff8535865a24da292c925065a27b2291ca0709270ca44f7448589a2134c4464465924e0cb44f744318a0a246a20dc0c10d410b9e317873285ab0b5417342d98b7e0b6220bc62112290fce2288814807b00f433b43d7867a411a1e6c0e70d3d0d4606783508147014c051414380de01cc64f9019193a01c4648914f191e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a142d78bf3009a03d40a0861f04a608243608021004e34046018cff0156313a342c00d0ed616bc5f980f518ee10f424243038606186a006c00d028216bc30f8d0087030ca44c4400d81ea12e4373800d090a068610a845914c900360a080f50dce2c642428c03075a003425c817d02fe11d4627900f20220e02006c3b5075a01dc25c800d19e200ac82b81a1034a3ffc2578c4e86fb2b746e08ae11b2d02ae22c80aa81eb187c2d780f50282340207ac0f513850d7e1d6845b041903d61af814101ea1dac1ca83af18060df4197904b0ee63f944c4833b209e265c28a899486fb412c3b8877481eb0d7c3738b190b5e03d41d7842f06fa311207ac1411806050407a832f172e303c3db883c81eb1a144db80f48d0b03d44d6833b20be272c28a86848ee31dc43dbcb9717fe28223b8c3db082628223acc63f0f6d0d7e1af81411805166e2d78b2c889f02a40588c4a870b01ec1c2435f82822ff40a085af0c3e0d7c3b58bf30aba1eec1d583b304a61b041048021004e07a42cd85bb010a0e543ac844f15f10d7e1af88eb138216bc3738b19085e0e540a0877109e63e5c728826704be3d5c4df8f808ee3412c3ba871701ea1dc44d789b486bf05041af49c993563df472182611e91270e0a08bfc935726ac12d82671c8126ae71c825f1e7d1dc632687731fca1dd438b80f5135e26ac4e489cb0ee126be0e08515138526b64d789ac859f02a405982ce8eb31d64055831509d63eba475c6e70c3e021433e459b91d6166a374c6e902f91eee2d78cdc8dcf1424282850b0f7616bc3738cdd8ed631dc5f947bb8a0a142c69a46e7888e199667e85f086bf2ff466e87bb18060d7c33286e69a6f33f42234d25866e0d5268ec1a102393456026824c991f02e484647519a2a1d42150ccfd054105062d78141164b141467541419a4a05024e0c37d201505062d7861f02822f224dfc1eb04a905064e081408dcf1b9c4df46c18c2e07b4647414182822c642d786c10592081468e827e938f02bc22346c18282094c3a9814104a6142c58c817920ae1a4e056844684a700ac3604141963216bc30f8d331a6e198c27981530282052c349826704c2007400282c504a50e161c280309383072c69c49bf937e27e2373c05d0a2a1b9c1958994937f412c3ba87170656270c4e089bf081a271a3ddc7bb14fe1a1482f47bb8f76412c82f87731fca2c948274d3b8656268a69bcd3b1a6d1eee3dd8a549a7716bc5f98cfd1a73142c2234b2d803200bc5964d378a1616bc2f88d3581aa111a697cd2f1cf2367c0958e5c821f03640874d3385920a0a697cd2b1b6204c47574d2b824a049c6e24d2986322c12692c61f0b5e14245e44d23808e2e8a68fc2c904fa347613983728d0b1a1419589968dcf27cc4fb89ef0dce27c24d7c9af1356145439f4d1b8a0a3412686d00f096534162d78ceb8c3e2f22641c0450e1131b61ac837298cb0c3418481a702391e0e3c18a1c96531164278482d8c22198a006c00d065e20b24e5c9cb0b8e272258ccb29008a341468685af041215841264ad596320ce456a49b798ca26da594cd0d18d92c9663085150b8e29b2178c62505e2412a580cc831d292ad632089b90c352a9e5538ab4953b0cec54e49cf99d637344e78f3295f319343ba871706aa017457c8a4b03822ca419d8b0095f314542338af906762c9268cc30d1a2f03ac30d4d15815e02b41ab4d138a161fe2688c6430f6d3436682857681eb03d402e49b985ba34322bbc0470aed26c617b861a81eb26e407a89af935e171c4d849bb894e127430d49b9937226ea67ec0af0bbd1a4e434869299d733f46754d0d85be00c2685cf871bf608dc7b24d099b6612447014d07855608aa682c61f0b5e340c0448093088d340e0428b58917722ec45a84df168d22ee26c84d1117534065ac8cff863a02825dec5090b5e187c571c31d0f452ad6571833f15692e8e1dc855f04dd2e0628c8ba286bf042402e8c070efa0cec1e3868506be14ea589cb8107f22ef2585cb13142d1a163428b0a86bf0d7c6034cfd847208cc6eb4cfb896a33e631e831299ef37dc7c282371ec533ce321846105be186a1b0cf991f760d847964cf18a123f7c01880f7049d2a7e19d833d153d33be440851f10fd320e6418ed8914b0ce44524c83824e37e2344c689190533b628888ec99d73d644e78de299d30b842414ce78096040250dca1b0652280a553c33d06762a9a672c1190df1338e282857e8d4b142c3524ce1863a0c2266fd05702f11dc619d877099bb28445038a0f1412282c66cc51518f5335e044817c99ab189c5d94b678c9204245b3473f8e7e2cf25acc5050cc52d2604482c704fd26f62df902891b7147c62048c391b6230c26b84c116b121ae43e84e1144121a643584d509b221a2435c9bd09c221aa46bc8d709aa136445f48d79692138446b48d189aa1384468441f883e198a5c4c4bd09ae21fa475c63f0b31236e5c488db09962d32461c8c3097a23aa669ca070fa71564450400d801a1f4a668c24107de16aa667c5590b491d862df8761209533161d18cc4999b0c4c0ee4ccb80ce374a410c747104133261008990998f18bc3928666998b0e845a14cc3874a407265fc509049d32f626f8878997718fc30d80658ac6019261cc395187132e626688fe996f0ea410647258e4a125a620c73f1881) (ReplayFast.packedGroup 6 0x14e42fa8ad29c6300b400d80fa9773294c0798938925f2924079892e973f2e7c28c8bb896cb069482b430b8c16186418543fd96ca156c1fe4e2f85920dba716c5b30b721122367c3f90d9e207a572c0d508991b9e57286e69c5711646bc4e218b6e090a70ec39507de1a92178c33f05b6042c26682f098af142462b47198bfa1c6268bc32b13f126c606780948edf0ab43b7489d81fe0df2448c891113a0cf419f889e8b2b11242ca8656894f047408d849d094e26c22cac4490a0611322c8c58d0b2a186a2c5c58b0b21306616e8c19183d0c0e16f80eb0605314e280820c971703a468b4aa78d1a40324f6c089030121562d88854917722ec62984e109b6234a458c4d909be2e2a452c32b065e27b2251c4a30936186a44ec891114a22c2448c89111391b9e78c8dc1025e3ab2130caa70dcd097e0978135026e394a12dc25f04c2096c710425f9c3a097c75b41198232190c2584e2990ce244c079899082ab055443a409f8c3e027a6c4c61d1b11389e30e82c91b130c746984d479e9e3d8c11a8df697f3153c21a48939c8a351c6c448919122224a4a2c9451b8d2c9e5fc893c83273ff40c98372963b3a3c6d082371d152bfe115830e953b0cf454e4ac395fe2b0c19c8b2692870cc4194894295db2c741948aec90471164609481d8b6a2072234c45301e611a240ec507075e10ba40cc81d10320fe4411467580ea01e433a4e1b8c8a00326e5c26104be3a0a6c2c5b91ff1360e30686170b2d1e6603a80790f311f263e48e6082cb38b477581651cd935360b28e2e96bf2d7c6a64d819b06372c6c0825b1b09372e12f82611b95378623d83bc9b9302c42984d839b0637241338de08dc716d43714b8f8b7e2e3a70bc5b5049938562d9857e81af141c1d780d70de1305660a88a88dfb16dc37e47558b6e0ed43aa40cd8502033404b4e138ac208143784e118fb21f426fcc4f714e537b653b8de78402265a6f2c87d1bc7135443c4dd7839e154a6e7c4270d7514a630f86210a513716320830e9b6b403c25b4c998c6a326266accd5051617c2402c805080d366e2de85e29b1b02241414d7f855e0baa348c6210d21172600c85c89afb16dc1414d7b8b6e09ba6bcc507075e08524d6c9ad00611b261cd86c8837b08740de4ab79af22adc6ea4d799af208dc11a8f4a9af33cec11c8f5e9ae7145459e47258c5e1c94335456d8a1215b26b7c6250ec5359e45684d5182935963ea850109c6358e02582149ac340742289036903f115c40f45a78b7e169a6afc5b504953576284820c9ab305a40af8e2486470c8c48842a7854e095a6abc5070461355606985529aa713a43284d519aa205940af8e329aa338a40b48ef09a9b353470b4d4b9a96384a0b0ce6702c239d26a6ce7702c239a26a5ce6302c239ba3adc75b0bcd35264f18201130d351e11b8e3c95cb2b9409b812b1da5351612980fa97ff351409b8bfe9a8b374c0968da4860308bc115830103e5350e01580fa8d6f07bc35b4d418a021a52034c137030a01a269fc30707d934f60958e5e9a4b349472f4d398faa14042a381a9049e117408e4d259d5212447504d1d87c63b7a689c67d1a2303542244d0d815a1122437c07f10dd25d600b897499d306a40904975805a0eea4acc02f005a33a24a9c5b7049921864ba88610376254a4abc88310fe146444742a392b6256428a895683e307c41518228981f303c11780eb0172046a680c22f01720482623cc4719ff066c0bd40e781ce347267ec43b0a7117162d9827c8a37171428d866699bb037c08f4cd5855608ba0d3c1a70241323615785e6989718ec61bc4e50ca130ce2ae8c710ed6416c0268c31172f08941044b3f8ac61f761ea859c8e6b0e742f187dd0ad51bb61aa8c37066e2cfa2b6cfdf0429102e23084b286471bb4874873483cf04243bd86831865055e19181e70816055a175c55905d60d1c5cb856c983b16fc6928373055e30da41ac8350b491c0625f87008d0318c4340904688cf410c2334c0f83e608b2601c7170dfd2ffe0958eba959b18bc340911a85df3b545668df4837b0b6c1774069818a06f4886806897fb170c7d9475b8eb619225dec127024a371a5ddc6170c120c325d1c1fd1fe52e5e64f81fd048209f25c0c5b3059217c2380d04b0e021dd259fc2af06dd2cb62db80d704852c661538af98f0e095a352c0930d491bc62da86f08f4716dc3d1405380a64182574c23515d12b8616382c101752b761e580671c012b562a985010a0a03fa27dc14709f5272e02583b893870a0c14082c104ad270628a90468f2f02243cb49bf8172176a227c07700ea113a217c07500f610ba4dbc2d51c1126d608b8d0c935f045c18643ff886613dc1ff49ad93723442419c55f075a09323d8cba304951e963d884db09be1e923d8c7b109c220ca2c8c5910c351ab60e786ac91230cec44848eb8c8216720a0c45d20ad00360a08bbd001920f621a81808f471584102826e83f307e412b400d82820c7400680a11a2500360a0831d0b5e187c00687a28f7702bc3c9459b8332415a07ac18102fa03843a9400d801a2c64282859b040a16bc07a87b78596111a2cdc5af0b351dc660e8b8117751b9e56a8b3e8d0b183c126459b80420e4e2b0859a8587117c1c940f584fe271c12b40dd8c863232055c0dd19a9008614082830586095a006c00d0ed6)) (q (ReplayFast.packedGroup 6 0x28fc28185b910b2188436481cf07d5219625c8a2d107f0e74399c06707d91b2649b81c9152622243b48a83028e2a4454a87010972412c3bd86830bc616ec3ba8767142e200c403862114a203fc60580f3147e313439986c906311da654a81c9152622243b48937010a20fa3b4ca95028e2a440e48a930e0212e43b485b70ece285c30f904b0ef61a0c2f185bb0bce0abc28281cf0cc60b941ba806302b6062c2e948598a062f223b4c1471522072454987010972322c4ce4767828e2a440e48a930e0212e40f143eb812603d414141c98e0228b42738a6109d2294425c88890392019c3b3871718ea28fc3b483f507da0fac1ca83a107962a0c6168a8a8393051c5488701145a139c53084e914a212e44448a9510b2179c37f871718ea28fc28182b5133a16e40e4857e90b3178c2dd85c31516019c1f683eb07420f0c41c8a828e031c0450b88210af5213671883ba907f189430f8333133a16dc33186490a021dd45288a6f0e2e136423448218a0a375a393c4b519f21942380c14715222a543808a930c4a19243bd86830bce051c15d8a908e03064454a814715222a2c31685c30e022a4c34488f115651c060a381e715211b261a7834d087d150e2dc899c8713073c34b41c982b6147c537414791122a544ff8329142e1c043648a930c3a27fc21e8a3f145a150c4018807126e02141c4850109d22ce46aa8553032241344ce81bf03922a2c4f3807f14de02ec849821d00ce0cfc6c38147055238921c4c9370d922a4c21e8a3f145a2944079839b09ae11bc38a872707121c6e0f28a60871324dc228838914dd1c063648a93087a28fc51685430a0a073c2a984b909ce13a40338a6114a20e6c63a8d3f0e351b2636485050af51b262bd8a950a86073c2a984b920961dec18387010c8a28b40068a83087a28fc1ce86c907da29440018d408e0328b42d785b10b662a0c51f899d073a1c043ba8747107d1dde428856a8e032a5431288210c8d150e2a18a93087a28fc516885914a20e6c3bb852b0e011dde3bb8a6e8e032a543808a608eef201c4018865048e10f451f8a2d10b229441cd884d0a862a4c3bb850f03821c547f28a9518462cf2432c43d147e2164528884d0a8626745168a93152a1b241998a83001a24da42cc621109a151c3bb81530e5d21365168543152620862708888902f0ebc3b5454383ca151c0c88a8b14c21ddc51681d10796150c3e547cd843a3dca3e5c61d15cd1e1626a86c88eef16cc39ec85913391cde6aa84488e571cac5f085c717c91cae2df85c317b91c3e5f18be90b7a2f9a2c2c55b0b8e1612385c5bf104222a2344c8170bc512fe25f84c911a112fe25f84cd09b22d1225fc8b5097e22da2f5c689190e2d1c46984cb170d172e28382148b57154421a43dd8096378212dc3dd04b6387a2d2c55d182514fe06881d88a2f012c23d901b020113ee2d7826e8713147c27d402388b21bcc10a804b077600b41c48383095a12cc0d4811b0046021420b45138a12060227fc20b041e16cc8aa44f98942039a24ac17d20de060220ac5eb0cc5104e2508ce887f7012c4a883bc87bb01f412d8eb504ce3b1a1e0c02b005e319c37183bc873f28a41ccca1f074628821cbc935149e03cc44342698b7e327a131c339067e2c8211ec17d008605ea0ebc0a90162075a10cc0e5134d059e71b84111e45058e0218b08816b010c04b40818a0e058c0b38219047a02041fc8bcb09ca2e92040c50702c60204280826317f210845ea8911036a2dbc05a8dc284c708642728a66847b2e142728b788433141c522850102ce020410c8b6107f22da44628511036a1e1210cc1670102140425c8219047a29d41fc845704c614445e7826909fe051c58643218d1a029a134c3cb0e560fd403383ea84c7115c40f872b0bfe0fec39c849520a22f3a11ec4b9091223d44ab890908ae207c6138494843312240b3808108ee141c28086610432149c47a895712060e7436742198972149c10c8b13179a0e7420985590e1e0f744504219836a08645df8559073a019c1f68ca90ad508661fc85110781059e0b180810a0212e45e98bc717ce13944868bb5036a144429f87390bfe450c0a38b1482c702040b1832d1629058e0b1816707f229d20b1c08102c6059e2838a4482c7059c0b18a7482cf140454041638972058c20a81670bea191c3be816b0731059e0b581670a821cdc7f641638e1e1c2c19087770e4e1cf4323854102c617d47f640818a0e257c4c1897307f202044bd855912b60e74426408192b632ac4c285010a0e257c4b983f90f961f344bc84770cc212e461f84f910ca145c28980670c9a1dd43bd877d07b61d5c3668307078e104c20a83eb0a820e5c1cf80c1037608644bf83d30aba1bdc12190ef04d2020210cc2190ab616942d585cb0b06098c15f823c9957141c4af897307f214044bc84b909ca30fc4b5484d909a2282134c50712be14044b983f903fa25cc4bc8269130a1394432852d12d6019c2888e0c84d325e47f187750ef60f6c366841510ca09a46554aad953e2ab2552c77117a9215642a8aa51b7e08d47854aa5847208cc6de48559e0a36ec11b8f028f2316cc42a42e78c5e2fd466382e70f2204945524e398da609221d8c5071849007e1d8801e9c6b158c1ea8596864b3e7c7bf83251dfd38ce0338df695a716e414144f989f2) (ReplayFast.packedGroup 6 0x33145b54a518b3606022e5c3a90b95293e06f811c947f2e2c08e4a2d8a1e208250bcf551c0e08d47ba4013843a004a4ffce891b2a08d474149e7855e1d6a4e4cda7046636924d6c2351d7d269e6c089c9025e096a4c2cd5309d2182c08649838b6e1a424bfc10b1d5d25f630f85b7200d25ee0498ad28437086c1b1497988f6339a4b6c2391bb925a60e58cd692cf2fb44cc49418c2e183430986190b3a25046c141038b6a0ebc283810292bf335410e8dde8b8317042f145618a1208c20f4c56103d209ba3e4d14f04f505960b287c892b725b44b3851f12f11b5603b86d482d30e7c526839b147905960b2816902be388a461cc59118629a24a7ce4702d23c724a5c3bd077216d45f94937930a25c428f8968925f1404118491d9fbe083221cc3790871037606e89ac921b123c2468f908873015c21c90d2921314140bd49039e5e3c942c18f0e91eb011410748f1865a24ea474c4e1099223a2469c47b01fd23466848e0c91872a0428f8a5a916f14542888b5a8cd33f847f3866891432ee44454115822a252c195891c8e57372c70c470f8e561c3a1f3c4bd203e300c1f3489d8aae2282423caa70b41133e6bc86150de105662678159108e292a267c8791106133c43e415989ba134c51040ed82b21a9c076802d1b6922260d2909290cb137460d4859953a2bca425c673050504662958118909336640978e58904704b46c54815964e295a403c02501f503be08b80ee9007403c5e841e186160aa40f047eb925e22023c0c87501e627ca3bbc4590e511dbe446893b01e629523b4c2d704f51d9e73d8bbd1d611d9630686050c26186457c473d8c2e183430986190f0e453c15385988e7727d4196892c8e7318844a747258a221b3a390c77117951c6e069876e8b0b18b42c24711897a2e9a040c50901011c0e3178bf48e03188441140eb8a0203aa172c60105c91bfe31f8e348dbf141c65b45c585921712364c63f167d02ae32280aa8d4316cc699469788b23592339c0cf1b9d18de2d98d1e8c6b0b7c68c40218b6600822f9c1291a5502ae31280aa8a8712fc46144f985ba307a1c6c383071a083224bcb5116c214645ae43eb81961aea190c0492091078630581e085cb182430b860f06410a4e07c80f700c907d6154822e814f029c34b41db99523f620c9c4e5004607d20a3c5b30d2104f619c8496814f029c53d814714c20b945168a95027a2a4c0538a7b028e298428c862f0dbd04f6053813d088a22240a38a6114de115c0c983110526279a0c9c147014e064c31c81db09da02143504193828e29840538a7b152a18bc28c8193027a2a4454585d917f90a4e0a38a610216029c53d8a950a3217cc3924147828e13e45164147828e2a4c54a8a6f0c4a029c4254265852644aa0a3c61d0ce624dc364850b091204f454880a714f628b41328a5107d60e5431b8a830b6a198c2938a8b0bb22a54537862d0b8614540a38d7487d7187428585430dfe0fb400183ea8a871c5c0e08a6e84cb28b44448673126e1b24285826509ca0e541d78a8302a632542a1857e837b18d40de46c9814e04f422246a18c42141c1f5467382ba15ea32bc22b0f0215841374637872a0e841328a508c67042c1c4413d8e7a16cc516813d14a215ec2f3c0850d2113fe28a8ac487e316cc16484ff1a6504f60538a7b09f2222403385db1506179c39c873b0e2e0fc43198937036a03cc09e46338e7a16cc53781c1072a0e6c587902b147d179e0538a7b18c214e22edc0670a930e8438144f9814e29ec26e888887eb170c34443f38c7220e44d28bf3055609aa1f5c6570e790b9626388888327064c44483eb15221a5c0538a7b098e0b9454a43eb8326029c2f084890a660f5e056844c87130cfc16d8acc85cb1cf45c085bb1581064e0a380a70d2e1cf41648192828f29840a38a8305ca2a4c053884914f50b965488a9505ca2a2c40a85c3204d0b9631d82e5093e1942172c55d134a1fac15585da828f29840a38a51145a029c53d84590dbe2a4c272888909ba019c29c873b07ea0fb41ca839d0b9628fa0e4c22503f5051e053897d14f5029e516814705ca279c35083eb152622240a381c9062241343dc854909d2029c44e42e587d62a4c38d8489014e051c49b83eb15260724287888907e6042c52884e92075051e1c481c90a1e051c5488a9509f2279c1eb8a170bce0abc15a82e5133a06ac1ac80af054a211422445e7828e2a440e4850f152a13e44f385e70eca3f9482385f3867e27fa1ebc3d705761c443c744f987d62a4c0e48547209a1a5a24bc2db0c6d03ae274824e814f07240d4811d01d2021407583eb152607240d4867314a2298430e80a70be6188c319861b151615745168a8307421ddc3af40a78af607240d4849709f204841f58a93039206a43398a5114c20d24444811d1516130401680a715ba28b227cc5050392152427c915901be05ea24bca6107d62a4c0e481a90ce6294422881070c3a143c54186c90972104c24b863d145a1c8430d83a10e8e2cea364c1c9035204841f588f1152519ce274811d01be03ac08645358ce61bba1f5ca950392143c40188070212301c3ba83370bfe27fc19d8a170a6a073c1b9832b063e2674570852b14c2410453741c98ed22a0c0a38a91152a1c0425c81c91526412c3bd86830bce0abc1838767142e2224645899d10ca))) (q (q (ReplayFast.packedGroup 6 0x271c11742cb8c8a003409e414d8b6602bc165876504f904f609e879b18c104f66308645063604f41cf859f0c56191c3ba87470662053445689268b3f18ac32387750e8e22a41ca82f103aa1a7c659873912850e7e1c0859f0c560e7a2cfc13d0c56191c3ba874711520e54630875708b20bc46ae838101e23054194859f10ca21ec3e9887890cb1df435981bb10ca27ba2cfca270fa628ea09ecc610b3e318431586470ee61b6c5798b5d027a0e7e32387750e8e22a43ab8c15185a0e7a579c64506362bcc6108380827b24e409e8cad131130862d98b6e95e73184284862b0c8e1dcc7f2864506360ca41c08af313ea31cc4418c21111d31ce0858c73028d3186630852498cb02840a34c6197da18ac32387750e8e31843ab8559089622a40fe8395113e334c5044c619426112c626c20113152b7e646897a92871d1c4a187d315bd311e1f08df6982b32bc2ac8c15176b07f41ca889e96a704840918cdd19fd1cf62ae8b528b1b18242c642918c0a1cf2013c02705211b8e37186df8abe2ed232bc45b0dbd06b614181ad0501064e31d819287fb171c1fe43c1853a195a148c0190781055e1488156985b1564454844b0fa6359c1ca81fd113e28d2579ccdd15e524e61948874913f29a466886a48d3f0cc434f89308cd3249449c86691279217e42f885d86620ca442e485f90be0cb444f4c278b6a09ba611c4e10992239a60fc5b31a81306e00d809100963112609cfc31f960f847064c0b821221643bd48c787420e744634c098c36120c23a89ca91bb135427088dc980707f465748d989aa138446c4bff824e3b924f9c991065627ca5fec33f13e904fe1ca813e97eb28641948a0097db1e6c5094be78b7e1c0a334c5bf0cd12f6608f8cdd08ba0432489cbe717b2244a389c5b50e252f66195892293370ccc4cd4bab89a22eaa5cfc5bf17b126a6766812f1bd524ce4d4893296ab13445264aaf955e285259fc5b316aa17124a0c605128123566a58d591a9a3bb23d9cb9f0a2a1eca458c8b111a926ce19989b28f1315843c48b3e97d334ec5024ad393a60cac4c3499993f60cac4cc48a5815e02b40e5835915a50e06452838113152f9e199832d13112f965aa827c97c70c6405040cb819609fa5d3cba7088d2f861fc8a2497bb16e434c4bd58aba2e2a5e9c99f0656280258bc0cf162d26fe4df835897a30cf43914bcd8aee1ab25e5c1c114e12f1e4cf83331271044e3228112977f01942cc4bb9875a2aca238c61f0ae611c25dac3ab1c2d2eb60228049030126962ae89a5070630c25d3c0cf04fd2e96155830e95c303dc07c8ae0971b11844da4aeb875a2baa5c5c3af1c2d27f64cd832b13f9213e4278b8d09be23625c3c0b905a702b41694b79815e1aea575c55d076a2baa5b7c0a11a812dae4da80fa96c30bdc345484b9096092a5aeca0d065227d22ebc6410bae089c2cc49b58c8626d25adc861036606e447c447188e2186a5aacb1704fd1b0630b86c08e270ebc3898d788d831b04137471b97021c6c7174b538abe200a5a8c4230ff123de22080ba91ab23dc26888d4969b005c04c4b2ba01a26da577cadd00612bae3108a95156923d613e88f504fd163630a858d096d2b766b1824e95af13646f143398c4a0ce255ec6610be11dde34b84e307761dda55cc4e116b52aae5558bad09be23b2555c4c51971298628f8b2a91d7089447549a98662284a31ac63518c921a61a780ba80bb1464262805c8c97117c56e452b811a0eea178c4e30eed044e232811314c228cc82587731fca14ac17889ee8a572aec3128ab90673145481242f1867e289c4e08a248227148c19c811313ae28cc29582f109720c6429a452b8c56073c19b833f0da22bac4d48aee85e3192c287882109c627bc43c82f11445044e29183391c2228cc4f781cf155612e42a188210a56110c569811317020cac4344aab887a288482587750e2e0e7c0e08a24953b125c28a851f16a526a660489a8945b024c285817c86730ce451846818216147c340433988ca275c29189ef146628bc19f8a2d09720ce4530ccbd144d28b619f875d014d21662df8a608a6b073c122853510410ce65168c06827f142c09f426386722aac19c826315ad0ce642c8339153a2af25a3c78704a92d160cd81209683011c13b4b3f8a12093c22e8a5096772ffc59d8f07025e3aaa59ec20114512cee5ff8dba965310ac3314a5194a205fa593d08306e52c561068b290ac12c4e5b588bd099a2d52586c4cd16812c264ac83ba95e70f3462348478c2a1864423419d83460674686842b0f412b9e4938333131924762778d6a8d7f1afc48e46d58d7e1b5206ec6bf01b90c8635f832085271afc149471b8d7e1c6a29ac6bf0a692b8635f8e3887831afc1e042198d7e0862032c6bf00c92b7635f8cba95a71afc8194ab58d7e2ad2369c6bf0da515b635f856c959b1afc5704ac18d7e343a1c2c6bf07092ace35f8cf0887f1afc21f49b98d7e26e2371c6bf0dc517de35f85f68e9f1afc3a742478d7e091a0e3c6bf038d1ad635f86b482271afc0894aa78d7e40c205dc6bf017500c635f8030952b1afc7ef4a9381e621e2548c3a311652a2e4a18a0695070bec0d3483b8b7215fa1f7c4d9107504fe04986a502fe0fbc09f4a7b93de29be195898c94d316e4049828094c31a0c6bf85e49077302c41d4a55969a) (ReplayFast.packedGroup 6 0x29c1ad815d137e18ac324877d078e1dec19a83070eea0f6c12c8a7d153226a42ae8e21136628bc1ca853907da0d0420c851d00ce017c0e149b79796294a4d4ca9905962a324cdc5b71649265e2c2862b014e19243bd8bd317d21a0c6344935932a0cac4fb464786320b4a2c2ce1b037d0ade68b8996837f0adc4d481bf0726168c2c2892a837f06fc15b89a90726168c4e28585859231c41168645136d06fe15b81bf18e224d410e862b014e2794323877b066a161449e41bf8b460adc4d4839313ca31c4116864513b218ac323877b066a029c32281bf13ce0b2c4cd49e7948a268c547807f043a0c6471d49e5814e31c426a8a2b043a28cc0848beb0b09276616489b6856f0adc4f489a9056e294c31589a9056e29041328a2f0c8e0e6c3ba8717114211ba15bc9a91416276c49089d9014e279c4ef845307f2284415b89e49423157471089d7072a135463546ed8c8a16fc18c86ec9417029c31586490ef61a0c5058c691279282e199832d131226fe2db89be93cf0ccc4c349d190ea0cb442d455b93d227644f280a70ab6277a4e2cbf7130d26fe4f389c49353168c4898645137e26a24e2c27d03e22ada4dfc5c5059207c44dbc319139d26a64d48444936326c457349a98c3e244c2db80850e5d13664d484d9125526ce53e84db145d26c627089a990ce0ccc42d48e99476136c50f48c191d22d5c26688c0816b033405a80af04ad23664e18b7904ad099613288d909b22d2a4a6c0851811237646e8b4f09b2231248fc91f1366253248fc32b065a247a0fdc1fb0c351da603c8075015202cc3b441fb83f62a52479c8f307f2233a4bbd00f05a9258e02c8bf11bb525861d58d5e8d3707bc34d495585160dca123c5b3048d156e2ad85bd07f220d24a1c94312c2115c4b1419b834e04840cd86d09287114c228896492033c2475e812b1ba923f60e9837291f72ea426688fa917b3eac6238fa48963240452a41619aa2058470c42198b92120c2b340df8062086406f84b0915f07045b84125824a36ba40fc72b1d0111a6322846916251ca647e8729037625da394c8af11fa25522bcc5010e522b742bc425b84b6049c6c041b98372218a3acc759103e368245acdfb1e3e04c474b47e5916a2a4445e41a1897206823e3cdc112863c523b6c76d0f8e1f92483c0af0bb91dc65618aad067e2a7c56d476d973a1db45cd47218ee21c82066c0cd04f924064808b9107360e845c14901873a0e845b94323921e241c191890092db26a47cd48fd836a06cc59941b991fa06e4457494387c23c5a44cc4c3113122ae5ad88aa87eb18b41fa49318b7a2e7a3d9cdf71e3a04ac76b47718f662f142888bb28e431ecc5e7468d8ee22a943908511176d174e34684b287ef13cc156c4851f5d061e3878fb4830b02b41ac401d839e018c005911d003a0ab42e9400b830a061c1fb800a91c73a9c5ff8e08919319f4222416582ca2c42417caf1046a20ba3b3c4f71c091d663b381311a790b5616a89b68c971d643258030916f36441198d92914700b41de446b9e4611ac6ff486585520c0242fcee3024e3a9242ec5090a160eda40fcbbd1b651016349840482cb059411a88d48d131a2458247df96ee2e1428f8b7e8ebb27144e84749809a0eea1efcddb07be376238dc5c5054e2e022e6cf2b1c1204ac772427184e217341b946bf8d7e2bdc6e982371e911afe7ae896d1e711a7e02583bc8d333d547ca82391c0d121e80384868d131f6438d467588461a2a334c41d088d17062e08ddc85d33e7476a82e91ec117067b483e11edd074e05780b903a50ab615689be892f2a7424b88b716d115ae01b80351c310b5616a8bfa8a8316fc34445258b6a1a62169c37506e21d2414f82d287cf0e6c1f3435f8da626e420b40d781ae20741d785070b6a0d7c62280450d7e384c4d8446989c213244714343874e019455a429b92f629a414d8af88683136c2a090231fc504fe81f81c101e204fa198c07900ea0a0218bc5590ec62ed422542cb8ab6171c64c42478cea091c6c680ba83c72eac52384c5149504f62ac856b18720ac209dc13b03c6228a09dc13b027a21ca09dc13b027a13844eb413d827a0e02132c8d91181098e46484c9116504f6131813d10bd098e09d84e1151604f609d8645062e04f40f18de50c5619243b98fe50c8a098c1328885001a222c5e8888e84cb19243ba87570bfe12e42ac87631fe60e540fe856105e21ca444f8cdd10fe116c440840710f6207c1fc848d1da1098e631888283c704ec2708522827b055409d84e10c8a18ac165800d0c9218ac3b98fe5163e098c3918b208277029c09d813d0652274a09ec9d5027704ec0f1885e827704f40f1833103c618ac323877d0d661914132813b0c8a0c6c07f89251416281c07980671b2d04ee18d8925140e019c2928a0d021604e409d8dab02be0f346db42658c8a0c6c34f41e384ca078c2344265827a2fd40ae862b0c8e1dec34183810fbe1f8412c8a1d0b821d743b0834106860cfc15e826488d304f45fa4331866219a2165c645063638cc089413d859611a409e452589c637ca234c5250c8a0c6c234885d066238cc49344698c56191c3ba8717124a21dc4328a0b08d2283a432c5af16dd1a7e0ea8925142221dc50381b51545149631586470efa0f1c292833110b60cc436b89308b3f03e407b86d2873f)) (q (ReplayFast.packedGroup 6 0x2f8c39c43ed863238ba124c56904910fae28c8964849309241f5832d07b607f41f683f79fe6156405343ed8c56274a1f5c9210c560f6c0fe86490eea1d1c2b7839d022502d605a81ac87b7008c2d143b595ae21aa1c9c8c70fc90cce4c9833312590dbe1278add109a08521afc02d17190d2622d85ca868316dc42542fd85922cfa160c35b16b50af60ae87ea854b18b41fe4247810a051a01cc6c30f41008e01c8027151229140118a81111e137c32687750e8e029c3e98a3280470a9401c80271512291428280a7111e0fbc52b82470c4618a453384e3004614d2152c039042f085c49e42478ec60e745194217865a28120c2c8fb098a137c4734125815e06141b94039824a04243bd86830072029c0ff81090eea1d1c3bd868305f907fe6348a40807308d4092803903fe0af405341ff8b8a0b24160911d054a0d3c123403982121dcc7f2877b0d061dd43ab87470c4a096401c80a708960af41a087e9125228ec52081ff065a31041348c890a36085a1a0c747014e0bf63e98c69145d0af608487750eae1d1c2e282410d8e0af451d8a3911d20ce215ec7d317c1085e28e82bd042d00e6084877b0d0600e412ac0a718d21a7201cc5b30592171412a8d41229e00e212ac2490cde1e14232424992520cb44f84125846a009c084877b0d06095451e81250492029c6348a85028e29ac21083f9001104960138a3d02121dec1838a4d024a22c44428a2905f30e6c39941258492009c08487750e2e073c09282c7950a30740534125839e009c51e8a4d05921b4458283b714522b5c17d82f9110a0e6c0338855024a11ba12ac2c702121dec3418235004e29dc17e825515090bf64f181090ee63f9432282c903ce0cdc4e08a6a858f08d4013824905822a1437680a68583073c3228d288493009c2fc423597d208d4124810904fb1dd43a387bd014d09264c781090ef60c1c433898d09c220fa11ac0271331084e1958a0483f7006413841e786320dba0e5c31907ed06fe66d8cf5046a305a055ce290666013a013c0270aba35ec1244027804e079c05582fd070102ae01386450156079c0068381117619343ba877b0e2e1a0c5fa8783037e178c3b685c30b7e07045e041bf872a2732055c1bf03ce07ec109802704921da43cb81cb0f06009c5fa80ab0c9209963bd868304ab31a405341cb875a0ed422c87d509c626d40e54249804e0e020e5c3ad0c86187c0e5421383ce009c1c085b7049616dc282901b19ce247c52841fb9c36079a0fcc329141102d602180b483ef07dc26684c9118907de55c88ec83cf009c2d1405b8c2a167c6ae4027804e016c322800d1a21072e4dc86d31299016e013805b03cd07261da83ad06bd009e32281cb03ee00340e48509004e12e40df864504921e9462781a10de60ed41d680f7010a0d7a0fbc84f03cf26c401341cb804e19140f381cb0b6e0a0c0138645090a235c46e81f704ca30741f5824a83ef0e4c31b808512f9072e01386450396079e24284b9223a208419b850f180e23720e5c4d9004d01f6284801701f22942013c1cb004e142430f81f70b6e2f22013c6450396003401382af03ee16dc125839518ce266c4e1807d03ce029c3c68a45150229d46378a3283cf412c3ba83db0e2e079c1a041f78c8a072c0068027055e2f4c5f481e78ec2029a0e5c0271226016e2db82c70582092c35d81f90501009e0138c7103ce016c0e4c5b707d9016e0f381bf00b60dbc1ba834d069e072c12a405b83ce06fc01381f704261914320855d0c3e1f4413e824b0cb2016c0e481fb03960d2427884590e0233cc6ae82f501f21f741af43498f1203e42b641fb8a1219042ae861f06e60bcc1a782f903f509f62ae861f010a2bac02d81c884271424320855d0c3e43840e78245223a0bcc1a782f9042633ac32c81fb83f60d240a0823c84ab1f4405d41f783ce06fc01381f718e2092c22286610cb243840e7911d05e60d3c1a48feb20ae32420fbc1e703ee19142798e091eae08e47cb41f7a03616120f3c1bf004e31c42ae89130b6e09f41418e210fda1aec02381e7075a26e48a786410d46168480680850e01079e63388d883930b740e4406b8c9600c430c83d5096d016e320821300b609540358b4703ee30646e284a9108d009e01389b303ce0bf62db85090e19079e4d98645001a079c32642498a124384122911d05e60bf417c82130e1a26fc124861515c235724dfc6590c3e0ed42b881fa9367213c489470d8c3e1c3413749a988b21bcc56e8e3116d5079e3bd868313522f4a013c1e7004e19144d5c00d0889247e691824a804f009c427c5b704fa092c3d188d8813b074c12b402783ce191427980ff004e16bc7cb8ea711420ad4714402781fe19140f384f30496009c7cb8ea7013a09544d58e2883cf079c0df90e1223a0be455b41e783ce16dc48941e78496406c0f385858a0a073c88e90831921079e63381e70b6e213a0f3c585178e247c0f38bee909f236413e45858c8a003422186bb0d42156e322800d1225098e13184e116190bb61768c68837f06fc2c2884f0ab616dc5f9484f837e2b4a1a0c84f08320d024d4c0a71b3627f24cbc755177122be04289828f2f1424710859f16590fb63cb8448868322bc5be433598d22fa20dfc62b014e1614324877b0d0606fc52081c398d229120dfc62b0b0a06fc09d89971336) (q (ReplayFast.packedGroup 6 0x33c13a400397a62a6408487750e2e08fc0018a53145e13544db839b1482158434e423f950a28bc0018a5309aa19343ba8747019322b4053406386762802001c62900061112005c763014d000e0018a2f09c2222a001ca710c522a643128003150a2fd40118c03014d000e314802715322034825877b0ee61b347f2869d0006286462a82050e1a298c17884e30ae6265a001c629004e1894404880b014e14845e981cf0a020d6c0fe82590dfa000c11d823f00c6002c14480c9057d18a634e862915311c363b98fe514c22802314c1090eea1d5c3a38625014e1c34542844b062e18a2386c56117a503f62df80fc83430e54283888f11061c3461a888d03421da619c88808e1b255c38687618a5a056a386c5071106316c61284f106922caa155c885014e223c2e388810556223c21e88830a2a11fc01d873f10fa0ec444642ab91021604447879f061617b421e88f7110614c415585150e191cde10e8f628e130cec43a47038aba093435e83f288a7219c1958874827f114c09f46ff8a4e2fcc1f9804d0b9d1bce2938bf307e601341c183b90d5702145a846a38402264a324c2611e2509d62158e2d0e11084606c8491042209d2315c4e301fd15e63c8857e8a97312446f44ad8a9e152c1788459084a12b439b87f90af1189e27985091629039607f80fb01ca08522f4cc5f18ba198a2ebc5590c55168630f8c2a8b0b18f45d041cb839622aa2b1c0850915002e00580628ac3187c262c0851b0912ee0429006814b029482b447f88a6324a1f8c1cf0a0a1a845d683f088eb18bc2df8c2e81eb021407a820a88e7249c5498a2080b3016435f444f8a3212043814267898212ec441425b84b6099c40f44158032350a1fbc509032509ae2ae8639186209ac155900d10710f1629383c507e50f560fe8022837b0cfc0de43858c82157436f8bd51c2e0ecc6188b9712950c1661380268603132c66541d798a2075a161c1f705e22372160c6490212189c5b64291840e08140184235862618f418e42279f261aac701422585560c042c582f5128107ae6f681bb189a284a0e5c861058206d459841c7822619040a24185809a011c0d64145838e16cc0a285090c42061432687750e8e072c1ca882d0419072e45480a6830b16cc2848621097232fc2b086f30c220e545ac8aab1ade06120e3c6a30ad2082c11a414581ee03e435181130c4215a432281c708ea072c18e81eb014213e41c28113028a0a441fb4145828a029a0f5c6450ad2044c35181c708ea072c18e862101f2142405084f9082a083c7a78f85047237da0e5c0f70c4213120e3c6a3022614242b48645038e085430881cb0046051c10541cb8a12085422d84590c2203e4310831d0b0a08941138ab3015202c448b81ca838f1a8c0898569058607ac0e38029089d071e2b4847302260b0c32286a303d60c7407c80a101ee18841a184f900620a4c2b4820f1e9e2efc2eb86ff060a315c0e3803f0f6618620f5c0f900461dfc1058279041e07ac14985b3044a16845a4900d0eee111a161c621022603dc23986a30ad21914262831d08e6113c31080a108fe315c2b183d508420b0a23fc5e916b1113e23985090ec2113c2a8847e8ec303e431082930d77021455a44c580461dfc04284c48d4702142d886908be737c46fa84f71b6d04be096812f1b8d0b9e25d851908a20b9a245c61f0d75107e0d48a3e846708cc7ca441d883a107a119c90d1d96122c76440598d4601642f9823312c6123c6d345f39ba2123c6d2405980b208e411b8afc8bbb241c3c985dc826b04d4574812f1ca9097e05c8760826734bc12f87690be604cc6d1476984be208c6c746a38d46123c75b89ad1b511d8605682d68a6b047c5588017005a14d239cc2d10e670354716472b9602212409a81291b59191e0c0864702fd034629f80b901a11c367cc8aa91c191bb658e88e3025204d46d946e983e20a2c13d46d9802e228a068c0d105ad1b1e1bf82228d7716d47f746a392c63d1a33dc1b503662c6a2fac3af1abd1616305858488cf17d423346558db242a413f46538126142c37443eb8a2a0faa325c7a30062081c37140cb81962f920f0c515208a40fa0e5c1e10395191e0cc853e8b97190c2e54095812a005c02286e281df0b7c07746378c8230ca172c2e50afa09322e1c5c3205118d6126826f009a03721d5c3ab076626e228dc51b014d18ae3858e1d106918a6100899e8c4708044ca42679c321cac1338e8c8c330804433438d9c620e322e5c2df135d167e274904c8b0b185430c86348adb0e8451a41db873a076c44e45358ca60eec111451b88a212f45c944df91e2280a26cc9a10656280a254c78701990ff63e180a681df118407743f784e6453c184430b8172177a0e5c3570615044e09d807d822615a41fb81cb0c420ff42dc807d1a0612a203ec09305921a8442281eb00fa083a254c11307ee0ff4572844d108a25ec057867a87fb072c1fb84a902260ff40e7884287fb072c1fb864507fa136405344c584f20c820e5c645098a072a26ccbe9183a2f4a262c11307ee191426280851b0a0c6469844c5898a044c32281cf0c8d131621e83f7804607f432a83f684f300bc3ce40f584f203d2124cfb90b063d92089c2170af6244c084877b049216e442c869d02121dd43a3857b049215a408988ad0cde12a6042873887fb) (ReplayFast.packedGroup 6 0x31444381e502cd03160aa888b018a223a03fc88d02aa026c4454053911e014c03f888d097e058c44284ef0b6a187c0de8503180901fe029887f10fa21e45c4807f110a0e840648cc30e99032643c807f110a032443e407f80a6223c0de887f10f2059c44383cb0b6a140c17287ca80a7014c03f81e502b101fe029887d111e0554445807f110a21e40d088830a06139c053815304ba20ec43341a182aa222c447885702d716fc053407f93a215842294053911a058c4428155111601fc02989d082ab223c0aa81a102d6076c442416b90f2069c1108163111a15a4273816a834f10f40de41a182aa21f4447887b03b622140d38887034221fc43c875f10a222720edc035044105560ed815510f5076e4e8805b10f222140ed82a50422029a152c1db12ae0a943b083b0854b223400681631109076e01a888502c62234274816b83220aac443415590f2223c207816b110600d42808885034e058c443888d0c5a155c44e81930e8a21fc0aa82b90796167c2c3821d10e505ae447816b03b6316a0b5c879081e05ac4428769111a312c43f8167089e221c133c5c7014d088644781bd0442029c440888302b221e443e851518f621ec10888850ed6221c2408c0c844321f444781db11060e54440851518f108460ed8163111a084427281530761084643c888310fa11fc44041db90f212e40ed8b991119076e0b184db110a00d444141bd90fa21fc1338957110621e427687110efa06f4825888c837b06444b7888682d721ec1ce8163111a15a40d38887113a1d340ed837b078e21fc20c83f710b605ac29e8880834f221443d8163111a06440d3887d192e13a443f888310f20e7405387251101069e4428163111a064443d81a709ce21fc28d8878834f21e44418cd911010686442887910fa0e8c44e874d074a06840ac81c1110106864428163111a21e444e87450db6139c49c8877209a21cc0de887482cf06844478035111618e46a98cef02cd06862ae86390342222c27d876b0b5e064402689a509da07a423b8629041106860d085e1088906862ae887910fe2e2c70b887d072a068444186eb111d06862ae8b8b10fe00d44458881111e147c0b3c55d10f221fc43e861d0f3e059c0d0887b0b6a1b7c5f9826f0d7609aa0d0c4bd0c5e31d41cd87151ac23f941e18c430ccd059e43c887f0c5e21f4308848b10f631d438a80a71fca32820b1c155014e156404d888b111e1894357876303fa008c21e88791ace068443e415f85da029a062c62d0b860fd4287870910ee031467784e710422742062c8830a2a220204dc0c50ef61a0c04d40c58212223a04dc0a718d2223a03fc879097213241da8e2b10fd014e2b08c8b10cd01065a281a706e500de17b8318806b014c1e185af02be09bc21e807f18520e5401a81e50e1a12ec30f8537010a059c0b1898507720ddc20d841100821d6401b8211013603147e842118796241447788cd0d9e0fe4062c4911dc100de01b8a228083406c0f2811f020a18f45b0403780ae1d642a588e511ce1eb47e88f271c0a3b841e4818b006e031406c804104220a9411085d08823406c0428c291d463a4c327868b08661d64208443385ee047a20dc07f087a00d404285af02be09bc0b38163130a406c02983c31852079438684bb0aa61944282863d023e04cc1798ea3082334942a542f388e60e5c1e5887e80a716bc0af826f087a01fc614803503ca1c3425d808502ce07440b18fc71e4a380c75089850262406c04d854b00a619447e4863d023e0e3a029c43d00fe30a401a81e50b5e057c137808502ce07447e384bb1e4a058c7508e03026226141dc80c50e1a3f2c0c5843300e63eac30f864f0d16256417182f705e60bd476f8fb91ee6036414a805282cf079421e85af0c3e20ac0c8863909d2269434582f50dfd058e03f870d087a12ec28b8ad482bf00d430f860f0c1219442d7858e813722e445f83f9116501fe01a85af0c3e093430786090b1e194201ac163097616bc21e880502be3c9c7028d1b0e1a3f44221803500fe1e8c368827305f901fe04d807f1c9d058e18e841080ff186403f8131026e3a8c3158fce82bf02142d7861f16b2058c25d843d006a106c04285af0c3e1d740af8da10e5e03fa0afcdc701e2057c3ac86a71b71058e21e803508361c3425d816301e204c43ac8f2d1a361a9c6fc8ef482c7346c25d854d1cf600d4386843d01fe058c280855311a6138c3b581671e4607445a183e11e49153621e80350836021409b8d1b0ff214042a680ff1d4d1d764c0897107f22572208c5af087a201401a870d097637dc78e8fad083604c4749800d0821106e479890a882338c407f81630a02391c2a984e30a2e40347d288bd08222d0a01ac70d087a12ec2d7861f0a6e009c042875d04b200fc3b6831d1bee3c747d8818b162e00d47498d4101fd00d672380351e3a253c098841a8edb1b441648b170d711d7630f85af010a2d64489474180923512137cd1504dd01fe49b875d00fe1f7a386c61f0b5e021480242438486416c8074629810a1bf21c7c8d11a3a0f8c2468fca8487403c7ff838f048512ee30f85af097502ce05985de8c33233c43788628baf190c67045a58c3e1692290cca51511135630c8884857f0d2457742898b7e175a13ac4c70a321d0202dcb8b075e207402d423f81e6276a11ec17d047a))))) (q (q (q (ReplayFast.packedGroup 6 0x140c1a480ff099e41340098489091e01fc30e82331676052c1b581750712275c4c384cb02e50e2608587e308663ada1a4d04d0026122406b8503091e030c0a8807f039e320459d848b046735243f18b3d1319035e0098489209a08cc674807f01ae14bc09940d781ae142c28380fe8403402432840d7802601fc03584c70402114c06b80fe840301ac0098489209a08cc67480c300fe004c82682011312261c31989a28403030c105801300fe131c826817316763524290820102160e244fd4173818612d403f904d06d605cc35f81f1134d08ce061801300fe01ac263823308a6082c285904d09122d4c15e8b3b1a92042c4618ee2857b004c25a807f00d6131c244836b11861a62119c013096a01fc03584c701861224826823319ba03fc20a8401099e0af41b581d304521afa15ec4c71676013c6a481b512fd08ce00984b500fe01ac26380c30912413420c82bd02660d246ab836b201a0ebc46182330416381c11c8f548833047c090802b04a602e44618229142d0af607f801300fe01ac2638489209a230c42f848c818712f4285850701fe106403f80130912413415e8ce9018604ca15ec013209a03fc03f806b098e12244618ea5047e0af420d44bd802601fc20c806b098e122441d88c30a5a35a2247cb4519d2154a0a4c191029105460098489209a082c1298191023e05260e8848b02a60524247815085e7089c58e86ed05e51236244852d1c0e367c6d88957021608fa22bc0130912285c4ab8721092e0f2c03381d11c010af62448457057a250a0adc15b02a612340a444bb81fe1d4c2628252815f02bc2264487890e132c44c448790f2131c55d4481821620bc6d8447f9b6604dc758446986fe251a22fc10b020e3524578445382a61682227cbdd088910ce51782b5131910a634b8444884b1f54222412982660dac09440699b223a1c7368e610ad601a211fc873047e24821f1c98713120cfc4d1412982521afa009cb990026194431c8a5e852f1a8c52e418d83ea255201cc283007209ea0bcc3cd01b6046c5a6817880272e64009412da09a14140e7817b079a04ca009c581209a2774533801314c604b466a818d0b5e264c52e8297014d04b625a904d13ba087403f83e306ce2a0c7bb8ec5025a3c3a1f1ca67209a277410e89f5067e3d92009ca67209a27745fe801287bf0cfc4f743a3884a11121c6c5c107be0f941f18f6686bb0e8c222435581e601fa131d04d03220b240c686be83ef0e34806413d989e113c09e81f705da10a209ec44f0866096425f8c4f0a02098c2ac811305c612e42298625021216fc6448c410eea1dcc1aa87470eae04f40cb835d02ae169a229ca67099a058a219c263086609740fb443384c6264c266886d11b621c2131cc4f0c8a0ec413187630c4a07da131c43d08660e74131444f984610ce43c84cd144510a6460803508d104d62888972821b0434497845b0776011c2894129886604d42148129139110ce4ff88b7047208dc73f4429826a20c220dc4c70e3d039622580a681af0ebc06b84cf00920392118c44b087a0f52072c0e50461106628184118b720fe6042857e87ef0c4405041e38f4616bc01a8b0303c50fd615d8c88837b141437e4103960617d408181bd0e810f262f787388787087c37443b98aca23aa1d8c003152d007600e90e085f3137417c43ad88be174a076c88901d90b2e05488a4834f16bc165876b034e0eb437f43779a6e2af2103c7a30b6e078e06e81bd97021a2416485b70c3e021435583190afe2c3c21486150c122c6413f40dd886a068413986d080d70adc55081bd14fa0dec01b83190d1100de1bd8a7f154200dc035837714ed01ae01b8a7900d6099c540406b856e2a840de8a7d11060dec53f8a2709c2019c30f85b3010a01ac7058a81001a13cc1aa8525066e1a4c24386d080d70adc55081bd14fa0dec4418a7f006e289c2708067059216cc3d18e09010a341c2798ab70dfa14940a38bf90ed900de1bd8a7f154206f453e82b70ff6190454081090eea1c5c1d8861f0ed631c42ae8395040e08145c08689010a16ec575873f03c6143c67980dd006e01aa1d8c37b14fe2a840de8a7d150204243bd82b7059216cc53b80a705d70bac2dd8b8086f70dec441418d843e06342e2437b944e019c15b8aa1037a29f41bd8a790b662c0c4af89e086f7289c15b8aa1037a29f42d9882b03220c4425c807f00ce0dec64b8a4b0a921bcc53b437b944e0adc55081bd14fa20ac03f80670622278452d819b05ef042c6d941bd814e2a042df837b14ee15640de82f7147506f615b8a8106f606f453b437b8bc20dec15b41e39496296c0f1901c8747108c41d42cb98e21b7c1354297852e1cc4165437b93f219dc2b0844486ef29e45b3877b0d0627e433b8bc303fa19141bb8de701262b7c3508a7c86ef29fc54081090eea1d1c51d8a7f144e0e741ea856e85ef1cd451342ab8c9a29ec3d589f2854b1d6417d88b48443189c0ea42118aa2210a0edc6df0c9506f61448678834f09ac5f941a185922e9a0b3cc9d0bc9056601a844882ab305c6ad83e11a9d03267928f2307c2371a062c6f1004d026e1ea844a80ff0554445807f0136223203fc07f0c7630dc029407f814e0554445888f10fe18bc67789bc80a701fc442888f10fa014c43d83a302aa222c38580a680ff014c0aa844500fe) (ReplayFast.packedGroup 6 0xa4025802105be0b7422c84e501ba252437a4029809600a4010861305e2021a025c02105be0b74034804a80530b7404581fd041e037425c80c308b2022c16e820f18221dfc01082f1005201d4518408b80420bc416e84590116083405a85b30889022e01082f107b628c40148661066201d603a808b00560c72045c08b004a2c14222408b8f8e271c20240758cc2008417882dd0c26190c22c862111ea271c57c40698a0e16e42178091106e00c407d838b0d49012e010802905be0b7422c8091106e03ec04c8a2c8043012c16e82df004201d40188613039209e403483a9088a05340a38096810f051c222406980960b7416f802100ea00c41d486130392116431084e30a020dbc01f808908910086025802905be116401084e302321f5421880fa8043021c16e82df0042022c222402185ba0b7c043808b0c2616cc0108b9903921f64034402185ba0084025820e8117116428385b9057e20743bf81ac810f1884309847700961394014847b03020b74043808b0cc501a616f8613039202c418e865500d1030e2fc82870af5022e16e8826810f06b42dc808a809700a416e809100960134023818501ba19842728181011500a606f82dd0052024406e84e50d2e185c3aa85b3030a021c010804904420b2406140878086021c046822103a61d9417e40df85ba00a406f809188b216e4048801f009206b206fc4290051037622c8add0cc214240c286f501c602d2014c6130c86188401484e30a0212b433140298c262f7416e802901ba1a440e98765041e033206ec5b30c26113a061c2dd0c26190c22c86210d2223d40e98af8805316dc01482df05ba20cc01840298c262f7401481d70fda0da41b58068805300a43098bdd0faa0bc428086fd127d026616f8b6519ca415a045c3db09bd00ae1648444804b1ca40dc401791a600941af8643002e045c205852908c20b7c32180850b4a1ada012c02d01161a7c4ba83dd010a005c31081170c86102c28389a9005a009401580df08c20b7c2c8830f0356026414f8ab68133045c32182df0c42102c2308507135216441878099156e0d941ab40a98b9a04bc23f409988c20b7c2e580a10b21022e30f811705be190c07f88d3075e1cf44a6407b8b720a0c47a808b0e9d01e6054844680d301ec03c8077064a20647d64041838a0dca009c191002601a406184448027010406180130b5e1944383860904de2c3c63381e30411016608f819b04a5004e02080c3076e010403480c3002612248268099138e08bc02c82510ea60434009848903a205ca02cd04d096a004c24480c300d202640e889c7045e040402085eb04c601641b580dd12ee03ac43c4101896a01044a8827905aa04a443c40998d260482020c041013211a206ecd491bda135426384808133413406180690082026432886090c72037430385090c3a172411688c9156d037627d844481330104284809906fe08542ba871c8133082c04c80c30082251c308814700d2111204cc27901861d22020c0410202013406185fb020230ec02086510c0e042c1278661209a18e410f809900d2004c24482e501ba094c08f810d12ae21e41c78fd281bb1944303806901861e8c06e835c821b12d4099836b0dd9042e204847d0aea15fa080c0410ca21b1c305860920421022020c07f008212d40348013091241340808223156204a409981d3032208ba080c0130912413466e809900d2004c244904d00d6230c2638ee3021624840da82bd1e5103d6244895b0a3204d2020c191209a010407a8099002612242be810d02022ac429a824f0cc21c1a086c0c3010a01a430e8e3108fa24fc331857109f60e8a080c0690026122425a904d0252115c4ab8879090e130c47c83cb043a3dc207ac1910515010604c8013008203d40ad8069096a413430e8651187618e443288fd045d03d6020801309121af402c404180261224826804081d7117c75d4099840201a604c80690a02030c0758d5502b20dfc1b740eb81ea02640348501002612248268bd90186187405c819f035634340fb80850da2064401a8d13041608bc02c409980d2140406180130912073c41080eb01f204040be80cf013211247f486d0820320840d280f583be004a075c1cf00d21404061892f01d62f3430886fd021901a606180130912413430e8069048a14140e78821091e0404356817b019e069405d8449032200d4162818d03a203d402c4101820221e40098489018625444e5900d05a904060348505039e41340098489091e030c30e812d190225445ac8d13201a08f40708753020207ec02c40698186004c24484b5209a0d6c07f81491506048c08f8121168a00ac00b802d203602e40568229012e40342248373006a066c89d816505aa013c239806882930644009848903a203fc0098149072e01fc51580670996367a0a4c0c3002641340a8887902e60f2c6338149045a1f320a8c013096a03fc244904d02660dac0a8821f05e5054625a80ff02660d9c395836b02a2413409481f10786096c1f1417385aa21e20a8c4b501fe030c009904d162e033c3398097003208b4094887907960e3410e8149912a0f9c44b40d781fe2b1c1cb8ea881874134009848901ae140c247814902e612d403f904d0026122406b8503091e04cc1b580c302a21874119814b02ea0e2418089d682e7030c06b8151096a)) (q (ReplayFast.packedGroup 6 0x29c19a800280bb012c04e806b0eea1c5c04c826500061dac2ae826f014a01742dd85cf016d0296322800d0e7502762b180350006012c3b98fe50eea1c5c04c80a5146e027451c40a580961dd438b8563013200d400187731fca02945238a59097e103451140a5813a292463a8a24813b11d4053409994ce295c5228c751465012e0258099002e04245f4409982122374326409787be28ca002c0050871003e002800e811700141e8400b8116025c5198625001610f41ed81c7010d025e04b82c10ee63f943ba87471466029c51588a9181a0e541788a230a3e289204bca2107de10f450f408b83fa022c04b87750581022e0fe8641012e1dd4084864d027a237416181450faa1a5c04540978e8e0392049c4f1002e13ca048c6e700fd021e1cc839d0ad901de274801280e71d4c310832080e310dc21d8c8f1dd23f543388fcc80df377c70185831c1d01b66868aca802b38c400a867f009201b403780ff0e26105454a90210aba25dc43c8435015101be04280ff08fa15d434a406d80da03fc2808415009208242db86850df901b607f85010c4215d45e44065885a1e840c080e112f100260d8851d0a7500160048004809704f4326400580960014084881080971f8402580650eea01b43fe40658eea01940028645076200d43ba80370bfe01bc039881109fa1fda032c6e100ca01dc3eb8071102101de4128075806a081a032c5ff00de01cc0328825105200d44fc84fd103501c60378071064d01b63ab86cb014d019619587ce8097029c408800500e601c42d48108800b00143f0800986521f6a002c04b101e01b4039807100ca050c002800915a20292036c80f002612e4036807f0f7e03cc36e87f680db012c407801309d21fba032c06d19c5012e025880f0fee019400984b900e61fbc2728c3f0fe501960368013097201bc03980710d8a1ed43968395068e029c36588110ffa16b4293880080970dec42940438426010c12c8912808704243b98fe50086096415b832b13ee35cc053825d0b8e28040e389fc8087096415b89f309a20aaa00ac015100d00ae1a688688053312c00b83190a1200ac014817f01261f5405080868057091c0158c4b002e010c18d813b04c2012c485890f122200e444d404b86a609847cd8deb12da04dc08880208087091c2848029010a18844b48594807318c42a0402b89c602140a380430bcd00a62848029010a012a014c02b02e203dc07c8077002e11643108075007218fc03280a10e020b840f6878705360a042db8b09005100e601c802985e200a401580f707ae415a01cc0290056005c1e6862108f6021401c8fff095e2b9406a8e2d200900e6015847b00ea00a40b68171002e0f3403b80390e7a35f41028996807317641e686e700720db409d818680730cdc01c81fd06ea04ec1914075802e0c62014c02b01ee005c014831318c900ae03a802b005a0244014c2c9005102463ea802b0cae1112015c4591aba142465387d5012200ac4d583ba8057005c03a8091005611642848ca7011a304413d86c303cd00ae3ea802a81231424310809080eb005c04b801702761424653831b0faa0d4c1308d27130601d42dc80930e96191c3dd86a9108901d600b8509194e0c6c22c8d5d0faa0eec03a8c110c8e1f244e740978a12329c18d87d5079a195c41e816f00f70df403f404b97ba1bf40c94047a2aa0a0a014c59b164d00861a98648803f09b413988fd04ad005e00b81fd00f2012c010864308b21884042841703de00a434b804d0092304402286f5003e35743308047088a0b2435c88f5013a1b42023c4b90aaa210422a893280531164310808500f2190c2ea801788b2188400b87d5005201ec0238837041a196c27c871b0889011e03d8029002e1f5401084590c42011c03480850b162e042224047805201ec03c80170faa188436480470a0e02462dc8bc8808f0eec02386a1088901ee00b87d508b201ec33085b30746083203dc0170faa012c03d85070a1207541ed8025063a3c7203dc04b0c422b8a03ac52b1ab900a60148069810a2f72014c021002e1f5403c864308b2188401485b300d23574106865b082e01d400d89c715f20332034c0790042021432186210432105a014c425002f01e4010864308b2188400b86590b7216cc20b806903e601ec2b38483005101ee01080170cb216cc2dc807908b218841d38777088901a655b8733002d010e2dc8444802f010c03480790042190c22c8621010a105c048801703e6159c2c88096802f02440108085082e01a400b80790096190c22c862117760c3c04c80b50ace162403d8b81063901ee03c82f1088a0f5c572807a816b01a40108085082e02443108565159e200a04cc0690c86021422c8621012f2b3c25940918042021403486430c422b3c1d6401786620084321845908f612cc1c1900f010a1164310841706860a4c00b4069810a179c08b864308b21884034809101f501a603480b48087006402140918a0e306a021c043035901e604280790b6e0cc404881170392092a048c021010a105c39e809108ee1bf2048c9cd00f3008404284170ae60bc42af84590b4a260c04886fb012e01e414840978c8603b407740918042021420b867f0e7a11e437e408b802e03ea03ac5670d3601a600c84a880971394321865080530bc422240218052008430b89528053) (q (ReplayFast.packedGroup 6 0x4c30e858e802b029c3308659001627bc00a8a2f1c2a29ba00ac9ef00360cac519898d0b72005200dc9ef0cc2196451486fd14dd005600a85590b7e20d200acbe1143d002e5198465002a28c4089804b0eea1d1c05388a9072a18943bd86830eae29ec18b808718d200a40058a2f18ae18440a34015814e28c453d8a290a46007c51782ed1465002e025877b0d0631a4517800b10f1001601085af000a2c0c31e86510036009405c8015018a0c2a00dc0350d260092002c005006a006c8048ccc803700142d780210d82187c009801b0c9e0f1401880850066014c33183b301210096012800480a700d400290030b5e004c01884130c3e092c12684bb0c1e40ac2a280458eb201fa019c0350b5e111c69a86648063004c002803509ca14b200dc005006a40240ee40058066004c01085af0c3e006c36080590c9e01c42728057000a12dc308861500ba198a002cd0500662c0c1e680450066004c03884e500a6142c23980ff160616bc01a803100de384401082cd012a006c360805707e6016466a82c50ef2275c43c8aa70bbe060c06b8423054623545888b5f02c21a1c57d8295043a018400240538b5e00cc58180130042006c3608035006201c402b84e5058a01643bc864f059a187c042838700a6198a038c033006216bc01a806f008a2c0c4eb80130c3e13b404284970cc63eec1ef808080b316bc01a8031006601bc581804513ae0b140ee882b045e351c39b863b00b2297c5b68b630a320ba2037c01306ca077463f86090e3211dc126405d84de02441264045808a01fa02bd00f093602142d24053896e14343498178808b00cc0228031006a02d41668446808b00842d780330d822c0c00980350c3e13b4022855d019a0fca022c033160616bc66a80210036403c02280310bda019c0374045804227f2019c05700a616bc010863d0ca2006c01881050d820b3c039809d201e1ebc02e86d3006a34d4371804509ca1d4c20782a1002a0a1430a86f905f6041c01984b9191e14fc054887915da2b1c058806f00e2020c0288061011502c60c5819704923c82041c0610d1e240c33d813101063862054c05700a616bc010863d0ca2006c01881050d820b3c039809d201e1ebc02e86d3006a34d4371804509ca1d4c1d982a1191e14fc054806700fd02a6064806f19be072a02ec031004216bc029863d0ca2015c16781050d8201cc042861f1376017204ec61f01b901ce30f82ff078207a42c680850c69015e0298031004216bc02b86370781015e029863d004216bc3608031191e015c129811d00bb1d44187405780a600c401a85850bea34d2029c5af013a014c02e84fa80a700c401a8573062631fc5c58d34807b03d44ad83eb12d500c601880130e4d00c62d785f1006a00c401e8053084611dc4e386ff0bbd014e018803d004216bc2f8803504961dac126825304861854304830b06ee046c28380a8807b008458180530a160e42018c5af0042006c36085f1006a187c058864f016e2c0c029840f08820314059824301be092c12682530c2a183c82a830b0bbe01cc369822503b20a140228d0b044e224c58e894500ae030401e81890d1e022c21b803118260d8445340df8166187c1d783b309da02143d790550616177c36984a71749031601085af0d82187c1c2852718e215741d98209010a128c1dc4053804216bc02986370a4e31c42728c76816f02c42d78313016e031437f805281bb15742ce80cd810a128a062c0211226030e0428ca2816f13940d38053016b016c08140b18b5e1c640ee40918cb619d2029c5af0be200d469b401b8036416c41986df0f6100c67968b1d02623832010c0530c12194403a8021003e0774189803518a200c404884ed00a6183c4c18074815312dc27640538152014c4a980350162108c28640b18b6e0fe2054c5b707f2254c23b8651003e33ea029c8af006a007c0298561015200d42c240a98b6e254c00f826f006a187c31d8b99070e406c2e78c7f0626008425b8ce5010a129a048c55d0abe02a2018c55f0f4616dc1488031030a092a010c7a3003e16dc0108025016202e40d481ab0122021405a80b70276098418a8f9e816f187c31a85d70aba08aa05ac035189618ec5cc8c7f09320c4c2d28afe812300d42964025806a14c2010c0351b9216dc30b826f003e00d430f8021016a00940488313063a26e44198584812318340ee803509e20242012c6170c1a184c20f4021816e007c18e8035001a0754061813b004a0082061c31d002e024c15640b78b6e185c13789530c1a184c00f8035187a077418989b907560bd436487b706ed02d60cf80350a6502a680787ae80eb168c00fc0750f462c0c1648035001a02a400f8340815316dc164827f006a187c0d08085056502962768012813b093402ec6091999014e1898c7e802b2cbc2f8401180220054001401180a6157400880c50c8200d43b58aa1189e269462c852d010a3f4c7d882f508e1014e0088641002a000c01a85af102e1dac31b89a5229e068200ac011002a140431480110aba0314320804b0ef61a0c2f185bb20b640342cb401580d6313c025877d078e230c29c401180961df402e809d00d6029432284eb0022157430f8305070a3ebc6b6856103b6005418188e300a502963fa87f110261c443f3409983f227c202ec04b0ef61a0c02e85af0b6e) (ReplayFast.packedGroup 6 0x307a01ec3ed20ca01a4223400180022a1a01dc001143500de00084d8804f000426f4023800212c200ec0010d1900460008114801f00043b7400d8002290a004c0011405001e0008a9a800724ec000c0030046001c000801d002201e401b801917d2002c26d83388003001c0008645001a009c00e4001842e006401d801d00961df41e387731fca0b8c011800f06b6000c003891304b201e409e80370f5235cc3828cfd00120a64000403b92260074011800f0006001c00f8079007a0ff439f4023803a00ec10b80230076012c3bd868304a900ee003800300460ed401d804b17d21df41e382b720ba006201dc64500961dec3418561006e01fc1d880a70076070c18382f9001500ee6348a56804f012c3bd86830c8a0ec405385e318d2326a011c00f000e007c2ad400f801e1914003800d001e001c03a8380801f2fd409d804b0ef61a0c0538c690f05000e0078003042e000c0368782801f2fa4001c00f1226001c0078035000615ec0038035001e16dc0118563004e010c1028c890b7e307415780cb054e00ec6a0866e808704243ba80190eae189434e857b191216fc60e82af0196274412087a71fea24a2011c5a3001f001c01a800f00da057c5fa400f801e04243bd8683004631a44ce4023971e029a007c007006a000a003c043004617e2000c1b702121dec3668023065a0d14372916f07b2003c02a80510002001c101823a8087029c021804f00fa007404881090ee63f940118645076201ac5f3808b0105024601181cf058d01f60118a88809f008c5448043009e000c1fa90fc809f010c09d804b0ef61a0c0118b3518d22cda021c02317da008c021806d1331010e00e80430046091c01b801911620ce454440439332008e00e804b0eea1d1c01180a70fa6002a011c023008601f2011c0230131010e053804b0eea1d1c04d80238226012c3bd80230b72029c021804f05920baa027c113014e008c2dc80031816012c05380230eea1d1c454839501ca07f43ab8559113e085a021c11300961dd43a380e503fa1d5c05380230ab222a41ca889f0b45008e04a838100fa012c3ba87470ad2112c290838100fa012c3ba8747089607f40488023009e10f4021404f80320e0403e804b0eea1d1c22580910ee63f942ff856913120cb4027809700d635cc3d48b95063e071c3e28cc8812f02441c0807d00961dd43a3823081230e0403e804b0ee63f943ba87570e8e0b8c1ad8091000602542ac844b194a18942df8c4104d21c8c667819702ae0ac427a8018812b2674048c38100fa09f402540898b62091437790e1033a0a7c21f40738736002a036c99b010a1414036808900e601c2036c02107e201b2047c5b10065022e4cc801716aa03f45444083975e04f407e8bb081033e8c7d084f71df5005600a841c80e7005459c403f802a00fa038c0150b2901be00a8c0e80c300546c2405d802a2d6202cc0150b1d015e00a867c80a7005430d404d8f02248a024ca4f023a11741064047801607dc45e4033802a198a018c1c10031008600a84c4803b002c32283191c6601fa00cc9eb006200742078445003a103c018801900660082018c07f0062006428280330026139c5a9800b13be296403382f6803b011c51c80490062006401981cf00a60b4c00e804c80a71414208401d802a073c2828365092a0074594404d802a141488e8b871596021404783510cc5011e00c80471472013404285a0809b01fc5358031002612e400585db1491012601880c30031011e0238031003214242088934808f00c400984e500662afc57a8b7b11962dd43198a74806700c458189ea806300cc0188a0e80670ca44fb4031802a29cc01880330032131401880470aae29cc53a86251746008a023c049008e29cc018807d00961dd43ab874714ea189400c8a6d14e2071c524816307de28e418b80a6809329cc0198030808f29cc0188a75003200cc053807d00961dd43a3844b05120f52019c07d00961dd43a3862301c900c65358935006229cc0af8a748063007c538402f802a05d2012c3a10015006648a89f6802b006400a8c171a4208e466d4019805e002c0aa800b002a187c60b8d21004a35ac13c900f201a122424f84a51ae2321400c8593046e33d200cc195002a348406380510cbe18042fe865d1aee1664146843b0032003c2f49013024e043a017c04d002a187c310865d041609e435883bf084e011a012c3e51a9d005600a861d0c42150c48e40198092027a00acd890032181401285fd00620c241b5802f002a197c300861d0c42167425284ab0aa612146b540319b120d946008d8906d20d940178025002a18042fe8031094a1672018ccb11a5a04dc03f402f804a00646c480150bfa181418683651b89009600c8d891a620dac17f8cc1190a01fc0958c16803334c430e8318802b006400a861d0bb21c3c6bb4019802a17646bb82af003200945ef8bdb0c4a1d6a012c61f004a24c45eb40258c3a044c025877b0d06059c1d84019814e171c2de8a98802b389c30f820b037e0a741158019005e187c310800b077a353c60b900f07c2356a005ca33004a002c00a8a2309ce004c2914015802a275c04b89ef10f20b6c3408a24802b002c01280150926281c4f78ad907ee338a012c493004a002c5818a06804b11940058523002a02142bf850b088a008616584468037)))) (q (q (ReplayFast.packedGroup 6 0x37ba020c0411f3d023e050808e815701f4055808080db0094039806c809302cc26a40038006012205ac003124902ce00181ea8163000c05f40ad80062aba055c003046902a600180d0814b000c2ee409f8006097a000c1050001027600187708137000c5fa409980060e0204bcc7f0001025600188908127354c000409183ca0002046c00100063332045c003161502266518000810f1ee4000408383220002040c4b5000101f6328800080f318f400040778c76000203ac639000101c60018a0c80df000c504406d80062c8a034c00305ad019e00181d480cb000c50a405f8006286202ec003142501660018a1c80af000c4ea405580060b42029c1dd00010146001898a809f13a4000404580c20604019808d04ed01060018352805f000c3c140138006168a006c0030625002e0018794800f03fc002c02b1b41000e000807f0056004c02c800501fe001c27680031b4100260158d96800b00040038059002613b40048505000a438405080571a210016000800700b2004c2768505039e000c03f8009062202145a9857f001a11ac0058087000a05a2006c00100b2004c28b8c6700aa09c458e400b8002001c02c801309da14141888b53039e01b403f80090eb2011420082711a222ada004c001000e016400980090a16008403f84ed039e002c188808516a616841058901052e352401582f680170004050808912350026000800d0016001c01789670b6a2c0c5f9800904d500be006800b000e17e40008b0300810036006802f0a060142017c001000e0164052400d800e0ccc03f802b17de00040038059002613b400180ff003607446ce400b8002002c0038059002613b4042802e801701fc000800700b2004c276850300a200340058025009d01462088000809f0164495400b8002001c02c801309da000c25c80a711521d143a68fe50d660d2c1d2846f148e295c015862f0b7e04e400584910ccd0036000800700b2004c276800314c6294c228802508da029a003c0010026001c25084a5093a01fc273863b091201640158085001a2c0c1e68e031c1a36e422283d7086e103c08d80db005a03a46d08053009e1b646ff837900a216041e986f70cda0ffc8058e0480a300040038b030026139c03f8085001a00ac1eb811b088a036c6d0863b093a03a4029902f009f0004581863b00b215742da806f2056377c1cb821d047d0036000800500fe00ac00980070942139c0358e0d001a00d4544400d8002001403f802b00b2003465183b7010e37fa006c00100fe00ac00984e700d6016407f8da1006a2052003c007010a003400380011606013c06a8124809f000400984e7009e0dcc22680011606021400984e719461a4c4e38358809f0004042801309ce2b946518446808b016463e401780021e84067842b0af21112006c0010026139c21a8ca31085001e000801309ce01ac03f8007001a0c4402281d302ee021401580d3086a1ad436a8015009d003602c80ff06fa000402c80ff0026139c42180d3000a02f400c820b1592017400b400780b203fc03f805f0eb200040098085000e0b243cc84e700fe074c00680d30d6a066433480510031017e000801309ce210c022c05901fe0112027c04f0031017628a852080b30004581805d0a0e016202ec00116060214000807700b23094226884315ca049202cc00100ee271c34984351a6a31b2008c011010101560c080651681012e4158000806f00dc67688fe806f147c01b40498792016201ecdeb1e9a08e47c140118be600f400840378a2a2382000c001006d010e29c8467158900e6039901c806b145400c402983c20062013c1cd13d9005e6e68eb9024e3a12008cfa91dfa13dc7d3400f9896009c6258029006d002682d89608007005c0088003001e15440094003810a00e400185b30011000e01c80350416005c00880ab1232021401783b71baa3d4401580028073005c00888a1102a010c11f804d067e00e489740438022005c007831106e2004400b80430f820d3c56680171225010e1ba80170022003c00984e701e20dcc541875913a101062db8702802f021407880170d5a033c02e842b0891005e2828017010a015a00bc1cf0a0a03c4356806d087a320c221817b048a44740d180bb05522ada008c0f10a0201dc021801700221ab40e7817b0aee314c308814100ae068c0204011808601dc00b80108087010c03b81cf004d010e078807f0eb2140402580f10faa039c00c80490c22010c106404981e21f54073850100ee01fc02a8049015a01c401b405580323fec028c02b009f38343b38db8809703c403f85470a02154c69c813280873fec201400b87d2002a01ec3e1001500ee02f800a8057019c005401d89ae002a00dc3cb001500363ec8ac08013006c00b40079c2a005a001c56907250006000801d076100060038019004e00ec036806b014e0b6400680010ac2009a000c00105b20034004832d0512000a011c0c90015007e002801d807600dc00bc01d087a007400b801f0b66008c1db802b0da2153c0a78032805700743ec844300560b242d9801d00da110c5f283191c5e17dc582401d802e002c03f84f3090a007400780ff00ce367a00ec5b3002e12142798153006601fc005801f00c2217401180671bf9005e01e8017008614b400e800b00fe024c53280671c0d00f601e8043810a) (ReplayFast.packedGroup 5 0x1419d800301e21d6407389090099001e007800301e22a6402c88150a0a00ac15d800700220084042804500a9001e5338a8f003600f2002c00500060024003802b002603c40004013953200440528a8d04ce383a003c00f000600140358007001603cc26980130169001e01d800f000a01ac0038a5700b2134c0094007800a01ac00a800709fe0062009c2bb008d001e31680150026001a00ac00900f2012a009c005006a01aa003c00f0006001403580f1000e06bc0dd874b001601bc0398042800f01ac29d8743079e001c03280110e961112003c2bb06c50016024800f0122000c0788013000a298c523807101e6001c4964013801e000c0788a9900b22054003c505004e00ac15d8de91bf60a7c0344005801e002c053862f000a19ac28f8018800b13043c5878f0e2e1a0c002803903fd00163c580130bfe1c5c09f80188007003c01680490096000c0058059002a001c007802b000a01040194015805201aa001c09b002a00ac01180030152371a001c02d00fa026c01180850005012e25c807c802b06bc04d82bb00460054688404997a600ee02a803717a60154011403780a20ad40104033801e002c0428dff00c201b2002c00f000a02140de80fe80470aec010c02b1bd1005e007800a802b003c0158de9000a027c02a865301fd003e007800900f2024c035400f8026012c29b8017001e1084284907a801f003c0c78ffb00461424019820d01ee415c1eb8693003e402c00a8279004201240a54033801e039c0c78ffb0046116c20380530c06082c0274017801202ac0ae800f0a6e0064296804b05c6118c00b80e700661d6401b8e0d1dce3cb4754803b0146036414740338a1211ec07b805a802f14240078537003214b40258403002e00ca02dd05721ee0f5c65a869280a7016c203404f8092240403f404b8a6e019c4218435010a0222023c1bb04361b5a020c3fb1b4100f60e88e0280030a94000402d80f20022008c011010602c40108098802316ac041400d902a0134079833b016900260068001800200b4008801f0012047c128804b1a02351a008c011005b01dc02940118012047c0168121010a02042098123201a0f5c6868015009e006424586d9002100260258041001200f4222801f0142011c1058147012d011e020803d073e351a01ec03d0012142c047403d8012010401e80af045d00f6050806100aa33da004c0810012003c01e847b08f2011a01ec04100ce01ea004c04b00120e5c11f8087043a3d8c0fa828b043e00f2004c0ff00122742043c815047e0cf405a835500150106040804f010e151c2a88041013a0254015837d05de36ac4a88491201a)) (q (ReplayFast.packedGroup 3 0xe943a282b90ab2326402b807900fa001e25c8030800b007c001c07f000e0244035800301e2002400281af0376017c222874b00310016007800b000e0244035800509a6003401780130022006e0158dc68027029c2df85d91faa0844797400d80362a62004c00f000a00340014007801e002c002800700d60024009805f00b205ac1734013800a0024017800700d606ec002833b140209d4053400994ce01c419d89f4800f001c004400d801a002a003c007000a004c00dc06300bd004e00780850006004c00580f3005602d400c8061037a0edc019401980aa00da009c07900fa15440094015801e0132009c00f000e) (q (ReplayFast.packedGroup 2 0x29c04184b90016024403f802b000226444c980250ffd0006007807500fe02340088007010a371c01f81b3127a03fc0008da106760052005c011000e01ac03f81bb003500261978007800a003c02e80a700160094454874d074a001c041806501160022003c00f000e002a004c00f00ba002c01288a90e9a) (ReplayFast.packedGroup 1 0x280010f36001a000c003000202b403f8017004a0074583874d074a00c2000c00f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32581 : (runProg 6 (evenMask 217) (s32581,get4 s32581 0) p32581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s32581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4295 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z877 20),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1894,(R (R Z5990 u28 28) u68 68),Z1894,Z1894⟩,⟨(R u121 Z2951 121),(R Z6865 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z268,Z268⟩,⟨(R Z1127 u94 94),(R (R (R Z5402 u26 26) u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z6220,Z2185,Z2185⟩,⟨Z3333,Z7083,Z3333,Z3333⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4892 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1376,(R (R Z5559 u93 93) u109 109),Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z6464,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3654,Z7370,Z3654,Z3654⟩⟩,⟨⟨(R Z704 u94 94),(R Z5052 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1675 1),(R Z5737 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6717 u68 68),Z2613,Z2613⟩,⟨Z3866,(R (R Z7683 u52 52) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4406 u93 93) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R (R (R Z5353 u26 26) u90 90) u100 100),Z930,Z930⟩,⟨(R u104 Z1954 104),Z6040,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6906,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5423 u93 93) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,Z6280,Z2222,Z2222⟩,⟨Z3388,(R (R Z7156 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4937 u26 26) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u30 Z1455 30),(R (R Z5597 u100 100) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2415,(R (R Z6526 u52 52) u116 116),Z2415,Z2415⟩,⟨Z3718,Z7460,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5206 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R Z5792 u109 109) u117 117),Z1726,Z1726⟩,⟨Z2665,(R (R (R Z6746 u52 52) u68 68) u116 116),Z2665,Z2665⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7742 u28 28),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5370 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u104 Z2072 104),Z6108,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3059 121),Z6978,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4846 u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R Z5463 u127 127),Z1210,Z1210⟩,⟨Z2246,(R (R Z6342 u52 52) u116 116),Z2246,Z2246⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩,⟨⟨Z603,(R Z4965 u127 127),Z603,Z603⟩,⟨Z1571,(R Z5654 u100 100),Z1571,Z1571⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6596 u52 52) u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3763,(R Z7512 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z782,Z5261,Z782,Z782⟩,⟨(R Z1764 u100 100),(R (R Z5828 u109 109) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2828,(R (R Z6783 u28 28) u68 68),Z2828,Z2828⟩,⟨(R (R Z4060 u26 26) u90 90),(R (R Z7813 u52 52) u116 116),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4746 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1082,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6166,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z7054,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4869 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5518 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2262,Z6404,Z2262,Z2262⟩,⟨Z3591,(R (R Z7281 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨Z1614,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6660,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5320 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨Z2878,(R Z6818 u68 68),Z2878,Z2878⟩,(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4301 u26 26) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z6000 u68 68),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,⟨Z3341,Z7096,Z3341,Z3341⟩⟩,⟨⟨Z499,(R (R Z4897 u76 76) u127 127),Z499,Z499⟩,⟨Z1389,(R Z5567 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6484,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3666,(R (R Z7409 u52 52) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R (R (R Z6729 u52 52) u68 68) u116 116),Z2651,Z2651⟩,⟨Z3881,Z7705,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4419 u93 93) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5357 u26 26) u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1965 104),Z6056,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3021 57),Z6924,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4830 u76 76) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z6296,Z2230,Z2230⟩,⟨Z3424,(R (R Z7170 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z550,(R (R Z4941 u26 26) u90 90),Z550,Z550⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5625 u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2427,(R Z6544 u28 28),Z2427,Z2427⟩,⟨Z3735,Z7483,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5223 u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z5798 u117 117),Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6753 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4010 u76 76),(R Z7751 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4636 u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1044,Z1044⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6124,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7009,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4850 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R (R Z5487 u109 109) u127 127),Z1223,Z1223⟩,⟨Z2250,Z6356,Z2250,Z2250⟩,⟨Z3503,Z7241,Z3503,Z3503⟩⟩,⟨⟨Z615,(R Z4976 u93 93),Z615,Z615⟩,⟨Z1578,(R (R Z5668 u100 100) u117 117),Z1578,Z1578⟩,⟨Z2487,Z6614,Z2487,Z2487⟩,⟨Z3778,Z7518,Z3778,Z3778⟩⟩,⟨⟨Z794,(R Z5287 u109 109),Z794,Z794⟩,⟨Z1771,(R (R Z5836 u109 109) u127 127),Z1771,Z1771⟩,⟨Z2837,(R Z6794 u68 68),Z2837,Z2837⟩,⟨(R Z4105 u117 117),(R (R Z7828 u52 52) u116 116),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4772 u76 76) u100 100),Z163,Z163⟩,⟨(R u30 Z1090 30),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6180,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7061,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4873 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R Z5525 u93 93) u100 100),Z1358,Z1358⟩,⟨Z2280,Z6420,Z2280,Z2280⟩,⟨Z3611,(R (R Z7292 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨Z663,Z5027,Z663,Z663⟩,⟨Z1640,(R (R Z5692 u100 100) u127 127),Z1640,Z1640⟩,⟨Z2560,Z6692,Z2560,Z2560⟩,⟨Z3828,Z7608,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5324 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u52 52),(R Z5872 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u104 Z2907 104),(R (R (R Z6837 u52 52) u68 68) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4269 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z5345 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z6014 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6887,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z292,(R (R Z4799 u76 76) u93 93),Z292,Z292⟩,⟨(R u7 Z1143 7),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6248,Z2207,Z2207⟩,⟨Z3373,(R Z7134 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z517,(R (R Z4903 u76 76) u127 127),Z517,Z517⟩,⟨Z1427,(R (R Z5580 u93 93) u127 127),Z1427,Z1427⟩,⟨Z2402,Z6500,Z2402,Z2402⟩,⟨Z3675,(R (R Z7442 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5198 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z6734 u68 68),Z2657,Z2657⟩,⟨Z3885,Z7715,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4486 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z5361 u26 26) u90 90) u100 100),Z969,Z969⟩,⟨(R u7 Z1990 7),Z6072,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z6937,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4837 u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),Z5436,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2238,(R Z6310 u28 28),Z2238,Z2238⟩,⟨Z3434,(R (R Z7200 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z557,(R (R Z4945 u26 26) u90 90),Z557,Z557⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5633,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3754,Z7489,Z3754,Z3754⟩⟩,⟨⟨Z762,(R (R Z5231 u93 93) u117 117),Z762,Z762⟩,⟨Z1756,(R Z5806 u127 127),Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z6760 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4024 u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z6136,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7032 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4859 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1230 u84 84),(R (R Z5505 u117 117) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,Z6372,Z2254,Z2254⟩,⟨Z3521,(R Z7251 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z623,Z4981,Z623,Z623⟩,⟨(R Z1600 u93 93),(R (R Z5672 u100 100) u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2498 104),(R (R Z6624 u52 52) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3787,(R (R Z7544 u52 52) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R Z805 u76 76),(R Z5312 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1790,(R Z5847 u117 117),Z1790,Z1790⟩,⟨Z2842,(R Z6799 u68 68),Z2842,Z2842⟩,⟨(R (R Z4192 u26 26) u90 90),(R (R Z7840 u52 52) u116 116),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4783 u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1108,Z1108⟩,⟨Z2164,(R Z6194 u28 28),Z2164,Z2164⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R (R Z4879 u76 76) u109 109) u117 117),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5529 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6436,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z5034 u109 109),Z683,Z683⟩,⟨(R (R Z1655 u94 94) u128 128),Z5714,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2592,(R (R Z6702 u52 52) u116 116),Z2592,Z2592⟩,⟨Z3854,Z7615,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5329 u26 26) u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R Z5964 u68 68),Z1873,Z1873⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6842 u28 28) u68 68),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4380 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R (R Z5349 u26 26) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z6024 u52 52) u68 68) u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R Z4806 u76 76),Z296,Z296⟩,⟨(R u7 Z1149 7),(R (R (R Z5416 u26 26) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2216,Z6264,Z2216,Z2216⟩,⟨Z3382,Z7145,Z3382,Z3382⟩⟩,⟨⟨Z538,(R Z4929 u109 109),Z538,Z538⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5586 u93 93) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2407,Z6508,Z2407,Z2407⟩,⟨Z3710,(R Z7449 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5202 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,(R Z5783 u117 117),Z1714,Z1714⟩,⟨(R Z2661 u116 116),(R Z6739 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z3976 u76 76),(R (R Z7730 u52 52) u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4590 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z982 20),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1996 7),Z6092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z6955,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4841 u76 76) u100 100) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1199 20),(R (R Z5446 u100 100) u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2242,Z6324,Z2242,Z2242⟩,⟨Z3446,(R Z7205 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4949 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1554,(R Z5647 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6576,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3759,Z7497,Z3759,Z3759⟩⟩,⟨⟨Z774,Z5242,Z774,Z774⟩,⟨(R Z1760 u100 100),(R Z5818 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2818 126),(R (R (R Z6777 u52 52) u68 68) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4044 u76 76),(R (R Z7780 u52 52) u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6158,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),Z7044,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4865 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u84 84),(R Z5511 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2258,Z6392,Z2258,Z2258⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4995 u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5678 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6644,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3805,(R Z7578 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5316 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5856 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6810 u68 68),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5398 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2175,Z6204,Z2175,Z2175⟩,⟨Z3323,Z7078,Z3323,Z3323⟩⟩,⟨⟨Z484,(R Z4884 u76 76),Z484,Z484⟩,⟨Z1372,(R (R Z5543 u93 93) u109 109),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z6448,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,Z7309,Z3645,Z3645⟩⟩,⟨⟨(R Z699 u94 94),(R Z5041 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5724 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),(R (R Z6712 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3861,(R (R Z7630 u52 52) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5976 u68 68),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6852 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),(R (R (R Z5338 u26 26) u90 90) u93 93),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1895,(R (R Z5992 u28 28) u68 68),Z1895,Z1895⟩,⟨(R u121 Z2952 121),(R (R (R Z6867 u52 52) u68 68) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,(R (R (R Z4792 u26 26) u76 76) u90 90),Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z6224,Z2186,Z2186⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4893 u76 76) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1377,(R (R Z5561 u93 93) u109 109),Z1377,Z1377⟩,⟨(R u126 Z2388 126),Z6468,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3656,Z7398,Z3656,Z3656⟩⟩,⟨⟨Z705,(R (R Z5053 u117 117) u127 127),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6719 u68 68),Z2632,Z2632⟩,⟨Z3868,(R Z7688 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4408 u93 93) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z5354 u26 26) u90 90) u100 100),Z943,Z943⟩,⟨(R u104 Z1961 104),Z6044,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5424 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,Z6284,Z2223,Z2223⟩,⟨Z3413,(R (R Z7161 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z545,(R (R (R Z4938 u26 26) u90 90) u93 93),Z545,Z545⟩,⟨Z1458,Z5602,Z1458,Z1458⟩,⟨Z2423,(R (R Z6528 u52 52) u116 116),Z2423,Z2423⟩,⟨Z3719,(R (R Z7466 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5794 u109 109),Z1729,Z1729⟩,⟨Z2735,(R Z6749 u68 68),Z2735,Z2735⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7745 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z5371 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u104 Z2076 104),Z6112,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3060 121),Z6988,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4847 u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,(R Z5480 u127 127),Z1212,Z1212⟩,⟨Z2247,(R (R Z6344 u52 52) u116 116),Z2247,Z2247⟩,⟨Z3473,Z7223,Z3473,Z3473⟩⟩,⟨⟨Z605,(R (R Z4967 u93 93) u100 100),Z605,Z605⟩,⟨Z1572,(R Z5661 u100 100),Z1572,Z1572⟩,⟨(R u104 Z2482 104),Z6600,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3764,Z7513,Z3764,Z3764⟩⟩,⟨⟨Z783,Z5270,Z783,Z783⟩,⟨Z1765,(R Z5829 u109 109),Z1765,Z1765⟩,⟨Z2830,(R Z6787 u68 68),Z2830,Z2830⟩,⟨Z4082,(R (R Z7815 u52 52) u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z159,(R Z4749 u76 76),Z159,Z159⟩,⟨(R u30 Z1084 30),(R (R Z5387 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7055,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4870 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5519 u93 93),Z1341,Z1341⟩,⟨Z2269,Z6408,Z2269,Z2269⟩,⟨Z3603,Z7287,Z3603,Z3603⟩⟩,⟨⟨(R u30 Z655 30),(R Z5013 u109 109),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5688 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6664,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5321 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,(R Z5868 u127 127),Z1827,Z1827⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4303 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5342 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6002 u68 68),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6880 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,(R (R (R Z4796 u26 26) u76 76) u90 90),Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z6236,Z2194,Z2194⟩,⟨Z3351,(R (R Z7105 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z503,(R (R Z4899 u76 76) u117 117),Z503,Z503⟩,⟨Z1390,(R (R Z5568 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2394 126),(R (R Z6488 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3671,Z7412,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5195 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z6731 u68 68),Z2652,Z2652⟩,⟨Z3882,Z7708,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4420 u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1966 104),Z6060,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3022 57),Z6925,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4833 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5431 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,Z6300,Z2233,Z2233⟩,⟨Z3425,Z7188,Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R Z4942 u26 26) u90 90),Z551,Z551⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5628 u109 109) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2434,(R Z6548 u28 28),Z2434,Z2434⟩,⟨Z3737,(R (R Z7484 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5227 u93 93) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z5800,Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6754 u28 28) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4014 u76 76),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4646 u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z5375 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6128,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7014 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4851 u76 76) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R Z5493 u127 127),Z1224,Z1224⟩,⟨Z2251,Z6360,Z2251,Z2251⟩,⟨Z3505,Z7245,Z3505,Z3505⟩⟩,⟨⟨Z618,(R Z4977 u93 93),Z618,Z618⟩,⟨Z1579,(R Z5669 u100 100),Z1579,Z1579⟩,⟨(R u104 Z2489 104),Z6616,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3780,(R (R Z7520 u52 52) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z798,(R (R Z5288 u109 109) u117 117),Z798,Z798⟩,⟨Z1773,(R (R Z5837 u109 109) u127 127),Z1773,Z1773⟩,⟨Z2838,(R Z6795 u68 68),Z2838,Z2838⟩,⟨(R Z4117 u127 127),(R (R Z7830 u52 52) u116 116),(R Z4117 u127 127),(R Z4117 u127 127)⟩⟩⟩,⟨⟨⟨Z194,(R Z4774 u76 76),Z194,Z194⟩,⟨(R Z1099 u54 54),(R (R (R Z5391 u26 26) u90 90) u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2160 u58 58),Z6184,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7067,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4874 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,(R (R Z5526 u93 93) u100 100),Z1359,Z1359⟩,⟨(R Z2289 u100 100),Z6422,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3613,Z7293,Z3613,Z3613⟩⟩,⟨⟨(R u30 Z666 30),(R Z5028 u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1649,(R Z5696 u100 100),Z1649,Z1649⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6694 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3829,Z7609,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5956 u68 68),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2908,(R (R Z6839 u28 28) u68 68),Z2908,Z2908⟩,(R (R Z4271 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4312 u26 26) u90 90) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5346 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6016 u68 68),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6888,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z293,(R Z4800 u76 76),Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z6252,Z2209,Z2209⟩,⟨Z3375,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z518,(R (R Z4921 u26 26) u90 90),Z518,Z518⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5581 u93 93) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z6502,Z2403,Z2403⟩,⟨Z3677,(R Z7444 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5199 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z5779 u117 117),Z1706,Z1706⟩,⟨Z2658,(R Z6735 u68 68),Z2658,Z2658⟩,⟨(R Z3895 u76 76),(R (R Z7716 u52 52) u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4488 u100 100),Z35,Z35⟩,⟨(R u20 Z971 20),(R (R (R (R Z5362 u26 26) u90 90) u100 100) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1992 7),Z6074,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6938,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4838 u76 76) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),(R Z5439 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2239,(R Z6312 u28 28),Z2239,Z2239⟩,⟨Z3437,Z7202,Z3437,Z3437⟩⟩,⟨⟨Z559,(R (R Z4946 u26 26) u90 90),Z559,Z559⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5636,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R (R Z6564 u28 28) u52 52) u116 116),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3756,(R Z7491 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z770,(R (R Z5234 u93 93) u127 127),Z770,Z770⟩,⟨Z1757,(R Z5810 u127 127),Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R (R (R Z6762 u52 52) u68 68) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4026 u76 76),(R Z7767 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4667,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5379 u26 26) u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6138,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7038,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4861 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1231 u84 84),(R Z5507 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2255,Z6374,Z2255,Z2255⟩,⟨Z3522,(R Z7253 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z625,Z4986,Z625,Z625⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5673 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2503 u128 128),Z6628,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3789,(R (R Z7550 u52 52) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5313 u26 26) u90 90) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1791,(R (R Z5849 u117 117) u127 127),Z1791,Z1791⟩,⟨Z2848,(R Z6802 u68 68),Z2848,Z2848⟩,⟨(R Z4206 u100 100),(R (R Z7849 u52 52) u116 116),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1114,Z1114⟩,⟨Z2166,(R Z6196 u28 28),Z2166,Z2166⟩,⟨Z3320,Z7073,Z3320,Z3320⟩⟩,⟨⟨Z453,(R (R Z4881 u76 76) u109 109),Z453,Z453⟩,⟨Z1368,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u100 100),Z6440,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3632,Z7300,Z3632,Z3632⟩⟩,⟨⟨Z689,(R (R Z5035 u109 109) u127 127),Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),Z5715,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2596,(R (R Z6704 u52 52) u116 116),Z2596,Z2596⟩,⟨Z3858,(R (R Z7616 u52 52) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1874,(R Z5968 u68 68),Z1874,Z1874⟩,⟨(R u57 Z2939 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4279 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4391 u93 93) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R (R Z5350 u26 26) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z1951 104),(R Z6028 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2964 121),Z6900,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z297,(R Z4811 u76 76),Z297,Z297⟩,⟨(R u71 Z1158 71),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2217,Z6266,Z2217,Z2217⟩,⟨Z3384,Z7148,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),Z4934,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5591 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2409,Z6512,Z2409,Z2409⟩,⟨Z3712,(R Z7450 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5203 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R (R Z5785 u117 117) u127 127),Z1723,Z1723⟩,⟨(R Z2662 u116 116),(R Z6740 u68 68),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z3982 u76 76),(R Z7737 u28 28),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5366 u26 26) u90 90),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R (R Z6096 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R Z6961 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4842 u76 76) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u20 Z1200 20),(R Z5447 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2243,Z6328,Z2243,Z2243⟩,⟨Z3469,Z7211,Z3469,Z3469⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4950 u26 26) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1557,(R (R Z5649 u117 117) u127 127),Z1557,Z1557⟩,⟨(R (R Z2477 u46 46) u64 64),Z6580,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3760,(R (R Z7499 u52 52) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z777,(R Z5243 u117 117),Z777,Z777⟩,⟨(R Z1761 u100 100),(R Z5821 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2825,(R Z6779 u68 68),Z2825,Z2825⟩,⟨(R (R Z4046 u76 76) u127 127),(R (R Z7794 u52 52) u116 116),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5383 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z7046,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4866 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5512 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R (R Z6394 u52 52) u116 116),Z2259,Z2259⟩,⟨Z3572,Z7265,Z3572,Z3572⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5001 u100 100) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1606,(R (R Z5679 u100 100) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R (R Z6646 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3806,Z7581,Z3806,Z3806⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5317 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5863 u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6811 u68 68),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R (R (R Z4259 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z6206,Z2177,Z2177⟩,⟨Z3324,(R (R Z7080 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4885 u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,(R (R Z5551 u93 93) u109 109),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6452,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,(R Z7354 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z701 u94 94),(R Z5046 u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5725 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),(R Z6713 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3862,Z7637,Z3862,Z3862⟩⟩,⟨⟨Z859,(R (R (R Z5334 u26 26) u90 90) u93 93),Z859,Z859⟩,⟨Z1885,(R Z5980 u68 68),Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6854 u52 52) u68 68) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),Z897,Z897⟩,⟨Z1897,(R Z5996 u68 68),Z1897,Z1897⟩,⟨(R u121 Z2953 121),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,(R (R (R Z4793 u26 26) u76 76) u90 90),Z270,Z270⟩,⟨Z1129,(R (R Z5405 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2187,(R (R Z6226 u52 52) u116 116),Z2187,Z2187⟩,⟨Z3337,(R Z7085 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1381,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3658,Z7400,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z707 7),(R Z5056 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5752 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z6720 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3875,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4411 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R (R (R Z5355 u26 26) u90 90) u100 100) u109 109),Z958,Z958⟩,⟨(R u104 Z1962 104),Z6048,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,(R (R Z6288 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3415,Z7167,Z3415,Z3415⟩⟩,⟨⟨Z547,(R (R Z4939 u26 26) u90 90),Z547,Z547⟩,⟨Z1461,(R Z5609 u109 109),Z1461,Z1461⟩,⟨Z2425,Z6532,Z2425,Z2425⟩,⟨Z3722,(R (R Z7472 u52 52) u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z746 71),(R Z5221 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R (R Z5795 u109 109) u127 127),Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6750 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4004 u76 76) u100 100),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4630 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1032,Z1032⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6116,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3071,(R (R Z6990 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R (R Z5484 u109 109) u117 117),Z1217,Z1217⟩,⟨Z2248,Z6348,Z2248,Z2248⟩,⟨Z3491,(R (R Z7225 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z606,(R Z4969 u93 93),Z606,Z606⟩,⟨Z1574,(R Z5663 u100 100),Z1574,Z1574⟩,⟨Z2484,Z6602,Z2484,Z2484⟩,⟨Z3775,Z7514,Z3775,Z3775⟩⟩,⟨⟨Z787,Z5283,Z787,Z787⟩,⟨Z1768,(R (R Z5831 u109 109) u127 127),Z1768,Z1768⟩,⟨Z2833,(R Z6789 u68 68),Z2833,Z2833⟩,⟨(R Z4092 u109 109),(R (R Z7817 u52 52) u116 116),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4750 u76 76) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u30 Z1087 30),(R (R Z5388 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2145,Z6172,Z2145,Z2145⟩,⟨Z3231,Z7059,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R Z4871 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1352,(R (R Z5520 u93 93) u127 127),Z1352,Z1352⟩,⟨Z2271,(R Z6412 u28 28),Z2271,Z2271⟩,⟨Z3609,(R (R Z7288 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z657,(R Z5021 u109 109),Z657,Z657⟩,⟨Z1637,(R Z5690 u100 100),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R (R Z6668 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3826,(R (R Z7603 u52 52) u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5322 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,(R Z5869 u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6832 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4304 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R Z5343 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z6004 u68 68),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R (R (R Z6881 u52 52) u68 68) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,(R (R (R Z4797 u26 26) u76 76) u90 90),Z290,Z290⟩,⟨(R u7 Z1139 7),(R (R Z5409 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z6240,Z2196,Z2196⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩,⟨⟨Z514,(R (R (R Z4900 u76 76) u117 117) u127 127),Z514,Z514⟩,⟨Z1391,(R (R Z5571 u93 93) u127 127),Z1391,Z1391⟩,⟨(R Z2396 u109 109),Z6492,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3672,Z7419,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z6732 u68 68),Z2655,Z2655⟩,⟨Z3883,(R (R Z7710 u52 52) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4422 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,(R Z6064 u28 28),Z1969,Z1969⟩,⟨(R u57 Z3029 57),Z6932,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4834 u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5434,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,Z6304,Z2236,Z2236⟩,⟨Z3427,(R Z7192 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z553,(R (R Z4943 u26 26) u90 90),Z553,Z553⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5629 u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6554 u28 28),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3738,(R (R Z7486 u52 52) u116 116),Z3738,Z3738⟩⟩,⟨⟨Z754,(R Z5228 u93 93),Z754,Z754⟩,⟨Z1746,(R Z5801 u127 127),Z1746,Z1746⟩,⟨(R Z2745 u61 61),(R Z6755 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4015 u76 76),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z4015 u76 76),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4648 u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z5376 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6130 u28 28),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7020 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4854 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z5500,Z1228,Z1228⟩,⟨Z2252,(R Z6364 u28 28),Z2252,Z2252⟩,⟨Z3512,(R Z7248 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z620,(R (R Z4978 u93 93) u127 127),Z620,Z620⟩,⟨Z1584,(R Z5670 u100 100),Z1584,Z1584⟩,⟨(R u104 Z2491 104),Z6620,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3782,(R Z7522 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z799,(R Z5290 u109 109),Z799,Z799⟩,⟨Z1787,(R Z5842 u127 127),Z1787,Z1787⟩,⟨Z2839,(R (R Z6796 u28 28) u68 68),Z2839,Z2839⟩,⟨(R Z4119 u127 127),(R (R Z7832 u52 52) u116 116),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4776 u76 76) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z6188,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z7068,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R (R Z5527 u93 93) u100 100),Z1361,Z1361⟩,⟨(R (R Z2290 u76 76) u100 100),Z6424,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3618,Z7294,Z3618,Z3618⟩⟩,⟨⟨Z679,(R Z5029 u109 109),Z679,Z679⟩,⟨(R Z1653 u94 94),(R (R Z5701 u100 100) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6696 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3830,(R (R Z7610 u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5958 u68 68),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u104 Z2914 104),(R (R Z6840 u28 28) u68 68),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5347 u26 26) u90 90),Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6020 u68 68),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4802 u76 76),Z294,Z294⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z6256 u28 28),Z2210,Z2210⟩,⟨Z3376,Z7141,Z3376,Z3376⟩⟩,⟨⟨Z519,(R Z4923 u93 93),Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,Z6504,Z2404,Z2404⟩,⟨Z3707,(R Z7445 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5780,Z1712,Z1712⟩,⟨Z2659,(R Z6737 u68 68),Z2659,Z2659⟩,⟨Z3899,Z7727,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4518,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R (R Z5363 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1993 7),Z6076,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4839 u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1195 20),Z5441,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2240,Z6316,Z2240,Z2240⟩,⟨Z3443,Z7203,Z3443,Z3443⟩⟩,⟨⟨Z561,(R (R Z4947 u26 26) u90 90),Z561,Z561⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5639 u117 117),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6568 u28 28),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3757,Z7492,Z3757,Z3757⟩⟩,⟨⟨Z771,(R Z5239 u109 109),Z771,Z771⟩,⟨Z1758,(R (R Z5813 u117 117) u127 127),Z1758,Z1758⟩,⟨(R u126 Z2815 126),(R Z6764 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4030 u76 76),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5380 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),Z6144,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u128 128),Z7040,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4862 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1232,(R Z5508 u127 127),Z1232,Z1232⟩,⟨Z2256,Z6376,Z2256,Z2256⟩,⟨Z3524,(R Z7254 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z646 u93 93),Z4989,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5674 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2507,Z6632,Z2507,Z2507⟩,⟨Z3801,Z7561,Z3801,Z3801⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5314 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1805,(R Z5852 u127 127),Z1805,Z1805⟩,⟨Z2850,(R (R (R Z6804 u52 52) u68 68) u116 116),Z2850,Z2850⟩,⟨(R Z4240 u117 117),(R (R Z7851 u52 52) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),Z1115,Z1115⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨Z3321,Z7074,Z3321,Z3321⟩⟩,⟨⟨Z462,(R (R (R Z4882 u76 76) u109 109) u127 127),Z462,Z462⟩,⟨Z1369,(R (R Z5534 u93 93) u109 109),Z1369,Z1369⟩,⟨Z2306,(R (R Z6442 u52 52) u116 116),Z2306,Z2306⟩,⟨Z3642,(R (R Z7305 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z691,Z5037,Z691,Z691⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5717 u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2605,Z6708,Z2605,Z2605⟩,⟨Z3859,Z7627,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5331 u26 26) u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R Z5970 u68 68),Z1876,Z1876⟩,⟨(R u57 Z2940 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4280 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4392 u93 93) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1952 104),Z6032,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6903,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z298,(R (R Z4812 u76 76) u127 127),Z298,Z298⟩,⟨(R u71 Z1161 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,Z6268,Z2219,Z2219⟩,⟨Z3385,(R (R Z7150 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z541 u76 76),Z4935,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5593 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2411,Z6520,Z2411,Z2411⟩,⟨Z3713,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5787 u127 127),Z1724,Z1724⟩,⟨(R Z2663 u116 116),(R Z6741 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7738 u28 28),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5367 u26 26) u90 90),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u104 Z2070 104),Z6100,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3048 121),(R (R Z6969 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R (R Z4843 u76 76) u100 100),Z334,Z334⟩,⟨(R u20 Z1201 20),(R (R Z5453 u100 100) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2244,Z6336,Z2244,Z2244⟩,⟨Z3470,(R (R Z7213 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4951 u26 26) u90 90) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1560,(R Z5651 u127 127),Z1560,Z1560⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6588,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3761,Z7503,Z3761,Z3761⟩⟩,⟨⟨Z779,(R Z5248 u100 100),Z779,Z779⟩,⟨(R Z1762 u100 100),(R (R Z5822 u109 109) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2826,(R Z6780 u68 68),Z2826,Z2826⟩,⟨(R (R Z4048 u76 76) u127 127),(R (R Z7801 u52 52) u116 116),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4737 u76 76) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1078 30),(R (R Z5384 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),(R (R Z6162 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z7049,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4867 u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5513 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,(R (R Z6396 u52 52) u116 116),Z2260,Z2260⟩,⟨Z3575,(R (R Z7270 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨(R u30 Z1608 30),(R (R Z5680 u100 100) u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2535 121),(R (R Z6648 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3808,Z7584,Z3808,Z3808⟩⟩,⟨⟨Z811,(R (R Z5318 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1817 u103 103),(R Z5864 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6814 u68 68),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4789 u26 26) u76 76) u90 90),Z247,Z247⟩,⟨(R Z1124 u94 94),(R (R Z5400 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z6208,Z2180,Z2180⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩,⟨⟨(R Z488 u76 76),(R Z4887 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,(R (R Z5555 u93 93) u117 117),Z1374,Z1374⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6456 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3649,(R Z7355 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z702 u94 94),(R Z5047 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5729 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6715 u68 68),Z2611,Z2611⟩,⟨Z3863,Z7639,Z3863,Z3863⟩⟩,⟨⟨Z864,(R (R (R Z5335 u26 26) u90 90) u93 93),Z864,Z864⟩,⟨Z1888,(R Z5984 u68 68),Z1888,Z1888⟩,⟨(R u121 Z2949 121),(R Z6859 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,(R (R (R Z5340 u26 26) u90 90) u100 100),Z909,Z909⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5998 u68 68),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2954 121),(R Z6878 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z285,(R (R (R Z4794 u26 26) u76 76) u90 90),Z285,Z285⟩,⟨(R u7 Z1132 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R (R Z6228 u52 52) u116 116),Z2188,Z2188⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩,⟨⟨Z493,(R Z4896 u76 76),Z493,Z493⟩,⟨Z1384,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6480,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,Z7407,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5193 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5754,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z6722 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3880,(R (R Z7703 u52 52) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4418 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R (R Z5356 u26 26) u90 90) u100 100),Z961,Z961⟩,⟨(R u104 Z1963 104),Z6052,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),Z6923,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4826 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5429 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2225,Z6292,Z2225,Z2225⟩,⟨Z3422,(R (R Z7168 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z548,(R (R (R Z4940 u26 26) u90 90) u100 100),Z548,Z548⟩,⟨(R Z1473 u61 61),(R Z5624 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2426,(R Z6536 u28 28),Z2426,Z2426⟩,⟨Z3733,(R (R Z7477 u52 52) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z748 71),(R Z5222 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5797,Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6751 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4006 u76 76),(R Z7748 u28 28),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4632 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R (R Z5373 u26 26) u90 90),Z1034,Z1034⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6120,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4849 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5485 u109 109),Z1222,Z1222⟩,⟨Z2249,Z6352,Z2249,Z2249⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩,⟨⟨Z609,(R (R Z4975 u93 93) u117 117),Z609,Z609⟩,⟨Z1577,(R Z5665 u100 100),Z1577,Z1577⟩,⟨(R u104 Z2485 104),Z6604,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3776,Z7515,Z3776,Z3776⟩⟩,⟨⟨Z788,(R Z5285 u109 109),Z788,Z788⟩,⟨Z1770,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1770,Z1770⟩,⟨Z2836,(R (R (R Z6791 u52 52) u68 68) u116 116),Z2836,Z2836⟩,⟨Z4098,(R (R Z7821 u52 52) u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1088,(R (R (R Z5389 u26 26) u90 90) u127 127),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z6176,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7060,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4872 u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1355,Z1355⟩,⟨Z2274,Z6416,Z2274,Z2274⟩,⟨Z3610,(R (R Z7290 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u30 Z660 30),Z5022,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1638,(R Z5691 u100 100),Z1638,Z1638⟩,⟨(R Z2556 u117 117),Z6672,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3827,Z7605,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5871 u117 117) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6835 u68 68),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4307 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5344 u26 26) u90 90) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z6008 u68 68),Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R (R (R Z6883 u52 52) u68 68) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z291,(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),Z291,Z291⟩,⟨(R u7 Z1141 7),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,⟨Z3372,(R (R Z7126 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z515,(R Z4901 u76 76),Z515,Z515⟩,⟨Z1393,(R (R Z5577 u93 93) u117 117),Z1393,Z1393⟩,⟨Z2401,(R Z6496 u28 28),Z2401,Z2401⟩,⟨Z3674,(R (R Z7421 u52 52) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5197 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z6733 u68 68),Z2656,Z2656⟩,⟨Z3884,Z7714,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4478 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5360 u26 26) u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,Z6068,Z1975,Z1975⟩,⟨(R u57 Z3030 57),Z6933,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4836 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5435 u109 109),Z1182,Z1182⟩,⟨Z2237,Z6308,Z2237,Z2237⟩,⟨Z3430,Z7198,Z3430,Z3430⟩⟩,⟨⟨Z555,(R (R (R Z4944 u26 26) u90 90) u109 109),Z555,Z555⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5631 u109 109) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2449 u103 103) u109 109),(R Z6560 u28 28),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3739,(R (R Z7488 u52 52) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z758,(R Z5230 u93 93),Z758,Z758⟩,⟨Z1755,Z5805,Z1755,Z1755⟩,⟨(R u126 Z2809 126),(R Z6756 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4022 u76 76),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4662,Z88,Z88⟩,⟨Z1049,(R (R Z5377 u26 26) u90 90),Z1049,Z1049⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z3107,(R (R Z7025 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4857 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1229 u84 84),(R Z5502 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,⟨Z3519,(R Z7249 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4979 u100 100),Z621,Z621⟩,⟨Z1585,(R (R Z5671 u100 100) u127 127),Z1585,Z1585⟩,⟨(R u104 Z2495 104),(R (R Z6622 u52 52) u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3784,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3784,Z3784⟩⟩,⟨⟨Z800,(R Z5306 u127 127),Z800,Z800⟩,⟨Z1788,(R Z5846 u127 127),Z1788,Z1788⟩,⟨Z2840,(R Z6797 u68 68),Z2840,Z2840⟩,⟨(R (R Z4191 u26 26) u90 90),(R (R Z7838 u52 52) u116 116),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z6192,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨Z436,(R (R Z4878 u76 76) u109 109),Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6428,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3619,Z7298,Z3619,Z3619⟩⟩,⟨⟨Z680,(R (R Z5032 u109 109) u117 117),Z680,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5707 u100 100) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6700,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3833,Z7614,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5960 u68 68),Z1871,Z1871⟩,⟨(R u104 Z2920 104),(R (R Z6841 u28 28) u68 68),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4367 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z918 20),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z6022 u52 52) u68 68) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z295,(R Z4803 u76 76),Z295,Z295⟩,⟨(R u7 Z1148 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨Z3378,(R (R Z7143 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z535,(R Z4925 u100 100),Z535,Z535⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5585 u93 93) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2405,Z6506,Z2405,Z2405⟩,⟨Z3708,(R Z7446 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5201 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,(R Z5782 u127 127),Z1713,Z1713⟩,⟨(R Z2660 u116 116),(R (R Z6738 u28 28) u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z3974 u76 76),(R (R Z7728 u52 52) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4554,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z976 20),(R (R Z5364 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1995 7),Z6080,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R (R Z6944 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4840 u76 76) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R Z5442 u127 127),Z1197,Z1197⟩,⟨Z2241,Z6320,Z2241,Z2241⟩,⟨Z3445,Z7204,Z3445,Z3445⟩⟩,⟨⟨Z564,(R (R (R Z4948 u26 26) u90 90) u117 117),Z564,Z564⟩,⟨Z1553,Z5640,Z1553,Z1553⟩,⟨Z2454,Z6572,Z2454,Z2454⟩,⟨Z3758,Z7494,Z3758,Z3758⟩⟩,⟨⟨Z773,Z5240,Z773,Z773⟩,⟨(R Z1759 u100 100),(R Z5816 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2816 126),(R (R Z6769 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4042 u76 76),Z7769,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5381 u26 26) u90 90) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7043 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4864 u76 76) u117 117),Z387,Z387⟩,⟨(R Z1233 u84 84),(R (R Z5509 u93 93) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨Z3534,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4994 u100 100) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5677 u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6640,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3803,(R (R Z7562 u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨Z808,(R (R (R Z5315 u26 26) u90 90) u100 100),Z808,Z808⟩,⟨(R (R Z1813 u100 100) u103 103),Z5854,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2858,(R (R Z6808 u28 28) u68 68),Z2858,Z2858⟩,⟨(R (R Z4255 u26 26) u90 90),(R (R Z7852 u52 52) u116 116),(R (R Z4255 u26 26) u90 90),(R (R Z4255 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5397 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2173,Z6202,Z2173,Z2173⟩,⟨Z3322,Z7075,Z3322,Z3322⟩⟩,⟨⟨Z473,(R Z4883 u76 76),Z473,Z473⟩,⟨Z1370,(R (R Z5538 u93 93) u117 117),Z1370,Z1370⟩,⟨Z2310,(R (R Z6444 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3644,Z7308,Z3644,Z3644⟩⟩,⟨⟨Z693,Z5040,Z693,Z693⟩,⟨Z1659,Z5723,Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R (R Z6710 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3860,(R (R Z7628 u52 52) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1877,(R Z5972 u68 68),Z1877,Z1877⟩,⟨(R u57 Z2945 57),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4402 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R (R (R Z5352 u26 26) u90 90) u100 100),Z928,Z928⟩,⟨(R u104 Z1953 104),Z6036,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6905,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4813 u76 76) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5422 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨Z3386,Z7154,Z3386,Z3386⟩⟩,⟨⟨(R Z543 u76 76),(R Z4936 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1450 30),(R Z5595 u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2413,Z6524,Z2413,Z2413⟩,⟨Z3716,(R (R Z7459 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5205 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1725,(R Z5791 u109 109),Z1725,Z1725⟩,⟨(R Z2664 u116 116),(R Z6744 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u104 Z2071 104),Z6104,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3058 121),Z6976,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R Z5456 u109 109),Z1206,Z1206⟩,⟨Z2245,Z6340,Z2245,Z2245⟩,⟨Z3471,Z7216,Z3471,Z3471⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨Z1566,(R Z5652 u127 127),Z1566,Z1566⟩,⟨(R (R Z2479 u40 40) u64 64),Z6592,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3762,Z7508,Z3762,Z3762⟩⟩,⟨⟨Z780,(R Z5251 u100 100),Z780,Z780⟩,⟨Z1763,(R (R Z5827 u109 109) u127 127),Z1763,Z1763⟩,⟨Z2827,(R Z6782 u68 68),Z2827,Z2827⟩,⟨(R (R Z4059 u26 26) u90 90),Z7812,(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4738 u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1079,(R (R Z5385 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R (R Z6164 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R (R Z7051 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4868 u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5517 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6400,Z2261,Z2261⟩,⟨Z3579,(R (R Z7276 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z653,(R Z5011 u127 127),Z653,Z653⟩,⟨(R u30 Z1609 30),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2541 121),Z6652,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3809,(R (R Z7586 u52 52) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,(R (R Z5865 u117 117) u127 127),Z1820,Z1820⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z6816 u52 52) u68 68) u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R (R Z4261 u26 26) u90 90)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4790 u26 26) u76 76) u90 90),Z267,Z267⟩,⟨(R Z1126 u94 94),(R (R Z5401 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z6212,Z2183,Z2183⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4888 u76 76) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5558 u93 93) u127 127),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z6460,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3653,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R Z703 u94 94),(R Z5050 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5730 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2612 u116 116),(R Z6716 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3864,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1893,(R Z5988 u68 68),Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R (R (R Z6861 u52 52) u68 68) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32581 ok32581)
