import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s15267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 909835981346619424) (lf 155653) (lf 155653)) (lf 499741) (lf 9076870067985174806694) (lf 112163608428616)) (node (lf 5435957257) (lf 56630151028807) (lf 2056413) (lf 138004682342412)) (node (lf 14966841503) (lf 5302214727) (lf 3162439) (lf 1130514569895690302)) (node (lf 1062944631225090188) (lf 15101305037) (lf 1572928) (lf 1044912086343483404))) (node (node (node (lf 1409359877) (lf 8560172060188781084734) (lf 1409359877) (lf 1409359877)) (lf 1581121) (lf 136355080077512) (lf 123159932829786)) (node (lf 12013723795) (lf 57729796874309) (lf 3318163) (lf 1130507970409906202)) (node (lf 15235080355) (lf 123159329702032) (lf 3375461) (lf 630578716770140168)) (node (lf 12819226791) (lf 1585320401457348688) (lf 125357748158536) (lf 107756703186964))) (node (node (lf 1188989885118226436) (lf 14161584323) (lf 1666395640378834994) (lf 9150539929242110165056)) (node (lf 6107144219) (lf 128107132035209) (lf 3293455) (lf 1130507971080994852)) (node (lf 10847144912193109418018) (lf 16711950549) (lf 3391859) (lf 8560226073697495678984)) (node (lf 1466515) (lf 1035953273856082082) (lf 7084324429206577840156) (lf 936857579513495572))) (node (node (lf 385041) (lf 117111747322053) (lf 16712130743) (lf 1130494775062216712)) (node (lf 120956816408716) (lf 44535388872717) (lf 3195173) (lf 1130511270018580522)) (node (lf 1417261) (lf 1810525) (lf 3539325) (lf 1044912086343385100)) (node (lf 100617327796375) (lf 1892455) (lf 123156845821996) (lf 999900282681540634)))) (node (node (node (node (lf 548883) (lf 1044949469739221024) (lf 548883) (lf 548883)) (lf 1564735) (lf 8121032807) (lf 126457259802696)) (node (lf 9731940489) (lf 13423403202) (lf 140754267504860) (lf 16846274580)) (node (lf 10625756950164884652048) (lf 5436465225) (lf 3342663) (lf 138004682801220)) (node (lf 3288719399) (lf 14832738461) (lf 1785946) (lf 7674638245168773726220))) (node (node (node (lf 2483134469) (lf 8560226103384309628990) (lf 2483134469) (lf 2483134469)) (lf 106115691389105) (lf 15906676941) (lf 136354475212896)) (node (lf 945853788618670227) (lf 12101532530700077023300) (lf 3211529) (lf 1130525562596212762)) (node (lf 11611185315) (lf 14698586323) (lf 3506533) (lf 936823494652723208)) (node (lf 4362477613) (lf 15101305041) (lf 123159932829786) (lf 127550328406036))) (node (node (lf 13422895236) (lf 15235342531) (lf 2023603) (lf 8412670170690432434248)) (node (lf 86871888846994) (lf 6107537483) (lf 3211543) (lf 138004682539044)) (node (lf 126455515504802) (lf 16644833492) (lf 3424633) (lf 76967961591820)) (node (lf 12349489316) (lf 13134604253569890156580) (lf 8043645193033766928412) (lf 693636808134836246))) (node (node (lf 647215) (lf 125907571875973) (lf 206716307144808) (lf 1130507969201946632)) (node (lf 2214846487) (lf 114912724033677) (lf 3309863) (lf 1130525563669954602)) (node (lf 33538124898341) (lf 6241869853) (lf 3473791) (lf 7674521151578461880332)) (node (lf 12953526455) (lf 131407277777063) (lf 105565330604086) (lf 891809487940616224)))) (node (node (node (node (lf 1335429) (lf 1071961175925178404) (lf 1335429) (lf 1335429)) (lf 4362592311) (lf 66527500738633) (lf 123158993305676)) (node (lf 14026940553) (lf 15436669122) (lf 17249018081) (lf 1130507970141470742)) (node (lf 2885984291) (lf 6510223433) (lf 3178833) (lf 1130525565817438282)) (node (lf 4228243495) (lf 794719) (lf 2031736) (lf 8191291194421656813580))) (node (node (node (lf 11074084997) (lf 8560181070686570725444) (lf 11074084997) (lf 11074084997)) (lf 140750441922736) (lf 1958118) (lf 7527172396562072010796)) (node (lf 1252030385236402194) (lf 128107132035271) (lf 3178765) (lf 16845832224)) (node (lf 15369347237) (lf 14698569875) (lf 3441003) (lf 8191210127429340741640)) (node (lf 105564995961004) (lf 6913040483) (lf 109961632350236) (lf 936845484885409812))) (node (node (lf 9887797112474236461060) (lf 55530505183301) (lf 1859795) (lf 9150620998433449492552)) (node (lf 119857371898002) (lf 13691871426) (lf 3326231) (lf 1130511269750145062)) (node (lf 1400875) (lf 1794139) (lf 3187075) (lf 792710503452540940)) (node (lf 1499191) (lf 130307766132901) (lf 8265060165114212745244) (lf 7674701301061115166742))) (node (node (lf 1433759) (lf 125908377182341) (lf 16712016057) (lf 1130531058946473992)) (node (lf 6375596059) (lf 8117504253868195217548) (lf 3391803) (lf 1130512369932877872)) (node (lf 97318390292621) (lf 6241820749) (lf 100066027552796) (lf 7305604284502109274124)) (node (lf 136352328261814) (lf 135805726941351) (lf 123157516910646) (lf 114361557975072)))) (node (node (node (node (lf 1597603) (lf 999910180299456586) (lf 1597603) (lf 1597603)) (lf 105565935550622) (lf 136904835915977) (lf 123159530176596)) (node (lf 1543675923) (lf 40136939708425) (lf 3187075) (lf 137999044313114)) (node (lf 12013838499) (lf 123709085556881) (lf 3318163) (lf 138004683014238)) (node (lf 16040468655) (lf 15034212510) (lf 109964048269376) (lf 882790193923571732))) (node (node (node (lf 13221798021) (lf 8560226107782356140102) (lf 13221798021) (lf 13221798021)) (lf 5033730115) (lf 7047094321) (lf 8486367065097252634678)) (node (lf 12215107735) (lf 128107132035269) (lf 3162383) (lf 138003608223776)) (node (lf 1324087980348203042) (lf 14832804037) (lf 3408241) (lf 7674728314962298044424)) (node (lf 1466419) (lf 15369789635) (lf 125354795368476) (lf 909831583300042772))) (node (node (lf 774704907479523460) (lf 117111478853827) (lf 991349) (lf 9150621013826612281444)) (node (lf 15944730714125) (lf 1679437) (lf 3178785) (lf 1130525563401519142)) (node (lf 95669055742114) (lf 122610245001371) (lf 3416479) (lf 891789696731086860)) (node (lf 105015777091751) (lf 1062977070778040484) (lf 100067101294636) (lf 855768595756744730))) (node (node (lf 2214731789) (lf 8412670170696942895236) (lf 761917) (lf 1130494775330652172)) (node (lf 12819095707) (lf 8707854109071898083468) (lf 3375425) (lf 138003608961118)) (node (lf 130304007577741) (lf 14832853205) (lf 119857237147676) (lf 882782497342226444)) (node (lf 1414164371881738266) (lf 9076870068535266394278) (lf 116561118134336) (lf 936853181466918944))))) (node (node (node (node (node (lf 286725) (lf 936857579513495584) (lf 286725) (lf 286725)) (lf 4362575917) (lf 1908841) (lf 116561655005256)) (node (lf 3288604689) (lf 6912811079) (lf 2105581) (lf 16844587028)) (node (lf 999903581552459926) (lf 6375989323) (lf 3211591) (lf 1130517868430622782)) (node (lf 1062946280693858444) (lf 15101304989) (lf 1638472) (lf 6494019602851450667020))) (node (node (node (lf 2483101701) (lf 7674737351848366751806) (lf 2483101701) (lf 2483101701)) (lf 35738356162593) (lf 24294211658) (lf 125358956118106)) (node (lf 14161207443) (lf 44535120437257) (lf 3482023) (lf 1130511268944838682)) (node (lf 1351717) (lf 696403) (lf 3391845) (lf 693629111150739464)) (node (lf 16040452263) (lf 1585320401457348640) (lf 123158993305676) (lf 108856349032468))) (node (node (lf 145140366835721) (lf 15235326147) (lf 2056439) (lf 8265123235300205346880)) (node (lf 6107160603) (lf 15638012041) (lf 3178773) (lf 1130512369127571492)) (node (lf 127005875298467) (lf 16711852233) (lf 3252619) (lf 1071984263790657544)) (node (lf 12282388643) (lf 57731139018789) (lf 7379472334386467536924) (lf 936859778536783892))) (node (node (lf 647185) (lf 125907840344261) (lf 16577781943) (lf 1130496974085505032)) (node (lf 14765236364) (lf 114912724082885) (lf 3162407) (lf 1130512369530224682)) (node (lf 26941055131685) (lf 6510321755) (lf 3359103) (lf 130851279110156)) (node (lf 105015642742935) (lf 57731273252903) (lf 125355869110316) (lf 8191210137324945391642)))) (node (node (node (node (lf 548899) (lf 130855843004448) (lf 548899) (lf 548899)) (lf 4362592311) (lf 7047274569) (lf 136352864600136)) (node (lf 11879456909) (lf 126457260597442) (lf 3129438) (lf 137998775877654)) (node (lf 10625756967207516225552) (lf 53331750395977) (lf 3490121) (lf 1130525565549002822)) (node (lf 4228259887) (lf 1826911) (lf 1835104) (lf 999900281742016524))) (node (node (node (lf 4630618117) (lf 1071971073274806334) (lf 4630618117) (lf 4630618117)) (lf 141300197695665) (lf 15906676909) (lf 126459138850916)) (node (lf 1243008891726479364) (lf 114912455614661) (lf 3227913) (lf 138004682457114)) (node (lf 125905692565667) (lf 14295916739) (lf 3457383) (lf 7231979435594699227144)) (node (lf 11215908654132681342992) (lf 17248821457) (lf 94568469331996) (lf 855780690384781332))) (node (node (lf 13422952585) (lf 14161633475) (lf 2056419) (lf 8265123239698251857992)) (node (lf 981871590655615122) (lf 6107553867) (lf 3227927) (lf 1130496976098770982)) (node (lf 126456052375714) (lf 16644735176) (lf 3449251) (lf 738667307118788620)) (node (lf 1507506) (lf 13134604255219358924836) (lf 7527172387765978988572) (lf 7010456384819777716246))) (node (node (lf 1216014783430770704) (lf 125908377247941) (lf 25233924212) (lf 1130512367248523272)) (node (lf 4228128799) (lf 130306155323533) (lf 3391789) (lf 1130531061228175402)) (node (lf 33538393350181) (lf 6510321749) (lf 3506559) (lf 6493947545257412608012)) (node (lf 16711622839) (lf 128108608413863) (lf 109963377180726) (lf 909823886718533664)))) (node (node (node (node (lf 1597573) (lf 1071961176059396134) (lf 1597573) (lf 1597573)) (lf 516151) (lf 8121032777) (lf 125358016593996)) (node (lf 14027202705) (lf 1646665) (lf 17249018049) (lf 1130514567211335702)) (node (lf 2886000675) (lf 101553310987325458780586000) (lf 3342673) (lf 138004682850378)) (node (lf 11879702699) (lf 778331) (lf 109963377180726) (lf 84664543035412))) (node (node (node (lf 13221568645) (lf 8560226106682844512324) (lf 13221568645) (lf 13221568645)) (lf 140750441873584) (lf 1958062) (lf 8043681230626878980140)) (node (lf 100066162565266) (lf 15638012103) (lf 3195149) (lf 138001460477984)) (node (lf 15369281669) (lf 1744981) (lf 3457387) (lf 8560145008904202862600)) (node (lf 97318457409680) (lf 827491) (lf 112160655638556) (lf 130853695258644))) (node (node (lf 9887797121270329483268) (lf 55531042054213) (lf 1859763) (lf 8265096220299510841420)) (node (lf 1286173) (lf 14631403723) (lf 3162395) (lf 1130512369261789222)) (node (lf 368683) (lf 52232909840411) (lf 3219847) (lf 101164465160204)) (node (lf 34638307581975) (lf 128108474179749) (lf 9150503880653881835548) (lf 7453367393773962166294))) (node (node (lf 11678236816) (lf 8412670172896167502018) (lf 1153058410315186360) (lf 138004682309640)) (node (lf 4228112407) (lf 8707800064226900869260) (lf 3473723) (lf 1130517867491098672)) (node (lf 95119232770189) (lf 6241820701) (lf 109961632350236) (lf 7674539165976971395084)) (node (lf 4228358187) (lf 131407143297191) (lf 125356540198966) (lf 122058139484192)))) (node (node (node (node (lf 106663500726404) (lf 130856783380574) (lf 106663500726404) (lf 106663500726404)) (lf 105565935485086) (lf 136904835899593) (lf 125358553464916)) (node (lf 1812111379) (lf 57729796874311) (lf 3219847) (lf 1130494776270176282)) (node (lf 15235063971) (lf 123159329734856) (lf 3440993) (lf 138004683096168)) (node (lf 11745452199) (lf 14967062686) (lf 112163608428616) (lf 891797393312530452))) (node (node (node (lf 1122313) (lf 1071984267951407174) (lf 1122313) (lf 1122313)) (lf 5033746499) (lf 24696914000) (lf 8412670160794827784246)) (node (lf 100066162565266) (lf 13490495625) (lf 3211535) (lf 16846274592)) (node (lf 1324114368627269666) (lf 120960574963908) (lf 3457393) (lf 8560172030501967134728)) (node (lf 450611) (lf 15369789603) (lf 126454307012636) (lf 936853181466918932))) (node (node (lf 918820095555379332) (lf 125907571876035) (lf 958565) (lf 137997836255240)) (node (lf 18143888187405) (lf 44535388921925) (lf 3244321) (lf 138004682555430)) (node (lf 11678351531) (lf 9224371956933029675210) (lf 3441021) (lf 909804095509004300)) (node (lf 105015777091735) (lf 1044961022799544484) (lf 109962706092076) (lf 882790193923620890))) (node (node (lf 5435957261) (lf 8412670172896167501956) (lf 208914994659388) (lf 1130496974353940492)) (node (lf 14966579355) (lf 5436465227) (lf 3522881) (lf 16846274744)) (node (lf 130303739076749) (lf 14832853197) (lf 125354795368476) (lf 891789696731185164)) (node (lf 1414163271698956314) (lf 8781695141208057757862) (lf 119859653066816) (lf 999903577189629984))))) (node (node (node (node (node (lf 548869) (lf 936859778536783904) (lf 548869) (lf 548869)) (lf 4362575901) (lf 7047274597) (lf 119860189937736)) (node (lf 5436088337) (lf 12027736546106405347394) (lf 2105565) (lf 137999849668628)) (node (lf 53330676293661) (lf 6375989319) (lf 3227975) (lf 1130525565012131902)) (node (lf 1433647) (lf 14832804045) (lf 1671244) (lf 7010555458514021908492))) (node (node (node (lf 4630585349) (lf 8560181067388035842110) (lf 4630585349) (lf 4630585349)) (lf 1441187619047702576) (lf 24294211626) (lf 125359358771296)) (node (lf 12013756563) (lf 57729259970569) (lf 3383707) (lf 1130512368456482842)) (node (lf 1315075282931302404) (lf 6107603027) (lf 3424613) (lf 74768938336264)) (node (lf 16040583343) (lf 1585320401323032608) (lf 119860995244116) (lf 111055640723476))) (node (node (lf 9664798852) (lf 13624729795) (lf 2023651) (lf 9150611986836148224064)) (node (lf 6107127827) (lf 8560226109437932765320) (lf 3195157) (lf 1130514568150859812)) (node (lf 127005875364007) (lf 16711950537) (lf 3375481) (lf 675616911396077580)) (node (lf 12282388627) (lf 13134604255219359170628) (lf 7084369465202851627036) (lf 999913472794427412))) (node (node (lf 385055) (lf 125908377215173) (lf 2039929) (lf 1130500272620437512)) (node (lf 1302559) (lf 114912724082829) (lf 3227943) (lf 1130514568553513002)) (node (lf 33538393350187) (lf 6241869909) (lf 3383707) (lf 7231799293808627335180)) (node (lf 9076653869361651925142) (lf 1612345848116297798) (lf 126455380754476) (lf 936842186350477344)))) (node (node (node (node (lf 1161964990027153412) (lf 7231979450987862016036) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4362592303) (lf 8121032805) (lf 116561923440716)) (node (lf 14026940557) (lf 126457260597442) (lf 3129406) (lf 1130496975025029142)) (node (lf 1335331) (lf 5436448841) (lf 3162443) (lf 138004682817606)) (node (lf 3154468903) (lf 6510338139) (lf 1867876) (lf 7674701295563557027852))) (node (node (node (lf 4630683653) (lf 1071984267414536254) (lf 4630683653) (lf 4630683653)) (lf 1153027620231119024) (lf 15906480301) (lf 136354743648356)) (node (lf 1237015) (lf 13490512069) (lf 3260681) (lf 138000118136864)) (node (lf 15369281699) (lf 14295916691) (lf 3359083) (lf 7305766411889671651336)) (node (lf 106114751783085) (lf 1153045214564942032) (lf 100066027552796) (lf 882802288551657492))) (node (node (lf 1155085) (lf 1613893) (lf 2056403) (lf 8486529204579442917448)) (node (lf 119857371906203) (lf 12175256455500821782594) (lf 3277079) (lf 1130500274633703462)) (node (lf 126456052433063) (lf 16644833480) (lf 3473785) (lf 747674506507747340)) (node (lf 1458340) (lf 130307497681061) (lf 8265042150715703230492) (lf 855766396733489174))) (node (node (lf 1302673) (lf 117111747289221) (lf 16712130745) (lf 1130514566271811592)) (node (lf 2080595991) (lf 130305886822541) (lf 3178801) (lf 138004682588202)) (node (lf 11068316684945203691532) (lf 6510321741) (lf 3539327) (lf 7010456379322219577356)) (node (lf 136902151184567) (lf 131407143526567) (lf 116560447045686) (lf 936845484885409824)))) (node (node (node (node (lf 1335443) (lf 1071961176327831594) (lf 1335443) (lf 1335443)) (lf 864796144030826654) (lf 136904835916005) (lf 136353133035596)) (node (lf 936845489248239752) (lf 44535120453701) (lf 17248821441) (lf 1130525562327777302)) (node (lf 11208532131) (lf 123709085556937) (lf 3391829) (lf 138004682899536)) (node (lf 11879702695) (lf 15034212570) (lf 116560447045686) (lf 792718200033984532))) (node (node (node (lf 11074117765) (lf 1071984267817189444) (lf 11074117765) (lf 11074117765)) (lf 1597507) (lf 16040902830) (lf 7379562420672666271798)) (node (lf 10604437650) (lf 13490512009) (lf 3244301) (lf 138001997414432)) (node (lf 1026915284114751620) (lf 12544308438262509879364) (lf 3285391) (lf 1071961174046130184)) (node (lf 105564995960976) (lf 843875) (lf 116558702215196) (lf 882809985133166612))) (node (node (lf 95118293082253) (lf 55531042086981) (lf 1728691) (lf 9150539935839179931724)) (node (lf 18143888236565) (lf 119860459299010) (lf 3195163) (lf 1130514568285077542)) (node (lf 3154468899) (lf 122610245066955) (lf 3375485) (lf 855760899175251980)) (node (lf 105015777091763) (lf 130307497435301) (lf 8265096193911231774748) (lf 7674728322658879438870))) (node (node (lf 1187857) (lf 7822338331541218279556) (lf 2056411) (lf 137998104690700)) (node (lf 6375858207) (lf 8707854109071898132620) (lf 3522875) (lf 138004682637360)) (node (lf 97318390243469) (lf 6241755165) (lf 112160655638556) (lf 792710503452639244)) (node (lf 4228210715) (lf 135805189808295) (lf 109964048269376) (lf 882809985133166624)))) (node (node (node (node (lf 1089541) (lf 7305793463174249873470) (lf 1089541) (lf 1089541)) (lf 864796144030826654) (lf 128108541542600) (lf 126458065109076)) (node (lf 1812127763) (lf 44535120453641) (lf 3227907) (lf 1130496975293464602)) (node (lf 11476983971) (lf 114912656949392) (lf 3490145) (lf 630578715964833800)) (node (lf 12819226795) (lf 1843297) (lf 119860189937736) (lf 936833390257324052))) (node (node (lf 145136608681988) (lf 13356277955) (lf 24696913968) (lf 8412724203990356328502)) (node (lf 1269787) (lf 15638077641) (lf 3244303) (lf 1130494776941264932)) (node (lf 1324114369164140578) (lf 6375923735) (lf 3482023) (lf 7674737322161552801800)) (node (lf 1499315) (lf 15504007363) (lf 136349911810076) (lf 999903577189629972))) (node (node (lf 918828891648401540) (lf 117111747289283) (lf 958549) (lf 1130485978969063432)) (node (lf 10537353356) (lf 44535388921869) (lf 3277089) (lf 1130500274902138922)) (node (lf 11544125602) (lf 9224371956933029675162) (lf 3473789) (lf 936825693675880460)) (node (lf 101717107859607) (lf 1062975421309026468) (lf 112161729380396) (lf 891797393312579610))) (node (node (lf 2214731785) (lf 1630279) (lf 2105595) (lf 1130500272888872972)) (node (lf 12819095703) (lf 5436465223) (lf 3547567) (lf 1130511271360757822)) (node (lf 1062946280693907620) (lf 14832853149) (lf 1409068) (lf 909804095509102604)) (node (lf 532541) (lf 9076843046387410583718) (lf 123158187999296) (lf 909834881834975264))))) (node (node (node (node (node (lf 286739) (lf 1044946171204288544) (lf 286739) (lf 286739)) (lf 4094009373) (lf 57731273498697) (lf 125357748158536)) (node (lf 5436219409) (lf 127007083520195) (lf 1941725) (lf 138001460477972)) (node (lf 10625612834976808796176) (lf 1712209) (lf 3293511) (lf 138004682752062)) (node (lf 3288719403) (lf 14832803997) (lf 1736788) (lf 7231916387398939181068))) (node (node (node (lf 1409392645) (lf 1071965575716585534) (lf 1409392645) (lf 1409392645)) (lf 1441187619047702560) (lf 199018181902378) (lf 126458870415456)) (node (lf 14161240211) (lf 57729796874249) (lf 3178761) (lf 1130514567479771162)) (node (lf 10773348923200854310916) (lf 745555) (lf 3457381) (lf 693629111553441800)) (node (lf 1450033) (lf 15101321425) (lf 125358553464916) (lf 114354578259988))) (node (node (lf 109960827576452) (lf 14161600707) (lf 2023635) (lf 8265060189303468556360)) (node (lf 10404368998033204142098) (lf 1663051) (lf 3162391) (lf 1130525563267301412)) (node (lf 100067236438178) (lf 15034122440) (lf 3408249) (lf 693631310173995020)) (node (lf 12416606373) (lf 13134604255219359170596) (lf 7379562406379015110684) (lf 130855843004436))) (node (node (lf 647199) (lf 117111478853765) (lf 206716307144808) (lf 138001058430984)) (node (lf 2214846491) (lf 112713566560397) (lf 3260711) (lf 1130517867088445482)) (node (lf 26941055131661) (lf 6241869901) (lf 3408255) (lf 7453160222693544607756)) (node (lf 9076653868811560468630) (lf 131407277777095) (lf 136350985551916) (lf 882802288551657504)))) (node (node (node (node (lf 1204357) (lf 7674701308757696561188) (lf 1204357) (lf 1204357)) (lf 532543) (lf 7047258185) (lf 119860458373196)) (node (lf 11879456905) (lf 15436677319) (lf 25636356158) (lf 1130500273559961622)) (node (lf 2617548835) (lf 6510223437) (lf 3195211) (lf 1130517869235929162)) (node (lf 4228243499) (lf 6510338139) (lf 1884262) (lf 8560145011103226118156))) (node (node (node (lf 9463472261) (lf 7674737355146901635140) (lf 9463472261) (lf 9463472261)) (lf 140750441922744) (lf 130307430383788) (lf 7379562415175108132908)) (node (lf 3691175955) (lf 14027399367) (lf 3293449) (lf 138000520839200)) (node (lf 11611185285) (lf 14698569923) (lf 3391851) (lf 7674701293364533772296)) (node (lf 106114751766673) (lf 1859683) (lf 105563585773596) (lf 909823886718533652))) (node (node (lf 9887652997286160605188) (lf 46734412161093) (lf 2056371) (lf 9150611991234194735176)) (node (lf 119857237680274) (lf 119860459299010) (lf 3293463) (lf 1130507971215212582)) (node (lf 1035927981531652258) (lf 136354475966664) (lf 3506553) (lf 765688905285664780)) (node (lf 1507492) (lf 125909316706469) (lf 7822338307344378200092) (lf 7231979443291280621590))) (node (node (lf 1433745) (lf 125907840311429) (lf 17249018041) (lf 1130525561388253192)) (node (lf 4228112411) (lf 8707854109071898132676) (lf 3359035) (lf 1130507971886301232)) (node (lf 97318390292645) (lf 6510321693) (lf 1277980) (lf 7231817308207136849932)) (node (lf 16711688377) (lf 127008828350631) (lf 119858981978166) (lf 1044931877552914464)))) (node (node (node (node (lf 1597587) (lf 1071961176730484784) (lf 1597587) (lf 1597587)) (lf 105565935550638) (lf 128108608659657) (lf 119860995244116)) (node (lf 1204243) (lf 57729259987013) (lf 3162371) (lf 138004682424342)) (node (lf 11476967587) (lf 114912724066449) (lf 3490133) (lf 130856782831710)) (node (lf 12819243183) (lf 123160269373598) (lf 125356540198966) (lf 855768595756695572))) (node (node (node (lf 13221601413) (lf 1071967775276744774) (lf 13221601413) (lf 13221601413)) (lf 4765294659) (lf 16040902830) (lf 8043645207327418089526)) (node (lf 12215050386) (lf 128106595147913) (lf 3326221) (lf 138002265882656)) (node (lf 1368103) (lf 14295916741) (lf 3375473) (lf 7305793433487435923464)) (node (lf 105564995944592) (lf 15504023779) (lf 123155772080156) (lf 891817184522125332))) (node (node (lf 112711552966797) (lf 97926681079912863791333380) (lf 1126035161941164210) (lf 9150611997831264501844)) (node (lf 18143888236557) (lf 14631395522) (lf 3244315) (lf 1130517866820010022)) (node (lf 95669055742114) (lf 122610245066907) (lf 3391869) (lf 882782497342128140)) (node (lf 101717107957927) (lf 1062977070778040516) (lf 9150539909450900865052) (lf 7674755344256643710998))) (node (node (lf 1140957193) (lf 8412634141899923931268) (lf 958525) (lf 137998104789004)) (node (lf 10671579287) (lf 8707854107422429315212) (lf 3350935) (lf 138002266783818)) (node (lf 130304007577765) (lf 15101305051) (lf 116558702215196) (lf 855760899175350284)) (node (lf 1414164371881738282) (lf 9076870068535266394310) (lf 112163071557696) (lf 909831583300042784)))) (node (node (node (node (lf 872488965) (lf 7674728344649111994430) (lf 872488965) (lf 872488965)) (lf 105015575691422) (lf 136355080093896) (lf 136353669906516)) (node (lf 10403111059) (lf 57729259986953) (lf 3252619) (lf 1130500273828397082)) (node (lf 12013854883) (lf 123159329734800) (lf 3514795) (lf 5682227753418909384712)) (node (lf 16040452267) (lf 53332689952801) (lf 123158724870216) (lf 104457765650452))) (node (node (lf 1188989885118226436) (lf 13624713411) (lf 811091) (lf 9150503900445091135552)) (node (lf 1946378259) (lf 14027399305) (lf 3260687) (lf 1130500274499485732)) (node (lf 1324114369164197927) (lf 15101239497) (lf 3359091) (lf 8560181037701221892104)) (node (lf 1466531) (lf 15504007331) (lf 6715389547731715719196) (lf 1044939574134423572))) (node (node (lf 918828892453707908) (lf 125908377182403) (lf 16712130791) (lf 137997836353544)) (node (lf 14765236378) (lf 42336231399437) (lf 3178789) (lf 1130507971483648042)) (node (lf 11678343330) (lf 9224362949183415074970) (lf 3506557) (lf 999876089398591500)) (node (lf 135802102669479) (lf 1062977070777794724) (lf 116559775957036) (lf 936833390257373210))) (node (node (lf 3288473609) (lf 5302198343) (lf 2056429) (lf 1130507969470382092)) (node (lf 14966579351) (lf 6376005711) (lf 3195205) (lf 1130512370872401982)) (node (lf 1062946280693907596) (lf 15101305045) (lf 1490998) (lf 936825693675978764)) (node (lf 499757) (lf 9076870068535266164902) (lf 125357211287616) (lf 936856480001851424))))))
set_option maxRecDepth 524288 in
private def p15267 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c2441c07d01d2041c05885139106136a25bc51309ee12da43dc08b02ea21ea471c11d0336057a470c88911ad237e0ca814688d311a446ec47b0a8e15642ab48db801e00bc46cc0e3019d235e219869689df065429d422783f213bc2b282268a93152c2a446918d42222434845158ab2145246ac15f0dbd234e44a88d187c210c2247c391091d233e07c821e919b05740ad801500e213e2444c0f71111232e010868683f306ec10981f8898b13142a984a89193061c0c486ca915f0c1418188ae83b703f40ed821e918f00a4462c1a50865219e018886691870e9c1cb48c188ea1b9443286e2917f150c27248bd89b622ee2a184aa917311d433688650cd522de0448044915f1b5443286d29157020c03f865e9153008401e4859891e158e23d88590ac514864238520914f0f1c29fc4410a7e148243dc03500b1141e43d84e48993039c06b806b00a2128625c85510961126627184e90932128425385070991227e25e806a893f01ac25c84bd0932127c253850509931324020489b80d60a1425e85430a092266086815e912b044c09d489188ea2262447c47507352236432870a8d4f1a9443286a6910b00f400080b08df71bec03548838a86132a43dc54309791bee25f886301611326002828485cb15442634281804601f410cc03d042f01ac44284a6817f06840ec8146805311fc44880bf0052068410b817d023a057a10bc0290df608a40ec81208053223c36d887b042e1bd40cb828100e6224401481710dda06340808719110201ac25e849f09ca222c0e88218850300a435d887b00fa225210cc89b0241085e05f86c90db6043c448816108fe069c0be8219042e020c35d4219833a21ec440807302021c6210bc18900d6221c25e8221093e048427281d1027102fe014889102c205cc0ba86ed0dea061c05f80e502021c6435d8881010601ac25e849f09ca086436d8887111608840e88120817f00a4448817508fa02fc0d0821f0436076411940bf8d7600a444881750dea1324339807f02e61bb436d81130502034c45686ab006a21ec02d818702c2223410b8121044206ac44184ed0e2a126417482e5092e1c243898025047202fc00644d3913e138a10cc1a1022a08640a3430981da02c2140c6bb050213243394281805222440b986ed0612068436d811302ea1bd40c38217024208841404217805222440ba86f502e61bb4089818703a2229c10b44c9805200d443d8044893715442714309805222440ba86f502e61bb401a887b08fa086c11988a9008a19ca014c681112222dc35d8079032e00a4376830909a6040407e80f90e321a5c35580d7013a220444688ab00d6063436d814703a202c4263849b0991134e44888b7032e134a184c891116e065c18484d39136086a184c68111221aec00a83090d56035c01486ed08fe060408a86db031a006403c888d08ea040407e82d70e321a5c3898881013a0d4c45740298d02224445b86bb00f222340cb816108ea05bc0af86c9002a006401483090d56035c02784b10932134c45c821b020203f416b87190d2e1c4c04e8353018d22e6448889b116f11fc0bf8183033a22d243dc89108fe01b4037821b035e21ec0bf8183116b045c0af487b912201b4037821b035e1bd4110887b02c211f404687150d7608cc44681d90db6062444148b385b211d443282e705ca1c343848715052a22c41cd87188a03154428048b185fa03c403584b9093214441c68312915f031c03584d50aa612ea455c09d115522b623a80cc9153020c44681871152040407e80f90e321a5c3558881013a01ac455c4b90976126e24c849b09b21354084838d018d22a60c3821f0436076411086db02260a02184c0f909f10a06041888d020e136426d8499093e12e427184ab00d604ec021803d07c20a0418480250e1a1c541558708914f04e42718499094e01fc44688a7000200f2453c0b102722296266853509cd228e058803d1143131c44fc551094d22462be889102a61bb244ec2d9059914fe2b2853e913708a437d489985ca0b4a44bc4a109d122563398893805e0112297c5590a5d1306274806b09421302444c475111122460ce815a911f1aec446c0e508ea039c07486ab11121a5a445c1130271085e10b86969113027c0684887835601ac27688858aa212e2441c475010e06ac2768499097201ac17d82fd10fd220623a8305060621fe38688650e2521f629d86c890f701b4037821e90f3068429dc115028d128e251853a90ef1234424846690eb0c1c17744f988ea034210cc1d90df5085e0ed86fa824308640388216823f047c0908456844f13e411344a58a8a12942b1848e90e706f40e5487182020e620abc19d02ad05660cd815890df0e14214826b05dd146e1d085490a96146a436c45d06460cd2435c00f002e09d2434c08f0089219e161804890cb091416b48638a6a1332430c47b0a4a152c2ad41198232046c22b485f847e217a155c2ab051708f4145485f85c60b3a42ec133025a006a42dc389091121662b2855490af116423483c710ab151c291c5590a45214e216885187021222427c3f306152136234884b891a21262a288478aca158a422c0a70195210e228844707fa0fdc0d1814690831164235483f86560cb400d483d8376082c0fe81f6861704740cd814e85530c2c154446788b2119a154c2830551) (q (ReplayFast.packedGroup 6 0x1b140358023097a22ec020467f8e320cf434b44db8e0a1c0c33f835309b51b06374867b0dce0d4c44886e48d7f1a541a986928d7b238c37646a788ea21fa347c4750dfe1c1443283530e011a1646083530dd118de14c8040815f063c376405b8206016c47180af0d5617be3768541805207d4383449f853e127a26fc4b900d5136e4488700898f1b0c0c586de80b701c4219805a89831a74255c11304fd03f623a8303060a1a9a072c47506060c1438088650dfd016e02d80fd01ca05ce36d81910e0d0396173805b01fa05cc07280710e0e1c64440806b0972154426f84ab0dda057c0ad810d022e05843648023024912ae057849783ea1aaa220c88d0e210b9e03e86ba84ff130409d417381fe016e02d807111ad04fe2ac85410881016e02d85ee827b11d4109863680b7016c0388137886600a202dc13700fa02bc072805b027a139c09f86a10dde02744738883098e034c06b85510d7a19fc253803f10f6008c360413f827a039402d807d027d04f602d80af026e1a6c04e888301aa1a1202dc13700b622ba081c0710865016e057807d01ca01c4240847d03a61a84363809d00b6034c0708173020e08c426d84dd02e2150c29a86df093a12ac25f818d00d6040c01f800d052609fc11a82890dfd040e0368071004623d4360405b83a61b1c03e80ad01ca01b435e81030e06125c00e801f0046009433f86c10dfa016402d887b02c20b9c347870103120bec443413780fa02b4072806d044204dc0e88121027a074c0b986bd0d8e040c3818497003a007c01180250cfe1b0437e805b10f60b9c347870103120bec10bc2170085125e05786a1013a01f423a803f094e154424b800d046a0b5c380823904761bf437f8683855a0a22081c6bd015e02b408184750d060e541ce86be8d0701b400e801f004a19fc34186fc8d7f02bc350807d01ca00fc255854309b61afc08446c780e2043408988d48d7b02b4057810308ea1af235fc0d50d0d1a0e174805a82e702bc0e8812103a602b4081807d01ca11d406981730212136c2a184ab0d061af61ca86bd074e1c0a35ec293053a0a8c37f86fd0d6b08f41444173815e074409080ad020611d40b9468380fa010a0b9c39d072904f6110813703a2048410886ce826f088403e80af01ca04dc09e869b11ce131c26685510a6a129c25f868300d605cc35e8679804600f20b9c07d00da00f400e801f0cf221ec02c86cd02e62322341c8a30db20404367822311e21b3209ec0af01ca01b403884e7027a06d434f413d81ca139c09e807d11ce131c2a884a711c219f400f803c89cf01f40c48006886f0f8421b44d78dda23ac3644137826e120405780e1027b039426b88e7098e154425384cd0a6a139c03e80e500e2001c01e8189031a000c01186bf027a05c41f084370dd9135e03e80af01ca01c40038189031a1a7c0b8869c826f120405780e101a601f407284750d36027447384c7099a132c2a885350a86129c25f84d7018e04dc36a886505a6224417386d30dae1b4414e820d804a00fa09bc0e506a61b6408086cf041a0b2c03540af919601c409b8899015e238c03884330dd902be35a8137015e233c07c80e500e211d434180cf002a025c05884cd0a6a12fc035818f02921c1c1f9833d0dfd1b0e0c781870ddd1a0e069813701f2039403886b50d0601ac0c784330e0d1a0e05788cf01ca12e425e85510a86136426580b101321a0c1c881088d6b01c443e413781f601c42198718815f233c09b80fb01f2039423a81d10d6a1b6438286b911c601f4374818f0d861b1c0118111050200f42538551092e1c2c38882d7046a02bc006470b80e20c043858719119b0fcc21b46b58d6a232e09b88af80e210cc36d402180421a12452c2a5007d228e23a88ae8d6b01c435a88998866220243ec07d11e51b0e038853a8d6b074446780710d6a226419e887d07e614ec361487d83a201c443e489980e2053c21b81150d911ad647188cf01f2039403888a3086e238c19e83f30dfe1ad444c86e291471c1c35d86ed1133063c140488587d210da09bc8cf007604dc442807d11561aba442c8cd01ca232c09fc191000f12bc28c84e90272001c00188a2826f233407d80e500e2232c0c8813f026e12bc28c84e9111604e444c86e8895f12bc2678884827f232c0c888cd01ca01c403e80770cee05c434186ad0132222c45280b0826f232c0c888cd01ca01c409b8535097e139c09f83e100d610dc4404137919a04dc47c85ee8a0f141c09f45ef80e223ca09bc8cd111203e42278443026e079c23a85ee9197233407c80fb01ca11d446586b30e0a01f401e84a7095615442a184c709b602c404b839111ed23e626e84cd01ca11d40588097071a23de06780d3021123d60ba81b291e710cc35d48cd919a233a470c06d00e206d2467c07111c1233607c807108ea074c46586b300fa00f425384a90aa2154c25c84b3119e06240c686ef0dbe23340b8815f02c219fc00a804f01a6033a467c0f90d6601f407d870501ca11d419e86ff10ca1c04181806a8d1f1bbc0e9868e916b065c46746bf8d7e22d436e48eb822e23aa284c1f50dd913de27b850882e305c40ad48f18db623be0cc84328943128403544c5804201f406a803f098a02aa476c1f50ddd23ae0b7815c91d322f408340bf822a02fa473c09d016123962b384f18ab2) (ReplayFast.packedGroup 6 0x1aa2006c00d00fa01fc357801f001a01f4358401f803e05540fa800d00fe01f4357800d00ee01f408b401f91de003403f805b010223b4028400d801a00a4462800d803e016c23a800d01ca02ce1cd8704801b07d4006405f841e04f2006c0b3001a017c37a80f188ea11f40aa80c784621aec11185fa80bf007c36386df00be230418184c90dd1017e182849f05a61ba2028c6f30dba067c028401f803e00a4462801f80be05540fa805f0d7a007a02fc4db003f03c42a0813700be085c078817300d612e42a884a70166003402d8475003e1c0c37f86cf0dbe2194028870100de031c15586fd004a06aa063c06b0976154c287844b08860f841fc827f0562110200fc0f10db604dc10b80f102e6031c0b8810d07c2031c03584b90aa2129c353870d003e06ae0208293051d05c607886ec821b01ac25c855109da09fc086820f02ba05840d5413781e2150407886db0166017c0788715042e05cc02d86ed00a201bc006805f0e2a09f403584bb0aa6143c25c8551094e031c23a84d7093a1c6442f80c50e261c6c11d82b9026d03c610b80b303b603c436386de81e303c410b8171018e062c36388c10d9617bc149806b0976154c287800d086610c403786c108830c74005889c842f03bc07386b282e305c405981db8d8601ac0ed81f50d9d076e25e854309ca234a0b8c00d08ea03c4363870b0dbe03bc03585ef09760a4c14c85530dc2143c42f84b5086605c40378137859a0b6418e40f1818e017c36b86e70e0606440cf815b01de058435b40c7918e02cc37a80b30d8e141436e405f80be0bf4264844080bf076c01481db0a26016c23a80f103b605540ed817300d612e42a884a7026e085c38686a7003e010414982a30d6a1c2200fc06b0976154c28784d5001a00740028001003e0b3406386b70d020b64069816100bd144e0aa88e30a251ade10788868a27076c284421781661bd40edc8c509b6016c23a80f1026e144c0ed86cf0d8e062410b86de83b704dc289818b03ea04dc21883e10866067c03584bd0a8613940ed85ef07ce0a9c375451381661bbc37880ef0d8e18dc36e86cd05aa085e08980c2826f04dc014813702aa04dc10b88e30a11085e09b8173042e144c035421782e60a7402d8475097212f42a88543094e13941cd805b0db619fc02080030272074405c4137918a136c02d8475026e03c61cd80f0826f0a7405981370d86085a282c0b311d904de0598505026e0b540c486ce826f0a7403585ef0e1e067c09b45ef8d96234433e450581661bbc36e870f033e1412289c0ef02a9141605982d5026e01aa059c0b3032a238c21985ee8307144c08540f181de03c43824137886e12f42a185050306059c25a8700816702cc0cb81368d63016c0cb821b04521ac2283c50700d51a160c6888a81671a1402d847501660e6c47788810e31135e23a805b09ae0e5a059c0ef11de05cc059806a8d1f140c2a9850e8d0b23bc0aa444188ea0bfc17d84408cfb01ac25c8551094e0104001827e816707d405944b5847607d40b8400d88ea12d40064677832a01ca08bc6ad022e19da31bc1a31199135e1d3871485a711d416b823f00b60e5c16982c7041202f4240847d11821b8417e82990dda1b9c4488433062a19ec07081990d5a08c406b86dd0446171a059c4bd0a86139437688e30db608240b9805b09ae064c087815f027200540e881d301661a5a26dc1a30865132623a84b580b60e6a259c1d3000d127e180817085ab062c0c886cc83b71b4c371819f02be043409d41718d8e1b9208bc19302e100360068719001a05540fa800d022e05560148706822f076c08b818505aa064c24f807f0102055444886f2893f003423a81db10ca0b5c11f888101e201ac25c8551094e12763868709004a18da16ac00d0dd9045e006887d0d7a045a11ac07500e5045e006820902e6076c44080f100d612e42a884b100b611d4376815b02be058400c811705aa1b2416c88b30046014c34041db86a60034389418385f608ec0b3c29d0509055603f80770cf9031603f830507c6127a061c8d104fd014623f815b02be01cc08b8182801b0304062800d018605540d280510e09055634a805b00a21c1410f821b03a2088444186b88187030406184c902aa0c1c2198185033206940cf84db0dbe03943778077003e059c250804e82ab1324240847508fe055416982d705b208fc17c804d086606140d284db0da21a3a0aac4c906a6003406280c100b61afc38081a5043e086c0e8822111061ada006c00d00a21c140d281db0df101460fa86c70dd10036264800d118a1a3a006c4c906a6031406080c308ea0c1437b8685060e231426d870100ee007c16982d705b208d402884b50966150c2a9849d097600340aa806a8d0b0d4c264848108ea11fc34282d305ae0b6411f82f9009a10cc0c281a50da2136a342c701034a1a1237bc6c7118a1b7a342c1db0ded13260fa84c90d8e1a120c1c08d03051c3e0cf815f00321b1623a82d68d830f8413f44c983ea030c182835308ea1b1418386c70dca1ab436082d300fa007c16c84c90e17061421946c7833e10ca362c30506a6016c240847508fe1b1416982d705b2006411f82f9009a1b1c36886c1033e057a368c081053a22c2363c185031601cc0af808b0db91b1635b86e50e1e01f4471819f02be0a7436a81170322))) (q (q (ReplayFast.packedGroup 6 0x147604c809d0e8d146601c801a8a2f0ef4289c46308ad03de07b809f017506de07c819d042905e60bc808b811601720d8c1b700de06c2288c38900ae038a287c197043d1436423848a8a170ec41e3447788ee0ec4453450986a615aa282c493091113fe1bf84b089fb0f1413dc4410a6109ce139801304f513ee046805c89f3114c1ee44f5861206aa276c491091113ae28a8523078a10fc19a44e986520cea273c1310399139613583dc89c7125411744e18776006a26fc3bb0772006a26ec2b902e1136e2a485308963125424440ff847a1a0a03cc23b053e00a2027c02700f2013c07f82e50961013e06d804e89b3009403f88a489af0e0c07144d5804a0a64014c285005200fa269c77d05c21ff2266c42d05ed132e03784328993029406444c781920334053810c857f0afc02544c5874e0e621e0c3c108ad0926124824708ad130e1208274845708ac24444c1821e19e42698138897f06f40e441b5812606d225ec3850911127e1208278821322f408440ab893e02aa25dc47103e112e60e38456843701bc036821a896b05ec24444af803209da250c1190269127e17284c2886b069421a449d87c20a4224bc51106251206172813c85d30bf402d4243811a0ba402e42418486090422b447d807a228409e447b834a0872062c18901890a0607482808137026c26240ff81d203fa221c0e909cd059e17e81668793116c1e4433588ba0cd21e5c45b07950f1622d83c4878f116c1e344418a9614920b9c55902e50e7e2ac84ea871b154426f435f8aa214321aec4fd09f50d6e27e84f486a7147c28e43098a3e145a173c51f0a150b5629e853285a714f429542cb8a7a149a15cc5650a590aae29a84dc84fb154c27f42178aa613820edc56108f506ae2af847a82e7155c23d41718aaa11ea0adc55d08f505562ad847a80d701f4035413d813a0c2209bc47506b9045e23a835e821b11d41ad400d801a22e2083c245051103c6006866a81cb003433440e1801a19c2035c8e90079017e24a885080a301bc21a401f803e003408b801f001a043402880f111c6039423e8231003e0384444800d0cca22ac32e865f01e6088c32d8099020e03ec337830300d612e425e85510a861364265810b016207441c6805e820f003423a88ad01a6041c26e8535097e01ac181839b0cdd03c600f800d01e2045e0708668821b038433640f1803e2224227844303ce11f40288231021a03860788481008a22dc03680e0821b222400686610cca197432f81d3044617a207fc099016103f6006866681e3120423a88da81c3038c4564051803e0144047848108ea0114449800f11b1014600688ef0ce5007e00f805109b61aaa038c2b507ed014600f807100a1030e08a813480e3007c47180710a1102ce036839a80e3136c00f40218536226a00fc021003e02cc355401f803e0084350869b05aa1a7c34c808301d61aa407e86ab086610c40cf83e109810086010801f0e02055436780710167040c44740718d66039c38283030d8e1bbc041818900d612f42a184e50dbe1bbc0c488d2804302cc38980c300e211f400f82310166008407f850902b61aec0b0844f0886079c02f82d501de1bd411180830596221a010c01f0166008437a40c381661c4c00f80b30dea223c010c01f0166030c0638020818711f4118848101c21aec11184750e321a041a980d70b9102ce3638103016607d437240b3818611d4461847d003e08c405980c7090203840fa84750dba19ec35686e901ae088c1a985c8818f00bc45b40c3803e11d423e8231073607d423e8481075a11d436e86ad0dd21b9c1118353073e190a059c00d03ea198a057c03110d1007e00f819302be02bc010808f00ed02be00f8193086501de008804480b71284029401f803e23bc24b815480430034339401f91de1bb2006c8c7001a016c23a801f0d42034400b802105ae1c02010c01f00421b3c028c4db02a90086006801f0d22008407486b28043014400f86ef08ea016c343813d1152129c2a884b9031201ac18180b2803f007c01084db08ea016c05780768043014400f847500b60084057c0d1002e0b5a010c2d500ee11d4432800d00b61c3c3628017047e13e4351869f0d4a1a6c34e8025053201fc02084a70aa2138c469401f804201dc44481170042030c3538021003e238c23a8051027a1bd4057847d01e201ac16580c681e312e42a884a711521a2200fc00d00b611d4078839b003d03c6028802102e601dc09e888903b600840b9805100ee043437a82cb01e1043623a805b01a2025c09e88890219030e23a805b0736008409b80768043136c02880c3111205c402d84750736014409e82d50356008436c88a3043106ae02880c3111204f4219819f05aa085c21881ab02260f843608895060613a434a851903a612ba10bc4b30d19030e16a800d00b611d434d839b001a1b1c34e81130d3e01fc00f86a901fa030a0edc6d5035712cc349417181e603ac345413d80fa01fc35740e58d86131c36e405191de0554477805b01ca0654028807681cb23bc0b9805b08ea01dc1cd800d003e11d402d80d1012e222438c80e51102133429a84bf05ce01aa09bc8890cfd01462408050822f03cc34b410d80d612f42a184cb01cb1b6c34b81d3016101de00686aa80a322b4039808b01c500a628084a6803f03cc07a86951112) (ReplayFast.packedGroup 6 0x36c3ed47098e121d62385c79901ae1e82384c7a301ae1e6a383c023007d01f6074807c8d570b8c355470581d61f2a381c06d06391c06007801704ed060e074818301610afe04882be8dff04740cd81468a7714ec01886fd80de0112379c245052108e621d82390d8d05360d1814c8a4310242ab4171891a082437940f585fe03d40b8450b891a148428546f983d221ca350c20102e50f1e0f484be82a30ecc16582d502a20f1a211c6a10845145628a8840820302440808072826f0de409b407f80fe010237bc36d02e505f614c883282a31b0c091815102f91bd61b8886c8a2b151c28a886c8de7069c116465f84ca1722266c0570999139624a865e85e710a427242f185e6121c178420d85460832378c36702a9089610782248ddf111c22480a887730ee412f83d68ddb0fc422b46d384e21b4a375c329065a0342374c1330db5145e0de85168dcf097c195833a8dcb041c1fd46e380660122365c1c10d951b8607c80d08dbf1b1400f46dd84960b3a36dc6d503951b6623181c308ad1b5e109820f0bd1028e05184568dab06fc0e0801a8da7097c36741c383861b4a121c03704851b4e0e2801a8da3068c0a446cf8cb607340df801a8d9b073c0e681bd03e116a61c883930b5113b61c184ec899b0e2426646cb81a203722aec4590ab91b261c184b0884f054416384268d8f0ecc21144db90ee0d4c10484da8d3f148c34f465383de08ba0b2c40502c90c6618c8072859b0ef416645618ca6006a2afc25d067514de20688568a1300e413b82b9803204d20b8c18b010e221a0b4c36b0c2d059622d816502e605c42848539057210f40b186c282cb059429c85230a5e15540b486c28793116c1e445298ac214da173c40f0abd09ee173852882d7048c0e44165876610f40b2816b04f61b0a2b4c5690d870ecc21246c190c219821e4c3c902a91afe22d8508823f068c08f454f90962102184c3090a9e210235ec2c710e91aee0f588728d7304cc0e646b7849e13d235ac1a908791ace13483da8d6304541fe46af876e0f6a28dc51b108109d6008801904e9144e1db85128d5b0ed421242f785ae0bda355c23f05a10896112848c86a70d4c23346a585120ff232ac4290d49123e108848e8ca7118c1df84568bab093419d45d186ea16da293c5270cc1157e12986610abe14a2275c25509d513861c8848a84df0f7c1ec826f09c113d622e84f4879311041e445cf8ba2194c2e7836d0ba9194e1b783750ca517461b8836b06e617422ebc5d706ea19521d1c39107451aa612282d08a130ecc43083c6874314241d04317862e01ca353c3090a51190e0cf815f00320b5a023c0470c851436204850c8d4b098c2e446a3882a0edc34e4671882a19c2350c52f0d3f14e421d469d88be0fda252c4a510810f9614183e48d371034286469984a621b234bc26307b915a616a8569091906ae08281aa8d2b0ecc42b427b84f60f1a331c40f0cc50426472848c80fb01f40844693860e1a4a334c29f0cd10496011812484730bec11c439781f60e5a285c4050a15053e0d1814e88f7040423d414181f6050226dc1a70461052e0ca814c822704540a5404789b62102005c00b008d02260898088879309541e445a58b4a0da42bb462d881e18b232cc40f0816104c32c4693853a1a02348c463076e0fda347c4090c111a36303862d882618b2328c25504a61802327c405081e1034328464d8c9e10243264141814e0502345c10f032204e209bc329026d0b361df801a847308e416d82cc8d130f9c1464159823a0562343c04900260a22341c1bd03990cd61c2833a864b0d941928334874b122c4248840835706ac1d2421d845208721d5c42910b50ea61d583a909111a0634082a3054a20e2340c82f054e20c233fc3d70cf7114419d4669853619a22a9c55308cd19ce0e984428213042401e4671876e0f5a2a9c5530a9919be0a9883c8cdb0844246466b831a2252286c4670a1a1512334c2970e7112ce1db83d887ff064425943fb87fe11141fd46678cce1f7406c877a8ccf036c06a87708adb0b94058439786b20e5a26ac68f059911861bc8488805300a4392871d01ae1c8a014c0290e420364393402981b6035438f400b8016000c01441ed88c207b42f7435d846e1352112c22506ba15b2332c7ff054a202224cc72910060a7c4044357876e0ff2023c499027500be017804682830d5c068411f823e051a044c18d0281011e04480468cc7094c330c3b30789197e1c183ac8cbb120c11845c9876e172227ec3b309fa108a32dc1c10399190e1da84228bf7117c2f7c49308e5172620b83d68ad715ac3b482db0ec915ae16e82df0fa9159622a81ca874706ac1d145638a1a05c2235c45908d51586423848c8abf0c2419a455d86e211aa2adc54708cd07e60ed835b03f11566243817e8aaf1164109884c8aab0ecc1e3446b91ba11aa2a9c4a3087513ce16a84f280f30c0403c44dd89ba10922a8c5630919150e22981cc8a83150c2a0879f01b21dda2a1c5430fb1152e06d80d50ee513d627a833488d3116423445438f2e036c3b6454181aa035c3aa453d833604740a44535914202c2299c1950a5914c630d860d04a2180a296c1150291049608781248a5703e4064452790aa119a1e4c3b30791149601c849e86a710f4251854c829f0fcc0a741ab86a606aa28fc19d00e5)) (q (ReplayFast.packedGroup 6 0x10d207bc0f70ec610dc080404180761d6404f874501621d3403c81d3113e22ec45f810107c60a0c3b0868b00821c943a5410180f202c4283874c81ef02c43a68079113e22fc3b1819f0d0a1d3a058c0f70ec601fc3a380a7014a005433a8236811303dc0a3407f81621d540a787510112042c03f874d013e00ec3ac87450272040438e8749030a110a09cc0b10eaa02240858139030b074410f413980fe1d3404f874501da053c3a8808302720f8403c8506829f1d8c03f874d013e1d14076803b0eb201e404b810b033208d403980930eba0bf43a9833d0df61d7c0e881d30eda1d5209cc0890ec6042c02880728163022400a81f503c5022611f876280ff01fc0cd81a10e9e07d43aa407f80fe0612042c727028d01fe03f876107d21d8a03fc09f007602f4201807f03460fb43a28759002e003c00a810b0cea0cf43af839b06621b640a3407f8dde13f41fb84510151018e05280a7031d00ee04f874500d6027c3a2807f01121d343a981d30eaa00ec04283e103a201e408580b100c608743a8406380c61c7401d808507c201e400b808305120a4c33e40b1832e06743a8874f010612aa044c7070109018e15a800f009100ee007803b0e3a0ad4024403b8076018c00b804305260a2201dc03b00fe074404f8745094e126c09c875d05f60bfc3ad87630ebe02c43a681d301121d543a9876d012904e600b829c811302141f0807f013e1d1408581d30cd61d5428f874e810b005c148407f802e0a240448863095a0ad438e807f0e9a02143a882ad0566095c3ab40b1813e005417f87630ebe053c0e2872306aa02a2042c015032a09f203fc2b50e3a022443184ad099e225c149807900fe02c43a88063010902c61498079008302c4020407f80fe02c600181388113027c3a2806b013e1d1404b80b0810b027c3a28079002e0a040ca819703261d343aa874f01e6022444f808504890a7615782888503027c3a28079012e042c03980750e9203a437d427d8ec60fcc0a44089917e1274044425789b21d82122c769051108fe0d28755033e07d43a7409f847e1d8c0cf874f034a1d5404f81f50e8d08fe2198762846b042c11a41e382be1d3a0c7c3ef07ea115a0c2c015029101e63b181e3030a0054085807302be1d3c0c78755029201e43b24237829208361f686ec83c71d340c6874f030a00540af4167821602d2051c0b50e8901ae0748748803b03a404b80010a3a1b44035400981e622ec04285190e9e129c2808009071a06440c5874d0ea2007438e853d07c20fcc0b38758803b14f41f4801c807f03cc0428005007e129c45d850105ca02c400487630c6e1d6417e81670a320f84390403f810a19d41068757048200fc149829d054e1d643b083eb0519001607980050002008c058874b09a214cc27b83e102ce028a0a6c19900e5049e048804a810b02143a44111860a1d6418187630eb60914344410b82061d8a03bc763030e1d4403c84c080c301841f0814c80c3018403b875109de1ce43a54077830e00ce37f874e803b023c022876100260074018803307860afc3ab87610eba0a84047804b056a1d6417e823700ee140c13e825705b20b4416d40f783461d8a075c0e901d61d140f1875480f30fa43b0806d00de01e438e80910e7602ee3ae808188721d4203cc11102460fcc3ac83e90ec20f8403a8023053e010403c84a709521d6c04082170ea2058c09383c3087208fc3ae82e305a10206049875d01020bf4051c7070eb102063a480930eba01d403682e50a02008c1f086750de61d6414e81670102002425682ab01ee01940c787550ec60fb41f880a30e8a0cf4058875f03a211ec1cc8221073a042a051c1e30176028605080a281ef0a041c6874501ce03ac3a3875503c603da379c0930eba008c1f58761054e02041f084a709361bcc3a6870787e61d8a379c111031a04ea260c0930eba1bcc03a808f0e3a024c3ae874909821d3403787070eb21dbc0a447078e92023c38e80e901261d7403a829d0e0e22ec28c8755086b10d43b1476f80320a42379c2fb05fa1d6c3798758898303a40c684c105020ffc0e882ff0ea61d543af87630edb08a423d4769855e1d723b2c753017e1d2a39dc08f00e51b4606980c88a33063c44f428584821462012c6750cf200f43a5801d022a009400d82410ead01de14283e107c61d8c3a680770da11ce6011807882030c14080875e81030204020472783b21d4a392c8670e391aae355875682030bf4080875c8107020c3a4472386b22192390c53d0e9d015602a80e28c73083c31c42db85b61f0c16f875c85b70b8416d875a835708140d5471f86d60dbc2da471b8b161604082856e8b87080c10285c28e130a7414a873a8d03063c37d467b88ba158a333c42d10b513f6224845307ed08ee201829f0d010086180823b00411356333870883570dbc0d543c38e960f0c3ab407b84760c0414b82df09aa0a12010c07b004109be214826e877710a41eb42f3870a09ac33d82f285eb0be417a824d058e13f2095c3bb02560bca38cc20706de05ca29fc53f0789079e23181e68aa3084c100855082a3069c0a8435584960d5416b44af802212ba38ac019028d1c4e215813109651c4621583d887cb102c1f2446188ea118227dc03509f51c3e1c3833a8c73084c31c470d84a20f1206dc0db01b203543bc40db8ede) (ReplayFast.packedGroup 6 0x14ec018804500de14b42318071083207b40de81eb04360792038c8670a7606dc0eb80bf00620114037852d08c6024406380af05760454091807103aa06cc0af82f1012a032c41f817f0c29032e15d80c70062011404880af0a7601bc29681b7017e075c433807108c604540ea81b302be0254178806d024618540bf80a700360cbc1a484d7019505fe23184570a260ebc29b861282bf04540ee815f05a21954061842d02fd0776125851683ab0a1c36f8063850e018c00d41d388c60fdc0cc8349021e030c26b8559098d071610680a70692135c0644071806201142658031008a01bc296853b036e075c054886708c601c2054c451015106d623f819c80d3005c0538068812b15ac04a81b50ecd06de439853a836b0b843eb41b3808a01bc22581ab88660fda0d0c2fd05f620da0a4c0310dfa05220cfc0f30d010676471817e81df077429d40ed88ce151c297835302c61092074c36d0ba1039e07380ed01d203cc3ec40e7833a039c07787cc833b1c143e4419b874e0c6a0ccc4170d2103e607c84c8832f01b4190419590822124336413d8bae0dcc1b885d281570264055813c81bb0374071837d0dc1064e20383b10e19064622d86c0831f082c113418d862206aa0c4c7970f2a088c3c94187841e084c2e2418585ba0bec02d40a981520b3208bc20f10b1033e0ea81208147028c08b40a5814a033a0b7c29b0e11059e01880c282af0e142af414f847a091c19d414d8722192a0a5c44508a6112c03b413b84f60aa209cc4190bf5049e40484710fe104961b884ea823b08140aa411188b61174324410f877e057a086c1310d99042e34f86608203065c0d9806d0a1d03ee0f584be81ef06ec09f40eb870e038a05dc4930ca502c60ff81fd0b81028e06480cf01f6043204ac56b0fa5024e04980950c25027e1248288802b005400c827504de09e204ac5310126093c30340938ca214c2044c1530d59021621284f303ed020e0de85170ac1020626f8131006501e640282df0efd01de124828c80e704c424386d309f20732035c4b908e501a636a86df08ad019e03384050816181a033c609081e18aa001c65900050196018804880c30c3c21d40518a860f6a021c4550d7101061368334807f0edc20b86b2807b120c116403b86520cec1268526806710ac1ee402587260e9200ec24d058e1332005c1530376084c0ff81f6801304bc0e64007811a0162002c48501c5000e327864c800300140e880070e9a02c43a280010082000c277874b00ee00ca001c00503a2001c3a6803f0e3a0004034804100ea1d4404a818700061d8c3a7875900160c2c03083e10eb60d743554005800e1d340588745007e1c74000804100ea00ec08580050ea202540c3818b00061d8c3a787550eb2002c08e829f0086007425384810e8d0016003874d000202c43a28041000a1d54004874f00ee1d2c08a8084801300143aa80070e9a02c43a2803f0e3a010403a803b0216047400e874708fa008c3a5816f02ad001602080930eba001c3a680b10e8a00fc38e800100d2019403a80050ec600f425380090ad90076295815701a20df402a40078ea600fc38e804100ea001c3a586790952085c00081910eaa06243a88229036205840924007800206443aa81890ea208a40c680510e9d000e000818b0eaa061c3a7876303121d34393884e8003000401f80070082025400e875b00061d64037809f020d00761818078800f001c000806701621d140208075007e1c74049875d0ec60bfc012875f0e9a1d4c3b683ff0ea9001e000806701621d140208075007e1c740e8801d000e1d3200ec041007e1c74012875d012600743a4402580061d6401f871d0ec60fcc012400385fa0c1403c875c800302c43a2806b00061d340588745008201d401f871d0432000401186fb0e960744039400381621d14035804100ea00fc38e838d113e086425388bf0006010c09d829305060f84147875880e70454044405182de06c2020c0b10e8a014401f871d02161d8c03980410e9101fe0e3828480a302043a8403f807e1d8403f803f0ec202043a8843900a102063b1810b029901fe04780910175014615f875c807f1d8c01f8759056e1a240098048807f0b0c2c1803f0eba0b0c14a86e30ead00fe1608126804b0a3c15987610102042c01f8676803b03ac0e88751010600ec08587270eaa088c3a981dd03be075c3a28025003a14d201fc14b01261d743a981d103ba07640ef81d70e8a00fc3aa400b8146024438e80f70ea21d843a981010e9a0624041805107c20f9c3ac82bd08e2108403f800b05321d5c1e9874b021e04ec24d84a70cf101fe03f807980f21d7a028c05101450406037888481471d843a9803b02160af42388321083e0e9c1f3875f0eb20cf405140f78ec219d40498199057a0c7407b8753012606d4115842d036503de18e8381064102c601d8166810b0654042409f82160c5c354407f860a1d64158811080f3042c2624041834606943a686730ea900ee0858017013e1d1401d875900fe1d1c020830506020bf43b1875f0eb61d741ac82cf072e1d2418c8315034606640d2874d0ea21d5409386730e3901060208083046a1d440cc87628083027c3a2806b01ee07440208755020202c43a6807f0e8e01e400a84ab04fe1d3c0878157036e1d2c47581610442221c3a8410187c2)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc2b840e981d218441b785b282a31ac442140138026016209ec18906e60602022c1510e3e1862012c045004211942018413004a1c4c08b40258826057c0108465022e009409e8387033e1b9c0b3404d825a20fa012c13d02be100c209802108ca045c012819908f20d34420849509ae151c026839f033a060c0cf8123031605b20cfc4030da61aba0cec46100f60f543694199882611ac0ff85da827b100c0af84130042119408b8025027a104c23585db040e16c20c1c63106ce18ca0bfc42d097905f605983ac804b0edc0124179847619a439b82a10e79059e0f886e882bf11941a5415186e60dac2db40a386ee028a0a6c1ff02a613d421f84dc828b08040ff85aa8287032c07ec37f069903be1e7817c808700d40714031876e0d5c11e86a4804b09ac1dd402180420094018833f008900c60a88021004a0edc1bf840301de11fc0de85130656010c0af8143006103be0a883b708c6100c32f83b902fe0f5c0bc86a5038609ac0a1816701fa060a012c0250309018e20485ba804b00940de815108ca11fc243834b080600c40a181cd028a1be438984290266018c06f80b1029a03ba0a2c14508661a42012c151076e118c0de8403096604b409980950332009430b419982a2066420184b3026604b432a8463037a0edc04a83d7049a0c2419286f50c1d06662318151080612cc09681bd076e04cc04a83d7049a104c301860506ca14520c5c41302a6176a018c3b708c600c41fc41898c1a0dd42da418186e216ca077c5f70aba17e2010c021008a05440778265031204c40968133107e21cc0f480cb0e1e0d840c04189880601420c2c4090b1d0606058846a82071024050c62706d61872022c4130d1d00860a8840308c60edc0c480ef04ca0f6c0108151031203bc32f847f08060edc1328463008a0fe40188455030901160c4815101de09940c08403058a0a1c1db83db0cbe11fc0a1813302bd00c62318103118a02840f340218062011401084cb07f103f616780fc831311941a6418588060f5c243833a83070edc138815e8303100c0a884650302195418f84cb055e1a420c0c3b708060c6c1dd826b069d05fe13884030cfd05be0b7836b06da18320b7c16f0c3105f619b845682f3019437183de81630804058415982b213920b7c36b06e218420b3c4750652115a0afc83f0db103f600f81d901f9054620686f90bfe0536107854e82930e441d2413d8b620dd430041258726053208bc1170c15047e060836903f1045e01585570bd5045624a84da80fb083c10986348047008c03e410f821e0dd41b78646821f17341b685ca81e70cec03c832d065604bc094801a81b31c0414240d58b86171c103862e819b07f410085c6817f10b402b8180816b128c0a8843c815f04942ad40a1814202d2056c3b507c902ae0bc80e2815310a402f409d892a08ca03cc079039902660e684550e1d025e12983b10d321a9c1e2407b86f213a203cc455067501d62b2870e80e30da435040698652098419a405580aa1d040be883880b7114c224844f08aa0ff408f84fc80ab1a4c0b7873e80a7098c1dd404f814e037a016c02d01b2035c3d3402d800203543bf402b80561034346402b8c5a182a010c02100c9009e3f9878b01ae1f82010c1150292008437c853a804314ec231814505860ad40d581b7058601c405680c703d60ad423181450062011405781b300560d2426b806d0042071c09183b707da02a4061815f03a6009c1c5813d0b7a00b4320863f0c8a08041e4402d805a081408b402d88b6117432b402b836e045415d80af038e00c441f80cb08ae043c03c4021804200c40b380c3004f10b405780c7033900860188167018605842c0846500b606dc08a82bb0586071c05f83e100e202b414982b5015e14ec02280c703a2118c03a81b500aa02a4073809508ae1b7441f8349073a009c000802d00421eb43d7802b00a50086111818b0f461ea401087a4805b1efc21c87aa804f02b40738027005a1e3c21c8784805b027411187870ed600b406a80aa804f009c027805300d21fda029c2fb05ba0c4c25b805280d31fac40084d303160ba202ac031022a0aec03881b7017e0b0c0e3805b08ca0ad4057853b018e011403680c3036a025c03a814508c607440b083e102be01a41f6810f00f2015426380cd07160d4404c84a5034201ec04e8223033e1e0a04ec77508721e0203dc0f3004e013c03d843903160614403407b8fd21fac3f7807b0fcd026600080990f6e1efc3da807b0f7102663d9843904461ea2034c09500d1025e231809701320274166801b010606241fb832b0389059e15a853b028a10cc0cc415987160e92077c4650691032e41f833a80f30aec24385590b92059a02dc031008a024403a806d036e045415d82c30a7607ac23181d1018e02bc0e380bf00e20ad40d9805b069220fc19d8513041a0de4061880b01960e6c0b0839101de013c3c8405b8df2118c0568115073a135c06583ed041a025442280e702fe1ffc3d3877f0ff2200c3f687df005a07d40c587e50c86056403c880502c20c0402d417f82fe152c2b7417f8f621eec3ce80010446035c2d740cb88c607441fb8199059a030c04b81611016032c3e340ef8f820cf43e240cb809e060c3c682230f1101a603480d0812b11d422b8331065e006a038c0710a76078407781ca80e3) (ReplayFast.packedGroup 6 0x1a5c20f40d182320f02065c33f000502b60c58189009a071c077403f807e105c0b640ab87660ed4315409d820a063a02cc19900b1026e2078100811f1c5c2b1400181b61c2c0004033802e00ca023c43b0d7a011a046c80f0e5e1f4401187f881171ccc41082a31051020e0c280830e560a7c40e4083854a0a5c39640758f7a1fec3f1809b0e6101ce15282a7103d0176071805d00da0342021c82d104e0a7c39a40418086010440e82a11045010e4128043105101a622d845d0b4d010e14a882080830a6c14b881e807b0a8c399402b8b4a0dcc1b28578805301940e6402785da038a00cc4e70262114c388400589aa00a414c80db0002001406b8798800b1e8414c87a2800700640018049009600bc007808f000a03741184019800600640f7802b071200f40138346807b010403a402b800600640f7802b013a0e0c0e7808b09ad00ae0018019068e0e1c24981ef0396113c2448075034202ac0de4019800600641a68383004f02742718873116a037a00cc003069600640ca8003069600641a6838701be135c24a84210056038436482ed05d60cd40a083ac8033000c1a5834d09ae12541c38019009a01cc0b58133048601741ea83ad00da11841cd401980060d2c1c3834d09ae12540f484210056038400c8027096a1422013c24d005610840e680ad022d00661c3809900f603cc02184fb02fa0172008c387071209ca001c069000607bc00880fd027d00460348027002204b400c84af070a000c0f7802b066e067c23385470a4605c42c640198022000c0f78027025a108401e4011804e006400886ce804f000c0f781e9004e023408b40338b360c3c2cf40278106000c013803903de02340158135033e119c2a288470a9a128c0b082210065020e034800303d2009c04181ef011a00ac12681cd015b02b407f805a815b1644233854d05a6151c2918661015a18aa046c08d004a067a046c02700d2000c12f82710d9e0f5404180e1000607bc034834d067212c2041c1ef026e1082013c00303de009c034834d06fe01e2013c027000607bc0348143026600f600181ef0056160c00181e900d207bc1a6837f029e0cec0a884310355009e00181ef00d210840ac834c800704ac001401786220c342d140038006005c01383c70195009e0348003002e009c01c837f0396113c36a80410962097c217402780d2005c1bf81c28007000c0e74017869a03e4034400380d2009c00b8131083a0d0400180e109fe05dc04e40278262005c20e808d0699005e0348027020e060c09781290db6005c41f8341092a04c40ce802b01c213fc0418177007a06d437281a502f1060e01381af035a04a408386f90396237c0c141c38aca0cea013c027013a009c0d7c1bd0699009e098806902ee009c2fd802b01c213fc1a6402782ee04c40348421004e0ce40e5844f0a09009e43d806902ee06bc098842109260d041908461039602941ca82f1004d06f60f784930465018e03183b50bc9018e2f385d90bbe11640318466836f0ae413c41b589de21e411641b3828a11a20d5c743106a0a6441d417988660fea02ac17900a9068601c81ce833f01a407c859082a31144223815082bf016c0e6415986fe0f4419d844d0961053e0a78288827f01943718078826f097c13883d30d9d010612e8040825701940e740f9868202ec0f780f910e204dc46285a9103501a61a3834b03de023424a81ef027e04ac20a86030806044403485a0827f07bc09f808d811a17ba09fc6f90b0e04ac20a8403064604fc2cb815f05cd04fe191845d027e05642a8857a825712540f786f902561072065c495019504fe22e83b304a606ec29f4069864604fc034419d80e61082095c0cb0262073a080c45d02b60b2c12983c5087e13d2065c233020208ba046c44903950166179826b070a10a437382f7006a032c0958059011a0b5c437416b8dce01e413886ce827f0ecc291813f0aaa06e40b5419984d601ea039c0730262002427386e704e21b52020c04103950656135804c821b04340ca8025033206542f441998bb206a41a9410d88ca0434012819508ca17cc1d9885702461b320cac1950b01062603a825f031103d623286cc810302bc2c2403386a621dc24580f50875002632d80810066114c004404188aa01020c5c6d300990056008801483131ba40e740bf817e109c2664185904a1ccc14c88208307114c2248433080105d623380b50a99059e04c8167039905c609185d50795055e22a81570081040e31d836b0c79010602086d480d314e42b381710879009603480250856100c09883d908a6139a012c02501ef07fc2be404f890e11fc027845680d310342c64063864603dc2a34025804a00842bf402582ea040c031840d004a11ac312836306da188c034861282eb009419f81038206018c206846b0c3610341b586248207018c081846a82b3169c1b9857a82071034012861b06e60dc42dc8613062a06540ac85fe80c705d4012806304ca19540c1804d01d211aa031c409004a060c313810308d609941b7804d00c5060e012833f02eb009423581850caa161c1b88584809b026438781330099022e02181750115040e081846a814f029c42e81818032091c421403f826600fa0b6c05b050e1b5208fc201023d009e2d48027103215d4164857881f303e40e5416784ce096436a415f8b2a)) (q (ReplayFast.packedGroup 6 0x1402185830dae0042007c001039a001c02d80ff0b06001400181f1039a001c1a384ed019e003a008c08b00e61cbc150872a801f0d1c1ce81cd038202dc00780d30006005c36b84d700220bac04682a10079005e1a3839d016e034c04986d70023203439587cf00461fd2003c0030975001600181f10002117c238846f000a004c22883b7077a0044003803904ee05fc2504013838e117c035809f02a1004600281c7000607c4000845f0a4a001e00281c7000607c4000845f013e000c0f88471000a160c032800300310016002800303e211c40098000800b004400181f108e200040e6805b01fe11541a0800300f60cd4003800480271a1c0af4011800607c40008471039a016c07f81cd03820d1c22a8001000607c4238805b020e028c0528015002211bc00b800301620d1c08083810912004c175812100d21b5c01581550a8211042bd86630aed004e1c08107075a0bc405980130511005e00181f1068e01040008471039a070422a805b020e028c080401588be01440188015028e068c07f86a28023000c0f88471000207340e0834708aa016c08380a3022215cc2c9811f0b39003622b81810d4900060018001089e00a4090801f058e0394031800c800b033404e4001800a000c0f8841d0002005c0088039004e00cc0db4027838e04a4237846d0cce0362008c001000a005c00181f1039a019c008846f0912009c1a38157016a1632013c0110682009c13940178002001420e800303e2005c03281c7006a11b403b80550092010e276804302f6135a024c3470636065c054404389da135c17584fa806b000400280170006048c30385eb0bea1824108850a802f1074001800f006a160a007c0c7009603040e6806d06fa1b2a000c005000607c400080170072071c007846d093d003e00b81c7000200e4002841d000607c40218129107e003a021c00303e200e4019c135023611bc236833700d5005e0028583002e00ca020c49110a500ce2c380090b1e01842c6401780ce000c0f88341039a055c18d80330e36049a007c46d01a100060018005083a010415f80c700961a1c024806f00da003c10a80c9000201f400b4041800a160c20e8003006b0a3c00cc1210dae020a00bc5410b6100262b783730b0d00060208001030d001e18d871b002e19943944005800a0a2c371800303e20024238846f08da00641d580ad04ea21ac03f8431000d002600181f108e20064002800303e211bc236847100120d1c01a8133038e038c2614035800610c414586e3002a001e090815d000e04840d8843100fa176c408881502c6205a004c28b0dc6000c1a0826b00b21c6c2c180170931001e36b8042800b000c0f88009000a0134238846f08da0d1c02883ab09da0e0c099812d038e0f3402780950069001600181f108e211bc236810500a2071c03b8051025a04cc004800300ea01540038059068e0ea407183cd0e0601ac04a8845024200140c3808280b30d0402c831a80eb10c40018009036201dc028812d0266044c06a808f068e038c08583a90e06066c1e680b900d60254422812100fa039c03a882d1026205c39a80c5104d042e2188003001206c4090807d105a20ac21c8816811f10c41a0807b00b2043c1ca8125011d038e21488508183031c071409d8b3a15cc060809c820304042c1410580ca1b8c028409d8b26167c2cc809d0ae504062c085890b0a161c0fe8327005903f620a847281f315f40d48580805b0dc435b40018002135414a802d0fbe00b42a5879c808f119c2a684a3008d03d60a5828b07ad03ce22d86f681df18a41b5861e81d303a430c83650c4103a61b18168803b042c00e842281c317e41b585fc816b162c2c78583016a161205ec58504aa161a057c20f015d02d6128813b032502be29486b4812315bc1b48588810f024417c4071889e199a02ec02500e202bc02e407180e20e2423388770412021a054c38901be1bac19a40878a8e148c330824d0a9a128c29786c7087610f41638307034e19741774071821a0094054807108ce153421680b480e3119c2a380a905b2116c05e8003052601c4233854708b6021c1b786a0810f149c233854d0946151c297869b06a610ec11c808705fe0d7c24b40bd88ce151c27880bd001616b205ec5570b7d02a601280a9015f048c34a40a98d06017408640098262002204bc45d029901e622d853e80770de401d4061881e025a02ec0250006018402e8167022a119c2a38545108e14bc0b780a880bb018423385470a46153402e8115015e198405a824d090e01e2057c4670a8a211c2a3852f0b9e02a6234848d03e61b0a030c025078e00fc309811508ce1534251803f00c2155c31e405d878e009402e8115015205bc23481ff015d02a608a816f007e02a42f140af8bba02bc2ef40a983fe11a202ec00302ce0172031c07d050618e201fc03f01c2002201fc68300c60434001803f0399018e341854301c202a40c5802507ba121c0e6846508ce151c27881b900c6037c05e81ff02a607ea070c683021a000c134825b0d9d035e2be80890b1d02a605483c701e902a6232802501c20bcc08680030caa035c22580a9028a011423440e18b22017602e810d00060514235833f01d10176012813d036500d606f80e3006a017206ec5e106d6177a068c24101a1035e21480d707b1036e187858481af) (ReplayFast.packedGroup 5 0x42c6858308b606341a0858a800b003c00280210b0d001600280010b1a001c202858e800f00140128591003e001a002c0010b1a00142c8808101ee00142c8842d000205d42c64005800a001a009c6bb0afd001619980010b1a124c35d801f03de15fc2c78323076207fc10081bb0afa15bc23b8079024602f403881c880030014000800f8006001e0fe8580800b000400280070b22004c2be82030b02125401284da800f0d140024001800e00042c88005001e16142ae833f0b0d003e0008591000a001c21483810caa098c2c78025008d001e00085910026000c07c800e8003001c2c28429000a0e041a280270b0612440008403082a163c147828301e20014214885300be15f40578580800300141a28491002e000400a40178b0610a42c780f50506102c218883a800f001400b8587000e00a61a28582802f0d04002c0050052005c20d8346802f005c01685110afa10a4014858708ba002c00281ff02b60b5406b8671049a025a016c56f0052161c22e800b0b1600b42c0871b040a0e8a016c0170052001424981ef08e60d1c2228052802f162c06d80290016005a014c58b005215bc1b780050686160c2c58311002d00a60028343005100162c888410a8e00b42c5859108b2004c002802f0add0016002834c805f1c642be402d8b22162c005802d01b60e4428d402d885216442c5802f0b061954131858f004a00b2017c4130622154a016c50d071e16241bd804680570d14001400183d60d14000402980220622013c02f00961b8c04340238ace1382010c02106861642010c33f0292162a00cc389085a006200ec3910cf5006e0a9856880330ecc02b82f5060e0072005c01b001611e407081a90449002e0b786f90046017400c800b0205006600c86550005006601180190a42028200cc0190046008400d80a108ce151c29780888017002c00d402381de05bc0f786bb0036054c001813906c203a423a8505085211e400c80ab0376021410480ba803f07bc09c800280370374022851102dd00662f6836b0be1005e1c883a109c1005622f80fc802704c401f401183d60002005c00b04260422007c02506a5003622d81910d7e056c126812305aa02fa003c32300590016132804c8003000c0f8800108be00142258121003e041c238869d07fa068c38a86c4800b000c0f8800108be001400380ad076e105400681c70026115c24280a701bd003620a8014800f000c0f880050002001c238800f08e2117c0e380110072009c09a80c302360032008c70f08a211bc009400f839a026432d81bf00b608f400d803701d5001e1a38003024207c4000845f001e071c292800700ca))) (q (q (ReplayFast.packedGroup 3 0xac2c08015000216340018019041e006c2be4017800216341d980150006164420680190a6e03b42be40158b0a005c00e858b002a0d0400280010b1a116c0aa84410b0e198c014401d800a00042c6858501e6008a00ac015002f00042c6800508b6164420684670a8e152429180f302e61bc42c5836106e216242c38329019605c4366401586e20d042c3400982ca15f2001c0150b16001400185870012007200ac0010b1a000c0048587000a001c2c883450136160a007c40f0051001e000858d000a103423440038ade00042c6845b0042160c0018581000e10442338549023a00ec04840078b22008400185810ade) (ReplayFast.packedGroup 2 0x163400281230d7d001e003800b8026003c2c58003002a0e24000858d00160d8c2c48157039a072c03d832904c205c400882cb0b2215344204013801e00042c6840f081a160c2c880130686002a009c0010b1a10342c884050b1e007c2c0800f0b16001422d81730ace123c009400f8002163400b800f002e)) (q (ReplayFast.packedGroup 1 0x7bc249801f0392163c0388008800b000c0038591001e03ec2bf800b00260054000858d000a116c2c083b3001a076c2be835b0cdd003e00580130002) (ReplayFast.packedGroup 0 0x2163400180150016001c2c8800f000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15267 : (runProg 6 (evenMask 217) (s15267,get4 s15267 0) p15267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h103 h107 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84) u93 93)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u56 := (R (R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84) u120 120)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7468 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u62 (R u29 Z1510 29) 62),Z2665,(R (R Z5127 u20 20) u84 84)⟩,⟨(R u7 Z341 7),Z1771,(R u126 Z3198 126),(R Z6100 u55 55)⟩,⟨(R u71 Z751 71),(R u7 Z1990 7),Z3642,Z6580⟩,⟨(R Z1127 u94 94),(R u126 Z2388 126),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84),(R Z6944 u80 80)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1606,(R (R Z2718 u84 84) u120 120),(R (R Z5165 u20 20) u84 84)⟩,⟨(R u65 Z427 65),Z1830,Z3326,Z6260⟩,⟨(R u65 Z853 65),(R (R Z2081 u103 103) u120 120),Z3775,(R Z6716 u80 80)⟩,⟨(R u71 Z1172 71),(R (R Z2475 u44 44) u64 64),(R (R Z4843 u12 12) u76 76),(R (R Z7074 u74 74) u80 80)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u65 Z1694 65),(R (R (R u57 Z2948 57) u59 59) u61 61),Z5615⟩,⟨(R u29 Z609 29),Z1863,Z3388,Z6368⟩,⟨(R Z943 u3 3),(R u108 Z2280 108),Z3835,Z6876⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2556 u117 117),Z4924,(R Z7153 u74 74)⟩⟩,⟨⟨(R u7 Z305 7),Z1749,(R u121 Z3048 121),Z5980⟩,⟨(R (R Z702 u80 80) u94 94),Z1937,Z3489,Z6464⟩,⟨Z1076,Z2348,Z3879,(R Z6899 u74 74)⟩,⟨Z1381,Z2613,(R (R Z5066 u20 20) u84 84),(R Z7359 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7481 u80 80),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1553,(R u56 Z2671 56),(R (R Z5133 u20 20) u84 84)⟩,⟨(R u71 Z361 71),(R (R (R Z1813 u67 67) u103 103) u107 107),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6168 u55 55) u74 74)⟩,⟨(R Z780 u12 12),(R u56 Z2036 56),Z3651,(R Z6628 u55 55)⟩,⟨(R u7 Z1135 7),(R u126 Z2394 126),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),Z6987⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7789,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1637,(R u126 Z2815 126),(R (R Z5176 u20 20) u84 84)⟩,⟨(R Z436 u74 74),(R Z1839 u44 44),Z3352,Z6284⟩,⟨(R u90 Z895 90),(R u121 Z2115 121),Z3782,(R Z6788 u80 80)⟩,⟨(R u56 Z1197 56),(R u108 Z2491 108),(R (R Z4876 u12 12) u76 76),(R (R Z7080 u74 74) u80 80)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u65 Z1701 65),(R u121 Z2957 121),Z5666⟩,⟨(R (R Z646 u69 69) u93 93),(R u53 Z1879 53),Z3424,(R Z6400 u55 55)⟩,⟨(R (R Z966 u67 67) u84 84),(R u108 (R (R Z2291 u76 76) u107 107) 108),Z3860,(R (R Z6886 u74 74) u80 80)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z2585 u54 54),Z4983,(R Z7173 u80 80)⟩⟩,⟨⟨(R u7 Z316 7),Z1754,(R (R (R Z3093 u28 28) u59 59) u64 64),Z5996⟩,⟨(R u7 Z710 7),Z1963,Z3505,Z6484⟩,⟨Z1081,(R u62 Z2358 62),Z3884,Z6912⟩,⟨(R u90 Z1421 90),Z2646,(R (R Z5089 u20 20) u84 84),(R Z7437 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7538 u55 55),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 Z1560 63),Z2680,(R (R Z5141 u20 20) u84 84)⟩,⟨(R u71 Z367 71),(R (R (R Z1817 u67 67) u103 103) u107 107),(R u126 Z3302 126),Z6200⟩,⟨(R u1 Z817 1),(R u56 Z2047 56),Z3689,Z6664⟩,⟨(R u7 Z1146 7),(R u63 (R u43 Z2407 43) 63),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),Z7028⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7801,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1656 u80 80) u94 94),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z5247⟩,⟨(R (R Z514 u3 3) u12 12),Z1850,Z3372,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u90 Z908 90),(R u121 Z2128 121),Z3805,Z6853⟩,⟨(R (R Z1230 u84 84) u120 120),(R u57 Z2509 57),(R (R Z4909 u20 20) u84 84),(R Z7123 u74 74)⟩⟩,⟨⟨(R Z269 u5 5),Z1724,(R u121 Z2961 121),Z5700⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R Z1920 u69 69) u103 103) u117 117),Z3430,Z6420⟩,⟨Z1023,Z2295,Z3866,(R Z6890 u74 74)⟩,⟨Z1341,Z2599,Z5005,Z7260⟩⟩,⟨⟨(R u71 Z330 71),Z1758,(R u108 Z3117 108),Z6024⟩,⟨(R u7 Z720 7),Z1972,Z3591,Z6508⟩,⟨Z1105,(R u62 Z2365 62),(R (R Z4736 u12 12) u76 76),Z6925⟩,⟨(R (R Z1445 u76 76) u84 84),Z2657,(R (R Z5095 u20 20) u84 84),(R (R Z7448 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7756 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1602 u93 93) u127 127),Z2700,(R (R Z5150 u20 20) u84 84)⟩,⟨(R u1 Z389 1),Z1822,Z3318,(R Z6236 u80 80)⟩,⟨(R u65 Z845 65),Z2071,Z3756,(R Z6708 u55 55)⟩,⟨(R u71 Z1165 71),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R Z4826 u12 12) u76 76),(R Z7060 u74 74)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z1666 1),(R u56 Z2897 56),Z5438⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z1856,Z3382,(R Z6340 u80 80)⟩,⟨(R (R Z938 u3 3) u20 20),(R u108 Z2173 108),Z3827,Z6858⟩,⟨Z1235,(R u121 Z2541 121),(R (R Z4915 u20 20) u84 84),(R Z7139 u74 74)⟩⟩,⟨⟨(R Z294 u69 69),Z1740,(R u62 (R u57 Z2966 57) 62),Z5855⟩,⟨Z657,Z1924,Z3469,Z6440⟩,⟨(R (R Z1072 u69 69) u117 117),Z2336,Z3875,(R Z6894 u74 74)⟩,⟨Z1372,(R Z2608 u122 122),(R (R Z5058 u20 20) u84 84),(R Z7298 u80 80)⟩⟩,⟨⟨(R u7 Z336 7),Z1762,(R u62 Z3193 62),Z6052⟩,⟨(R u71 Z745 71),Z1976,Z3614,(R Z6560 u28 28)⟩,⟨Z1118,(R u126 Z2380 126),(R (R Z4743 u12 12) u76 76),(R Z6938 u80 80)⟩,⟨(R (R u29 Z1470 29) u61 61),Z2661,(R (R Z5117 u20 20) u84 84),(R Z7456 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7469 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u62 Z1515 62),Z2666,(R (R Z5128 u20 20) u84 84)⟩,⟨(R u7 Z342 7),(R u43 Z1773 43),(R u126 Z3201 126),(R (R Z6112 u74 74) u80 80)⟩,⟨(R Z754 u80 80),(R u7 Z1992 7),Z3644,Z6584⟩,⟨(R Z1128 u94 94),(R u126 Z2390 126),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84),Z6971⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7777,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1614,(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),(R (R Z5166 u20 20) u84 84)⟩,⟨(R u65 Z428 65),Z1831,Z3335,Z6264⟩,⟨Z864,(R u57 (R u43 Z2086 43) 57),Z3776,(R Z6732 u74 74)⟩,⟨(R u71 Z1174 71),(R (R Z2477 u44 44) u64 64),(R (R Z4852 u12 12) u76 76),(R (R Z7075 u74 74) u80 80)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R u65 Z1695 65),(R u121 Z2954 121),Z5625⟩,⟨(R u29 Z615 29),(R u108 Z1864 108),Z3412,Z6376⟩,⟨Z958,(R u108 Z2282 108),Z3854,(R Z6883 u55 55)⟩,⟨(R u121 Z1276 121),Z2576,Z4925,(R Z7158 u74 74)⟩⟩,⟨⟨(R u7 Z306 7),Z1750,(R u121 Z3059 121),Z5984⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z1951,Z3498,Z6468⟩,⟨Z1077,(R u62 Z2351 62),Z3880,(R (R Z6900 u55 55) u74 74)⟩,⟨Z1384,Z2623,(R (R Z5067 u20 20) u84 84),Z7367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7482 u55 55) u80 80),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u29 Z1554 29),(R u56 Z2672 56),(R (R Z5136 u20 20) u84 84)⟩,⟨(R u71 Z363 71),(R (R Z1814 u67 67) u103 103),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z6176 u80 80)⟩,⟨(R Z783 u12 12),Z2041,Z3658,Z6644⟩,⟨(R u7 Z1137 7),Z2401,(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84),(R Z6998 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7790 u55 55),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1650,(R u126 Z2816 126),(R (R Z5178 u20 20) u84 84)⟩,⟨(R (R Z461 u12 12) u26 26),Z1845,Z3353,(R Z6292 u55 55)⟩,⟨Z897,(R u121 Z2117 121),Z3789,Z6848⟩,⟨(R Z1203 u20 20),(R u108 Z2497 108),(R (R Z4904 u20 20) u84 84),(R Z7119 u74 74)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u65 Z1703 65),(R u121 Z2958 121),Z5680⟩,⟨(R Z647 u69 69),(R u53 Z1885 53),Z3425,Z6404⟩,⟨(R (R Z967 u67 67) u84 84),(R u108 (R (R Z2292 u76 76) u107 107) 108),Z3861,(R Z6887 u74 74)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z2586 u54 54),Z4991,Z7179⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1755,(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),Z6004⟩,⟨(R u7 Z713 7),Z1966,Z3528,Z6488⟩,⟨Z1087,(R u62 Z2360 62),Z3885,Z6921⟩,⟨(R u90 Z1424 90),Z2649,(R (R Z5090 u20 20) u84 84),(R Z7438 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7604 u55 55),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u63 (R u29 Z1566 29) 63),(R u56 Z2683 56),(R (R Z5142 u20 20) u84 84)⟩,⟨(R u71 Z370 71),Z1818,(R u126 Z3303 126),Z6212⟩,⟨(R u1 Z823 1),Z2052,Z3696,(R Z6672 u55 55)⟩,⟨(R u71 Z1158 71),(R u63 (R u43 Z2413 43) 63),(R (R Z4801 u12 12) u76 76),(R (R Z7053 u74 74) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7810,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1658 u80 80) u94 94),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z5250⟩,⟨(R (R Z540 u67 67) u76 76),(R u108 Z1852 108),Z3373,(R Z6316 u80 80)⟩,⟨(R u90 Z910 90),Z2136,Z3806,Z6854⟩,⟨(R (R Z1231 u84 84) u120 120),(R u57 (R u53 Z2512 53) 57),(R (R Z4910 u20 20) u84 84),(R (R Z7127 u55 55) u74 74)⟩⟩,⟨⟨(R Z270 u5 5),Z1726,(R u121 Z2962 121),Z5710⟩,⟨Z652,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3441,Z6424⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2310,Z3868,(R (R Z6891 u28 28) u74 74)⟩,⟨Z1358,Z2602,Z5010,Z7266⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1759,(R Z3119 u122 122),(R Z6028 u55 55)⟩,⟨(R u7 Z722 7),Z1973,Z3594,Z6516⟩,⟨Z1108,(R u62 Z2367 62),(R (R Z4739 u12 12) u76 76),Z6927⟩,⟨(R u29 Z1449 29),Z2658,(R (R Z5096 u20 20) u84 84),(R (R Z7450 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z7767 u28 28) u55 55),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1603 u93 93) u127 127),Z2706,(R (R Z5151 u20 20) u84 84)⟩,⟨(R u1 Z392 1),Z1824,Z3320,Z6244⟩,⟨(R u65 Z847 65),(R (R Z2077 u103 103) u120 120),Z3760,(R Z6712 u55 55)⟩,⟨(R u71 Z1167 71),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R Z4838 u12 12) u76 76),(R Z7061 u74 74)⟩⟩,⟨⟨⟨Z141,(R Z7832 u55 55),Z141,Z141⟩,(R u1 Z1672 1),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),Z5467⟩,⟨(R (R Z545 u67 67) u107 107),(R u108 Z1859 108),Z3384,(R (R Z6348 u55 55) u80 80)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2187 u74 74) u122 122),Z3829,Z6861⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u121 Z2542 121),(R (R Z4916 u20 20) u84 84),(R Z7140 u74 74)⟩⟩,⟨⟨(R Z295 u69 69),Z1741,(R u62 (R u57 Z2970 57) 62),(R Z5960 u74 74)⟩,⟨Z663,Z1925,Z3471,(R Z6448 u55 55)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z2342,Z3876,(R Z6895 u74 74)⟩,⟨Z1373,(R Z2610 u122 122),(R (R Z5061 u20 20) u84 84),(R Z7299 u80 80)⟩⟩,⟨⟨(R u7 Z338 7),Z1764,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z6056⟩,⟨(R u71 Z746 71),(R u7 Z1981 7),Z3619,(R (R Z6568 u28 28) u55 55)⟩,⟨Z1121,(R u126 Z2382 126),(R (R Z4745 u12 12) u76 76),(R Z6939 u80 80)⟩,⟨(R (R u29 Z1472 29) u61 61),Z2662,(R (R Z5119 u20 20) u84 84),(R Z7458 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7474 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u62 Z1516 62),(R u56 Z2667 56),(R (R Z5130 u20 20) u84 84)⟩,⟨(R u7 Z343 7),(R Z1788 u3 3),(R u126 Z3202 126),(R Z6120 u74 74)⟩,⟨Z774,(R u7 Z1995 7),Z3645,Z6592⟩,⟨Z1129,(R u126 Z2391 126),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84),Z6983⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7780,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1628 u28 28) u64 64),(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),(R (R Z5172 u20 20) u84 84)⟩,⟨(R u65 Z430 65),Z1834,Z3341,Z6268⟩,⟨(R (R Z885 u20 20) u26 26),(R u57 Z2089 57),Z3778,(R (R Z6733 u74 74) u80 80)⟩,⟨(R u71 Z1175 71),(R (R Z2480 u44 44) u64 64),(R (R Z4860 u12 12) u76 76),(R (R Z7076 u74 74) u80 80)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u65 Z1698 65),(R u121 Z2955 121),Z5641⟩,⟨(R u29 Z618 29),Z1867,Z3413,Z6380⟩,⟨Z961,(R u108 Z2285 108),Z3858,(R Z6884 u74 74)⟩,⟨(R u121 Z1277 121),(R Z2581 u54 54),Z4953,(R Z7164 u74 74)⟩⟩,⟨⟨(R u7 Z314 7),Z1752,Z3071,Z5988⟩,⟨Z705,Z1954,Z3501,Z6472⟩,⟨Z1078,(R u62 Z2354 62),Z3881,Z6909⟩,⟨Z1390,(R (R Z2634 u55 55) u59 59),(R (R Z5068 u20 20) u84 84),(R Z7429 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7531,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u29 Z1555 29),(R u56 Z2677 56),(R (R Z5138 u20 20) u84 84)⟩,⟨(R u71 Z364 71),(R (R Z1815 u67 67) u107 107),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z6188⟩,⟨Z811,(R u56 Z2042 56),Z3661,(R Z6652 u55 55)⟩,⟨(R u7 Z1141 7),(R u43 Z2402 43),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),Z7004⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7796 u55 55),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1654 u94 94),(R u126 Z2818 126),(R (R Z5181 u20 20) u84 84)⟩,⟨Z493,(R u108 Z1846 108),Z3355,(R Z6304 u80 80)⟩,⟨(R u90 Z899 90),(R u121 Z2119 121),Z3801,Z6849⟩,⟨Z1210,(R Z2504 u80 80),(R (R Z4906 u20 20) u84 84),(R Z7120 u74 74)⟩⟩,⟨⟨Z247,Z1712,(R u121 Z2959 121),Z5693⟩,⟨(R (R Z649 u69 69) u93 93),(R Z1893 u5 5),Z3427,Z6408⟩,⟨(R (R Z968 u67 67) u84 84),(R u108 (R (R Z2293 u76 76) u107 107) 108),Z3862,(R Z6888 u74 74)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2593,Z4995,(R Z7193 u80 80)⟩⟩,⟨⟨(R u71 Z320 71),Z1756,(R u108 Z3107 108),Z6008⟩,⟨(R u7 Z716 7),Z1969,Z3545,(R Z6492 u55 55)⟩,⟨(R Z1101 u54 54),(R u62 Z2362 62),Z3886,Z6923⟩,⟨Z1427,Z2652,(R (R Z5092 u20 20) u84 84),(R Z7439 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7659 u55 55),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1600 u93 93),Z2694,(R (R Z5146 u20 20) u84 84)⟩,⟨(R Z386 u80 80),Z1819,(R u126 Z3306 126),Z6224⟩,⟨(R u65 Z840 65),Z2067,Z3708,(R Z6688 u55 55)⟩,⟨(R u71 Z1161 71),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R Z4803 u12 12) u76 76),(R Z7057 u74 74)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7817 u55 55),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1659,(R (R (R Z2876 u103 103) u120 120) u127 127),Z5431⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u108 Z1853 108),Z3375,(R Z6324 u80 80)⟩,⟨(R Z913 u84 84),(R Z2157 u44 44),Z3823,(R Z6855 u55 55)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u57 (R u53 Z2518 53) 57),(R (R Z4911 u20 20) u84 84),(R Z7137 u74 74)⟩⟩,⟨⟨Z287,Z1729,(R u121 Z2963 121),Z5715⟩,⟨Z653,(R (R Z1922 u69 69) u117 117),Z3443,Z6428⟩,⟨(R u29 Z1034 29),Z2332,Z3873,(R Z6892 u74 74)⟩,⟨Z1368,Z2605,Z5014,Z7267⟩⟩,⟨⟨Z334,Z1760,(R u126 (R u121 Z3156 121) 126),(R Z6032 u74 74)⟩,⟨(R u7 Z725 7),Z1974,Z3596,(R Z6532 u55 55)⟩,⟨Z1114,(R u62 Z2368 62),(R (R Z4740 u12 12) u76 76),(R Z6935 u80 80)⟩,⟨(R u29 Z1461 29),Z2659,(R (R Z5115 u20 20) u84 84),(R Z7453 u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7769,Z35,Z35⟩,(R Z1604 u127 127),(R (R Z2715 u84 84) u120 120),(R (R Z5152 u20 20) u84 84)⟩,⟨(R u1 Z398 1),Z1825,Z3321,Z6248⟩,⟨(R u65 Z849 65),(R (R Z2079 u103 103) u120 120),Z3762,(R Z6713 u74 74)⟩,⟨(R u71 Z1169 71),Z2454,(R (R Z4841 u12 12) u76 76),(R Z7063 u74 74)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u65 Z1689 65),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),Z5488⟩,⟨Z599,(R u108 Z1861 108),Z3385,Z6352⟩,⟨(R (R Z941 u3 3) u20 20),(R u43 Z2207 43),Z3830,Z6864⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2547 121),(R (R Z4919 u20 20) u84 84),(R Z7142 u74 74)⟩⟩,⟨⟨(R Z296 u69 69),Z1743,(R u62 (R u57 Z2971 57) 62),Z5964⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z1928,Z3472,Z6452⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z2344,Z3877,(R Z6896 u74 74)⟩,⟨Z1375,(R Z2611 u122 122),(R (R Z5062 u20 20) u84 84),(R Z7300 u80 80)⟩⟩,⟨⟨(R u7 Z339 7),Z1765,(R u126 Z3195 126),Z6060⟩,⟨(R u71 Z748 71),(R u7 Z1984 7),Z3620,Z6572⟩,⟨(R Z1124 u94 94),(R u126 Z2384 126),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R Z6940 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z2663,(R (R Z5120 u20 20) u84 84),(R Z7462 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7477 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u62 Z1520 62),Z2669,(R (R Z5132 u20 20) u84 84)⟩,⟨(R u7 Z344 7),Z1794,(R u126 Z3207 126),(R Z6136 u74 74)⟩,⟨(R Z779 u12 12),Z2030,Z3649,(R Z6600 u55 55)⟩,⟨(R u7 Z1132 7),(R u126 Z2393 126),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),Z6984⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7781 u55 55),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1629 u28 28) u64 64),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5173 u20 20) u84 84)⟩,⟨(R u65 Z431 65),Z1837,Z3351,Z6272⟩,⟨(R Z887 u20 20),(R u57 (R u43 Z2095 43) 57),Z3780,(R Z6764 u80 80)⟩,⟨Z1182,(R u108 Z2485 108),(R (R Z4862 u12 12) u76 76),(R (R Z7077 u74 74) u80 80)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u65 Z1700 65),(R u121 Z2956 121),Z5656⟩,⟨(R Z621 u5 5),Z1871,Z3422,Z6392⟩,⟨(R (R Z964 u67 67) u84 84),(R u108 (R (R Z2290 u76 76) u107 107) 108),Z3859,(R Z6885 u74 74)⟩,⟨(R u90 Z1316 90),(R Z2582 u54 54),Z4979,(R (R Z7166 u55 55) u74 74)⟩⟩,⟨⟨(R u7 Z315 7),Z1753,(R (R (R Z3092 u44 44) u59 59) u64 64),(R Z5992 u28 28)⟩,⟨(R u7 Z707 7),Z1957,Z3503,Z6476⟩,⟨Z1079,(R u62 Z2356 62),Z3882,Z6911⟩,⟨Z1393,Z2645,(R (R Z5071 u20 20) u84 84),(R Z7436 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7534,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u63 (R u29 Z1557 29) 63),(R u56 Z2678 56),(R (R Z5140 u20 20) u84 84)⟩,⟨(R u71 Z366 71),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6192⟩,⟨(R u1 Z814 1),(R u56 Z2044 56),Z3663,Z6656⟩,⟨(R u7 Z1143 7),(R u63 Z2404 63),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),Z7007⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7798,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1655 u80 80) u94 94),(R (R Z2821 u117 117) u120 120),Z5235⟩,⟨(R u43 Z509 43),(R u108 Z1849 108),Z3357,(R Z6308 u80 80)⟩,⟨(R u90 Z907 90),(R u121 Z2126 121),Z3803,Z6851⟩,⟨Z1222,Z2507,(R (R Z4908 u20 20) u84 84),(R Z7122 u74 74)⟩⟩,⟨⟨(R Z268 u5 5),Z1723,(R u121 Z2960 121),Z5696⟩,⟨(R (R Z650 u69 69) u93 93),(R (R Z1919 u69 69) u103 103),Z3428,Z6416⟩,⟨(R Z969 u67 67),(R u108 (R Z2294 u76 76) 108),Z3863,(R Z6889 u74 74)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z2596,Z5002,Z7257⟩⟩,⟨⟨(R u71 Z321 71),Z1757,(R u108 Z3116 108),Z6020⟩,⟨(R u7 Z719 7),Z1971,Z3589,Z6500⟩,⟨Z1103,(R u62 Z2364 62),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),Z6924⟩,⟨(R u90 Z1433 90),Z2655,(R (R Z5094 u20 20) u84 84),(R Z7442 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7704 u55 55),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1601 u93 93) u127 127),Z2695,(R (R Z5149 u20 20) u84 84)⟩,⟨Z387,Z1821,Z3317,(R Z6232 u55 55)⟩,⟨(R u65 Z843 65),Z2069,Z3713,(R Z6705 u55 55)⟩,⟨(R u71 Z1163 71),(R (R Z2451 u103 103) u127 127),(R (R Z4807 u12 12) u76 76),(R Z7059 u74 74)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7822 u55 55),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z1663 1),(R (R (R Z2877 u103 103) u117 117) u127 127),Z5435⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z1854,Z3380,(R Z6328 u80 80)⟩,⟨Z917,(R u108 Z2164 108),Z3826,Z6856⟩,⟨(R (R Z1234 u84 84) u120 120),(R u121 Z2535 121),(R (R Z4914 u20 20) u84 84),(R Z7138 u74 74)⟩⟩,⟨⟨Z293,Z1735,(R (R u121 Z2964 121) u122 122),Z5777⟩,⟨Z654,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3445,Z6432⟩,⟨(R (R Z1070 u69 69) u93 93),Z2334,Z3874,(R Z6893 u74 74)⟩,⟨Z1369,(R Z2607 u122 122),Z5019,Z7278⟩⟩,⟨⟨(R u7 Z335 7),Z1761,(R u62 Z3190 62),(R Z6044 u80 80)⟩,⟨(R u71 Z742 71),Z1975,Z3613,(R Z6548 u28 28)⟩,⟨Z1115,(R u126 Z2377 126),(R (R Z4741 u12 12) u76 76),(R Z6937 u80 80)⟩,⟨(R (R u29 Z1469 29) u61 61),Z2660,(R (R Z5116 u20 20) u84 84),(R Z7455 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7771,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1605 u93 93) u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z5155 u20 20) u84 84)⟩,⟨(R u65 Z424 65),Z1828,Z3322,Z6252⟩,⟨(R u65 Z851 65),(R (R Z2080 u103 103) u120 120),Z3763,Z6715⟩,⟨(R u71 Z1171 71),Z2463,(R (R Z4842 u12 12) u76 76),(R (R Z7073 u74 74) u80 80)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u65 Z1692 65),(R u57 Z2945 57),Z5606⟩,⟨(R u29 Z605 29),(R u108 Z1862 108),Z3386,Z6360⟩,⟨(R (R Z942 u3 3) u20 20),(R u108 Z2279 108),Z3833,Z6867⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z2548 121),Z4922,(R Z7143 u74 74)⟩⟩,⟨⟨(R Z298 u69 69),Z1746,(R u121 Z3046 121),(R Z5972 u80 80)⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z1931,Z3488,Z6460⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z2346,Z3878,(R Z6898 u74 74)⟩,⟨Z1376,(R Z2612 u122 122),(R (R Z5063 u20 20) u84 84),(R Z7302 u80 80)⟩⟩,⟨⟨(R u7 Z340 7),(R u43 Z1770 43),(R u126 Z3197 126),Z6068⟩,⟨(R u71 Z749 71),(R u7 Z1986 7),Z3633,Z6576⟩,⟨(R Z1126 u94 94),(R u126 Z2386 126),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R Z6941 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z2664,(R (R Z5121 u20 20) u84 84),(R Z7463 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15267 ok15267)
