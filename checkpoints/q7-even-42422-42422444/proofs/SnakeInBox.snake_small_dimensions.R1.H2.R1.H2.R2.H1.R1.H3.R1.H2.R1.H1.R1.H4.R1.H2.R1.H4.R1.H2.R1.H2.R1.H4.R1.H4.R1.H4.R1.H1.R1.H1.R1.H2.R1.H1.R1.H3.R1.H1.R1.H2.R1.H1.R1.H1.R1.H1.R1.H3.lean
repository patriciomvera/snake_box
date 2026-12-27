import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s13583 : Store4 := (node (node (node (node (node (lf 1204357) (lf 184724396539976) (lf 3391829) (lf 8855473099850629562452)) (node (lf 118757323341960) (lf 794717) (lf 7896026204447548293148) (lf 138002266718256)) (node (lf 1466419) (lf 66528037642341) (lf 116559775957036) (lf 1466419)) (node (lf 117111747289283) (lf 1728691) (lf 8486457142587358347328) (lf 117111747289283))) (node (node (lf 109960827576452) (lf 990910679573217428) (lf 3285391) (lf 131956428636256)) (node (lf 120956816408724) (lf 1008927826794610844) (lf 109961632350236) (lf 8560181037701221892104)) (node (lf 9076626847213796245654) (lf 1117024664621465800) (lf 9150485880549023481910) (lf 9076626847213796245654)) (node (lf 1630279) (lf 1693419988264583256) (lf 126456722931776) (lf 1630279))) (node (node (lf 11879456905) (lf 9076798002144061472918) (lf 3416479) (lf 137998776762390)) (node (lf 15235113123) (lf 140752589668568) (lf 123155772080156) (lf 130855440842862)) (node (lf 4094009373) (lf 16175177901) (lf 8265105215404137693238) (lf 4094009373)) (node (lf 5973286981) (lf 17249018081) (lf 9150611991234194735176) (lf 5973286981))) (node (node (lf 14295408773) (lf 136904298930391) (lf 1867876) (lf 138004682457198)) (node (lf 1400994) (lf 127558718603460) (lf 7527136367765052981292) (lf 8560262132181328658494)) (node (lf 13356277955) (lf 1153054011731837104) (lf 7896107289032050409536) (lf 13356277955)) (node (lf 112713566560397) (lf 3522845) (lf 123158993305676) (lf 112713566560397)))) (node (node (node (lf 1597587) (lf 712787) (lf 3359067) (lf 8855446079352376918102)) (node (lf 86871888846994) (lf 6510321749) (lf 100066027552796) (lf 138003206455384)) (node (lf 1466515) (lf 8121032805) (lf 126455380754476) (lf 1466515)) (node (lf 125907840344261) (lf 958549) (lf 8265105220901695832128) (lf 125907840344261))) (node (node (lf 112711552835717) (lf 1761367) (lf 3391859) (lf 126459138850916)) (node (lf 12819095707) (lf 123710025162911) (lf 8855355975473992138780) (lf 12349292684)) (node (lf 16711622839) (lf 1941613) (lf 8265060179407863906358) (lf 16711622839)) (node (lf 127007083520195) (lf 893021) (lf 112163608428616) (lf 127007083520195))) (node (node (lf 14161207443) (lf 48934106603593) (lf 3539325) (lf 1130494776001740822)) (node (lf 12215181474) (lf 15504023779) (lf 126454307012636) (lf 107764488814660)) (node (lf 12886466718) (lf 1957999) (lf 8412724203990356328502) (lf 12886466718)) (node (lf 5973286921) (lf 17248821441) (lf 131954818023496) (lf 5973286921))) (node (node (lf 14295408773) (lf 123709622493385) (lf 6715389547731715719196) (lf 138001460477988)) (node (lf 129753983303820) (lf 61029808136231) (lf 8412580083304722071596) (lf 129753983303820)) (node (lf 13624729795) (lf 811091) (lf 9150485886046581620800) (lf 13624729795)) (node (lf 1062962225558880396) (lf 3359035) (lf 131955086458956) (lf 1062962225558880396)))) (node (node (node (lf 10000343173) (lf 51132995625029) (lf 3514795) (lf 125358687682646)) (node (lf 1286173) (lf 6241820701) (lf 7896071240443822080028) (lf 101164196855816)) (node (lf 1458324) (lf 8121032777) (lf 7896071254737473241142) (lf 1458324)) (node (lf 125908377247941) (lf 7986798679) (lf 117660629778496) (lf 125908377247941))) (node (node (lf 918828891648401540) (lf 103367511405016791359471638) (lf 3424633) (lf 9150666050922397696102)) (node (lf 14966841503) (lf 122609909481630) (lf 8412670146501176623132) (lf 13557137440)) (node (lf 172627486801970) (lf 892973) (lf 112162400469046) (lf 172627486801970)) (node (lf 963883583378350274) (lf 2105595) (lf 9150539933640156676168) (lf 963883583378350274))) (node (node (lf 1220755) (lf 66526426882121) (lf 1409068) (lf 16845586468)) (node (lf 7046750245) (lf 15504007331) (lf 7527091331768779194412) (lf 127555697704996)) (node (lf 1441187619047702576) (lf 7584194609) (lf 123157516910646) (lf 1441187619047702576)) (node (lf 1044945627757707400) (lf 3178761) (lf 8486457149184428113996) (lf 1044945627757707400))) (node (node (lf 963870386419851410) (lf 15101272265) (lf 8412490002516081475612) (lf 138002266636326)) (node (lf 62126769446957) (lf 9076843046387410583718) (lf 7527172396562072010796) (lf 62126769446957)) (node (lf 15235375299) (lf 2023651) (lf 8265060184905422045248) (lf 15235375299)) (node (lf 16040714443) (lf 3375425) (lf 9150548947436481200212) (lf 16040714443)))) (node (node (node (lf 13221666949) (lf 102762974726246480931749908) (lf 3457383) (lf 8855464099248444571744)) (node (lf 10478164998020239958036) (lf 15101304989) (lf 8855301932278463594524) (lf 8560145008904202862600)) (node (lf 34638307581975) (lf 136905372803303) (lf 7896107283534492270646) (lf 34638307581975)) (node (lf 8412670172896167502018) (lf 16577781975) (lf 9150593972437638709312) (lf 8412670172896167502018))) (node (node (lf 1695903) (lf 9076798002144061571270) (lf 3539321) (lf 137999045165064)) (node (lf 158336117375009) (lf 6510338081) (lf 116558702215196) (lf 122057200336990)) (node (lf 499757) (lf 7315693613) (lf 8486457137089800208438) (lf 499757)) (node (lf 4899528773) (lf 2105565) (lf 117661166649416) (lf 4899528773))) (node (node (lf 14295408787) (lf 66526963769417) (lf 1736788) (lf 16845832346)) (node (lf 7046733833) (lf 128108474425541) (lf 8486322023603420708908) (lf 1044936280431722544)) (node (lf 106115624272048) (lf 141303419363505) (lf 126456051843126) (lf 106115624272048)) (node (lf 113263389532354) (lf 3227927) (lf 9150548943038434689100) (lf 113263389532354))) (node (node (lf 12416360585) (lf 190221820592210) (lf 7084369465202851627036) (lf 138003608846430)) (node (lf 132504104607889) (lf 66528037642343) (lf 8412634126500250615852) (lf 132504104607889)) (node (lf 55530505183301) (lf 2056403) (lf 112163071557696) (lf 55530505183301)) (node (lf 6510190665) (lf 3547567) (lf 9150593983432754987092) (lf 6510190665))))) (node (node (node (node (lf 1335429) (lf 1728595) (lf 3424597) (lf 126458065109076)) (node (lf 118759605059720) (lf 761941) (lf 8264961085922410414108) (lf 16845979832)) (node (lf 450611) (lf 62129454227529) (lf 123156845821996) (lf 450611)) (node (lf 125907840311491) (lf 1126035161941164210) (lf 8855392024062220468288) (lf 125907840311491))) (node (node (lf 95118293082253) (lf 972894631594852500) (lf 3457393) (lf 136354475212896)) (node (lf 120956816408716) (lf 1826911) (lf 7822338307344378200092) (lf 8560262102494514708488)) (node (lf 9076653868811560468630) (lf 1117024664621449416) (lf 109963377180726) (lf 9076653868811560468630)) (node (lf 56630687899719) (lf 1693419988130267224) (lf 136352327729216) (lf 56630687899719))) (node (node (lf 10134659219) (lf 9076798001593970114710) (lf 3441021) (lf 16845586572)) (node (lf 6778363941) (lf 140752589652184) (lf 8855464061865049227292) (lf 1044953870201847896)) (node (lf 1564735) (lf 15906676941) (lf 8486466144289054965814) (lf 1564735)) (node (lf 7047028805) (lf 17249018049) (lf 125357748158536) (lf 7047028805))) (node (node (lf 1745045) (lf 15101272279) (lf 1884262) (lf 16844619808)) (node (lf 1351139265865973805) (lf 129757741859012) (lf 7822284272944942678060) (lf 8560181070686570725444)) (node (lf 13624713411) (lf 1153054011597586608) (lf 8265042170506912530496) (lf 13624713411)) (node (lf 130305886822541) (lf 3244321) (lf 8855464088253328293964) (lf 130305886822541)))) (node (node (node (lf 1597603) (lf 14430150867) (lf 3391835) (lf 9150593984532266614870)) (node (lf 10604478619) (lf 6510321741) (lf 7379562406379015110684) (lf 138003609108574)) (node (lf 12416606357) (lf 7047258185) (lf 136350985551916) (lf 12416606357)) (node (lf 125908377215173) (lf 8121147495) (lf 8412679173491640680512) (lf 125908377215173))) (node (node (lf 112711552966797) (lf 52232775720983) (lf 3252619) (lf 9150666049822886068324)) (node (lf 14966579355) (lf 123160269340878) (lf 9150503880653881835548) (lf 104463940550718)) (node (lf 1581241) (lf 925805) (lf 8412634131997808754742) (lf 1581241)) (node (lf 127008023060679) (lf 892989) (lf 7896161336625625464904) (lf 127008023060679))) (node (node (lf 12013756563) (lf 66526426882133) (lf 3383707) (lf 138000119021590)) (node (lf 15436406946) (lf 15369789635) (lf 136349911810076) (lf 1044939577490210878)) (node (lf 12819284126) (lf 7584211047) (lf 8486511180285328752694) (lf 12819284126)) (node (lf 7047028745) (lf 1157561459784024256) (lf 136352864600136) (lf 7047028745))) (node (node (lf 18656706583) (lf 15101272277) (lf 7084324429206577840156) (lf 138003608223780)) (node (lf 129754184654988) (lf 108203214782563847118798886) (lf 8486367059599694495788) (lf 129754184654988)) (node (lf 14161600707) (lf 679987) (lf 109964048269376) (lf 14161600707)) (node (lf 1062970472097415308) (lf 3391803) (lf 136353133035596) (lf 1062970472097415308)))) (node (node (node (lf 13221568645) (lf 102762974726248130400632900) (lf 3391845) (lf 8855473100950141190230)) (node (lf 10478164998020239958036) (lf 6241755165) (lf 8265006121918684200988) (lf 828753600028393480)) (node (lf 1507476) (lf 132506789404901) (lf 105565330604086) (lf 1507476)) (node (lf 117111747289221) (lf 7986798647) (lf 8412724209487914467392) (lf 117111747289221))) (node (node (lf 918828892453707908) (lf 119311441748167) (lf 3449251) (lf 131956831289446)) (node (lf 53330676293661) (lf 1843297) (lf 8486457122796149047324) (lf 101166210973734)) (node (lf 172627486801970) (lf 7584194661) (lf 7896161326730020814902) (lf 172627486801970)) (node (lf 1035941177416278210) (lf 2056429) (lf 116561655005256) (lf 1035941177416278210))) (node (node (lf 14295408787) (lf 53332287332425) (lf 1490998) (lf 137999850618918)) (node (lf 3288653833) (lf 59930162520133) (lf 7822239236948668891180) (lf 828759099599880230)) (node (lf 1441187619047702560) (lf 13577312605488510992432) (lf 8855464076158700388406) (lf 1441187619047702560)) (node (lf 1044953874296258696) (lf 3227913) (lf 8855392030659290234956) (lf 1044953874296258696))) (node (node (lf 12416376981) (lf 16711950553) (lf 8486276978811053899804) (lf 138001461362750)) (node (lf 106114751766673) (lf 9076870067985174806694) (lf 109962706092076) (lf 106114751766673)) (node (lf 8338874188302428700867) (lf 2023635) (lf 8412634137495366893632) (lf 8338874188302428700867)) (node (lf 14966972615) (lf 3408193) (lf 8412724220483030745172) (lf 14966972615)))) (node (node (node (lf 882786900221427845) (lf 102762974726248130400518164) (lf 3359083) (lf 125359358771296)) (node (lf 86322065875085) (lf 14832804045) (lf 105563585773596) (lf 7305793433487435923464)) (node (lf 105015777091751) (lf 136905372803301) (lf 8265042165009354391606) (lf 105015777091751)) (node (lf 7822338331541218279556) (lf 2039929) (lf 123158187999296) (lf 7822338331541218279556))) (node (node (lf 13825720464) (lf 8191327264458147414166) (lf 3187075) (lf 138000118906888)) (node (lf 11476983971) (lf 123709958095064) (lf 8412724189696705167388) (lf 1044939576550686782)) (node (lf 499741) (lf 7315497005) (lf 8855392018564662329398) (lf 499741)) (node (lf 7047028807) (lf 1941725) (lf 9150593976835685220424) (lf 7047028807))) (node (node (lf 1286293) (lf 119311441764553) (lf 123159664394326) (lf 138001461231678)) (node (lf 7046832137) (lf 130307766132933) (lf 8855256905078282829868) (lf 8560262124484747264048)) (node (lf 140750441922744) (lf 132507057856689) (lf 131953610063926) (lf 140750441922744)) (node (lf 13826097355) (lf 3277079) (lf 8412724216084984234060) (lf 13826097355))) (node (node (lf 14563844233) (lf 190221820592210) (lf 7379517370382741323804) (lf 138004682588270)) (node (lf 105564995944592) (lf 7584161895) (lf 8855355984270085161004) (lf 105564995944592)) (node (lf 55531042054213) (lf 2056371) (lf 7896161332227578953792) (lf 55531042054213)) (node (lf 7583932489) (lf 3260743) (lf 123159530176596) (lf 7583932489))))) (node (node (node (node (lf 1597573) (lf 5839167571) (lf 3490133) (lf 131955623329876)) (node (lf 118759605043336) (lf 761933) (lf 8412535038512355262492) (lf 138003206307928)) (node (lf 1499315) (lf 7584161893) (lf 125355869110316) (lf 1499315)) (node (lf 125908377182403) (lf 991349) (lf 9150539929242110165056) (lf 125908377182403))) (node (node (lf 95118293049477) (lf 990909030104334484) (lf 3482023) (lf 8855473108646722584676)) (node (lf 120956816359564) (lf 6510338135) (lf 8265060165114212745244) (lf 84672462815254)) (node (lf 12953526455) (lf 199018987487330) (lf 7822338321638029361206) (lf 12953526455)) (node (lf 1468229559387750471) (lf 1153058410315186360) (lf 7822338331533634011208) (lf 1468229559387750471))) (node (node (lf 10403094675) (lf 1777753) (lf 3473789) (lf 16845717644)) (node (lf 1368103) (lf 827491) (lf 125354795368476) (lf 8560145016600784257046)) (node (lf 4362592311) (lf 15906676909) (lf 8855401025763917086774) (lf 4362592311)) (node (lf 4899512329) (lf 17248952545) (lf 126457259802696) (lf 4899512329))) (node (node (lf 10537312389) (lf 14564384969) (lf 1966192) (lf 16845717536)) (node (lf 97318390292621) (lf 129757943210180) (lf 7896071249239915102252) (lf 8560262135479863541828)) (node (lf 14161584323) (lf 974947) (lf 8412616123096857378880) (lf 14161584323)) (node (lf 1062970472097464516) (lf 3277089) (lf 125358016593996) (lf 1062970472097464516)))) (node (node (node (lf 106663500726404) (lf 14295916739) (lf 3490139) (lf 123159664394326)) (node (lf 10470252690) (lf 6510321693) (lf 7527136358968959959068) (lf 84671791693832)) (node (lf 1507506) (lf 8121098345) (lf 7379562420672666271798) (lf 1507506)) (node (lf 117111478853765) (lf 8121147479) (lf 8486466149786613104704) (lf 117111478853765))) (node (node (lf 774704907479523460) (lf 52232641372183) (lf 3375481) (lf 131956697071716)) (node (lf 12819095703) (lf 123160269340830) (lf 112160655638556) (lf 108861987061830)) (node (lf 16711688377) (lf 893029) (lf 8486421108292781178934) (lf 16711688377)) (node (lf 127008023044291) (lf 761917) (lf 8265096218100487585864) (lf 127008023044291))) (node (node (lf 14161240211) (lf 53332287348809) (lf 1277980) (lf 1130500273559961622)) (node (lf 126456052375714) (lf 15369789603) (lf 7084369473998944649260) (lf 1044939574134423584)) (node (lf 1581121) (lf 16108085454) (lf 8855446061760190873654) (lf 1581121)) (node (lf 119310502125765) (lf 3482023) (lf 8265096220299510841420) (lf 119310502125765))) (node (node (lf 18656968727) (lf 14564368585) (lf 7379472334386467536924) (lf 138000119152678)) (node (lf 4362477613) (lf 108203214755541699262988326) (lf 8855301941074556616748) (lf 4362477613)) (node (lf 15235342531) (lf 13651122103079349665842) (lf 7822338327135587500096) (lf 15235342531)) (node (lf 13893198023) (lf 3506491) (lf 8265105231896812109908) (lf 13893198023)))) (node (node (node (lf 10000375941) (lf 102762974726248130400632852) (lf 3424613) (lf 131955757547606)) (node (lf 1279072875734892573) (lf 15101305045) (lf 8412580074508629049372) (lf 828759097586614280)) (node (lf 1499191) (lf 136904835916005) (lf 7527172402059630149686) (lf 1499191)) (node (lf 125907840311429) (lf 16712130791) (lf 8486511185782886891584) (lf 125907840311429))) (node (node (lf 1302673) (lf 122610110881991) (lf 3473785) (lf 136355548954736)) (node (lf 158333969637404) (lf 6510338137) (lf 8855392004271011168284) (lf 111061815623718)) (node (lf 21072674866) (lf 7584194637) (lf 8265096208204882935862) (lf 21072674866)) (node (lf 1035945575462789314) (lf 2056413) (lf 8265105225299742343240) (lf 1035945575462789314))) (node (node (lf 10537312403) (lf 66526963769429) (lf 1572928) (lf 16845717658)) (node (lf 7046832167) (lf 107598678076773038304280644) (lf 7896026213243641315372) (lf 1044936279760633894)) (node (lf 1441187618913386528) (lf 141303419363561) (lf 125356540198966) (lf 1441187618913386528)) (node (lf 1044953874296242312) (lf 3260681) (lf 9150539935839179931724) (lf 1044953874296242312))) (node (node (lf 14563860629) (lf 16711885001) (lf 8855211860285916020764) (lf 138001998233670)) (node (lf 132504104607917) (lf 1908841) (lf 7822338316140471222316) (lf 132504104607917)) (node (lf 1613893) (lf 2023603) (lf 8486421113790339317824) (lf 1613893)) (node (lf 16040845519) (lf 3440961) (lf 8486511196778003169364) (lf 16040845519)))) (node (node (node (lf 17717329929) (lf 121510330671253) (lf 3391851) (lf 8855473106447699329120)) (node (lf 121506572181645) (lf 14832803997) (lf 7822320292945868685340) (lf 7969876220142187741192)) (node (lf 105015642841255) (lf 132506789388489) (lf 8412616117599299239990) (lf 105015642841255)) (node (lf 8412634141899923931268) (lf 13872496543863466164312) (lf 125357211287616) (lf 8412634141899923931268))) (node (node (lf 9731940489) (lf 9076798002144061571222) (lf 3375485) (lf 138001058430984)) (node (lf 12013854883) (lf 1153045214564942040) (lf 8486511165991677591580) (lf 111063963107398)) (node (lf 4362575917) (lf 16175177957) (lf 9150539923744552026166) (lf 4362575917)) (node (lf 4899528713) (lf 140754267504860) (lf 123158724870216) (lf 4899528713))) (node (node (lf 14295474325) (lf 14564384981) (lf 1753174) (lf 138001998102598)) (node (lf 1409195) (lf 1062977070778040516) (lf 100067101294636) (lf 1044939579503476798)) (node (lf 140750441922736) (lf 141303419314353) (lf 7527172407557188288576) (lf 140750441922736)) (node (lf 13826089154) (lf 3375389) (lf 8486511192379956658252) (lf 13826089154))) (node (node (lf 14564139157) (lf 23220420690) (lf 7527091322972686172188) (lf 1130507971886301232)) (node (lf 131954281685164) (lf 66527500755017) (lf 112161729380396) (lf 131954281685164)) (node (lf 55531042086981) (lf 1859795) (lf 8265096213702441074752) (lf 55531042086981)) (node (lf 7584096333) (lf 3490125) (lf 8855464092651374805076) (lf 7584096333))))) (node (node (node (node (lf 1335443) (lf 696403) (lf 3359063) (lf 136353669906516)) (node (lf 87421711769747) (lf 761885) (lf 8855256896282189807644) (lf 138002266832958)) (node (lf 1466531) (lf 66527500738633) (lf 8855473077860397006892) (lf 1466531)) (node (lf 117111747322053) (lf 958565) (lf 116561118134336) (lf 117111747322053))) (node (node (lf 112710479093893) (lf 990910679573102740) (lf 3359091) (lf 9150621013826612281444)) (node (lf 10671579287) (lf 123710025162959) (lf 8412634117704157593628) (lf 11409768588)) (node (lf 1515703) (lf 24294293602) (lf 7896125297933001785398) (lf 1515703)) (node (lf 118210990497987) (lf 1153058410315055288) (lf 8265060189303468556360) (lf 118210990497987))) (node (node (lf 10403111059) (lf 53332287348821) (lf 3506557) (lf 16845979788)) (node (lf 6912663591) (lf 843875) (lf 8855473069064303984668) (lf 12349292580)) (node (lf 12886466742) (lf 15906480301) (lf 117659958689846) (lf 12886466742)) (node (lf 7047159881) (lf 17248952513) (lf 9150666034429723279432) (lf 7047159881))) (node (node (lf 14295474325) (lf 16711885015) (lf 2031736) (lf 16845979680)) (node (lf 129754184655018) (lf 1892455) (lf 8265006130714777223212) (lf 129754184655018)) (node (lf 15235326147) (lf 974931) (lf 8855337980866691924032) (lf 15235326147)) (node (lf 990904631520952460) (lf 3391789) (lf 8855473095452583051340) (lf 990904631520952460)))) (node (node (node (lf 9463472261) (lf 1744981) (lf 3539291) (lf 8855464093750886432854)) (node (lf 10604470418) (lf 6241820749) (lf 7822284264148849655836) (lf 101164466110472)) (node (lf 12349489300) (lf 7584161865) (lf 7822284278442500816950) (lf 12349489300)) (node (lf 125907571875973) (lf 8121147447) (lf 8855401031261475225664) (lf 125907571875973))) (node (node (lf 918820095555379332) (lf 103367511432038939215151174) (lf 3408249) (lf 136354743648356)) (node (lf 14966579351) (lf 123160269275294) (lf 8265096193911231774748) (lf 13557252236)) (node (lf 2039993) (lf 893005) (lf 8855355989767643299894) (lf 2039993)) (node (lf 127008023109831) (lf 1711431637323710524) (lf 8412670170690432434248) (lf 127008023109831))) (node (node (lf 1220629) (lf 66526963769431) (lf 100067101294636) (lf 138002266505238)) (node (lf 2617548809) (lf 15504007363) (lf 7379517379178834346028) (lf 101166210138148)) (node (lf 35738356162593) (lf 16040902862) (lf 9150593966940080570422) (lf 35738356162593)) (node (lf 1044953874296258756) (lf 3514795) (lf 8412670172889455689804) (lf 1044953874296258756))) (node (node (lf 14429905047) (lf 16711885013) (lf 7527046286976412385308) (lf 1130512369261789222)) (node (lf 7583703085) (lf 9076870068535266394310) (lf 105564659515436) (lf 7583703085)) (node (lf 14161633475) (lf 2056439) (lf 7896125303430559924288) (lf 14161633475)) (node (lf 14966972619) (lf 3522875) (lf 8855401042256591503444) (lf 14966972619)))) (node (node (node (lf 13221601413) (lf 102762974708232082422267924) (lf 3506533) (lf 136353804124246)) (node (lf 1279072875734867988) (lf 15101305037) (lf 8486367050803601473564) (lf 1044936277747367944)) (node (lf 30239992635415) (lf 128108608659657) (lf 7822320307239519846454) (lf 30239992635415)) (node (lf 125908377182341) (lf 16712130775) (lf 8855446067257749012544) (lf 125908377182341))) (node (node (lf 1695889) (lf 135804250415303) (lf 3506553) (lf 137998105640968)) (node (lf 158336117121052) (lf 53332690018337) (lf 9150539909450900865052) (lf 13557383308)) (node (lf 532541) (lf 7315693645) (lf 8412670160794827784246) (lf 532541)) (node (lf 1035945575865442498) (lf 2105581) (lf 9150548940839411433544) (lf 1035945575865442498))) (node (node (lf 117108525670547) (lf 66526426865737) (lf 1671244) (lf 138000521707568)) (node (lf 7046750217) (lf 107598678076773038304280612) (lf 8264961094718503436332) (lf 8560262118987189125158)) (node (lf 106115691389105) (lf 132507192074417) (lf 8855473083357955145782) (lf 106115691389105)) (node (lf 113263389532354) (lf 3162391) (lf 116561923440716) (lf 113263389532354))) (node (node (lf 14564139159) (lf 9150593986187843240136) (lf 94568469331996) (lf 16845979818)) (node (lf 132503030833297) (lf 7047274597) (lf 8265060173910305767468) (lf 132503030833297)) (node (lf 46734412161093) (lf 2056419) (lf 8855355995265201438784) (lf 46734412161093)) (node (lf 1071978770998051014) (lf 3522881) (lf 8855446078252865290324) (lf 1071978770998051014)))) (node (node (node (lf 13490004101) (lf 990910679573217476) (lf 3457387) (lf 126458870415456)) (node (lf 86321998758028) (lf 14832738461) (lf 8265042150715703230492) (lf 8560172030501967134728)) (node (lf 105015642742935) (lf 1080992019110461640) (lf 8855337975369133785142) (lf 105015642742935)) (node (lf 8412670172896167501956) (lf 1693419988264583272) (lf 8855473088855513284672) (lf 8412670172896167501956))) (node (node (lf 11879456909) (lf 9076770979996205891734) (lf 3391869) (lf 138002266390536)) (node (lf 15235080355) (lf 140752589668572) (lf 8855446047466539712540) (lf 122059347820638)) (node (lf 4362575901) (lf 16175177933) (lf 116560447045686) (lf 4362575901)) (node (lf 57729259986953) (lf 17249018097) (lf 8855464086054305038408) (lf 57729259986953))) (node (node (lf 1220741) (lf 123709622509769) (lf 1835104) (lf 16845979802)) (node (lf 11544125602) (lf 129757943210210) (lf 7379562415175108132908) (lf 122059348181086)) (node (lf 140750441873584) (lf 1153054011731837160) (lf 7822320312737077985344) (lf 140750441873584)) (node (lf 1495254456089550916) (lf 3391773) (lf 8855446073854818779212) (lf 1495254456089550916))) (node (node (lf 14564139145) (lf 1810525) (lf 7822239228152575868956) (lf 1130512369932877872)) (node (lf 131953275011216) (lf 8121032807) (lf 7896161321232462676012) (lf 131953275011216)) (node (lf 125907571876035) (lf 1859763) (lf 8412670166292385923136) (lf 125907571876035)) (node (lf 7584096329) (lf 3260753) (lf 125358553464916) (lf 7584096329))))))
set_option maxRecDepth 524288 in
private def p13583 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb8a224c32d064d111e200841305aa0da410940e387520eb40714445863a0b72221c12b022511060c5820b8416088a21fc18b044d10f61e282c28867082c110442b83220b8a213c3c507791096166800c8843100c10a441f878e0ef220dc2cd0596003211ec23d02ad0fd612a821302ea07aa0e6c2830399054e1fa81528833019c08840e381e2038a20ac12b02bd1046391839c880b10c41d04327858a0c9a0e6c20704f906c60b081cd03610ff614c80a487f71b0417486bc87f3029c0238088858309c415dc2c107720aea1fbc04b011105b614e83bc82d705b40b58382820b041408643ef81fe0f1c0ad43e7815a00ea10fc25b0416087a0b3c04300e105960b381650705085e1c4821684370e2410d42198712086210ac38904290e7e1c2839e87470e141d142138712084a1f2c6ed08e90b561c382d485af0e1c16b43e3886610520aec44102b90f8622083e687bf11041ef43d987f20fda1dac3f907dd0ec61fc83e0875f1044202436d88220ff2173c425083d0ade21284188243112c090423d8896106a115c42107c9069622483ae8343111c1d7415d887e0eba0abc43d075d053e22283ae8247110c1d74121884e0db208fc1690df90116022863a8237011431b4119808a18e2072c3c90de502d63418687076203940ae865f084601141da836f06f218fc34086670c9e053c03f8689016a02ac34582bd047a08ac15b8588816b1a24211864f0cce022c04880b507c610ac1ec806d045208ac393868a822b011431e40e58cbe03141da867701ca0384003808d014a01e434140c5808a18fa035c2710585011608a806b018a011408d811582420464326406b818a022c04880450296047c08a8149029a02ec035411b8296046c32c4121818a023c003808b0122108c0228149029603840a6811500d5046602280c506f60dbc0a4814b02ae1c7c09040458c82195c02280bb018a046432a808f001207740f7864b08b619e208cc4230ca9011602286570e020464091867e8233011432b81a1023219320d0c0c503e208b40ee8009011e1952091c0d30cdd011632080c50246068405d80450ca9068609180c50342069438081dd0cba002404741a186de0fec1bb81a105e6048c06281a503ba002404786610e2e118a0d2c123018a197c022c3b5008901ae325806b0cc9048e09180c5034a023c00380e10ce9069632e87010cbd048e09181ef0cad048e1fd864302320314047800701960b9c0628643011e001c0708423034a19e208cc42306f60dbc09180c5011e001c07081190cf60ba4336411983420dbc1bb82f30cda192c08c85588c87190c32a465b85e6118a022c08b011e00ec022865a87f703141da83fb01761954045808f008a198c01d865b807e0292320c0c50cb61c4433943fb818a198c1fd834d0342190433a466383e2195e062865f0e2219da320c0dd01ee00ea1fdc37706de0d341a7835705e1069633a864b037a0692116c0e1001607c40ee40c58c8202ec0628654834b08b403683fb034919460c182e28c9b1934329464381ca190a214c44108520db2326c0d30cad192603e82c28c83190406280cf0ca1190632980c58072031432486410156108c05d864d08b70ed41b783b106f2199433b86750e0208b412182bf0572116a326c0bb015619e2324c66d01c2002c0ee86708c83031421186490176192a062c0cf0156190421180a906f60dbc06281230cc60ed41d8866b057e0ae42a846418152190408c80cf0cd1190605484230c82034c32646418846192c07286408c9b19f408c864c81cb039406e472d807e03ea395c0a902911ca61d9870981c203a21f5c44107d501ae05a806b0e120f8a393c3b507620b0c15543f588620fd2392c39f0e470ebc2178441087d1c861bd811080e701cc0ad43cf879e1012205c12b02190fc6220840a87d30fa422583f0886310cc218471f88461962200c44108011c7602d810e8847029c2114715807a1c5233ac6770e0219d21e9c3e308560f4a38dc44b07d11c6601c814a8e2f194c32f82e90e02197238ac00f00591c4e0f782b08e23023c00380e08cff1a04380867e8e1310ac1ec40bb8176038221dc3b301d510de01a80fa87af02a404743d187ae10ec1e8441d88821072211c047011d0f3601a814a86a70d4c1e68422843f061c14d821e817f02f405f8382879f0f3c21b43f187e2054a17ec38b05fa0e721c8c70907d108be1c881a3045d1c3e082810e8e1b04bc087440d84160974204c29d00ba08821d0c3850741099e1cb8267078604b41d344038866100a1eec40908960f721f6c40d08220fb2385c44b08111c26225842c880f112c203470781f200ea382c389049208141094703800200240cd41d782d2075a380c1ed02d207721fdc3fb07b710841ed46ff875e105421984428dfb07b40d84373872e0aaa120c29703d5075e0f681d6847709041b9823a855b0ec41da82c285570ab401c82aa8df70e0408646f9853e0ef237bc285065e09e613c83af0812112c21e46f5885e104e22084128de70a5c1de46f1850a09f2304c273074d17be2f785f7049618222f7c24f04aa17ba377c385071e0e82376c13f028213b223ac499027a11d2375c103028a04dc09846e985020a9410482788dcf1b9c12782510ac51b9e2b082590b111506373851904b21502373c24f04a2146a1cec3850739) (ReplayFast.packedGroup 6 0x1cac05040c5867a005c01582e903360b2c16f82f5018a109c01581750ad2158a1aac01706aa16860c2859980ba0d622c2c32f0ae10d6602c8111020e00321aac0170056066c00580e083e30cf40f880e706ae0d6416f837705961b041de41f1867a0d3c070803903e2002c0608149016a066c1aa816c81a71a5c36c80d30da9109e14c84268ad3168c2d085ba82ef15ac2bc81770b0d158e34a842f08021bcc2d985d703f217ea2a7c05b022514f62a7853c84a7158c2b4858504a616622b1c5ab04ae09542b145a38b96181c12986228b43095c12a85bc85fb168c2d0856b0b0e1bb417e4787825e044a369c13702691a561d180db81b6188a2f5c29d0149035606a86d301ae1a5206dc5eb03f2172a06ac0d501b61a4a325c3850496192a31ec3350c791e1614c82c28f07157c128857a84f3081c141827882f30b140bc4781871e156a3bfc27108791df612f843c8ef7081c141841784f60a8c15d430380b6028210bc04f042d05ee0bd8303082d0ac601b82b08ef3167409e850486df0e141b74707878e1c1c0af471f87320e0c167c2cf0e3d1dde19f818703c906060c082248deb0cb437a46ff84b610ca31fc0c30c7e0e8a37ac39d0c7f1bd431f4393850617ea0ccc29f067e06621a5c6ff0cd50bae16383930696031c175416b82d606da3bac05b022107be095871c83b707bc0ed432588020854027811081e303c419247738ad604f4279477180ca04422b3c1fd03f2159a3b7c66305b91db60c782e08e0b05dc382467d859219f2222c33d08891dae0d581d28ed30b24170467d835619f23b3c38d0cc11a2e19e82e48be30a0c2f84653867a1cd227ac32f066213d2305c2070de117e6001800b033517c614082850b9913de197833109ed17b61c7838b0a71009e14f8343004e194a2ddc5fb04b216ca2a7c54f04a614822dac68b042d16ae2d5857c8b5b03b40a845ab84b2157a126c53504ae146a123c5ad048e16ac12645ad8b5a16d42dd45ad8bda17e412885ac8b6b092c12b85b48b7716ec124860a849b17c412685b08ab30e3c1c585588ecb0e14202476380ce0a743b0c2250ebf0e04088475d86fa0b8a3adc0a5007a02023acc38f071a14423abc03701fd13f6197833109f913ee1978331065613ea26dc3310656136a3aac29d00ba09b411346678686199a3a9c2850a5105560ae83f302a91d4600a803f00591d3e140849288230e14208474d8dea0e72189c33d05920c4c16e44f9865a13e23a4c74905160a34253474b8e9615c414984928e970a2c146848c8e93176c14984ba8e8f1d1c2f0829309811d1e145828d0959173e197832d0b9d1d161408287095d029e19680a70cd51d0e19c815c882f19ac1d7c3af082d1d0606482f28e7f05f4223473d84aa152227cc33109d11096144848286db0b9416f8195084908d6183823482e305bc0b841df865a0cc419784f8834306841b681de8bab0b8c16f831d0335128e2ea873d09460a2c257473d851a0a4c2e645d5851e0a2414884a4896f12dc14985d48e7715b4149848e8e730cb42b94737865e0cb4253473585920c4c16f467d87320bba16bc6ff05ad054e0a2815286df0e341b7466d807219b21fac25507ea0e8a05dc189017519ee1c7839e87eb0a7c217840107e9197e163838b0852197a060c0c105bd19b6070800b03b9199e0c4864c8cc3092c202465f885e0e7a32ec15d085e0e8a2d5c24f04b216aa32dc7350105054e0a986ee8cab06541714653832a07aa2dbc42f0739091e1298255048e16da1b7c24f080908c61c68230812704ec0494235865a19b2116c3c506c502ee14f867c811b0f1c33d408b8cbe1c0432e86550176194c116866106ee0dbc11a4009811a0024045803903ba02a405a43dd81560132130c3c104c10f4602d866685d3003c1ee423585d2196a0d8c1f3046a06c2036c06d07a2007239ac16701091cce09b813b091d1cc609b813b092108c6125820504611cbe14a82208e4f06f4371430f861e0c342e04093850e024a0b2c38302ca1c7e168800c809b0134047471783de0aba387c33705a91bf614d82248de70a0c109c20704251bb62178283040e100410946e3838a072c37146c1853a066a35ec37d044906e60dc869e8d170f3c1d1468987020dd41214687871a0e821a9c28306a51a0e1e7839c87b70f6c036468186460c8416482e28cff0a6c219467d868e00ac0f5467b81ea057a33cc205042519de1a2867588960432339c2c905e10f561ea81bd003919c601b834e8cdf02fc064417182e20e0a1eec03d004102561ee809482f30cdc0bc466d82f619ae16282d48cd30a6415f4667824e1c3a0bcc179060e0b52332c17b088d1936164864c80b3042402c81108cc705fc0c7800c8067005c0194659872a0e961e183a48caf05d4111464d862e0b7231bc64d05bd098613086368c9f09ac161464d86fe04321d7c3af0425192e14784048c870cf41de464185920b7a202c405024518f61c2863c8c7f0b1416b463d8e4618ee186839e86a7081c10a432586a6053a11ec23d064918e61bf811080e70ee40394637872e0e9a210c421024511d600b80308263055c38d8130814f1bd41cf404b8096023a023c0a7008e01c20cfc1ed033d116e14f802b014906ce14a83bc833f05a40d94199877e0ef2002c199000a067a0f0c01703c2058c0cd444b86fe)) (q (ReplayFast.packedGroup 6 0xdd41bd83810cde0bc20dcc72703721a823bbc06308850c3e14e8226819b1014066430b84c60aea182c30506120c3c18885be860b0c1418585c6860b0c14187476f8496184a030c38d00c11db609581588e4b0e1439243f781520fda27fc2a50b7112de128825709fd12ae25b8291051e12aa1f7c035015a0fbc21b46f7868a0c7417281e90cc516b613685ac856b0ad437b473f870e0ccc2b1434b870e0d2a1f4c14507d21cfa3b3c25506a51d3e18b86408e9b0cbc2e94745861213123a1c3350666179213dc1e90edd08fe148820704f607b20b7c1d702de08fa09ac3eb02691cfe0a281ec8c9b1934148828909251ca619585d28a8f0cb43164061871e151a029c05300c20032220c3370e5101a6034875e83030a6c0c0425b84b6110239ac3890ecd0d061a0870882f70cb40bd406b852e01aa21fc297068607960c481e4825b0f0c096411d851605f412a811c843b018c10e442184da10fa0b6c34102d90bbe16485c505dd059e1c48420809301240b382208e5b0f243c2472b84d61022394c28f0e7d04c608181308b5f0f1414b82be879b07d407442d1870e0e242d740e185a2038217dc18908890bae17d82ea81ff0f3407f412d825a1c860868375074d1c160a181ec8e07040c214424f8b9616f412785b88dfb06242dd46ed827204dc23546e3828204fc27341dd83ba079a36cc1450ad50a9e15382ba8dab106c3484015802a00ba368c10102211b3e18485c2830b0eec0c2844b889604421b0c1b506c20e0a360c25508211af609d876486c70f1c1a080f506c51a5e0da81108d2b18e4170467383261bf230ac2c9062e1db2093c127020910ce0d5867286770a9430a421d84ba10ca0c2c185032e08741ac40558212015408841a182820cec0d045ad830e16b2349c18b04460df42224691868a0b8a343c3090c3519fe034811084f30e2413c4671849e09542bd4071815a01c201dc041007519ae2c982550afd142e12a84d28a0715540a2859c81b3142c28182550a01035e17f850881ab0a7c0f240d181a21b4436a80cf0d2d034606a80d701a21a4206ac6cf01b21a4a069c0d501a511b609b856a837b04f409f846c837306ec0de81b88027004c01040938166024a334c2990efd192e1c6864a8cbf08141258214887b1bbc1c8c3910dd506ce1e281b284d309a421e465d84ba018c33f4655868e1be20dfc2f5037e1b8a0aac28d027602cc0aa436d86860db216ec34305b9064614d81910d7a0d3a327c32f05260572183c307071a18ea326c57d051a123a31dc74d06b91896183862489630a3414484b08c630a1c3a7403f807e00ba315c32b0ec9189e0a0828d02b9111e0be835c86970cb41a5416385d2020208ec4470b6d02fe1c182f3017e04740644089868a190201ec2990111003e007803c816b0d840b180b48c4b08d412b874c8bab0e3c31d45c583ea0d322ddc34305c9089614e82248b5b0a6c11345ab87120a440ae42f785ee0bfc184830d0c490bde17b862b05f6189a17bc2f7060a18c2185c30b0c55168e1cd83228b430e3c1c68518809301240384599852a193a0f6c103026506de1e082c282d307b40b481b680df01bc04143cf879e1a1a087c1b5001a0144087456382760572092c12502090fb61c28293027e197213dc3ed04f50f4e05f80cc803b0f4c00e453d8316111228dc101024110ae19e818b0c990f6e14d877687af0f2433443d585061d121dec3470ca90d76196866a869f0d0c21541e9868a10120f3c1e90776079a16cc3db07a909361c38742833706ac13281d282370a140914119851e1c1207bc019033503ae135872e81d30d3c1af40db80720d3201ec03d00610306165818505b9008e126853c80070cf401180db01d603dc00183d7032a008419e80eb01d203041ae811b0df1000e01180db07ae000c0f083bc8007008c06d83d7067a0a7408c82d900061c22213c32f06df0a2c1b74405859a0b7a060c0c101c10ef619e80e907ae0ef40608708877b0cf407582d906ba000c39483bc87af0cf407482e3059a03821aac7830496095c2b041ef804202020f0c1970b4105de0c2820d044904661aa811880070cf400140db81b6008c02d80a482330b7c172837f0ee2066a06dc11900160cf439a80db053a0a642b440db87720a6414f836305ea0a7413f80da8233008c00580fb006a016c08c40db82ee13f406d8385026e197208cc09f0096044206fc67101f5011601b80fa801704ac2a740038006002c2ea402380460f1c022833d053a019c39083bc813b0dec0f740458046011404e8442808b0cf41e382e9077a0ddc171811903c202d41eb84050e0600ac06f8044880b002c003808f07ae00e41b0c1dd016905be0b781d8849b093412c8360872704f42d642b1806a0ac217ec3850cb905de0bb82fc8047008c1bf877480470cf401182e286c3145c28d82550a410d5616582de80470cf439a802286070bfc2e241f782c206d2073c2810725008e011872d01cd07c616f837f05960b3408880550019039e0118017067a168407381830eea06d608381090019039e23a80350ce20d841dc8703011e0c0a062c3850ab21012043c3850cbd008e00b802303c2058c2cc4023802e00ac0f88023067a0d5407380c5053a061402e840d0ac60ef41ae82df059a109c0da8087055607da043c00d0076021c0504563816a) (q (ReplayFast.packedGroup 6 0x7ae2a882550a7d027604e865303d5027604e8653045508ee09c813709dd08ae0ef852d071e08ac3b240ad816202b411d422b8272093a100c00b007507ae286868681db04dc09c84cc813b02740f1866701da04dc09c84e881db02740f186670a5a1a1c159825501d9027619f803b078e027437c41d18a420a3414985288337066c25c828f0959066e14882930bad061e39d8291051e12320aac4250a6a0a3423f403b807609fc0f1819b0856061c1348154830f0bd419f818707b607ac38a870103a1066e329803b0e8a0a44159415382a61d120aac3090e9100ee329803a81db0e3c3b2832d09e5011609383090a0500ee3a281e3007609a42b28385048e1a1c127833101da055201dc03b0aca0b4c17a81e302a608b419483bb05661cd43be8200807715940cd82d3086e011415981e3070a09c401d806d045608040ef8660833715941698153824e091c34382b3016609540a9830280770bd401d819a8acb078c095812705ea043408982f10352150e02f81b48a5b049c181452188fa0a2c24144b189621494149847e89630a44147847c88670e6421941438962050c2f944e9861213a228ec187039e0f6a286c25505650c0e184855483c7078c18144cf8662133a284c38d071e150a283c5070a5908f61a4823c8a0f10f42ba44f185121d92253c33109d50c4614a821c837f0cc419784f0837706fc0dd81c30d350a1614284a683c7078c188830d0b91141609b813909d913d62cb843d0a9912a6148828f09511096148842483c7194c0f144f3887a1672264c4430816017c250c2f505e212760d681b4866b01f40ad430583060b72161c2ff0c0105ae39483350e9905a618682ff0b3d035617f832b065e179a01bc1d102d205ac06a81e7006e00b215fc3050bba0a3c2fa41cf8e02073a0d8c64107760edc3b482c303620afa23dc2ff0a0d10ee18682ff0c3a095430042e185ea0b8434a843985960b321b1c2ff0c650bbe18682ff0c020a2430e41b183620bba12fc2ff0991089612f876a800300041b1405780ae08921ffc18b0ea90fe617f861e87d30bfc30143d98ce21624125857c879713dc12a84f486c70bd417282df032e106a1a8c2f506c50b36166805286070c4418140338066003c0ea430585120a2c2e842e9827213aa169c13b0dd90b4609c850883a70c2417f862880f301e40e942bd82ea19e2159c3090bfd093e1848504848f0c242ce422b871a080618486108027004c04041e386221b3a0a1c4b1052212ea098c1750ec502e62e580178a46005c05c801d02621ddc25085c3071e0e142d98291028615a41d086bd085e0546200820705a5050e2d985c30286091412585b900da00142d4817d0f1204ac153870701521b220a1c15102861e220a8c38f040210bc184839c8173007400b850d0a4611b42e184a10ad602e42de80b307d102e6250838f02a2091403685a9066e0a4c184872480db0f1414b82c2803b00743bb8017003a01b4291838f0b8616cc2b485bd05120e8421780b909e603d41e38309023a16a432a802b087502e609c824c80db007400b806d078e0af2036c01d0a460e3c2e185b3020601b41c28309058a0e7421782070851007628680170a4602e42b5801d03c6103412741e3826e054611586ee8173148c2e185b3017215aa051c02b053e028a05cc137065a0a0c184878a803b0f1415e40178b960c1400e8777002e0544122850d028e00740318323017105462868523071e05441234017860a00743bb8523003a0544033829d0a1a0acc1228221061e005c2f5837903c61e541e586f885670e3c123c39d045710bc100c3eb03d9054600e81370eee15aa03bc3c902bd01b6122872c803b172c182815100ee0074036813305a2170c29185c90ad20ccc0ab871b0e0a1e22036c523071e0b4403685c282a301dc098c13b094101de005801c80db17242d9839d06660a0c391401d860a0074286846d00da11b42868151085e0fac03b81ed026104ce1418287093904c628f847b033a1cfa03bc50d0aca1474081813280db0b442d885c10b8e148414183330261007600e824500b61e542b4401d8a1a051c1828323003a08a437086dd00ee01fc362806d0d3105461cf838f0a450076182801d0b960d54030839f085e0fac375852281731aec36582e907f2020200ec323060a0074236850d028e0b4425086e1050e172c13b86d90f1e0acc2df843907b21b3410083ff045602e40a883510b9100762868147003a1b84123805b0f29007602d801c8db30574217878f0b9514363c986d90a191e5614c83fd01420ba4048c42301010076048814704ee0acc1fe82e90a461b6434c801d0d991e4e0a285228f230a343924095812a09f20cec28708f5005e14e8221044e08340ce801701491e3e2d0839c857b0a74395805d04d60af41ee80a08f1b0e3439241bd837a122c0a084de8e1f0cbc32543af80b6116a08ec28f02fa04741b28367075e1c3a2dbc4410b6d06de13981b685a71c0c16986f28f170e3c3924133826e10bc1f581328b7f0cd419b85be86bf0f141af4637868a18da3c4c12b0792056a072c34301c91e161ba840a8f07081438147278e4e04423afc20502f51c9e1c0872e81d71d7c07546a184da102620483810831047619b811c879f092c1e780b785221a8200ec01d016d1a86125867884d30a5413442f186fe) (ReplayFast.packedGroup 6 0x7c61a282df06fe07c2154c32f0a5d08c6258815d039f0cc419784d081ab073c06a4117858e021c0d182ed022e08c20f8c77103e10a7e143811b08f904f609f813d08d10a4e27284910b120cc43134191869e10e40c8405980b21b54348837f0cfd014e1c08052802f0e6c00b411d84aa047211ec23d06d907860f08762850b0c5c33e40c5863a0312123c317086506de14c81b6847f0aa4185423d85960c120c0c20d0301089614483f483430a4c0d0421185121b020f4c251060d078e09d846883ab04dc09c84e2828311e40a084cc83a71b8c24941cf89ca050424841ab858a06aa0d8c13b092506ae102851b064906962718141091d06360c6848d028213820c6c13d027e11ba0b4c1650b6e1cca0b2c137027612320a9c39d085e104c1d683ab0cca05e409b856c828710443c5854082430e1416280a704220482091c283050e11fa074c2870909037e29b82890a91035e234828d09ad014e08380530ce606d206ac57b0b56124201bc2090af500c6030872480030b3401b800105ea04ac31b4001806e00c400080d501ae050400581d481ab049c0f182cd0c2a048c2058037859a00c400081e301aa0d1417a808902d20b9409f818f006e075206bc30d08f503560188001061a141204cc139027611c2049c4bf027e165a032c4bb027e164a022c13702761252018c30d006100de0f480550cc61b52018c001006e074c0938001006200dc0f180d7008a0ffc11f854d0cce14bc14580de808b00c40a18092806f011401b80310002078c2a38285071e019402e840d0b5a02641b780e880cb0a1415984f1053d011601b838f03c6049c06a86a1008a18540918774808b00c400082ef08761d9201bc1cf0062050c049838501aa00040ea8031031a0a340ae842f071e10ec1d0403180620c44018800103c6049c17a839b006e011417b81ab05e21dd2022c001006205941b14037808a00041b14031839e049c000878103c609c417a80d502a6016c14c840901420ff403280470eb600dc3338089006100de0f1827100020bd412382c30c9606940c482dd087e0d0c22d82ad006d054e000838501aa050c022815303aa0b0c1d082910e4506a6058814a81bf03543b2800103c6049c17a838506ca037c11e867c80cb063c0328694834b0bfc2f3418d85fe18720a1c1e303160b8206ac00103c60bd40a186fd01a9050e333808909f503a618485e281330c243074067874210bc1ef8098808b0c3409381e30002024c033816501d20bd404486670f02011427d8385034a1d941da814282cb0bd41cc81b08287050c125853b0dd6160a0a1c5450dd6163a033c30d0002019c0c68291053d03a613882f502561e240748225008503a600f81230815010e041804300e1019e04981e3024e0bd407481ab04e2019a074c12700021e040a180e90ec9050e000854682470bd40d44093861a078c166866705ea022430a800109f6050c093838505a20e6421984a10192001c20284c90ed20ecc0ba81650222080c02781a502460ec420182190bee12d4049858285a3049c00080df0bde078c166866705ea022427d81430ec90b3618681ce85670a1412a829f861217f2142c3090c31073e00081ce83530bc40d481b483ab0c340ea425f850e0a12123c2ff0c2501ae1e4806a82d705ac12a832f0bbd08fe2a682550a75063618484c2828700040f184a3047e06343338301028508fe0c682f9047e0a2414884bc847f17d414684b2808b12a402241e58a920a3424241d585fe131a06bc12701ad074e09383090aa503a618480e8839f0c24316418d831a12d414685f6831b0a2414884be82a70bfc3b7860081d317f4125860e81bf0e341c7854481af0bfc2ab409d83d202160648432808702140218082808b174c14984b48003078c022809d000103160c5868a808b078c022812705ea035c17881a9018a06d206bc063022103160c6826d003e0752022c1e3000201e40e980450002078c09382f50eea041c1788341035200940da40c1858e1e0a04ec07903a5011600081e300f200040f18351013a0b0402282a30e8a14b41598247027e08fa04ec00106a21d14123813f02a501e637b807f00a20442033c2f1022201e40864057826e0ba2024c09d0ec900ee2c982890afd009e1c58508800300ec17a80c100920cf406b81e301820124000802709fa17c401d812700ce031417f82d080030cf429e818b00020df402b841a81af0f141af822d01d207d41eb80de80ff0dfc08381090cc61112013c04901820cf401d81e305ea0a7c0c482fb004e07941bb803786fe0dc438e81cf04ca01fc01b40c185ea078c01d80c1078a1dfc1dd82c1079a0d7a060c25f03c60124060824501ad030617a833d0a7a0304166869284bf035c01d806681af00ec0f182f503a6097c1fc828d0dfa035a181c29d08e604f424b429d827e050427542018a96095429c40d784be08040a080d6840313f409380c4813b0cbc283406787f209541f4404983a600ee09381e300760274206829d05ea0804122851d00ce17ac181800f006a01240404303861e11d42f542018076027414e81e30856049c03386ff00c208041d0842f07d614b43758246813b194c0f1803b0cd20272134c2690a520a3c29a426985160a24292409d813a1a1c14482b2849f0fbc0ad80b10485027601d809d0cd2078a115c13909dd)))) (q (q (ReplayFast.packedGroup 6 0x10041c78185052202dc0c6c65f02ea013c31c869081f70cf418e8079045a03ec15882c082f3050c19e813504d6018c39783790365050e2ce8591071e050c000839f085e0b141c28703040a161a01bc207006d050e09a826b00c60a541108227071e05d4106820300c600041cf80a7085e050c0c9869682870fc43788572826b04d43738013071e00041c2839d085e10d421682b7080e05e40a1864d031a0a4c169872506620b8423584e309be0f3c08b81750626129a0c6c18d0b21065e0ba86d4831b05e4009838f026a000437381430c9a0e6c0c681970e4a18ac16684990b060f3c0ba82c6832f1934373839d085e10040cb811106fe1ccc15e8690832f1934373839d085e1004027865f0e6506360bc834500260e3c09a80010dce0e7421781430c9a10b42038435056e10043298131030a0f3c32f818b82ea013c22541858abe068c2c0414380c618c40c58001030a050a0c5c05903220b7a0c2c2d300b3061402c811102ee065c0da417980020e3c09a86e702f20e742178413031615842c582350af5062e0098179000204d41c786e70b3a19340d54179871e04d400980010c621b9c0bc8001041e050a0bcc063008a0e742178413014e05d43b0829b08da05e40b24135826a004c1c78001070a0e7c2178435056e062c1ec8213031a163c14983450e9e091a0c6c64d071e0e7c21a82b7085e100411182d10802193411183e503a60bac181866703fa0632111c22302220dfc08483088447013c02f80510cbe09ea109c64d071e000403c821305a61c92109c31d0dfa0b7a0c5c13500c609b40c5842104460eec3ae41ab873e10b4217838505f104d6009838f00020e141cf842f026a19340d5815d041f0cb42ce41ab8e620e3c09a859d0c9a0f641c7839f085e10b41c281ab0e6504d61cf842f07e20e14031826d05ea012636880488263122c248848f022e125a081c15d0c9e1ce2040c49905d6125a024c2c5082610a41ae82030cad004e0248299071e00041cd81310026089402d80a1008e005c001808108b60b8414187248183060c0da408180020e3c024801300b60a640508047002e0e6c0018131044a0b342bc828f0e49005e02d829901420294138830b0102003c21f82c101561c4a009c38f0002004c10780c106aa0e742178413002e08d42ce40c1809204c4009805b0182116c16084f9054609e2060c001071e004c1cf842d085e030414782c30ae5004e098804905320e3c000805b0142011c109801306aa0e7421781030269004e14c826b061e1d6c009421384e21c9c2c341ef85fe15fa098c04905320e3c00083ad073e10bc20083f1026207bc11282bf06aa016c052821304550b1e1a186810b75084e02a80250daa05d410942bf84e21dea112c58703df0a6402e826b084202841878047032e1d6c0f74131844a04c4125859082630e3c000839f085e10b41d683850b3a06ac2c840c18002012420983f102620e3c1c280c10496162c223856e818303040d5859c844b000402483ad071e0e7c21783f1026215fc1c7839f085e0b142bd838500b604440808209085104c6395826b0406105a060c2f70b1501262cd804905d200041c7813107b20e6c11280c10512084431582bf058e000c2c742c786520e6c102830500060b8215fc38f04220e6c00182cc844b01241748001071e04c41ec839b01820b1c1a18003057e00ac11282050ac207fc2c742bf857e07fc3b942c780020e3c09883d905d2012406082c70ac207e42b742c7873a10bc200839b00060bb408c81ff0aed03061cd855f000607fc2c1404985d200041c7813107b20e742178385009215f42c48205018215c43338595058e1c0a060c70f00020e3c1ce842f08020eb432f804f061602ee09c84e680930ba4000838f02620f641ce842f070a012433383010b0e084405d8331094e0304272430185d2012405d822a80930ba4000838f0262012402d830104220c2c16f43018af6109c2b6404985d200041c7813107b20e7421a82b700b60c1c1858301061600041d6839d085e100433c820502ea0004088869502020c5c043804886170154088837f0613041c3318690860f075402a827b004a007c0c7801a84f70d1420d86f704f6160c18b82fb85d61602174c13105d20bea17fc56d02f2157a17dc001071e0f641ce842f070a15f42c48593040a0b1438142e980020e3c09883d905f60bfc174857f0b160844102832909f20c16015822485d30004174839c85ff00041ec839d085a10bc1c283ad05fe1de40ea81ab060304e427242ff87560e74217841d064e00ac1a3857f0b16081411242fb82620f641c7800105f60bfc2bf8573065e084217fc39d085e0cb417b821106de15b217dc00102620f641d6859d071e0e742178385085a0bdc17cc1ab0b0d0bde2b784410af504c60f0813085eb164c374858a826304c42ce42ed8ace1572098c38f000204c405342dd86961552123c2eb0b1902f6198863e810b0c5c1238085017a1dd215fc5830a0a0b7204ec3170139068e16380c703460bb2024c057057e0122177c31d00050316062800285d310bc20e844885cb030c27185b709c10b86198832b09d90b7e198832f09c10b7600084ed09ea0cc410842d18e4a18ac19884ec859b0cac1978576859704e427042c382060482159c5b70c4a157208bc205071e045a156c2030b69) (q (ReplayFast.packedGroup 6 0x2cc03386530bd901f605d80910026000403e8085065a020203ec0910026000403e40bb812200ec00980010cba018c2d6854100fb0bf4196855480b3136c392403b802601f401d826903c2074201dc0590076004c0f5403b8002004c03e805901220bf41d18329065e10bc292840100750176287813f08fd016602c807d0026000402e806301b6073c39282fd06ce0914018825b041605d405d851504b214a205dc3850176120c0d084d681770e1415a405d87360ffc206854105fa0cac19780c50a5d016603e801300b2036c04940598026017402c80ec80fb004c03e82810ea5029e28584d680fb004c03e800101220bf40f580010026024403e82fd048a018c018820b02ea0b72049c13d028102460098087826e144a042c73d0a6d02060f582fc80fb0cb4197852a80a70604029841880d3095c01d40658496015e3418116808f104c20082d506d2086201bc24b022d006e02d804480270004043801b00261974023803700ae0b84169838f00021c942c382910935015e000838f0026006c32e8047006e009432682d30e4a0cc42774037806e003400d4049814208fc0258774808f004c00d865d071e00041cd83af006e0114027805f00a208f420d86d502ea060c0da810d031201f402382a700da0c840a3839f073210bc1b084010406161c2da821904ae04ca023c38f07361934129839d085e10040238586808b0d1c088804506fe1942023c04f00be01440cb821a808b044434b837f077900ee1a9818b0de500de009801b000216741c7839f085e19742c38385058a081c381402584c601b2007c2630532016c1fe80a1001e024200dc38f01fa006a00fc66900050076131805b06161e5200dc01b000219ec21783f10af2182c2c3401b80360c44009401b8026000400e801b003e0b4c01283cb09461e2a012c001004a096427b878b04fe0872012c00100c6087413f878b03be096c0df401f871e0004034801b00020074009840d004a0e3c00f402583aa095409b80ba8037007400980010036009401b84a30f160cb4195832f02d600ec2ed85cd00f2095c2d3403b865e096412a85a500f2173a01bc001048a018c06d821d041609fc01b817506961792012c01b003a004c1c78001004a04fc1cf842f086a104c15b803b008a12bc2528257088e127c0328079013a024c17584bc808b0954399403b8002091403180db041605d40538044804b0e6c1c7802504a60e7c217843508260adc01d82550ae2111c3358079013a024c175859480770e3c3998025848a018c105817501b6029c2ce401b871e0004034801d0026103402d839b04a60c2c3358013071e000405381750035007e1cf801f085e09542c28024803b10f41c7800100760b7c00e874b05a6104200ec03b05be004c1c78001081a0e74217801d082200942b6828b0af90076000838f0076004c00e839d086a0adc1cd82cb008e14141758057010a07ec3b9404780060cf41328085063a015c06380cd0dad00ee01d874b071e00040238411065e15e2023c03b0e96007400080130756011c0b281b103f211b2023c38f073a10d415b8079013a1af4040403b802600741c78001081a016c088830b06fe0e74348842f02ea1004379857d0ada07e42af4025870a0574108828f0ae1007e2be856d065e0a2c392401d80260e3c000801d09f2007c2c9857305161de4208401f871e000400f874b05a6011a00fc38f0002103417286f4803b0e3c000801d0e96011c00e8013000216741c7839d085e05a412e8048803b004c1c78001081a007400f803b0ae60cbc208401f802610341c78001073a18ec21781750826006c15981ee803b0e3c009801d0b39006e132805b0eea006c1c0837506fe040c34b401d80020e7421784130756103402d839b058a0b540ba877507020dd41bf8153003a099408186970037009400f801a8207069c11c81db02e5011e1c2839d082210bc0818736802f016c1fe80a1008e005c0b140db80c60162024c38500c6012202ac00300aa044401281f10d2e106c1ba81070daa012c190816101b61d02006c3430eea0dfc084810705c6060c0ca800c822f063433c40fd800201a2075c06301d5035613584088113018c22d401380260004043c38f00d30e441cf4037871e0e7c2188385065e046a019c32f07d9004e1c78013026a050c01b806900020e7c217803305c2126c2c3813b0b5500ce0198355071e0e7c1a2808701120b2417181750b0e0a441e7858f0e6218aa044c435056e064c07e4087868a0d541c7839f085a101c21a82b7085e1004248848f0262122c08c82050592123417183bd030605d410b869680670e3c1cf8435056e10bc20082710112045c17080d5010e199c18b818700661c940d2824b0d85021e17080870b560f94175829c822f0d143a780870522088c07ec2470b1d03be33b810d02fe063c0da40898922123c24c808104960c5c044846b01fa03bc36d406984d60a54031872f02ee01a41ac408785f6160a01bc38f02f204d40a180fb06aa00041ce842f002600dc18981750b0e164420080b7093500de1c7835500020e74217849b006e021c272833101a9021e1c78001073a10b42038435056e06141488087082206f408b8302810f000419884a7022e137a01bc38f06aa0e742178401006e064c2bd858d05220854043804f0da1064e21a82b7085e) (ReplayFast.packedGroup 6 0x3c16d87090eae0d32007c10d07020b2433a83b7001e056a014c005004f04ac1918012804304ac089800500420c84095810d07020dd41e980d280430014095805f021a041c087810d06fe0e040048399035a056405f800f87321714007801980ea08e2008c1ad05e100160048267024a00640108777078e04ac00482a10c86107c05c800506b6004411b82330cde034200cc0210eee0f1c1508643083e02e4002835b0031005e00b81f680430f1c20a40118042071c008400f8732003c1214021802207040e4869e8013002c004401f824a052a008c0110386071435140098eee0022008c6e503961a72004c12b002200240104013821a041c00f4009825600440958013078e057c0958113021a0424092837b00260d6c20f802900be03e407a802d01ba009c353812b078e056c041800904ed00a6038807280130024054803d083d009e0958013078e0c64092810d022604b41c0837b06ea017c19a83d3011a057c1fb80f9005a1acc34780cf0d8d00961e4800c8027004c011c12b0021004e0098021825604340838105003f032406840158256044c02f810d020e008a009c12b021a044c02f8105002a168c00f807706f60f2407280130019007e0958105073609dc021815902b60edc00f4011820a044c0088021006a01040a5876c803f044c02f810d020e041432d801f006a019c017870880470b1c0c1810e803f020c1f7865a803306ec0dc40178032044a00ac015002e009c2e58017003e00a4303401f8256005c00f80230d0a039425586070996185c089804f0049008e30380230053092430b4027802a005c2e58015003e091400b80230996091400b812b0226013c03d811501ca12ac303802503f61762009c03f025619dc1a28012804b0814195813b02cd008e30384cb0522008c0bd862e8047081430b401f8c6a005e09583c904e61c8200ac0150b96188c0ff8634802b04b40928015002e04ac32c8315048a0f5431085bd0c1a186c3af85fa802f04ac1e1801702560e540d48719069a007c205838106f60dfc05f811f09fe1b7a00fc719069a06a409583950886014402f807b022a0b3c00e811f0dbe07fc19d401d8df602fa00bc3350225005609580150f0a0e9200ac31f078604ac0af800d022619dc1a2806701e60054009c5f90e11003e2e280be801b057c07f815a8007004c01d8003001a048a001c013002e008c001803b00920004006800f004a007404984db003d0076131839b008a019c027805100be042c0438147047a1b54153801f064205d405a832b0e3e14ec00e82ac804b008c00780490686003400980170002199c0c48559048200940498058804b011401480510da9007629d82570a3d003e0078013002e014c01d8001010e007a007c013002e014c0068003009200041c2800f01261c943c085590a261374142834901e1003e009801700a6000c0248001013a156403e400d8046000c024801d001a003a00fc2fd0a7e095c2914017804600ec02480130736007c091839b00460124001801f0076004c0008385002e00940498231085e0e141cf855909ba14c4244831302ea068200bc0130006008c024833d04c600ec00080790ca61564036839f00fa10bc19784010a4a01a428a4003800600ec0098123004d000e01382830002009c13f80490046005c122827100b6029405083a3085e0f841cd8055000600ec009850f0a76038c2694003804e00ec024802300260e6c07d80030245009e042803b0092008c0098001004e024c01984db006100ce00080130046012401d8085004e03ec019803700ae0cc4267846909aa12dc1e7838d040a0e740ba842d0626101c26c822f054616ba02bc09300ae020428c405781261cd201bc53309a611fc28b838d0662094435e40338126073c01987350a221204293851904ae0fb2013c037004e0114030805100be021c1cf86d50e4a10bc0ba832b0802121c29d80b70a89009e1a2805300ba015c03284810a4e04fc1f6872504ae009c3a785a080cb0e3403240578eb2015a02ec53300ba1e3201bc3c5006e0a5c022864900cd00de329802700f200cc1cf842f080201f419780370a4d01f6043872480af01f402b85108067143c299852508fe145c1288032810b0124011801300020e6c14c805b002e0284052824504e2000c02a84db01da0bf2040c25705f9014e19582a88093004c011805301020214091827f00b60122042c0130046014c040812300261554029802300260204000805b00c20e7c21681110202048429f408184fe0ea41d68001070a09ac1888063044e05d406a80e906ba0f8c14f85ad033a07a4143848080fb143c125851080a7004c0488555070a0cb40a782e7089100ee075802380a6008c01d8013032200340aa40538076004c0408001002600ec011807d00a6037c0428289017a135a042c0bd09a5014e00080130076008c03e805303ca02f406b405380c6014a03ec07d010307ac32e80630b5a150203ec27f074601f421780630112104c0f2835d02ea1d8203ec3a3085e10741d4832701bd019e0228677021a017c06040238076004c000839b00fa064403380ed0102008c333820107161c9419880a68103004c000803b00fa019c07682fd0662113a033c19107360114027805b00a2017c36a808702ea062401183a305fa10bc19584010436143c29a847f0a76))) (q (ReplayFast.packedGroup 5 0x115a00bc71b0e1609f422a836b0da5001621181d7072e1a2412180050072013200ac09b0f0d004e33687108007119c001812c802300440f84009825e0022008c31b05dd002e1ba800a801b0e1c19981568013018c004801080170f04304400987021c32002c17103b1000e13a80048003002c0018001001a00140048367071e018410f81230a7e01ac0f583a3085e1004009821480131ddc010800907560eb41cf842f070e00742b1840109721d9c009c04f088500261cf842f0042004c01383870666181400481510ab5004e0118021002e0d941c784dd0aa2122400a8339051a004a00bc777002e0092013c725050612e43c885fa804b00841ea839f085e0e6c1c38725049a140406c815109b90086006806b00090036093800d0005007e1438094801b00040058777001900762b184c0801b0034013801f0e8e04940078443009e007401085310bc217a401284ac80430cdc010817d001207ac023842f0ba9009e00f8747024a003c2aa84c50c5a186c2ff8025871e1d0c12a86bc801b0034011c12b0119007600e838f0a7d007e002878904e2007c05882ba801b04940064021823a16dc1c78550801b110c02d800c801f003c00c8005025603ba00ec19b0bae12e4302813b0c7900660938002801f003c1e8854f0256000a007c127001a0d0c0018005031204ac33a400d801a000c000801703be006400787770335003e3928365071e003c06184dc8033077c04c825f0f161552006c003000a102c0958107021201fc331800d0ce9005e09c813b08ed00361db800c802b04e40f140138186003a008c26f04420ee41d3400f870e0b5a004c60504aa1882002c0230016003c002812b0012098c037400f800a04ac03b800f01f200141e4812b0012056c1318083054e0f9a007c005002204ac086800904c2003c013867704c6005c056801e802304ac0128004801f1e24002c12b022a0024133812500220f1c095815f0256044c00880f50ea2004c007819f000a04ac086801703cd004e0958113002204ac07a800f000a1d4400481ad035e043400b81dc802304ac0898011001e00240d6812b0a860432007c12b00260f1c0af8013078e04ac07a8009022604341c08375001e056c12780188027004c095810d07020dd41e9801480331c64157401586420342009c12b00260434004839905e20dfc1e3815f02b60d5c00e4013800a04ac08682f1002a0c8a002c1250012099c002400f8032090a002c00f000a0046190812b0025003e095811300521ddc0958009021a003c3b4801101ed003e004812b021a017c24e8021001204ac0028399005204341c0866f00be00fc08382c905e6) (q (ReplayFast.packedGroup 3 0x1154059801f040e082422c845d072e0022002c467000606dc00283d108a2115411d8453028a07b41f583f3072500160088005000e1afc35882b908bd00160098011000e1ae43538645002a117c22a8005026e0a0400b801b033211840068464802719b40a4801300221aac22a814508a604a4354401588ba0a9422f400780220dcc0038039015602bc35780a3013e1a940eb86ad055608a40b7807b05b21a32003c0110e2e0dcc32386af011e012c1ee800707060abc35b81f503e6038423183fb01961ad2008c01d002a022c1df816d01ce00ac22a845708b2005c09b838902ae0cdc0088460803b117c232802b03fa) (ReplayFast.packedGroup 2 0x30002053400c400188aa00140018001001e1182002c12508a9000e23380050006001c226845508be0a1c09f800908b2073420783b1012e013c097800b0e190026233800708be0f042cc4007800a11340018007027e1152003c4670006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13583 : (runProg 5 (evenMask 217) (s13583,get4 s13583 0) p13583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h3 h5 h15 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u5 Z302 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R u5 Z3971 5) u63 63) u127 127)
  have u20 := (R (R (R (R u5 Z4187 5) u63 63) u84 84) u127 127)
  have u29 := (R (R (R (R u5 Z4419 5) u63 63) u93 93) u127 127)
  have u45 := (R (R (R (R u5 Z4647 5) u63 63) u109 109) u127 127)
  have u53 := (R (R (R (R u5 Z4719 5) u63 63) u117 117) u127 127)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s13583 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u40 (R (R Z2052 u8 8) u39 39) 40),Z3708,Z5780⟩,⟨(R (R u76 Z594 76) u80 80),(R u62 (R u45 Z2351 45) 62),Z4957,(R Z6512 u37 37)⟩,⟨Z1235,Z2677,(R (R Z5276 u63 63) u127 127),Z1235⟩,⟨Z1743,(R u121 Z2963 121),Z5612,Z1743⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R Z2185 u122 122),Z3823,(R (R Z5851 u63 63) u127 127)⟩,⟨(R (R Z701 u80 80) u94 94),(R Z2396 u109 109),(R (R Z5001 u63 63) u127 127),Z6867⟩,⟨Z1391,(R Z2717 u84 84),Z5452,Z1391⟩,⟨Z1765,(R (R Z3094 u28 28) u64 64),(R (R Z5646 u63 63) u127 127),Z1765⟩⟩,⟨⟨(R u71 Z366 71),Z2240,Z3875,(R Z6036 u6 6)⟩,⟨(R u65 Z856 65),(R (R Z2505 u80 80) u104 104),(R (R Z5041 u63 63) u127 127),(R (R Z7026 u6 6) u37 37)⟩,⟨(R u62 Z1520 62),(R u126 Z2813 126),Z5474,(R u62 Z1520 62)⟩,⟨(R u40 Z1829 40),(R u126 Z3302 126),Z5696,(R u40 Z1829 40)⟩⟩,⟨⟨(R u76 Z481 76),Z2274,(R (R (R u5 Z4691 5) u63 63) u127 127),(R Z6292 u13 13)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z2610 u82 82) u122 122),Z5236,Z7792⟩,⟨(R u65 Z1689 65),(R Z2928 u104 104),Z5589,(R u65 Z1689 65)⟩,⟨Z1957,Z3458,(R (R Z5737 u63 63) u127 127),Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u45 Z2095 45) 57),Z3733,Z5799⟩,⟨(R (R Z646 u69 69) u93 93),(R u62 Z2360 62),(R (R Z4965 u63 63) u127 127),(R Z6660 u37 37)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u20 Z2681 20),(R (R Z5306 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1750,(R u62 (R u57 Z2971 57) 62),Z5618,Z1750⟩⟩,⟨⟨Z292,Z2189,Z3835,(R (R Z5856 u63 63) u127 127)⟩,⟨(R u71 Z745 71),Z2434,Z5009,(R (R (R Z6922 u6 6) u13 13) u28 28)⟩,⟨(R u90 Z1424 90),Z2772,Z5457,(R u90 Z1424 90)⟩,⟨Z1794,(R u62 Z3191 62),(R (R Z5662 u63 63) u127 127),Z1794⟩⟩,⟨⟨(R u65 Z428 65),Z2244,Z3879,Z6184⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u121 Z2535 121),(R (R Z5050 u63 63) u127 127),(R (R Z7354 u13 13) u28 28)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z2825,Z5488,(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u40 Z1836 40),(R u126 Z3306 126),(R (R Z5706 u63 63) u127 127),(R u40 Z1836 40)⟩⟩,⟨⟨(R u90 Z486 90),Z2279,Z4922,(R Z6368 u82 82)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2632,Z5241,(R (R Z1127 u82 82) u94 94)⟩,⟨(R u65 Z1698 65),(R u57 Z2945 57),Z5596,(R u65 Z1698 65)⟩,⟨(R Z1973 u104 104),Z3589,(R (R Z5751 u63 63) u127 127),(R Z1973 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2141,Z3763,(R (R Z5806 u63 63) u127 127)⟩,⟨Z652,(R u62 Z2367 62),Z4982,(R (R Z6796 u28 28) u82 82)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u20 Z2686 20),Z5434,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z1755,(R u57 Z3032 57),(R (R Z5624 u63 63) u127 127),Z1755⟩⟩,⟨⟨(R Z296 u69 69),Z2213,Z3860,Z5866⟩,⟨(R u71 Z751 71),(R (R Z2453 u109 109) u127 127),Z5015,(R (R (R Z6940 u6 6) u37 37) u80 80)⟩,⟨(R (R u29 (R Z1469 u21 21) 29) u61 61),(R u62 (R u53 Z2781 53) 62),(R (R Z5463 u63 63) u127 127),(R (R u29 (R Z1469 u21 21) 29) u61 61)⟩,⟨(R Z1813 u67 67),(R u126 Z3195 126),Z5670,(R Z1813 u67 67)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z2250,(R (R (R u5 Z4251 5) u63 63) u127 127),(R (R Z6240 u13 13) u82 82)⟩,⟨(R u20 Z974 20),(R u121 Z2548 121),Z5211,(R (R Z7529 u28 28) u82 82)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u40 Z2894 40),(R (R Z5493 u63 63) u127 127),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z1867 u104 104),Z3351,Z5712,(R Z1867 u104 104)⟩⟩,⟨⟨(R Z545 u67 67),(R u76 Z2286 76),Z4931,(R Z6428 u37 37)⟩,⟨Z1197,Z2663,Z5247,Z1197⟩,⟨(R u65 Z1704 65),(R u121 Z2955 121),Z5601,(R u65 Z1704 65)⟩,⟨(R u71 Z2019 71),Z3614,Z5759,(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2161,Z3789,Z5840⟩,⟨(R Z678 u6 6),(R u126 Z2390 126),Z4988,Z6854⟩,⟨Z1358,Z2697,Z5445,Z1358⟩,⟨Z1759,(R u121 Z3058 121),Z5636,Z1759⟩⟩,⟨⟨(R u71 Z331 71),Z2236,Z3864,(R Z5968 u13 13)⟩,⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R u40 Z2463 40),(R (R Z5020 u63 63) u127 127),(R (R Z6979 u6 6) u21 21)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R u62 Z2790 62),Z5468,(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u40 Z1819 40),(R u126 Z3202 126),(R (R Z5679 u63 63) u127 127),(R u40 Z1819 40)⟩⟩,⟨⟨(R u90 Z476 90),Z2259,(R (R (R u5 Z4587 5) u63 63) u127 127),(R (R Z6256 u13 13) u28 28)⟩,⟨(R u20 Z986 20),Z2589,Z5217,(R Z7695 u28 28)⟩,⟨(R (R Z1653 u80 80) u94 94),Z2913,(R (R Z5502 u63 63) u127 127),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3425,Z5723,(R (R Z1920 u69 69) u117 117)⟩⟩,⟨⟨(R u76 Z586 76),(R (R u45 (R Z2316 u37 37) 45) u61 61),Z4953,(R Z6484 u21 21)⟩,⟨Z1228,Z2671,Z5262,Z1228⟩,⟨Z1724,(R u121 Z2959 121),(R (R Z5607 u63 63) u127 127),Z1724⟩,⟨(R u40 Z2041 40),Z3620,Z5772,(R u40 Z2041 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2083,Z3710,(R (R Z5782 u63 63) u127 127)⟩,⟨(R (R u76 Z597 76) u80 80),(R u62 (R u45 Z2354 45) 62),Z4959,(R (R Z6548 u28 28) u37 37)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2678,(R (R Z5297 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z1744,(R (R u121 Z2964 121) u122 122),Z5614,Z1744⟩⟩,⟨⟨Z287,(R Z2186 u122 122),Z3829,(R (R Z5852 u63 63) u127 127)⟩,⟨(R (R Z702 u80 80) u94 94),Z2401,Z5002,Z6879⟩,⟨Z1393,(R Z2718 u84 84),(R (R Z5453 u63 63) u127 127),Z1393⟩,⟨Z1773,(R (R Z3097 u28 28) u64 64),(R (R Z5652 u63 63) u127 127),Z1773⟩⟩,⟨⟨(R u65 Z415 65),Z2241,Z3876,(R (R Z6040 u6 6) u13 13)⟩,⟨(R u20 Z877 20),(R (R Z2506 u80 80) u104 104),Z5044,(R Z7032 u6 6)⟩,⟨Z1553,(R u126 Z2815 126),Z5476,Z1553⟩,⟨(R u40 Z1830 40),(R u126 Z3303 126),(R (R Z5697 u63 63) u127 127),(R u40 Z1830 40)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R u76 Z2275 76),(R (R (R u5 Z4707 5) u63 63) u127 127),(R (R Z6296 u80 80) u82 82)⟩,⟨(R (R Z1100 u6 6) u21 21),(R (R Z2611 u82 82) u122 122),Z5237,Z7801⟩,⟨(R u65 Z1692 65),(R Z2930 u104 104),Z5591,(R u65 Z1692 65)⟩,⟨Z1969,Z3471,Z5740,Z1969⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2112 121),Z3735,Z5800⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u62 Z2362 62),Z4979,(R Z6664 u37 37)⟩,⟨(R u90 Z1317 90),(R u20 Z2682 20),(R (R Z5312 u63 63) u127 127),(R u90 Z1317 90)⟩,⟨Z1752,(R u57 Z3020 57),Z5619,Z1752⟩⟩,⟨⟨Z293,Z2196,Z3854,Z5860⟩,⟨(R u71 Z746 71),(R (R Z2448 u109 109) u127 127),Z5010,(R (R Z6923 u6 6) u13 13)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R u62 (R u53 Z2774 53) 62),Z5458,(R u90 (R u76 Z1432 76) 90)⟩,⟨Z1799,(R u62 Z3192 62),Z5663,Z1799⟩⟩,⟨⟨(R u65 Z430 65),Z2245,Z3881,(R Z6188 u21 21)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u121 Z2541 121),(R (R Z5056 u63 63) u127 127),(R Z7368 u13 13)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R u53 Z2826 53),Z5489,(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u40 Z1837 40),(R Z3315 u127 127),(R (R Z5707 u63 63) u127 127),(R u40 Z1837 40)⟩⟩,⟨⟨(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15),(R u76 Z2281 76),Z4924,(R Z6392 u82 82)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2635,Z5242,(R (R Z1128 u82 82) u94 94)⟩,⟨(R u65 Z1700 65),(R u57 Z2947 57),(R (R Z5597 u63 63) u127 127),(R u65 Z1700 65)⟩,⟨(R Z1976 u104 104),Z3591,(R (R Z5752 u63 63) u127 127),(R Z1976 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2157,Z3776,Z5808⟩,⟨(R Z675 u13 13),(R u62 Z2368 62),Z4984,(R Z6808 u28 28)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2693,(R (R Z5442 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z1756,(R u57 Z3033 57),Z5632,Z1756⟩⟩,⟨⟨(R Z298 u69 69),Z2217,Z3861,(R (R Z5867 u63 63) u127 127)⟩,⟨Z774,Z2454,Z5016,(R (R Z6961 u6 6) u28 28)⟩,⟨(R (R u29 (R Z1470 u13 13) 29) u61 61),(R u62 Z2783 62),Z5464,(R (R u29 (R Z1470 u13 13) 29) u61 61)⟩,⟨(R Z1814 u67 67),(R u126 Z3197 126),(R (R Z5671 u63 63) u127 127),(R Z1814 u67 67)⟩⟩,⟨⟨(R u76 Z470 76),Z2253,(R (R (R u5 Z4367 5) u63 63) u127 127),(R Z6244 u13 13)⟩,⟨(R u20 Z976 20),Z2566,Z5212,(R Z7578 u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z2900 u64 64),Z5496,(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z1869 u104 104),Z3353,Z5714,(R Z1869 u104 104)⟩⟩,⟨⟨(R u76 Z575 76),(R u76 Z2287 76),Z4932,(R Z6460 u21 21)⟩,⟨Z1222,Z2665,(R (R Z5257 u63 63) u127 127),Z1222⟩,⟨Z1706,(R u121 Z2956 121),Z5602,Z1706⟩,⟨(R u71 Z2021 71),Z3615,Z5768,(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z2162,Z3801,(R (R Z5842 u63 63) u127 127)⟩,⟨Z683,(R u126 Z2391 126),(R (R Z4990 u63 63) u127 127),Z6856⟩,⟨Z1372,Z2703,Z5447,Z1372⟩,⟨Z1760,Z3071,(R (R Z5637 u63 63) u127 127),Z1760⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z2237,Z3866,(R Z5984 u21 21)⟩,⟨(R u65 Z849 65),(R (R Z2502 u80 80) u104 104),Z5036,(R Z7007 u6 6)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R u62 Z2792 62),Z5470,(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u40 Z1824 40),(R u126 Z3207 126),Z5691,(R u40 Z1824 40)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z2270,(R u5 Z4595 5),(R Z6260 u13 13)⟩,⟨(R u20 Z989 20),Z2598,Z5219,Z7728⟩,⟨(R (R Z1655 u80 80) u94 94),Z2917,(R (R Z5507 u63 63) u127 127),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z3427,Z5732,(R (R (R Z1921 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R u76 Z587 76),(R (R u45 (R Z2318 u13 13) 45) u61 61),Z4954,(R Z6492 u21 21)⟩,⟨(R (R Z1229 u84 84) u87 87),(R u20 Z2673 20),Z5265,(R (R Z1229 u84 84) u87 87)⟩,⟨Z1726,(R u121 Z2960 121),Z5608,Z1726⟩,⟨(R u40 Z2042 40),Z3647,(R (R Z5773 u63 63) u127 127),(R u40 Z2042 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2086 57),Z3713,(R (R Z5787 u63 63) u127 127)⟩,⟨(R (R u76 Z598 76) u80 80),(R u62 (R u45 Z2356 45) 62),Z4960,(R Z6556 u28 28)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u20 Z2679 20),(R (R Z5302 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1746,(R u62 (R u57 Z2966 57) 62),Z5615,Z1746⟩⟩,⟨⟨Z290,(R Z2187 u122 122),Z3830,Z5854⟩,⟨(R (R Z704 u80 80) u94 94),(R u45 Z2402 45),Z5005,(R (R Z6901 u6 6) u13 13)⟩,⟨(R u90 Z1421 90),(R (R u53 (R Z2741 u21 21) 53) u61 61),Z5454,(R u90 Z1421 90)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z3119 u122 122),Z5653,(R (R Z1790 u3 3) u39 39)⟩⟩,⟨⟨(R u65 Z418 65),Z2242,Z3877,(R (R Z6056 u6 6) u21 21)⟩,⟨Z917,(R u57 (R u53 Z2512 53) 57),(R (R Z5046 u63 63) u127 127),Z7263⟩,⟨(R u29 Z1554 29),(R u126 Z2816 126),Z5478,(R u29 Z1554 29)⟩,⟨(R u40 Z1831 40),(R u126 Z3304 126),(R (R Z5701 u63 63) u127 127),(R u40 Z1831 40)⟩⟩,⟨⟨(R u90 Z483 90),(R u76 Z2277 76),(R (R (R u5 Z4727 5) u63 63) u127 127),(R (R Z6304 u21 21) u80 80)⟩,⟨Z1105,(R (R Z2612 u82 82) u122 122),Z5238,Z7813⟩,⟨(R u65 Z1694 65),(R u57 Z2939 57),Z5592,(R u65 Z1694 65)⟩,⟨(R Z1971 u104 104),Z3472,(R (R Z5742 u63 63) u127 127),(R Z1971 u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u121 Z2117 121),Z3739,(R (R Z5801 u63 63) u127 127)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u62 Z2364 62),Z4980,(R (R Z6715 u6 6) u13 13)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R u20 Z2684 20),Z5431,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z1753,(R u57 Z3021 57),Z5620,Z1753⟩⟩,⟨⟨(R Z294 u69 69),Z2207,Z3858,(R (R Z5861 u63 63) u127 127)⟩,⟨(R u71 Z748 71),(R (R Z2450 u109 109) u127 127),(R (R Z5011 u63 63) u127 127),(R (R Z6925 u6 6) u13 13)⟩,⟨(R u90 Z1433 90),(R u62 (R u53 Z2777 53) 62),Z5459,(R u90 Z1433 90)⟩,⟨Z1805,(R u62 Z3193 62),Z5665,Z1805⟩⟩,⟨⟨(R u65 Z431 65),Z2247,(R (R (R u5 Z4119 5) u63 63) u127 127),Z6192⟩,⟨(R (R Z967 u67 67) u84 84),(R u121 Z2542 121),Z5209,(R Z7459 u80 80)⟩,⟨Z1606,(R (R (R Z2875 u87 87) u117 117) u127 127),Z5491,Z1606⟩,⟨Z1846,Z3335,Z5710,Z1846⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15),(R u76 Z2283 76),Z4925,(R Z6404 u21 21)⟩,⟨(R u20 Z1193 20),Z2637,Z5244,(R u20 Z1193 20)⟩,⟨(R u65 Z1701 65),(R (R u57 Z2948 57) u61 61),Z5598,(R u65 Z1701 65)⟩,⟨(R u71 Z2016 71),Z3595,Z5754,(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2159,Z3778,(R (R Z5815 u63 63) u127 127)⟩,⟨(R (R Z676 u6 6) u13 13),(R u126 Z2386 126),Z4985,(R Z6829 u28 28)⟩,⟨Z1341,Z2694,Z5443,Z1341⟩,⟨Z1757,(R u121 Z3046 121),Z5633,Z1757⟩⟩,⟨⟨(R u71 Z320 71),Z2220,Z3862,(R (R Z5872 u63 63) u127 127)⟩,⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R u40 Z2459 40),Z5018,(R (R Z6965 u6 6) u37 37)⟩,⟨(R (R u29 (R (R Z1472 u13 13) u21 21) 29) u61 61),(R u62 Z2786 62),Z5466,(R (R u29 (R (R Z1472 u13 13) u21 21) 29) u61 61)⟩,⟨(R Z1815 u67 67),(R u126 Z3198 126),Z5673,(R Z1815 u67 67)⟩⟩,⟨⟨(R u90 Z472 90),Z2254,(R (R (R u5 Z4467 5) u63 63) u127 127),(R (R Z6248 u13 13) u21 21)⟩,⟨(R u20 Z977 20),Z2581,Z5213,(R Z7595 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),Z2909,(R (R Z5498 u63 63) u127 127),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z1870 u104 104),Z3355,Z5715,(R Z1870 u104 104)⟩⟩,⟨⟨(R u76 Z576 76),(R u76 Z2288 76),Z4934,(R Z6468 u21 21)⟩,⟨Z1223,Z2666,Z5258,Z1223⟩,⟨Z1712,(R u121 Z2957 121),Z5603,Z1712⟩,⟨(R u71 Z2023 71),Z3616,Z5769,(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z2180,Z3803,Z5844⟩,⟨Z696,(R u126 Z2393 126),Z4992,Z6859⟩,⟨Z1378,Z2704,Z5448,Z1378⟩,⟨Z1761,(R Z3092 u64 64),(R (R Z5642 u63 63) u127 127),Z1761⟩⟩,⟨⟨(R u71 Z361 71),Z2238,Z3873,(R Z5992 u28 28)⟩,⟨(R u65 Z851 65),(R Z2503 u80 80),Z5037,(R (R Z7016 u6 6) u37 37)⟩,⟨(R u62 Z1515 62),(R u126 Z2809 126),Z5471,(R u62 Z1515 62)⟩,⟨(R u40 Z1825 40),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5692 u63 63) u127 127),(R u40 Z1825 40)⟩⟩,⟨⟨(R u76 Z479 76),(R u76 Z2272 76),(R (R (R u5 Z4619 5) u63 63) u127 127),(R Z6268 u13 13)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z2607 u122 122),(R (R Z5221 u63 63) u127 127),(R Z7739 u28 28)⟩,⟨(R (R Z1656 u80 80) u94 94),Z2922,Z5587,(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z3451,Z5733,(R (R (R Z1923 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R u76 Z588 76),(R (R u45 (R (R Z2320 u13 13) u37 37) 45) u61 61),Z4955,Z6500⟩,⟨(R (R Z1230 u84 84) u87 87),Z2674,(R (R Z5267 u63 63) u127 127),(R (R Z1230 u84 84) u87 87)⟩,⟨Z1729,(R u121 Z2961 121),Z5610,Z1729⟩,⟨(R u40 Z2044 40),Z3677,Z5776,(R u40 Z2044 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u45 Z2089 45) 57),Z3716,(R (R Z5788 u63 63) u127 127)⟩,⟨Z626,(R u62 (R u45 Z2358 45) 62),Z4963,(R Z6580 u37 37)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2680,Z5304,(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1749,(R u62 (R u57 Z2970 57) 62),(R (R Z5616 u63 63) u127 127),Z1749⟩⟩,⟨⟨Z291,(R Z2188 u122 122),Z3833,Z5855⟩,⟨(R u71 Z742 71),Z2432,Z5006,(R (R (R Z6920 u6 6) u13 13) u21 21)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R u53 (R (R Z2744 u21 21) u37 37) 53) u61 61),Z5455,(R u90 (R u76 Z1423 76) 90)⟩,⟨Z1793,(R Z3120 u122 122),Z5656,Z1793⟩⟩,⟨⟨(R u65 Z424 65),Z2243,Z3878,(R (R Z6080 u6 6) u37 37)⟩,⟨(R u20 Z926 20),(R u57 (R u53 Z2518 53) 57),Z5048,(R (R (R Z7310 u13 13) u28 28) u82 82)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R u126 Z2818 126),(R (R Z5480 u63 63) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u40 Z1835 40),(R u126 Z3305 126),Z5705,(R u40 Z1835 40)⟩⟩,⟨⟨(R u90 Z485 90),(R u76 Z2278 76),(R (R (R u5 Z4731 5) u63 63) u127 127),(R (R Z6328 u37 37) u80 80)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2613,Z5240,(R (R Z1124 u82 82) u94 94)⟩,⟨(R u65 Z1695 65),(R u57 Z2940 57),Z5595,(R u65 Z1695 65)⟩,⟨(R Z1972 u104 104),Z3528,Z5744,(R Z1972 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2136,Z3741,Z5804⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u62 Z2365 62),Z4981,(R (R Z6721 u6 6) u28 28)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u20 Z2685 20),Z5433,(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z1754,(R u57 Z3022 57),Z5622,Z1754⟩⟩,⟨⟨(R Z295 u69 69),Z2210,Z3859,(R (R Z5862 u63 63) u127 127)⟩,⟨(R u71 Z749 71),(R (R Z2451 u109 109) u127 127),Z5014,(R (R (R Z6926 u6 6) u13 13) u37 37)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R u62 (R u53 Z2780 53) 62),Z5461,(R u90 (R u76 Z1436 76) 90)⟩,⟨Z1808,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5666,Z1808⟩⟩,⟨⟨Z440,Z2248,(R u5 Z4195 5),(R Z6212 u37 37)⟩,⟨(R u20 Z973 20),(R u121 Z2547 121),Z5210,(R (R Z7491 u28 28) u82 82)⟩,⟨Z1614,(R (R (R Z2877 u87 87) u117 117) u127 127),Z5492,Z1614⟩,⟨(R Z1865 u104 104),Z3337,Z5711,(R Z1865 u104 104)⟩⟩,⟨⟨(R u76 Z529 76),(R u76 Z2284 76),Z4926,Z6424⟩,⟨(R u20 Z1195 20),Z2660,(R (R Z5246 u63 63) u127 127),(R u20 Z1195 20)⟩,⟨(R u65 Z1703 65),(R u121 Z2954 121),Z5599,(R u65 Z1703 65)⟩,⟨(R u71 Z2018 71),Z3596,Z5758,(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2160,Z3782,(R (R Z5816 u63 63) u127 127)⟩,⟨(R (R Z677 u6 6) u13 13),(R u126 Z2388 126),Z4986,(R Z6846 u28 28)⟩,⟨Z1355,Z2695,Z5444,Z1355⟩,⟨Z1758,(R u121 Z3047 121),Z5635,Z1758⟩⟩,⟨⟨(R u71 Z322 71),Z2223,Z3863,(R Z5956 u6 6)⟩,⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z2461,Z5019,(R (R (R Z6976 u6 6) u21 21) u37 37)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R u62 Z2789 62),Z5467,(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z1817 u67 67),(R u126 Z3201 126),Z5678,(R Z1817 u67 67)⟩⟩,⟨⟨Z473,Z2256,(R (R (R u5 Z4551 5) u63 63) u127 127),(R Z6252 u13 13)⟩,⟨(R u20 Z980 20),Z2582,Z5215,Z7628⟩,⟨Z1637,Z2911,Z5500,Z1637⟩,⟨(R (R Z1919 u69 69) u109 109),Z3422,(R (R Z5716 u63 63) u127 127),(R (R Z1919 u69 69) u109 109)⟩⟩,⟨⟨(R u76 Z582 76),Z2289,(R (R Z4936 u63 63) u127 127),(R (R Z6472 u21 21) u37 37)⟩,⟨Z1224,(R u20 Z2670 20),Z5261,Z1224⟩,⟨Z1723,(R u121 Z2958 121),Z5605,Z1723⟩,⟨(R Z2024 u104 104),Z3619,Z5771,(R Z2024 u104 104)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z2183 u122 122),Z3806,(R (R Z5846 u63 63) u127 127)⟩,⟨(R (R Z699 u80 80) u94 94),(R u126 Z2394 126),Z4995,Z6861⟩,⟨Z1384,(R Z2715 u84 84),Z5451,Z1384⟩,⟨Z1764,(R (R Z3093 u28 28) u64 64),Z5644,Z1764⟩⟩,⟨⟨(R u71 Z363 71),Z2239,Z3874,(R Z6008 u37 37)⟩,⟨(R u65 Z853 65),(R (R Z2504 u80 80) u104 104),Z5039,(R (R Z7024 u6 6) u37 37)⟩,⟨(R u62 Z1516 62),(R u126 Z2812 126),(R (R Z5472 u63 63) u127 127),(R u62 Z1516 62)⟩,⟨Z1828,(R u126 Z3301 126),Z5695,Z1828⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z2273,(R (R (R u5 Z4671 5) u63 63) u127 127),(R (R Z6272 u13 13) u37 37)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z2608 u82 82) u122 122),Z5235,(R (R Z7756 u28 28) u37 37)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z2925 u104 104),Z5588,(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z1949 u6 6) u37 37),Z3452,Z5735,(R (R Z1949 u6 6) u37 37)⟩⟩,⟨⟨(R u76 Z592 76),Z2348,Z4956,Z6508⟩,⟨(R (R Z1231 u84 84) u87 87),(R u20 Z2675 20),Z5268,(R (R Z1231 u84 84) u87 87)⟩,⟨Z1741,(R u121 Z2962 121),Z5611,Z1741⟩,⟨(R u40 Z2047 40),Z3692,(R (R Z5778 u63 63) u127 127),(R u40 Z2047 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13583 ok13583)
