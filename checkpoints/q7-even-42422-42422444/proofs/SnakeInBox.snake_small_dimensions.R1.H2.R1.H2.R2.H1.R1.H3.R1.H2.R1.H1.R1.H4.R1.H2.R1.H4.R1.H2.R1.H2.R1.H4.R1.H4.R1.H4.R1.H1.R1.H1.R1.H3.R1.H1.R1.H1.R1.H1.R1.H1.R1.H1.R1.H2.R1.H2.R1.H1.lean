import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s15583 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 128658162139236) (lf 286725) (lf 286725)) (lf 483379) (lf 1144037465621381278) (lf 7379508363183486566428)) (node (node (lf 1204243) (lf 6124985642184786214924) (lf 1204243) (lf 1204243)) (lf 13624713411) (lf 140203907735759) (lf 8634085127377715462188)) (node (node (lf 86322065875085) (lf 8191210137324945391642) (lf 86322065875085) (lf 86322065875085)) (lf 57729796874249) (lf 140203706269886) (lf 131953878499386)) (node (node (lf 12416508069) (lf 999906875724660804) (lf 12416508069) (lf 12416508069)) (lf 14698586323) (lf 3342663) (lf 139651667968076))) (node (node (node (lf 4630814725) (lf 9150666053121420951658) (lf 4630814725) (lf 4630814725)) (lf 828761849185206420) (lf 15772459235) (lf 9150539909450900865052)) (node (node (lf 5704687637) (lf 828750301761896460) (lf 5704687637) (lf 5704687637)) (lf 117111478853827) (lf 1974510) (lf 9371846808334429126708)) (node (node (lf 12819112095) (lf 8191210142822503530532) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 3162383) (lf 112163608428616)) (node (lf 10994736881380318601250) (lf 117112082825364) (lf 3359067) (lf 9150611997831264501844))) (node (node (node (lf 9887797112474236461060) (lf 7305631303900850290696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 855786745484361882) (lf 125909249589412) (lf 9150611967044938924060)) (node (node (lf 1237138) (lf 828752501322055700) (lf 1237138) (lf 1237138)) (lf 7822338331541218279556) (lf 1728691) (lf 9150566944242804670516)) (node (node (lf 88521290514576) (lf 107764488208452) (lf 88521290514576) (lf 88521290514576)) (lf 1495239061920104516) (lf 3195179) (lf 119860189937736)) (node (lf 1433647) (lf 136904298930377) (lf 3285391) (lf 1835104))) (node (node (node (lf 113261375897744) (lf 8191210127429340741640) (lf 113261375897744) (lf 113261375897744)) (lf 140200551866527) (lf 131407411962027) (lf 8412634126500250615852)) (node (node (lf 102815008776339) (lf 909808493958610964) (lf 102815008776339) (lf 102815008776339)) (lf 57729259987013) (lf 1693419988130267224) (lf 109963645616186)) (node (node (lf 12013887651) (lf 8191237178713918963774) (lf 12013887651) (lf 12013887651)) (lf 7449731143) (lf 3408183) (lf 9372026963314640552008)) (node (lf 16040452267) (lf 122060489179290) (lf 3391869) (lf 139654620758136)))) (node (node (node (node (lf 1204357) (lf 8855491123045232099428) (lf 1204357) (lf 1204357)) (lf 12550824099) (lf 53332690018337) (lf 9150395794262824747036)) (node (node (lf 10403094675) (lf 7010429357724455305228) (lf 10403094675) (lf 10403094675)) (lf 14161600707) (lf 1144046262788374734) (lf 8855464070661142249516)) (node (node (lf 720662262378037388) (lf 999900283084193824) (lf 720662262378037388) (lf 720662262378037388)) (lf 119310502125705) (lf 3318163) (lf 123157785346106)) (node (node (lf 11879620745) (lf 972886377069412422) (lf 11879620745) (lf 11879620745)) (lf 14698569875) (lf 3457357) (lf 123159530176596))) (node (node (node (lf 13221568645) (lf 855777395541000234) (lf 13221568645) (lf 13221568645)) (lf 16711622837) (lf 15772442787) (lf 128653330300956)) (node (node (lf 117110136283283) (lf 882806691430170636) (lf 117110136283283) (lf 117110136283283)) (lf 125908377182403) (lf 1974448) (lf 8265096207105371308084)) (node (node (lf 14966579355) (lf 972878685991010346) (lf 14966579355) (lf 14966579355)) (lf 129207314800843) (lf 3293455) (lf 116561655005256)) (node (lf 1053944578930204834) (lf 66526963769429) (lf 3342687) (lf 136353669906516))) (node (node (node (lf 918828891648401540) (lf 747672311913824264) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482925) (lf 62129454227529) (lf 136349911810076)) (node (node (lf 2214780937) (lf 8191093040436098662420) (lf 2214780937) (lf 2214780937)) (lf 8412670172896167501956) (lf 958549) (lf 9150593965840568942644)) (node (node (lf 123156108116112) (lf 972886383511928902) (lf 123156108116112) (lf 123156108116112)) (lf 13758972100) (lf 3457325) (lf 9150593976835685220424)) (node (lf 7449485359) (lf 136354476007624) (lf 3482023) (lf 1867876))) (node (node (node (lf 3288473609) (lf 7969876220142187741192) (lf 3288473609) (lf 3288473609)) (lf 139650795946142) (lf 130857655943338) (lf 116559775957036)) (node (node (lf 981886983952629915) (lf 828750302432985110) (lf 981886983952629915) (lf 981886983952629915)) (lf 44535120453641) (lf 136905708208312) (lf 9150485882748046737466)) (node (node (lf 55528894341157) (lf 7969885257028256448574) (lf 55528894341157) (lf 55528894341157)) (lf 16040714443) (lf 3522875) (lf 8855392030659290234956)) (node (lf 1450033) (lf 69825498701855) (lf 3506557) (lf 136354072559706)))) (node (node (node (node (lf 1597587) (lf 9372026978707803340900) (lf 1597587) (lf 1597587)) (lf 1387172460461703188) (lf 1585320401457315872) (lf 8043681221830785957916)) (node (node (lf 12013723795) (lf 666609716033650700) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 1144046262788145326) (lf 9150638997438796218412)) (node (node (lf 2080595991) (lf 855771897110446112) (lf 2080595991) (lf 2080595991)) (lf 118760746303624) (lf 3178761) (lf 9150611983537613340730)) (node (lf 101166882275492) (lf 12544308436063486623764) (lf 3244369) (lf 131955623329876))) (node (node (node (lf 11074183301) (lf 7305577260705321746440) (lf 11074183301) (lf 11074183301)) (lf 1414164371814629418) (lf 57731139018789) (lf 9150566931048665137180)) (node (node (lf 954848892909928580) (lf 8781505939988143390732) (lf 954848892909928580) (lf 954848892909928580)) (lf 125908377215173) (lf 811091) (lf 9150539922645040398388)) (node (node (lf 1318945) (lf 909831590682116158) (lf 1318945) (lf 1318945)) (lf 1053962173398221003) (lf 3326235) (lf 119860189937736)) (node (lf 26941055082509) (lf 8120901717) (lf 3424613) (lf 9371999948313946046548))) (node (node (node (lf 647199) (lf 101164197216264) (lf 647199) (lf 647199)) (lf 1564735) (lf 1621361844068098120) (lf 9372062967922403770396)) (node (node (lf 5972959241) (lf 891813891221798932) (lf 5972959241) (lf 5972959241)) (lf 179225630400578) (lf 991351) (lf 9150611980239078457396)) (node (node (lf 2886000675) (lf 111063023288394) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 3309873) (lf 9371972920119112007752)) (node (lf 4228243495) (lf 1558297154224275530) (lf 3408249) (lf 139653278580836))) (node (node (node (lf 5436219409) (lf 891787499989942280) (lf 5436219409) (lf 5436219409)) (lf 21475344416) (lf 69826572574827) (lf 9150539918246993887276)) (node (node (lf 18143888236557) (lf 999900282413105174) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852101) (lf 1720444884563640414) (lf 9150503897146556252218)) (node (node (lf 12148056197) (lf 104460584615998) (lf 12148056197) (lf 12148056197)) (lf 53331750395977) (lf 3440961) (lf 9150593979034708475980)) (node (lf 16174686381) (lf 140202833862875) (lf 3408255) (lf 125359358771296)))) (node (node (node (node (lf 872488965) (lf 139653681234026) (lf 872488965) (lf 872488965)) (lf 12148170917) (lf 123709958062240) (lf 9371846795140289593372)) (node (node (lf 7748434236364146507923) (lf 8781316788803793485836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 55531042086981) (lf 62129856913457) (lf 7822320306140008218676)) (node (node (lf 6375596055) (lf 891800692518862880) (lf 6375596055) (lf 6375596055)) (lf 12175256455500821782594) (lf 3326217) (lf 139650460008506)) (node (lf 1400875) (lf 117112149942421) (lf 3424597) (lf 9371954912317672259668))) (node (node (node (lf 13490004101) (lf 675614716265152520) (lf 13490004101) (lf 13490004101)) (lf 12819325083) (lf 13134604255219358924836) (lf 9150593952646429409308)) (node (node (lf 954862087519248516) (lf 828750302298767380) (lf 954862087519248516) (lf 954862087519248516)) (lf 117111747289221) (lf 2023635) (lf 1474612)) (node (node (lf 6509830173) (lf 104465953521726) (lf 6509830173) (lf 6509830173)) (lf 44535388921925) (lf 3162407) (lf 128656283091016)) (node (lf 11611234469) (lf 8120901705) (lf 3342697) (lf 125358956118106))) (node (node (node (lf 1695889) (lf 7231979435594699227144) (lf 1695889) (lf 1695889)) (lf 1040447) (lf 1630363545429098570) (lf 9150395803058917769260)) (node (node (lf 10404368998033204142098) (lf 999900282278887444) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13826056386) (lf 2039929) (lf 139650057355316)) (node (node (lf 15235063971) (lf 1071975470918910040) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 3473717) (lf 139651399532616)) (node (lf 12819243183) (lf 122610245066907) (lf 3539321) (lf 131957099724906))) (node (node (node (lf 10805715081) (lf 5534689831825006821388) (lf 10805715081) (lf 10805715081)) (lf 4765294659) (lf 13503584177088541343790) (lf 136350985551916)) (node (node (lf 1279039888305635340) (lf 828750302701420570) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 48933166948361) (lf 140203773386943) (lf 9150539925943575281722)) (node (node (lf 161631296610338) (lf 891820483728162884) (lf 161631296610338) (lf 161631296610338)) (lf 101553901283135817486237712) (lf 3162439) (lf 9371972922318135263308)) (node (lf 434227) (lf 140202699612319) (lf 7822194192156302082076) (lf 136354475212896))))) (node (node (node (node (node (lf 548869) (lf 131956697071716) (lf 548869) (lf 548869)) (lf 12550840499) (lf 1144036915530023070) (lf 8264952078723155656732)) (node (node (lf 1812111379) (lf 6272559594774731063308) (lf 1812111379) (lf 1812111379)) (lf 14161584323) (lf 140203907735727) (lf 9150593961442522431532)) (node (node (lf 88521223348365) (lf 7010555469509138186272) (lf 88521223348365) (lf 88521223348365)) (lf 57730333745161) (lf 3187075) (lf 139650460008506)) (node (node (lf 12416589991) (lf 107759119499332) (lf 12416589991) (lf 12416589991)) (lf 14295916739) (lf 3195211) (lf 9150639015030982262860))) (node (node (node (lf 9463472261) (lf 9372063010803357253738) (lf 9463472261) (lf 9463472261)) (lf 4228177943) (lf 15369789635) (lf 9371900838335818137628)) (node (node (lf 29139004465157) (lf 7010483400919983849484) (lf 29139004465157) (lf 29139004465157)) (lf 125907571876035) (lf 16175186096) (lf 8412634130898297126964)) (node (node (lf 14966595743) (lf 8781505953182282924068) (lf 14966595743) (lf 14966595743)) (lf 129206375243971) (lf 3211535) (lf 8855355999663247949896)) (node (lf 837765199746654370) (lf 118761551593620) (lf 3391835) (lf 9371972926716181774420))) (node (node (node (lf 9887797121270329483268) (lf 720650712538939400) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532085) (lf 125909249589412) (lf 9371972895929856196636)) (node (node (lf 1294487) (lf 7231862348601457147924) (lf 1294487) (lf 1294487)) (lf 8412634141899923931268) (lf 135255098540210) (lf 8412724202890844700724)) (node (node (lf 1008894837821505680) (lf 972885284000301124) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1495237412451287052) (lf 3260715) (lf 8412724213885960978504)) (node (lf 3288719403) (lf 123159866671304) (lf 3309935) (lf 131956428636256))) (node (node (node (lf 1187857) (lf 855758702970912776) (lf 1187857) (lf 1187857)) (lf 105015844126878) (lf 131407411765419) (lf 112161729380396)) (node (node (lf 120409073901723) (lf 999880487445594132) (lf 120409073901723) (lf 120409073901723)) (lf 40136939708425) (lf 136905775325369) (lf 8265042167208377647162)) (node (node (lf 15235113123) (lf 882809987549134910) (lf 15235113123) (lf 15235113123)) (lf 7449862223) (lf 3359035) (lf 9372062992111659581512)) (node (lf 12819226791) (lf 120410617757850) (lf 3416479) (lf 9150593986731289870426)))) (node (node (node (node (lf 1335429) (lf 9150639028225121796196) (lf 1335429) (lf 1335429)) (lf 12550824083) (lf 53332689952801) (lf 9371756723147742019612)) (node (node (lf 12013707411) (lf 7231790286609372577804) (lf 12013707411) (lf 12013707411)) (lf 15235342531) (lf 1144046262788374702) (lf 9150611975841031946284)) (node (node (lf 1302559) (lf 101165808025632) (lf 1302559) (lf 1302559)) (lf 119310502109321) (lf 3416479) (lf 9150593969139103825978)) (node (node (lf 12416491657) (lf 108858631127110) (lf 12416491657) (lf 12416491657)) (lf 46734814781461) (lf 3490125) (lf 125358553464916))) (node (node (node (lf 10000375941) (lf 999903578733396030) (lf 10000375941) (lf 10000375941)) (lf 16644513972) (lf 1053967672365564066) (lf 131951865233436)) (node (node (lf 117108525670533) (lf 909828289194442764) (lf 117108525670533) (lf 117108525670533)) (lf 117111747322053) (lf 974947) (lf 8412670159695316156468)) (node (node (lf 12819095703) (lf 8781505956480817807402) (lf 12819095703) (lf 12819095703)) (lf 129207314768067) (lf 3326223) (lf 8855392028460266979400)) (node (lf 1417261) (lf 6510288981) (lf 3408225) (lf 139652204838996))) (node (node (node (lf 918828892453732493) (lf 7305676339897124077576) (lf 918828892453732493) (lf 918828892453732493)) (lf 1482909) (lf 66527500738633) (lf 139648446742556)) (node (node (lf 5972959255) (lf 828755799856988180) (lf 5972959255) (lf 5972959255)) (lf 1468216364308684866) (lf 958517) (lf 9371954894725486215220)) (node (node (lf 1335331) (lf 108864000032838) (lf 1335331) (lf 1335331)) (lf 13758972044) (lf 3522861) (lf 9371954905720602493000)) (node (lf 3154468903) (lf 1117015867454554312) (lf 3359091) (lf 128658162139236))) (node (node (node (lf 5435957257) (lf 882780300735184904) (lf 5435957257) (lf 5435957257)) (lf 1144019321196232862) (lf 129207784521898) (lf 8412670155297269645356)) (node (node (lf 981886983952621714) (lf 855785094336987158) (lf 981886983952621714) (lf 981886983952621714)) (lf 57730333745223) (lf 16711876792) (lf 9371846811632964010042)) (node (node (lf 10773348923200854310916) (lf 891817186803892286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14966972615) (lf 3350935) (lf 9150539935839179931724)) (node (lf 7583703085) (lf 12913153249393756454942) (lf 3539325) (lf 139652607492186)))) (node (node (node (node (lf 1597603) (lf 9372063007504822370404) (lf 1597603) (lf 1597603)) (lf 11363716796102272647188) (lf 1585320401054597152) (lf 8265042150715703230492)) (node (node (lf 14161207443) (lf 7969660049559096819724) (lf 14161207443) (lf 14161207443)) (lf 46734412161093) (lf 1144045712696787118) (lf 9371999926323713490988)) (node (node (lf 4228112411) (lf 882793493264105504) (lf 4228112411) (lf 4228112411)) (lf 118760746287240) (lf 3211529) (lf 9371972912422530613306)) (node (lf 101166211170440) (lf 12544308436063486509076) (lf 3293521) (lf 136353669906516))) (node (node (node (lf 13221666949) (lf 666607517010395144) (lf 13221666949) (lf 13221666949)) (lf 1414164371814629402) (lf 13134604255219359170628) (lf 8412724189696705167388)) (node (node (lf 954862087519248530) (lf 828744804740546580) (lf 954862087519248530) (lf 954862087519248530)) (lf 117111478853765) (lf 679987) (lf 9371900851529957670964)) (node (node (lf 2214846493) (lf 104465953325118) (lf 2214846493) (lf 2214846493)) (lf 1053962173263995074) (lf 3490077) (lf 123158724870216)) (node (lf 1351106279510458404) (lf 66526963769417) (lf 3457381) (lf 9150666041026793046100))) (node (node (node (lf 1216014783430770704) (lf 972878683709308936) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 516155) (lf 13282196226605860028488) (lf 7822230229749414133804)) (node (node (lf 1269787) (lf 909828289731313684) (lf 1269787) (lf 1269787)) (lf 113263121064130) (lf 1040503) (lf 128654940913716)) (node (node (lf 11208532131) (lf 118759604551760) (lf 11208532131) (lf 11208532131)) (lf 5436465227) (lf 3375413) (lf 128656283091016)) (node (lf 7449468967) (lf 1558297154224275482) (lf 3424633) (lf 1966192))) (node (node (node (lf 9731940489) (lf 972852292208951304) (lf 9731940489) (lf 9731940489)) (lf 175926021586976) (lf 62129856929871) (lf 9371900847131911159852)) (node (node (lf 15944730714125) (lf 8191210135125922136086) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874309) (lf 1720444884563640382) (lf 8265096210403906191418)) (node (node (lf 15369412773) (lf 1071961172301447230) (lf 15369412773) (lf 15369412773)) (lf 62128917192781) (lf 3522881) (lf 125358016593996)) (node (lf 16174686353) (lf 123710025195679) (lf 3506559) (lf 8634103170363527299168)))) (node (node (node (node (lf 2483101701) (lf 136355548954736) (lf 2483101701) (lf 2483101701)) (lf 12148170901) (lf 15101313184) (lf 112160655638556)) (node (node (lf 1220629) (lf 828747003226963980) (lf 1220629) (lf 1220629)) (lf 55531042021381) (lf 62129856716849) (lf 8265042163909842763828)) (node (node (lf 6375858207) (lf 891800694129475616) (lf 6375858207) (lf 6375858207)) (lf 12175328513094859710530) (lf 3260685) (lf 9150666026733141884986)) (node (lf 58827831877675) (lf 119311307415701) (lf 3473749) (lf 125358553464916))) (node (node (node (lf 13490069641) (lf 675614717875765256) (lf 13490069641) (lf 13490069641)) (lf 12550824091) (lf 125909316706469) (lf 9371954881531346681884)) (node (node (lf 253975) (lf 7010483405318030360596) (lf 253975) (lf 253975)) (lf 125907840311429) (lf 2023603) (lf 128654940913716)) (node (node (lf 794657) (lf 1071961177267748926) (lf 794657) (lf 794657)) (lf 44535388921869) (lf 3309863) (lf 131954818023496)) (node (lf 11611234445) (lf 123709622493385) (lf 3359083) (lf 1785946))) (node (node (node (lf 1433759) (lf 7305766411889671651336) (lf 1433759) (lf 1433759)) (lf 8523341855) (lf 1630363545429098538) (lf 109962706092076)) (node (node (lf 10404369013426501148690) (lf 101165002719252) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1646665) (lf 13872496543863466164312) (lf 9150639001836842729524)) (node (node (lf 11476983971) (lf 7305793463174249873470) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3506485) (lf 8855491107652069310536)) (node (lf 16040468655) (lf 122610245001371) (lf 3187075) (lf 136355146301546))) (node (node (node (lf 11879456905) (lf 5682263784414951669772) (lf 11879456905) (lf 11879456905)) (lf 5033730115) (lf 140203907735787) (lf 9150566939844758159404)) (node (node (lf 1279038238836817932) (lf 7010483408616565243930) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 57729259970569) (lf 140204243271902) (lf 9371900854828492554298)) (node (node (lf 11745419427) (lf 7969885260326791331908) (lf 11745419427) (lf 11745419427)) (lf 101553901350691461298454544) (lf 3211591) (lf 128656551526476)) (node (lf 3959857203) (lf 1144037465621479630) (lf 8412490002516081475612) (lf 9150639026026098540640))))) (node (node (node (node (node (lf 548899) (lf 136354743648356) (lf 548899) (lf 548899)) (lf 12148170915) (lf 1843297) (lf 98966515908636)) (node (node (lf 1812127763) (lf 6493920523659648335884) (lf 1812127763) (lf 1812127763)) (lf 15235326147) (lf 140203773485263) (lf 9371954890327439704108)) (node (node (lf 10805813397) (lf 855785095008075808) (lf 10805813397) (lf 10805813397)) (lf 119310502125765) (lf 3195139) (lf 9150566947541339553850)) (node (node (lf 12416508041) (lf 8191327254005001420868) (lf 12416508041) (lf 12416508041)) (lf 14295916691) (lf 3293515) (lf 9371999943915899535436))) (node (node (node (lf 10000343173) (lf 9372063014101892137072) (lf 10000343173) (lf 10000343173)) (lf 1396180759832051750) (lf 15369789603) (lf 125354795368476)) (node (node (lf 46732801187861) (lf 7010528436916257636364) (lf 46732801187861) (lf 46732801187861)) (lf 117111747289283) (lf 16175186096) (lf 8633995059783214399540)) (node (node (lf 10671579287) (lf 909828290939273254) (lf 10671579287) (lf 10671579287)) (lf 129207314784459) (lf 3244303) (lf 116561655005256)) (node (lf 1053937981860438178) (lf 1777753) (lf 3277151) (lf 128657088397396))) (node (node (node (lf 112709673787525) (lf 7305658325498614562824) (lf 112709673787525) (lf 112709673787525)) (lf 1532077) (lf 15369535652) (lf 128653330300956)) (node (node (lf 2214780949) (lf 7305649324896429572116) (lf 2214780949) (lf 2214780949)) (lf 8412670170696942895236) (lf 991349) (lf 123157382692916)) (node (node (lf 123156108132508) (lf 107764488405060) (lf 123156108132508) (lf 123156108132508)) (lf 1495239061920055308) (lf 3309867) (lf 123158724870216)) (node (lf 3288719399) (lf 136354476007636) (lf 3342703) (lf 136354475212896))) (node (node (node (lf 1140957193) (lf 7305793433487435923464) (lf 1140957193) (lf 1140957193)) (lf 139650796044462) (lf 130857656139978) (lf 8633995055385167888428)) (node (node (lf 120409073868947) (lf 7010456384819777716246) (lf 120409073868947) (lf 120409073868947)) (lf 48933703852103) (lf 16712122584) (lf 109963645616186)) (node (node (lf 8338730055520019054755) (lf 8781532989073698357310) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893198023) (lf 3391803) (lf 116561923440716)) (node (lf 16040452263) (lf 1826911) (lf 3441021) (lf 125358956118106)))) (node (node (node (node (lf 1597573) (lf 9371999957110039068772) (lf 1597573) (lf 1597573)) (lf 837768498751226002) (lf 53332287299617) (lf 7822320292945868685340)) (node (node (lf 14161191059) (lf 7305577262904345001996) (lf 14161191059) (lf 14161191059)) (lf 14161633475) (lf 1080995317913600174) (lf 136350985551916)) (node (node (lf 2214846487) (lf 855771895499833376) (lf 2214846487) (lf 2214846487)) (lf 118760746303684) (lf 3449251) (lf 9371954898024021098554)) (node (node (lf 12416589961) (lf 972886378143219782) (lf 12416589961) (lf 12416589961)) (lf 48933972254741) (lf 3178833) (lf 1736788))) (node (node (node (lf 11074117765) (lf 5460866824533992112136) (lf 11074117765) (lf 11074117765)) (lf 1531963) (lf 1876069) (lf 8412697168098940895260)) (node (node (lf 117110136283269) (lf 972878683977744396) (lf 117110136283269) (lf 117110136283269)) (lf 125907840344261) (lf 974931) (lf 116560312827956)) (node (node (lf 14966579351) (lf 855785096081817648) (lf 14966579351) (lf 14966579351)) (lf 981897982156300482) (lf 3195163) (lf 9150539933640156676168)) (node (lf 26941055131685) (lf 66526426865737) (lf 3490145) (lf 8855491114249139077204))) (node (node (node (lf 918828892453707908) (lf 855785093397463048) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417373) (lf 66528037642313) (lf 9150638988642703196188)) (node (node (lf 5972877321) (lf 828759098391920660) (lf 5972877321) (lf 5972877321)) (lf 1468216364308684866) (lf 2023543) (lf 125356405981236)) (node (node (lf 2617548835) (lf 111063023091786) (lf 2617548835) (lf 2617548835)) (lf 112713499443340) (lf 3178801) (lf 125357748158536)) (node (lf 4228243499) (lf 1794139) (lf 3252619) (lf 131956697071716))) (node (node (node (lf 3288604689) (lf 891787498379329544) (lf 3288604689) (lf 3288604689)) (lf 4228259873) (lf 1071985919098699946) (lf 8634031084182186917932)) (node (node (lf 1286173) (lf 909828289865531414) (lf 1286173) (lf 1286173)) (lf 48933166964745) (lf 3113076) (lf 8412634134196832010298)) (node (node (lf 12148056227) (lf 8781541996272953114686) (lf 12148056227) (lf 12148056227)) (lf 16040714439) (lf 3375425) (lf 1671244)) (node (lf 11216124826914795126800) (lf 12913288357932668928030) (lf 3359103) (lf 9150639022727563657306)))) (node (node (node (node (lf 106663500726404) (lf 131957099724906) (lf 106663500726404) (lf 106663500726404)) (lf 1387172460461588500) (lf 123710025179297) (lf 109961632350236)) (node (node (lf 12013756563) (lf 8191020978444014092300) (lf 12013756563) (lf 12013756563)) (lf 55530505183301) (lf 1974385) (lf 9150666019036560490540)) (node (node (lf 6375596059) (lf 7969876233336327274528) (lf 6375596059) (lf 6375596059)) (lf 1663051) (lf 3227913) (lf 131953878499386)) (node (lf 101166882275464) (lf 119311307530437) (lf 3342673) (lf 139652204838996))) (node (node (node (lf 13221798021) (lf 828744803935240200) (lf 13221798021) (lf 13221798021)) (lf 12819325107) (lf 13134604255219359170596) (lf 123155772080156)) (node (node (lf 954862087049461892) (lf 828747003763834900) (lf 954862087049461892) (lf 954862087049461892)) (lf 125907571875973) (lf 13651122103079349665842) (lf 123157382692916)) (node (node (lf 270365) (lf 972881985465417790) (lf 270365) (lf 270365)) (lf 1053962173398212802) (lf 3522845) (lf 125357748158536)) (node (lf 1351106279510409228) (lf 6510288969) (lf 3506533) (lf 9372026969911710318676))) (node (node (node (lf 1302673) (lf 999900281473581064) (lf 1302673) (lf 1302673)) (lf 4228341791) (lf 1925227) (lf 8412526040109193527340)) (node (node (lf 50031738724379) (lf 101165002522644) (lf 50031738724379) (lf 50031738724379)) (lf 13423403202) (lf 17114800375) (lf 131953475846196)) (node (node (lf 11476967587) (lf 12348883024) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 3391797) (lf 131954818023496)) (node (lf 11879702699) (lf 1558295504352788506) (lf 3449251) (lf 2031736))) (node (node (node (lf 10805715085) (lf 74773770665992) (lf 10805715085) (lf 10805715085)) (lf 21475229728) (lf 13503521126143666798638) (lf 1409068)) (node (node (lf 18143888187405) (lf 891795196571336726) (lf 18143888187405) (lf 18143888187405)) (lf 44535120437257) (lf 1720444884563509310) (lf 8412670162993851039802)) (node (node (lf 15369281669) (lf 8781623061066245931070) (lf 15369281669) (lf 15369281669)) (lf 62128917192777) (lf 3547567) (lf 8634103159368411021388)) (node (lf 1080961229026328720) (lf 140202833862863) (lf 3539327) (lf 9371972933313251541088)))) (node (node (node (node (lf 4630585349) (lf 139654083887216) (lf 4630585349) (lf 4630585349)) (lf 12416622741) (lf 15101264032) (lf 9150503880653881835548)) (node (node (lf 3557007381) (lf 7010456379322219577356) (lf 3557007381) (lf 3557007381)) (lf 97926681079912863791333380) (lf 62129454063665) (lf 8633977045384704884788)) (node (node (lf 10805829787) (lf 87967910199328) (lf 10805829787) (lf 10805829787)) (lf 120410416455883) (lf 3293453) (lf 9372062984415078187066)) (node (lf 10994520702001000833058) (lf 118761551708356) (lf 3490133) (lf 8634103163766457532500))) (node (node (node (lf 109960827576452) (lf 7305604282303086018568) (lf 109960827576452) (lf 109960827576452)) (lf 105015911276699) (lf 15369781444) (lf 125354795368476)) (node (node (lf 10604437650) (lf 720657309608706068) (lf 10604437650) (lf 10604437650)) (lf 125908377182341) (lf 1859795) (lf 131953475846196)) (node (node (lf 123705863954589) (lf 891820490707484740) (lf 123705863954589) (lf 123705863954589)) (lf 42336231399437) (lf 3326247) (lf 136352864600136)) (node (lf 97318390243469) (lf 136904298930389) (lf 3457387) (lf 136354072559706))) (node (node (node (lf 1695903) (lf 855758701360300040) (lf 1695903) (lf 1695903)) (lf 8523341883) (lf 1630361895557480490) (lf 8855337969871575646252)) (node (node (lf 120407060603027) (lf 8191210134026410508308) (lf 120407060603027) (lf 120407060603027)) (lf 44535120453701) (lf 1693419988264583272) (lf 9371999930721760002100)) (node (node (lf 12013854883) (lf 882809985938522174) (lf 12013854883) (lf 12013854883)) (lf 7449731147) (lf 3522869) (lf 9150639012831959007304)) (node (lf 11745452199) (lf 122060489244874) (lf 3219847) (lf 139653681234026))) (node (node (node (lf 11879587985) (lf 5903624713299868942348) (lf 11879587985) (lf 11879587985)) (lf 5033746499) (lf 132507192090831) (lf 8412724198492798189612)) (node (node (lf 88521223397525) (lf 855785094605422618) (lf 88521223397525) (lf 88521223397525)) (lf 57730333810761) (lf 140204243271870) (lf 125356808634426)) (node (node (lf 11678310562) (lf 891820485338775620) (lf 11678310562) (lf 11678310562)) (lf 1728595) (lf 3227975) (lf 131955086458956)) (node (lf 3557187619) (lf 1008928926708908190) (lf 8633850931400998748188) (lf 9371999954911015813216))))) (node (node (node (node (node (lf 1161964990027153412) (lf 139653278580836) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12148170899) (lf 53332690018385) (lf 8633886960198017777692)) (node (node (lf 10134659219) (lf 828743704692031500) (lf 10134659219) (lf 10134659219)) (lf 13624729795) (lf 140203773485231) (lf 125355869110316)) (node (node (lf 10805813389) (lf 972878685319921696) (lf 10805813389) (lf 10805813389)) (lf 110514274869385) (lf 3252619) (lf 8412724206189379584058)) (node (node (lf 12416589989) (lf 972885278631592004) (lf 12416589989) (lf 12416589989)) (lf 14698569923) (lf 3342667) (lf 9372062994310682837068))) (node (node (node (lf 11074084997) (lf 855771897982861344) (lf 11074084997) (lf 11074084997)) (lf 1396180759832051734) (lf 15772442819) (lf 1277980)) (node (node (lf 117108525670547) (lf 855785093665898508) (lf 117108525670547) (lf 117108525670547)) (lf 125907840311491) (lf 16175186096) (lf 116560312827956)) (node (node (lf 12819095707) (lf 972878685722574886) (lf 12819095707) (lf 12819095707)) (lf 120410416439491) (lf 3260687) (lf 8412670170690432434248)) (node (lf 1053944579064430763) (lf 53332287332425) (lf 3318163) (lf 131955623329876))) (node (node (node (lf 774704907479523460) (lf 747672310303211528) (lf 774704907479523460) (lf 774704907479523460)) (lf 1532061) (lf 66528037642341) (lf 131951865233436)) (node (node (lf 1543675913) (lf 738671708118220820) (lf 1543675913) (lf 1543675913)) (lf 8412670172895966150788) (lf 958565) (lf 8634085131775761973300)) (node (node (lf 123156108132496) (lf 108863999836230) (lf 123156108132496) (lf 123156108132496)) (lf 112713566560397) (lf 3391789) (lf 8634085142770878251080)) (node (lf 4228259887) (lf 136354006204616) (lf 3408241) (lf 139653010145376))) (node (node (node (lf 5435957261) (lf 882780299124572168) (lf 5435957261) (lf 5435957261)) (lf 139650796044446) (lf 130857656139946) (lf 9150503889449974857772)) (node (node (lf 837756402579759250) (lf 8191048005539336503318) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729796874311) (lf 16712122552) (lf 8855337977568157040698)) (node (node (lf 1351717) (lf 891817185193279550) (lf 1351717) (lf 1351717)) (lf 14966972619) (lf 3440955) (lf 8634031101774372962380)) (node (lf 16040583343) (lf 69825498701915) (lf 3473789) (lf 9150612001129799385178)))) (node (node (node (node (lf 1335443) (lf 9150666049822886068324) (lf 1335443) (lf 1335443)) (lf 1387172460461703204) (lf 1585320401457315920) (lf 109961632350236)) (node (node (lf 10403111059) (lf 7453151215494289850380) (lf 10403111059) (lf 10403111059)) (lf 15235375299) (lf 9372026984762365821102) (lf 139649520484396)) (node (node (lf 6375612447) (lf 8191210140623480274976) (lf 6375612447) (lf 6375612447)) (lf 110514207752328) (lf 3383707) (lf 8855464078357723643962)) (node (node (lf 828759099600830600) (lf 118754235842640) (lf 828759099600830600) (lf 828759099600830600)) (lf 12544308436063486623812) (lf 3211601) (lf 128657088397396))) (node (node (node (lf 13221601413) (lf 828743704423596040) (lf 13221601413) (lf 13221601413)) (lf 34638576050203) (lf 57731139264549) (lf 8634058096983858167836)) (node (node (lf 810733704834072708) (lf 101164465848332) (lf 810733704834072708) (lf 810733704834072708)) (lf 112713432342661) (lf 974899) (lf 8634031088580233429044)) (node (node (lf 14966841503) (lf 882809992917844030) (lf 14966841503) (lf 14966841503)) (lf 1053955576194228418) (lf 3277083) (lf 9371900862525073948744)) (node (lf 24741897609229) (lf 5973385289) (lf 3514795) (lf 9150639019429028773972))) (node (node (node (lf 253969) (lf 891813890416492552) (lf 253969) (lf 253969)) (lf 102266662387868) (lf 1621357445551784008) (lf 9371999917527620468764)) (node (node (lf 2214764553) (lf 855785094202769428) (lf 2214764553) (lf 2214764553)) (lf 179225630408775) (lf 8523817079) (lf 8634103146174271488052)) (node (node (lf 2885984291) (lf 972888582535184458) (lf 2885984291) (lf 2885984291)) (lf 13758922892) (lf 3211569) (lf 8634103157169387765832)) (node (lf 7449468971) (lf 52232909840411) (lf 3375481) (lf 136354743648356))) (node (node (node (lf 5436088337) (lf 7969885227341442498568) (lf 5436088337) (lf 5436088337)) (lf 21475344432) (lf 1957999) (lf 8855392013067104190508)) (node (node (lf 18143888236565) (lf 972878684648833046) (lf 18143888236565) (lf 18143888236565)) (lf 57729259986953) (lf 2089087) (lf 112162668904506)) (node (node (lf 15369281699) (lf 972881979022901310) (lf 15369281699) (lf 15369281699)) (lf 16040845519) (lf 3408193) (lf 8634085144969901506636)) (node (lf 16174686383) (lf 12913288357382577569822) (lf 3383707) (lf 9372063002007264231514)))) (node (node (node (node (lf 1089541) (lf 136355146301546) (lf 1089541) (lf 1089541)) (lf 12416622771) (lf 15101313240) (lf 9150485866255372320796)) (node (node (lf 14161240211) (lf 666609717644263436) (lf 14161240211) (lf 14161240211)) (lf 55531042054213) (lf 62129856913489) (lf 9372062976718496792620)) (node (node (lf 4228112407) (lf 8191237162221244547104) (lf 4228112407) (lf 4228112407)) (lf 58829979623499) (lf 3293449) (lf 136351925076026)) (node (lf 101166882259080) (lf 119311307530389) (lf 3391829) (lf 9150593983432754987092))) (node (node (node (lf 1188989885118226436) (lf 7305586267904576503816) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12819325099) (lf 13134604253569890156580) (lf 8634085118581622439964)) (node (node (lf 7822230220957683957892) (lf 7010456383720266088468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 125908377247941) (lf 2023651) (lf 125356405981236)) (node (node (lf 2214830097) (lf 999903583229689918) (lf 2214830097) (lf 2214830097)) (lf 1679437) (lf 3195173) (lf 1638472)) (node (lf 97318390292645) (lf 8120967257) (lf 3309929) (lf 9372062998708729348180))) (node (node (node (lf 1433745) (lf 101164197412872) (lf 1433745) (lf 1433745)) (lf 8523341883) (lf 61030076604459) (lf 8633886968994110799916)) (node (node (lf 10404224882845128286226) (lf 972878684514615316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13826064583) (lf 17047683319) (lf 136351522422836)) (node (node (lf 12013838499) (lf 118759604682840) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 3424565) (lf 136352864600136)) (node (lf 11879702695) (lf 122610245066955) (lf 3506553) (lf 2080894))) (node (node (node (lf 11879456909) (lf 972852293282758664) (lf 11879456909) (lf 11879456909)) (lf 1597507) (lf 110621361578709332567638062) (lf 128654404042796)) (node (node (lf 1279039888305635348) (lf 82470352060438) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 57730333745221) (lf 140204310388959) (lf 8855392020763685584954)) (node (node (lf 8412526040113556504708) (lf 1071961172301643838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 101553310987325458780586000) (lf 3227973) (lf 9150611993433217990732)) (node (lf 1466419) (lf 140202833862815) (lf 6641602571436743295004) (lf 128657893703776)))) (node (node (node (node (lf 1409392645) (lf 139654620758136) (lf 1409392645) (lf 1409392645)) (lf 12148056213) (lf 7181475939) (lf 116558702215196)) (node (node (lf 5704491029) (lf 6051252709085342334988) (lf 5704491029) (lf 5704491029)) (lf 112713432342723) (lf 1657386792662138928) (lf 9150485879449511854132)) (node (node (lf 10805829783) (lf 855785095276511268) (lf 10805829783) (lf 10805829783)) (lf 129206509478091) (lf 3326221) (lf 112163608428616)) (node (lf 10994736874783114616866) (lf 118761551708308) (lf 3539285) (lf 8855464092651374805076))) (node (node (node (lf 42334217805837) (lf 828750301493461000) (lf 42334217805837) (lf 42334217805837)) (lf 105015911211163) (lf 15369781412) (lf 8634103132980131954716)) (node (node (lf 10604437650) (lf 8191075026037589147668) (lf 10604437650) (lf 10604437650)) (lf 8412670172896167502018) (lf 1859763) (lf 136351522422836)) (node (node (lf 123705863938193) (lf 909834889216999492) (lf 123705863938193) (lf 123705863938193)) (lf 44535388872717) (lf 3162411) (lf 139651399532616)) (node (lf 11611185293) (lf 136903762026697) (lf 3162479) (lf 125359358771296))) (node (node (node (lf 1695919) (lf 7969849198544423469064) (lf 1695919) (lf 1695919)) (lf 140200551866543) (lf 131407411962059) (lf 9150485875051465343020)) (node (node (lf 120409073885339) (lf 891794095449096212) (lf 120409073885339) (lf 120409073885339)) (lf 48933166964805) (lf 1693419988264583256) (lf 7822320309438543102010)) (node (node (lf 15235080355) (lf 7969876249829001691198) (lf 15235080355) (lf 15235080355)) (lf 6375989319) (lf 3359031) (lf 9150666034429723279432)) (node (lf 12819226795) (lf 122060489244826) (lf 3375485) (lf 136355548954736))) (node (node (node (lf 792721505079361672) (lf 6051198665889813790732) (lf 792721505079361672) (lf 792721505079361672)) (lf 13356277955) (lf 132507192090799) (lf 123156845821996)) (node (node (lf 10805813403) (lf 972878684917268506) (lf 10805813403) (lf 10805813403)) (lf 48933703852041) (lf 140204243140798) (lf 1523770)) (node (node (lf 11879637157) (lf 972885277557784644) (lf 11879637157) (lf 11879637157)) (lf 6107603027) (lf 3293511) (lf 136353133035596)) (node (lf 3557187603) (lf 1144037465621479582) (lf 9150359765465805717532) (lf 9372063005305799114848))))))
set_option maxRecDepth 524288 in
private def p15583 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142c2e88a6294df0e041d0445d8a0a16f422e4a6d856e110a4ffc9cf13fd29ae1d284168acf27442b34a6988421192533c32507b92996148839c94c7133c26f44ad8ba60e4425684de886712ac2194a61884a108c00a4a5f87020f7252ec48300c1296e501827094b304fc09e806094af01f40a04a558262106a529c2b10739294629a84ec949f108421f4a4d88f61282525c5e109bd292609c80f8948f27e4292490186ba16ba479c27f060a0b4a473c331066a0a041a748e591ca044447948e591ce239408c890091cf045c089811b11cd23ce08a811311e5291613e82ef14870b342bcc579006d290600e806905f600da05ec08f017928fe07380e9012e0f722a0c1ad029e1502511c429144528f60ec81f485130a2c14484c291db23b44984a3b85060b0251cc9b5082d28de24084fa946b12dc2734a3383b204841314a31884210f2517c05b028128b6117811301ad26ce09789b2945711f40304a2985060b12513c36b05b128960e2849908e926ce0f389b294130dac16b49c3884211aa0fdc1fb046117be10785550ade09ba2f5c9db0bbd17a600982c289f313e413445db8bb6098a2f3c9bd041d170e13f82d88343170c0d045e38a2a00da2eec36d04fe0b4a25ac4b50aa5176e0f384fa8bab09e41664541838615040cf41bf805a01d40df85c9820e011a2e2c4f903ce09a22e1c22d04c50a0e1428283098517062c585ca8a5f073429745bf85fe270a21bc4c7086d084e26582128423132c1084215899608521c9c4c907250e46264839089bb131426e44e1898a13821c7c4c9071d10ce2638432886b131c21a45b18baa16c22a3c5e30a8d16be2ed8a088aeb176c2df45738aea15ca2b4c5750ad115762ba855c8a9715d42a545358aea14d22d6c5af0b5916762d7859c8b1716bc2c545338b5e14ca2dec5c90b7916262e485888b6717242d944b58bde12d22ddc5ef0b7515ae2b585c48b7315ac2dc45a98ad616a22cac56b0b29169e2d385c28b6f169c2db45a58b821692003c5dd000d14de2ee853689db17ac27645cb8bd213b2282c5e709d912d62e584b4800f141400349ff899627fa4ddc2871375052601481489447109c00a45498b921522043c0870181288609680c2943f047c061452f822608bc29780d68287048c20a81428a5f14bc0d0454388f61402297c5430a5d249625c84fe91db249411188ec8b0f15ac2c34a1d80220b1a05ec11f0179149e08f806080a7149c0294a1b83de01822bcc5790a21160e2ee858294330754030452180a614842ed8511006e00044f44a1783ae018250ac077069d284e1a9827d05d20b32508c077095114ae2958052941f014c29085db0a2200da506c40b1359282e17785069413148402949e993d205e22e6c1db092515de2e685768b0315ac2c045238a46014a4d6c05306f626b42904a0783b61282502ca0304e9168e3f283170ee5159626285a28a8b178c2b245438b82150a28fc5950ad6147a28ec5450b4e147229dc077037a14ea501c5d30ae1280626e85e189da17442f185e08b47133c26e45998bc6168a2b1c5990ac5174e2ea85d28a5314a402945978bc6165a4ffc1fb042115b6137856d0ac527f60fd820f8996083a4fdc20104ba08ca081c07502051426039850893eb04ac05e453f8bb614fa28ac5cd0a29276e2f785628a8315044fa81ec934300944e0454d8a9a07b22f6c4b509da26842e544f58bda13d24d2c4c5134915f64df84348a7700b402345398bba1502284c023008d140e29c853b0a061424288857f13b5149629280528a0f014c29085250a06141c288857d13b7276c01b49f98b9a15f24fbc15102f127d62ee854e8aa314242a849db80060b32081c10313b527ce2e0852e93e3176c29c452d8bba14b22bcc5db0af127be02985250a0e15f416549ed80a614b42ee852293d7142429d450f883e116428785ba93d314ec02985090a511536029854d0bb614824edc02b008d099e2f684f284cb099c02d826482bf276c2b1415d82ba057c26149e7877e13924d2c5ed099e13d2285c50b0bc226922aac5e30aa917b62f6850f8a1e177e2ef84ec93cb274c2d5415782ae00522b6c50f0ad9278e26984f493c304ec13845998a1e15b4138455f8bde157a286c5990a1a17962f284ec881f103c2cb85e30b55277e09c82708aaf155c138850d0ae127762f689db8bde154a4ecc211137b13b44de855693af09c44eac56f13a7142c2f084ec89bf131426f42278196089a4e8c5d50b3116862f785a0939f17542ab49cd82c607840d249cb877a13924e4c3250691089626982590449271e0048011058106e60aa81b9034526ae14389aa938b0d9414383348efb1dcc3be84470efd0bae175887305ce21ba175c9c310ea0bac43649c385fa0b9443849c180f200f221cc4c7087226fe27685b1137b17542f2415782ae056426149bb86ca0b4a4dcc367066926de26a83fa936b128425481db13670dbc030414980f20c2c01e4145829201540a249b1878213aa4d7c07d03e926b62ed858c93570d9419643ff82e611121fdc3ff00ba0fea4d4c4ed04de17842f1856e934f13441db84de934b131427649a389da16844d0c5ef0bbd267e0ad81a287ab0c5c1ea499d89e6173c4cdc5ef0bd9266626284d109bd265e1c18995870a00524c9c20104a608c24c8c15b03ba05f226dc4c509b5) (q (ReplayFast.packedGroup 6 0x1f2c2648afe8caf19943ba45c1862a29542e0453594aa14d447d8b53014a2d4401f865711792d4626484ed0aba2d443b94b53862a1a8c3434b5182d2085229ac53514ab2c945a4453591f614d418a86a3899219565a5850e8a6b13243518655007e13b429a8a550caf034c32b4a55949203e452a86c294e729cc2764b4f874a13aa4dec1e90951199633286a582d226f22e0c4c90b81195e1ef828d1691170632b86cf0d4a0a6401f85c09603195c352803f16012d3623781e90945155e12c8556969711bc2504ad9814a09bc56c856e96930cbc5a3c36909412d161c480e507bd12c622584b092d325bc4b482dd12bd2d0e36888bf0db52d061b48492967f11bc2874b3d883e15f248dc1f91235290e52184de96572cac00a4b3b87920e7a3aec44708921d7259cc00d16570a045954b37801a0a045994b35899e22d2532c3a514c92cce1d08089015d2cc60a0841a965f131426386d0965b0aac59680890741296e12c8a5a965b0aac595c0af07412ca650284de83f7134c12c84f282bf057c0fd4b25851e2c92593c3ad0e71280e1288a0309bd155e2ab8a78964b0a0421e49a38fb60ea426f85d90ae6277c31442b593460ad2591c3c309d5290e52185d0856b0dfc15a45bf89aa28da175c2eb0b7d15c653c857104e92c861b484a4895b02942564a039406277a58fc0a515a92c764e782109637131426486b096330474030456593a617442b24b1788de128a258c9d30ba212c258aca51130126f64de821496270dd44f24981827203da48ac4d509fd244e1d383a90e7923ee0f884a8917f131c22ec41f08b922f626480a511f5123e0f0848e88130e942048407081a24541c688be881322f44c0840912252c4609c8b0091c70e9c1d4869e917b0e34471840911792c3e09c89e488eb0d7423a4b0d898a29421f6c35707d915e6035857895af0bbc56b40db822a036a551c361059d27360ec8aa2934f09644f145c5825e17120efc4c5134d025e09480968373077c0dc446188c227324cfc1dd133d2c2e0d281e103aa129a584c331065e0e0414083a0960f037c1f04b05960a0124026805915f60cc2582c00d005629bc1994b0386d623ca580ca5101f12bfe14c85c095fb0eec20b4afb81be2bc22e4c4b909d101d603a85c895f301a4000450386d20784231848c800300042814af7888e200257ac299152d2bce224844d10092b6e174897c931b1d64238875285d7263417545bf931a21d42df8876931b2b6c4c647578f520a643bf43d98892111c3ab4097812e0f62578c38107bd27d609480b8853b008417984310539023e04789f495df109c19184648917054c0be44898912017c24548c1919a20bc0c488c0935b071c038849d135900be017804695db07e42f64aeb86fe0e3a574c3df066927964f28412837308dc0dc497d92fa0bd417d898a95cf061c21f4ae5818a20da571c4b9073d2b8625e83a095bf0bcc4364ad785ce2b5a4bec97d12f12b760cd899295b70bb417782e9131d153e0e589f68a6f14dc2a7497d860225f256cc55514f1263656c82ff0602263256cc9890606262a56bc2e110cd2b564de8a7895a70b8c4c14a438aaa08522f0c14d159513862f084e0923717442aa820e800300140008a4291eb23d4064891a8bdf07e42f744b5896a083a41ac853019620d2568c0c5106922e645c80c9019e22ca45cc8b9018e23a2419c0c5106524260648908959f09644f18acd84de17d62b985f4959707144f445038a0605e2564c27905be0b2a563c14d0bc7074c0bc40738bc61642011c02300e600f2562c36d05a52b0e02e8059028d1616140832c87b30f640754475863611d42d385849583091c02340db879e036a55fc36908be0a3c1974abd89aa139253bc121151512c626784da871712c41c58436869b0c941a645b58b1616d21e8c43f087a00d453b43458a0a16241a242b587ce0f42151c2a3056a005250ec00914392aee12c8270957300bc02648bb899622ea55bc4c50766292a55ac4c9040209745524ab389aa139a558c9e508212abe12e8a7e954f131452548b589be2a9c2e840f1917222d40788886955b0eec1ce4aab83f202741084a7983f20842522c4c509d923ee53c84ec917726f44fe4435883e10d2256c4c50752172c2f2859d095922de1bf83908b3f15742cf48a380320d6e1ad8a44913b227455588bb01e6228a44ec89d11f51436286838e913b22dc07a889c955703bc0788888955300bc0244aa78996274a552c19b0bbe276c118498582c2058c261491783a2046c29243ed880e0fb248ac915080e103448b4915930a102c48a4aa380fa2a860908060953f01f454ec12300c12a6e1b682d6953307540db81550345007e457801f11b5009e013803c8eab112c2238754952f107c21b4a95898a2a4e2f08998952307ac4d44a5b94b62662547c893019a21e2546c075112115e61aa82e90af20b3a2a0c4570a8111de22b84769517077c0304a89806a0052543c14f035e06720cfc1c3029e06b40cf4a8586c20b32092c125011e02fa541c127047e077c1314a8180ee01222b8c9cf0ae129fe0cd8471125502e604480e6816702e400480b294fb0ab421e4a7b87020e7253cc53501f50b262868392857f0afc00682c8868f00bc1a38a7785020b0253ac4e5096e10fa539c1f90aba083a538c381073d17062e083428a17) (ReplayFast.packedGroup 6 0x1b6c59781ff0d3904de3ee81370fb6052e1d98738826f2cd4405825f0d2104ce1c084090ffa1fec36387f30c6e1d1c225813307420e7404d83a5056904ce26784dd0b9e157c4cd8321057200540a581f904ee07ec4d38225026604dc1b181d313d10ad612282b4895b0e0415b824507420d3c015804700ae01dc24984a6856b1fec36387f3056a1a02021c0430426001a255c3e70f71084e1238b47066a004c008800d051a2caa021c043000e0e041ef821309aa040a109c00707020f7c50d8afb166e2d220fec4cb13b101d61c082b7088a07f4599404380ea1afc109804288bb00ac03b804686870f9c3e2404380ea010c2a487ce8667109421e4331807a065a03ac0750086131418a85490caa1ada15ac4cf02d2290a03ac2b5008601d412385490c4901d603a82b5862a131432a42158a120d3a03ac04300ea0ccc00880ed051a00340098b2b000d01d6122800701da271418a8075042a152407682b505560d3c284830e856b131428285bd0fe20ad4237845909562adc3a642b5898a13b42b9850104a2277a10ac00701da01d44e285490fa20854155861a842b133c10a8aff0e6908563a183b9116901d620d8075036b017415a40a387020e74538828100660b0a021c0430146295207bc03f1491028e05186d7000e028c021824515f6192415b8381074203dc265809b07be034c58a87f8835f10940b7843e8147010c051800707020adc1d0809b073a0e9426281af116a17942578b1c835f001c15b83810742026c57d83df098a034c12280f70b9614cc36289810c09040e11c84fe81ef106c081834e81472954021c00715f609141c083df01c60d0c07b84cb035e06d402185ff02d229ca021c31515f60e041ef80e301f20cdc069822d00861a0c0b484cb070217944e785b10429010e26585e50b96143c45f85b10a66073c52489810136028c1cf83a1074a0a445878a9700ce05a4543851d008506d60d7841f000e2bec1228381168a0f7c071834301ee132c18a833108ba187431c85ff02d2179428285b1036a2a5c148833f073a0e944f2445d800e0e0457d8b4507be038c19881af083e09141a180f7062a1174341877102d200fc2a58291160a0e840a280af026a07f444f445d87020f7c069828e835f0d0c3e740f781a60c5432c80f701f3117420d40f78c121b4459786c90bca172c5a181390b6214cc07b80f9013606bc1d08291152d0a6e01f8b10842b2a5c14d821488bb2bd40a040fb8b9600fc299858b01f50d0e2628007168a2bec2f285d306860e041ce8a71006602ba204c2ab165a0e84015834e86870e944cc4331856a2ce419742b580b22cc207dc34301f60a6e148809b07410a3e26585cb0a6602744c042778702155c52d809b074a0e7a0fec381006a00c41d0400788ba152400381fd0d5e1e74122866d04bf05a42f341ff876612c20fec45d0a9207f40ff8213862a084a11ac2590bdd084e265865483ff001c3c541fd8d4e001e003845d03fa135448a85bf066a0a341478235098507f622e824511ce117400381fd0662091436981ff066a0a04123800d069e284402341ff86d228dc5908501099a07a4123825113462b6431b41fd88ba07f40ff845d0a9107fe003831503fe135412384fb08de084c264850f09922c7c31e421389aa13ec23784c9062a2d5a0ffc1ff08ba001c1988b4709920c54109846f048e143c31e84ad1009084e19a82810a02097c1308061142a12920ffc6b709920c545a38b3f08ba0cd4140800d0022001c18a824716a202dc5aa860308122d4a0bbc4c913a5001e22e81fd08ba05dc003831503fe091c2648637056a18ba0ffc2470c9d07f612288e682ef001c22e82450a92239c18a82470d4613243198643056a18b2052c37f0a19001e22e854901da2d6c22e82450d7602943528b47066a004c008800d02ee02dc5a38335050209dc05289c511ce203433b84c902d2179446388c5118623244e789d106ae0a6c10984b303fe07f41c880070af62b22406c7f30272155a352c4c9101a1a943494b6181e60d0a473c8e708352d6e29a8b5a91cf2d1c03ac33500ea239a198c45d06612d765038b4080eb003403a4331968e0cc25adc4c9062a195422e86b70a932c945a38334836b15242de81b5169a11622f3c1f90996179a56ac5b70afd117622e8ad516c22d74241831d16b52d860718261124a0f7a5afc18709512d7628084fb097208e41ef4b5b80c22d660f984a896af143c3664b558a0227342524b538992274c2e889990caa1b425a8c4c913a615bc25484a103d211bc13a850f02721b0a57fc4cf156d281e50384a893cb04ec4f24af580fa12a256ac45d14370c742e6c4a10b9a12a24dec3ad0e651436264850c9237246c4cc48bd83e601823e5c1f3094d12b625687be8ecf07a44d446ab93a617c45a581fa8ccb07cc50d45b589aa13ea2a5c3430b6a10da29ac0a509922b5222ec24708ba187c52a88fb08ba14d43368767007e1abc3ce8169099613b42a589bd0369186e26788b5074a0c3229aca5508ba14d22fdc02d009914d618a853509960c5432a879a8a6b1aac263865488bb091c29a862914aa23ec12385350bf60c5430d845d0c7917ee26483150caa17ea32bc1690b8307e4107445d853213242e585e508ba162c2d88343035e2bd229aca5511f614d42e080a509920c5433b8657007e))) (q (ReplayFast.packedGroup 6 0x35c1d280a5055204140ba816f132a0e7a06bc105087602941548189030e095c0f9817502fe05bc0b3824701ae07bc0f482c10092099411a84d7026204f406186a9072a105426184a10d2607dc23785cf045e0d0435f820f0aa6266c0fd4341940a298a12bc10502de05d40528257065310f425e842305820e8212bc105030e06240b7817501ae07bc0f980a50552095c160c0a70029095e02482351586124c250422f8caa1a42082c1ef03e60294222843f057a10940be80f9845600f40c940d783de07cc0528247084210f421f82a9057a2aa40b7840f0d460ca4316866700c20e6c30380dd02460422052c4a901ae0b0421e8247095e0ccc190844502ce108c0f480a50c9e041409880f8820b0e9420e40d7858210f412384af06660c842228167084607a405281f30092061c0c481a901ae04141e3841c81af0994076823501fe0f1c4a1885312ae24a4456893511ae23fc032801905f600dc11780830226035c2968512846b042409284de814b08d4052869d00290296052834104ea095a20cc3e5083114ce20e813d147102963278a9301490b0616084a8841b083431442c1938e091c299817502de0b0410684d705050d061a08aa704ad14ce0f7843f097e12dc2128a3b02fa00a42994235851e08d414d4341954e0d02299c22b032502d601980b489bf22e441f8ad1105d103e351861b0a66055432142578c9e137c32f85c704ae103a33dcb2516420cd2303c0dd0c0d07560ea81db08cd12be33d8a4e814b12bc05244df89be1be235ac92d0363229c0d8891e814b1edc05287ee8d5f05540d446a990a6235c06388ee8cf710841e886a281d7049c0754667850200521d9c3b30dc60eb437943b387520eca1a0c7b706821ffa321c05f0345186e210846708d611f4299cb25065912be32187868683208c3b1878706821fba207c40f07ce186c27a84af154a205a207c6670cf619c4299840e8b8f1e5c3b886c90e921f8c38582930b8e27f21a1c3430f79197e360867b0e0a057c3f6440f881e197a2ddc0550b75193e2658b1a89bf137c327850c8cef19dc34b46a584a61c72351c42114d211ac0aa86688d3f2b14253469d87120374349869b889a0f8a349c3df01ba005226fc4df0f7915e600d857882bf066c0af469190461e1c3f7831711d91a0e48d86a088eb25644948949129e09f422b84748d03095c3704209876e08221d9c3b30dbd19de411819b0e3919b61738301109d19a6235847f034519661028207002919562628275149518be02b8059092517fe2ff82b48a671a0c1f3867a899f133c299451d83ca05f215ac2b50a3a1e5a316c997002a029c1cf429b8c5e18b414d464f8df21bc414986e88c871d8c14987b68c7f1bec4fe86b28c5f1d8c3db83a70ffd18b61d683a90e9515261d585488c53135c261461b8df21c14378870b081e1ba2045c08b011a130a0afc9fd04ae057a303c38907bd12d626884b48c070ec433445ff8cd20eb432d45fd964e1e3a2f7c4470da9179e20b841d07ea29622e9c27f05a9116620f84588b9f0da403045c78b3e2baa2ddc0590805156612c8a9089bf0dfc3c941fd83f203ec1d281fd073d12ce15283a087a712cc1e944b582d2131c25a837d02d213440fc820f0ab215742d985d9086e299426f449f82da05c400a445b898e274c2ef8b3d0b8e16ec24f81ad08b516c614c82970e450fae02985a507d512d60fc84b48b1307ac566457b898e2a422b9c1f9014208422b2c9a713ba17020fec09b03f9157e26389d288b7107c22d4557937e2a5a187c4a903120c3a2a5c28905b115261da8724875f0ebc3994533933a137a28ec3b50e5913862628564881f0a4c1b883a7081e2baa26ec47103f512c625d84e6895b0164200444d86ce0cba1c7c48109410d061bf8317074e0a4c1b8838f068216242cd44098016004c160432182ea111215ac3ab075e1d2214dc79907661cba147c28f0d3e1b241d386b0851f0a3c47183b30d310a3e34d83ad0d5109de13b8913076e1e4a13bc789137a1f1213ac4cf0fad08e605383a0844b0edc35a4213898a1382104c3b90e6507fe0fc81fc8297082410580148273082421284c282670ed44f2410389720e5427240fb89a222d207cc9d504e903de07b8447089a1d3a07bc80908961d6a021c3e709e9001e0038043042501d609c84108087001c021838107be038c57d80f88087001c122838100ea0f7c0698afb00860c5452a80f70c0e1b1c3678139098e2c0207bc4cb07020f7c06980fb051e18fc12f85fc80eb010c35d80f7000e0e041ef8afb008601d4314838107be08e448a824501a60a3c3fe87f30d0205a412c85c10bde154c0f4899b162e07ea07bc0430da6001c57d8043020603dc40b87f70c8a0e041ef80d30266026c5388b09074a0da451b8501099a280a07bc245000e010c57d838107be034c08184cb062a03ec07b87830c9a0a6c34840f7862a001c021838115f60f7c0698103099603ec07b83a514e2026c31481339302132c52840f7862a001c021838115f60f7c0698103099603ec07b8b350c9d03de1c083df01a62cd40998b0d01ee1a4a07dc76f0c6e03ec3404133966a1e12081c00707020f7c57d80430266040c26686bb07020f7c20487f7102e052c45a4137856e10f2099c043000e0e0457d83df08120c745a284ad0266091409b86dd0d9e) (q (ReplayFast.packedGroup 6 0xb0619c84ae8553074c29042178a3e0de20e7c1cf08ed06ee30f80a10c09039e050809f0c15025604a80e681df094c37d40a384a61c0a041ca4d09521284503847d01de139427584b9153e020c20e89b7080204a41f185650146061c5274083894211f450384a901de139454f84cd097612e4041846f03d20f94526841d0b8a26dc200812907c6118c12081bb0ade17c427882c10dd506ee56781770e5d03be04184a108de0f9407783bd0376134c27885f102ee1c920ddca4d0e7d03be0778a31074a020c250846f07ca29340dd874b0ea2131c09d8ab08377134c27885f10be616b40dd813b082106ee2af874281df128423e8a07095203bc09488bc81df1284148808308de0f940dd83bd01de293439f83a50e4a134c27885f10b2e2bac39841bb949a0fec09784a108fa281c2548a9f01060f9452685f5064a2afc1eb852f073606ec02a812d09be0e6c0f48a4d09c6130c10b81f11552042456785c70c321a8404e8570825f04bc254408389521b44041812f80f600a401e4083894211f450384a91412020c15486d1153e1b5436d82ef05ce210c097839b106504be50480830dae04bc36a86db05de0b9c42e84a9140e1b442dc8223108d1b5e25084a908fa199236ac6d51412020c36b82ef05ce20e236bc6d51412020c36b82e910751b56250847d140e293409686d500c11b6e25084a91412020c36b82e90db6218c0f989b28db7282404186d705d2215c2548a0901061b5c17481830446212236bc4a108fa281c2548a9f10ea24745ac89b5025a032447b46d58b7603bc20046d19412020c3688ad70da6260c17188748da70ba416e886a8da312a45048083031a1b444aa82dd12891b4617082e712810aa615484ea8107128423e8a070952020c45e41bb877a1002041c083037621c4096812311e906ee04184a9031a252a041c4a9010601ec01e818d005224f417989468107128423e8a070952293417581bb10da0bcc432808307f60ef42dd84030b7226cc096884510b6088c41b4083949a12a42508a0708fa2a7c42080ef010621142dc839b080220c40968ae481df12a41f980ee8a5f0c9455f86d08107293425484a1140e11f454f8841010604a4077c1f31369020e22a883d0bea0c9455f846310960544368839b080220c4097808301de14bc42d46d187a20afa2fac3e302060f0a0ddc4a108fa281c2548a9f060224644be81bb07361b4a0ddc4a108fa281c2548a9f123217d415f86d5058a0a14140834b002611ac0dd86d08dab00cc369c0cf11bd1b4615f82c5050a0a041a5866900ee2b022fac4a9149e061c4a345b982fe293c0be800b00260b122b6c4c513510e460f5856c86ff0dfc04f83908a330eec20e450f87760e7a229c5f5134d0196263850e8033006422980650b721462367c905019223aa063c0c7119d1b36177897c8d9321fc218888a8d8f26ec1a546c1856e2b84536465f87c6197c1ee45ef8bde1b32310c17d031d182631080a10c11120e24184a28d7f03e425046bb898e2802146c28d07ae0cd2351c3e313ea0f722f4c00b0bd103e61b780f88d27111c31e423184ba080411840f38d4603cc34946a9811202341ef46a381ea1a4a34fc3610001019603280368adb264c129856c8beb17d455d4693914203bc44d40f381e623e2348c83501a203244774683930a068a33dc127047e28fa327c0090c9d19e610082328cbf04a4073464f80220b0a31dc88910f218d611188808c5b0314443461b827618d2308c6190c260f9c308414780f2051a303c0c301820154004803c8c070d9414382d88bff2b1c29e85b9089d17f652382cd0b9f00144f445c7827604d431d4565864a0f8a299c3f107bd144e1d88aa6895f0d4c1bc448f845205cc51a843e88eb180c33c443b838a2be2211c11d01cd0a7619c829c881f077403043b384fa0b2a0d3c1a70346058c232434788c6123a1a0c42108cd0cc623d8466865323c4484885485930ac421e42b589962bb214dc4c905910a3e01989c70161095e26a84fb03ce2452117c0250079073621e81af0545057e2408a5c81f3076c54f40a587e2106a048c3e713c5008e125824d014a024415b80228123281c250843d069210845a04023804612a40f983c70a65008e0528235035e008c15b8328804702940488247088a059c1e5834f004609dc11582651286255c49a885305f61a0412b409393760d22048c0a5046a06bc048843b0456024c02b81ef0661024e115817d01f207cc0c84091835e029411a8247054e0054048838901ba0f8c19281a9014a06bc11a82a7002a0e2406e83e3068e181c1f2843f02ce020407689bb079608ac1328093051e159414d409392a623fc49488ad129224d41aa8113145a073403389ec812310fc0b382470126057c0d780a5046a0a9c00a8091014a0a9c1238093087e0f2c19b81af035212541158265125223bc49a81cd0446249c0bf817d0cf61a7c0f284748127091c1178277014a06bc11a82a7002a0ad4048c093012218a215ac1af079608ac132817d126a23bc111892682bf0a3c14d82b50bfe17f40af83b28583094c13742a9831a0baa12bc6830fc108d615d8320845f07bc106c47f094d029612680a483ef108c154843c820b019445140a5814a12a206bc2bd06410296052810502ea05bc1948105014a091c0b7843b01ae029c1cc820c81af) (ReplayFast.packedGroup 6 0x21e411b88810446222413d8005113201bc446805306be13e444a427b800a226411b888102f221e40f382cc800b062c037888d06c208dc440817910f204440a385290a5627ac2c085e3000a0b4211bc00f046e09e444281d783ae05f211bc23702f221e4088806f111a051c4438185112e282c416423780de223400783610a3a2262038c071110101be008806f05b107660a38a0e80df05e443c8011001e017c1a8836b06da05f444a88911132220408c806b05aa21e416d806f055220b2065c0210195013e027889880df0084184806f10f907461808896839705ac440404f809e225a0e3c3370d3e20b20d2c4f70985062e035889082f3014c0614147801e07040be814681b7036c4474147910207440e58889110608dc4408053038207441318888817b074c0bc853d0b2a15ac05e410b8b8e0184068c82d00fa060a034c883035a1532029c10b105a01a416d805301a22232085c0691122014c446805d05fe0bd40a34069912201a41ab88950216071c416410b912201a41a9888f00a622340858893061226ea085c89100d20d5c44a812d10f2048c065c0cb10f9034602e805505a6003401e406f8196224a034c89100d201ae035806f03b101a6029888d11220344416802110fa062c1838309112e222c449840d00a62234301889100d22204085805b111e100413d83770b22163c2c685770b0616bc14e831b0396071443f8455110622140aa81b70349062e029888d00ba0b5a068c053111a042c02e818b01a20b4c13f828c831701a444081d103162222068c0d100a622340858305051b222c00e8a0e80a701a4440828d10f204ac44481d11122047c43e806f00a620b4167c2e906aa0002029c28d10f2181c4488355051a21e408580691102047c43e806f025622240e880530b4a14944fc812d112a017402d82db0be61254167889307da2a8c277849111310b3e16d830b0baa222a146c89106f621f4037835502160a3429289f907660b3a146c06911020714442837b10fa0324146437b80d2220409082cd84462222146c5a71059062e090812b0315071e0968123031721e40c1c0c910f901a6085818b10fa00840918121105a225444488870306060444b888510fe01a40e3801b11220636180818c8317062c08580c910f2221c095812d0306222444a8897110a0a34448830106ae26b2146c0c910f204b444a840b112109e6036806903b321f4010882c831b0d5c50740d191262a3c068811f10f9062e038882c82d7060c4434147912623cc445404f80c22a2c0f181d911062204442815100d22b2c0278301112102f60e9835106d60d9423c88951122223c180806b0a420fa41bd408f86da0b62010c02100e306144434021851a00844498071111a0c244e0800d158901c60108893028e22540a4888b051a220444b807905c209e41af82cd0afe27e44f585910a9e220c0f0808f10f2149c1b48891111e169c4428071093a0b02047c881112e0084449814911160b8413c8147112a0d7c166857f13d6153c441828d0446221c444818b031a048443f80bd1109008644885ff051a220444b8079080e22341b685f7110600840308527024218ea010c28d1102225c0ed888500e2127404781510396222c43f86c9004206b40f6853702d50a3614685ff8292224c014889700f200f41838891080e2232146c897110222644458605051a224c17b808f0bfd0a3644c86051116225c440828d0bfe0bcc448428d912e01e4013830911220a344464605912e12642db45ff90fe1b242ff45f985b60bec169827f111517de1b6807914ee07844448527044621e205ec1e100f2224405e80608beb03242bc45f386ae28322f0c887030221fa2e3c07b00c116e61aa859386a62234301888e85070a0c5444147824610540a343b385ce225a05ec14d038a0d54038836f06d2225444780bd10fa043c56540bd86aa0cdc1d989f90a4a046408a8879017a21ea28fc119022a147c43c444f80d600da146c4071126052444582791132114424b888503120a32203c44f080e0cdc1aa82ce889f226422885b6880f01e419b83550afe27e44f58591080e169c442844f0b25101e4fc8591066e0d541b78895080e164c2dbc8850b4f0634443459380e212741bd444f880e22540918061038207840f2888313ee22021bcc451112d0cde17482e505ba20b44498149111507b60d681ec851b222c36482e1150a2b54227405186ce0a32027c04f0a9e14f42b5833708ae01444474337944a0d6444841b9838a27a42f0815110fe044e0dc8882811f062c443405180a22244228888d066e044c04788888227046c089889507b621ea19bc28706ca12644d58335066e11541bc8a250b4e164a047c10b011e21ec08880c310f1023e1ed88950232023c43c452186a614822cbc3531376223a2bcc0bf10f1114624d81c900e20b9c1aa82cf0afe27e42db85a70b221494228847906f6096c1f489a48ae322140e4807105d21a7c44085710302221a2b8c57910fd14be1aa88908a3f049443d40f381e621a4174897e81e70b74171887281e303cc07840a384b2028a278c2530e25138e2458196819b241c41f80cd11d112be12c86a488ef1a5c34283a90ce5104620885f9014217da208c09d013e194a200c40111c20cf44484401867e0ce4447407380d601cc16043d78eae201205bc033016d)))) (q (q (ReplayFast.packedGroup 6 0x13e02780f305da0b9416f8866809f013c0cf82f905e221b20cfc97905fe2192027c04f12f5032625b84bf019106761328938831b0c4c2e1831083170edc5534185877a0e7a0c1c44709c106060f28194809f013c4c4417f903611c440b417d8d9e21320bcc32501d105ae26384c90e4d008e2108a7d0045054e1d8879482a311ac23281e10921053e35f84a8829b15241d78788828f12e410e84e882870ef4275411b813a07fa08bc4d1022b13145004113803a12f42b24111876e298a086ca2308d5042e2d8872b052a1da206ec2ad0889036e2f885450b320f4c11940d98016003c05840d180ae28ba066c1bb013e027435640cb8bb613fa064c28905a9005e00b8af30192112c40140c995e6206a05ec013034606a40f08aee817710a400e408183de120a03fc1cd035e2984151832080e711fc5154071826a275a037c011001a02ba029c05307620edc3c4406b87621e32034c3671539014e3e283ab0f25013e07982f510dd00de34880cc8043066c118401d864a11aa00dc1e71541000e1ab806706760f3c06c853113e6161c28d83190006010200bc74d0eaa0f643af4005891212441b4846a800305e443c8021105a060c000807d110a00140e18883038a264444040058002001400b85b91519005e010801700fe000200bc17910f2000401080d0800b001400b8881003600040bc8879004220b4064887d00fa2214443818110fe2a34031889713221274034401b804220b40bc88790002032443e807d151a046444a85c5003601ac44c401b80022a340bc88790232225401080731059005e000817910f2008441680c910fa01f4442800500c602040dc400582f221e44448635004220b4002801b0bc100160bc88791112045c010882d0002018c2d78511000a014c2fa887d151a0084416800100c6074401b400180e22234000801706d6147c44a4017804220b4000817910f2045c44480bb00a6046444a89b3009d000644880bb0002005c44081c5004220b413c806f1116007417a8a0e80df02ec038888d0002005c44081c504f209fc292806f00e20b54446406f804220b44488515017a222c038888d060a01ba05ec01d05ea113a05dc89100e2164a040c00500a602ec2bc40719122000400b8881038a00844168279059d005e00081e9004220b405e81e51132224400b806b8ae2223200bc017017a079444c80011122078c44481dd1106070413c8021105a225c180806b10fe26ec0404017817a079444c80011122126c1ac81dd1106078c44481c104f2008441682db00d621fc0a98379111a225c00b80731129005e010882d000a046c0c685af002e1634038406b803606b40a780370a22145c29f8551033e0674035825508e616ba040c1530002008441680bd03ba220c0f288990382017c002888f08ae0204520888b006a005413f8285111a11b41778752817b224400081e900a6225c03080db111a114406e817c80d7070c0f64001910a225c0e5806b11320084416805303a602f450c88830316153c4f88511019622341b080008197008441685f9004220b401b801d02f2222c4798a8e817b074c010882d06a2062c000888d06d60d944488895111e125c1808521017a045408d815110f62224441823f1532053443f400185de0002035c021105a014c0ed889100c201ac1a8836d06d20dbc446888f112a284c2bf89f913d60d6c00d887f02fe220448b854f02262222038c01504fe0a1c445888f05e60b02010c5b7112201c400280530af2071413c8897004221f408680cb111a0d5417385fc8197008443e810d04f2032c44983090b2e09b40dc888881bb22641b4888f06de22541d9827d00d60d440ad88830386147c4f740db910a127413c836d06ca2264447817d02a6056c43f8541110501ce0b5836b110a0b6413f888b003a0a1c44780db11260bfc039849d112d036e58181d11116180c00e888f112e05ac442849d00e501be002805300dd02fe21084428103014c20788830a2215d40308a1703ca078c4428899111209e424c835d1202096c0e7406f817e2a3a002c06f111a14bc448818b000a2204037888d02f221e40a380db10fa043404040db80de22340028881066e037444c80db112a03e44428021087620b206ec89100de22340028881031605e443c81470102043443e8021038d00160bc8879000a21f4064862d030a20b2002c021105a042c0bc805f00ae036c44a800510f6014c5478143082a03741fe410b801e05f206dc0db110205e443c811900de22340b58885110e09e40c28181021620b443f801b03b1042e0c2889705de20b206dc18b02f221e408c806f111a051c040ca470b9e0b42002c081000a22640bc887900a6076c0c5810b000a22640bc8879022201bc446814706a20da4295888f1122160406d4081800a22640bc8879022201bc4468147110a09e4146852b0b0202041b4888f1122036e13e83b305950206442827902f221e40888147051a14ac2d485230a7208dc4408223111209ec002889900a6171444a8081110609a411b888102a205e443c8111028e004402984ef07de0f341e7888f066a11540d0408182f221e402980051132221413d82371102088c44485c5112a018413c8111028e0a3429585a90a4614b4040801101b613bc1f783cd079e223c231833481b7014c317826b08c608b406d428d82f2) (q (ReplayFast.packedGroup 6 0x16d20cdc6f5033619aa15dc19b0ce10ad63b0872b0dce2ad432e41d186f20742136cb130fed098620e823314ad025e1c2809684ab0e0412a828107c5081e103820508860a9c15d8014812b0254261425587021a6c57841178012045a112c9b9000d082e1198140823f030c510811f0835077609a81dc812b12ec04a400f8022003a0ffc4c504a907f61c184b280d701ac3ea41dd827618ca0e8c94512960b744aa40958982025429941bd89820e141c1849f044103be12c80ee83171994253417583a213fa066c9970a1d00260048049088e1f22024c04902ea0dfa024c0cd009105d6158838902e903ee3d886fb15ba19ca066c37f06be01ac54a40218f5a1ed433780210ded002600480fb031600240de80cd049613443ec87cd0d7a107c1c382b4837b0dfc1af818a836306f454040cd801218ac00480cd098a04d44eb825304861c0207dc305152903361bf80fb036203341af84d10a261a9a0d8c0cd03620334105412d8d26191a066c12d088e033407d837f07760c4400484d9098a0d7c0ee8af70c7a0a4415581ff03fa1df42ef85cb06fa0e042d0858b0fca0cd45b083d4825b002409640cd819a07fa0c5c009152a04ae1d8879081f703ec268822481f701241bf80fb0562062a07dc0fb088e046c31240fb80121af409580fa8417002435e41b1888e1ada0c5c4c509da03ec0fc855d074a0d84107412d823618aa095c00906090446238880681c30ac4222400991f60022001c933126224dc47e8003114d037625e84bf096e0264096812b09fd02064268905019e233a004c0e106fe002406e808104960442040c3bb0102179a088c37f01ba03841908247152a0edc08840e181ba00241bf80e115fa0eec28c83f706d5038607087c082d308ac0ab411182d21efa070c4d103150376004838f009212a433283f714d62a5203fc20b04c20384120404989a213640298aa680130d6c1bf83b502220c841dc824704ea136426280dd076601fc004804904962a9c23b84ed0aba09b40b3826504560ea40d889a881bb0dfc1da811106420ee406e816702e60c1c13a83590db20284521432185920ac411cc0d7097a08e453042cf8f760f9c3e0411182220ed40a9824b059e1a3a088c15306fe0e9c1da815304ea13141238655074a09641258111079a026c5388320879b13141db85e50d8627fc383411182220edc33f4111898a274c12f85d102221b120a9c3b902a619521dcc06b0a150ed61da835b895212840f4835a859f201c40c82cf0db10ed613a83b5060e2a9a1dac4c504b20d4c4eb43b38c5e1f2a1d7c197032a122c0f284a285430acc150865887570fcc332426d8c7e09e413643a984a603bc1d4870c874f14640a78afc844b089455343a3898a13b42ae820f085e0e1c2f64389874a2a521bfc37f0e6d0e1e1be81fc86ff0ee454a42238526088a0dcc4b7037102561f8809509fd0dee3668ad715be21921bcc66d10a20bbc4a34377956a1c3a1b5c3f5028200ec0c641b9897a0fc40dc828686cf01640fa4365811e289c27d408b811602c21afc2b1077605d61af817507390d860b3835e82eb0e0c1c281af02ea00521afc441097a0e721aec3c503190d6e13a85cd06de106c20b8131074a2ca21acc91b0d650d4e09a861a86a311340034347888a10fc1a2c2bd14c10cfe56284a086731994254433789422d740f741698d8a19fc0b48708866b168c4004331862600ba190c7bf095613d218dc42908cd069e0d3846886330e04351431380aa12b2188c2b3062600941d142ed815a0bb2184c40308350c1e1db87c6860b0edc3e142ed8152005206dc3e50d51024612e809107ce035406d40d384ba266c4ed89e307ca034c33c42d988a6071c1f280d381a62bc2168c0171271074e12981d2843b0ab41f8821c859f107c25a40eb83c6123204bc09701d50b36166833b067222a2166c93f067e22aa075c4ff14be03aa165c193032201ec01e418183b60602163c09f0c1d012e03b804a85830fc453342ad88f60fc4143829d0a8612e41988a830a650aa606a837f0ace19e2151c2990e690116022834a803b0c9400e867b07c10a761f884bd096e0f7422f8286851b0ef4144c3f1082d0a1e1f884fa850b28840928af084ff272c1de8ae284fb13041d0427b82e6293a13cc5c10aba2912136c3a90d95067e0cf887515a6262a135c17f12ed0786232846b03c21a0a0cfcadb033e21c212dc4b9077e294a018c08b073200c207bc0f710161d7441040f5915e03d44854255898e13243d0423f932e0e8211ec4c3046f0e241c38014846710740918416845b264423340c7818e213204ac127047a0252111c7210eca0a5c3b9421d800e297a0b4c1691175082601482c681f313f407c84fe82ff05fc40f41ef89520d2c03b802e83db082439e83b50f8900be1a5802f0691078e02c805d028107761dd8aad07460e1405741d98b3e22da0e3c2530ac6071a0e9c6810dd5072e06a81ca83a3048406540e781ce188c04e86b2816f271c05b41cf826210620e6c609013e027435841cb8bd627ea0e3c2530cf107160bb85ab09920a4c1b883a70536104c07a8344818b233c48280c511d5070609d81350c6d06ee09d861283732afc1ee41ad84b213c20cfc2e70da5003e007819e83430da41a3419f80121a720abc4e3032900c6018815681e702bc059803314f5) (ReplayFast.packedGroup 6 0x5c40b9816d0492092c1218085012228a416284b7017902460f289c90c2a1b943a0875901221d120f2c0a301720994170408584860924014816d021605c40b9824b132e028c04281e5028a139c25b838500ae016c01380c306510796192833114cd042e014817302da059c12182650492092c2fd81e5035212240518203057e042c17c874d05f60e2c1ba830305262572101c243049600a40b9821f02da05c4051823f0586193c4cb827304ca0b3a0f2c249005205cc0b8816d043e090c132804d047e028c16880b9834e109c1b0404d8586193c333842706cd00a602680b9044212fc10380290172088424484bb0486045c13280a309ce005a014c0b90442081425f804d0492092c1218203005205f61f3838508ce07541d940298a1200a41a740b982fa122408b80b9009a090c1328249049609dc00683c3010e051419a8215006d05f605c804d048609241258145010e0f0c00680d9006e009401e821500ae0cd421083848173013412182650492092c05680a9028a021c0f280b9014605f205cc509007a08541a5805500b20c4c152839901722ba20f2c2cb132207920f6c4af002d0796511835b03ca0d7a0a6c45d069d01360f6816b03da01342448249091e090c132828f057e028c0a682b50e72196c3a6831105e6116a0a6c24b048607b4247828f01460afc0a6405f85c60b5c16a805f00b2004c1da428f809a1224121826503ae0f640f684eb03ae092c1218265051e0a8c00982ec8547092c14781d7015a090c13282e1032e0c8416b41d78486028a026c1ed009a05ae2588220809b07b4247809b009a0a8c0b587290bca27440eb84ea854707b4247804d057e090c12580a3029b09940a682a285bf25a416f895d05ca256a16fc2df05e2259a0a6c01105aa0f0c0a6896885470f0c0a680b1004a0bd2026c243049609240f6848f014609940568145010e0134151865b02fa00f403d86b485470a8c00985e905db0b5417042a3815202b45118361070a0bb402b805f075200f417f82e283db090c1e481ed05450b4639b82bf05c1056e02f805906be07d40ad818e810b0994168400391ca23ac47e808500050f3e08b8265079d0fbe0c0851d032101ae0358a9487cf0cf40c083b503ca063a032c4af064e0fbc03288228547099415143cb8ef6198c3778ab50f010eb638b868d102e2ad440f411185f2044449d42bb8f5e0aec37c4111822220021c5c6f50f461e7453f866a81f70a5c3d740218f4a274c27685f10ad2008426e80fa84ef123c257817f079609dc4ba42f392ca10c449142e187160b844ad82f312cd0e2e4b583e712e102fe0b980be86ff1c44409868b06fe1e8214dc505053614342d9838a8647109c05ec0bd06450e4e1e2805286cf054402f8384867b015c02c849085d3109c1dc418183b607d20abc18109220d9c0ab419b898e066a151c0a3126909ae225879a83af0e941c982a30e3d06b6431897105d225aa00bc01704d503be0d684af01de075c22582970726166c2ce85b30bae10cc26d4295852a0fcc3d04327822e12bc19341d7895e0eb4077419b899220a40cd879c838b08140cb410b89120afc26385050b7a042c18887531162259422c833d0e41042e085841f0c8a1fdc3d281c50ef5065e0cb81d703250fd608b817f03f6207a193c7111016080419343f385260a5c3bb4295852a0a5c3b5437f956a202a193c711154a1a2a139c1fd06fe197c1938b088417082c20e413183fe1f844e984d309ea0fbc2b783e508de129c20d81e9026209ca1f7c4d304cd0f3608b848907990e1e1c3881e87db03444d7819683bb05140ee42cf87f60b3a0eec4c703ba209a1bcc5e513a20de2029c05312690fa60ee89048687288c31441cb87f6099408b84af068624e44158961124210c40e543e785ba258a170c2e705c225721ecc31112750f5602d83b702ad0f4e2448117079f12bc1e6c17f1275065654c8194876309940a281dd05f206b41d889108217131c1e684490a0a042c2d98436859f0b3c49b438984ca05141c442f585ea217a0ddc14503750e260e9817c8407080c32c80bd07110f36263857c834f0b4c56289bb00be069a0ddc6110376243a1dcc66908c90dfe008837e86530fec1678328876f016c02a81f4876b07d431043b3933e063a1d8c903093a24321b0c2d70c860d821d4c32b06310e2625f83230cb10e1e40e8447100d0e160d1835e86ff0cac32f437d89a613d2191c32308d50dee185819486f31fa445b87a88397072c40942cf859e1f5a154c2cf0e321eac3f582a90c950d0e1a187e086ef1a54410871b0f662ad4412436b8abe1f3a181c6ed0eea198455a877885fb177417540c7818e23aa17cc2f90d110bee38387f30cfa2abc3fa42b5856a1d6a17cc8110f3e0ddc40441cb8c821f9c0e58710851f0e6c14742f592de0bd44af42f785f20bec18182f705fa219a171c36b06f20b8c17a896686d7257442c82e912b50bfe2c2815085f30bec17f82f905e221d217fc86b05fe260a1acc36b06910bee1ac82fb05e60bd443b42fb90e60bec4c7437990b60b7442e428389ae0a0a1b0c9bb06c10dae4dd819e86c32a6c236435f800a119a1adca2308cd0d664c3897f060221a219ac03305890036008800d0161067e1bd819e860f0de4183432180b200f2188c98d0e750c1e42b895505d2252a182ca091536))) (q (q (ReplayFast.packedGroup 6 0xcc1a489bb05bd00ce39b80a304ca00cc0ce40298486092c12480170e6e00a41a7850906b100a639b80a304ca00a4019c92f052a088c1354029814609944b183a50e6e084c14a401781220036125800d043e005c1218265006603640cb8037005100ce1258005002e090c13280210053028c0a283531209005e0068033043e00141258027017a0e6c2758005043e00340198017004f06bc5ac803d032d005e006824b017a0034019821b000a02a41cc8017007a07cc25283430c5d005e006839b0e6e00cc10f80050492092c5ac8197008e17a436382ea801b087c00282430492092c222801701b2009c00689b1095212840cb826108ba11bc01c834f09ae022c55f80a3069e09941d281311266133c1668780801b00140148025001900a610f824b002e0232013c24b002e087c0028243088a099401384e7099a128423780a303ba099c3eb402784ca028c1c94017843e001412580ad002e0084049873709ae2d64165803d032e004c0ae82d5072e013a00bc21f000a1114124824b0486009c014803b002d00a6002821f16b2092c05680a9048600f40cb801301820b540cf8388804f092c0568249000a087c5ac80470152086c1218027094200a401dc3bf09d500a626b847d0a9600a41864027859600f44c8819706b60434009847d13760d3c0cf832d050a0e22010c4a90776098200bc11704ca12bc0ee81cb06320c545a58064802305cc0b882bf058a0a040f7400d96b200f2002c0110486099401089b107a6092c0088005004200dc1248243002e0044006824b000a008401b8249009a036401383ed0839003600880211362090c13283d3000a00441598021001a087c0b680cc801b001400882b3004226c4006804c806f00ec185820a80430014008824904960084275830b006e13ac1df824b043e036401340218042090c13280a300a600841e240278616065a010c24304ca028c1e68243049609240028011014605141328021018a030c15081bd00b60edc110839f09160dea010c00500220acc006c21b01520e641a140058022090c132824904960ffc00289b109d60e941df8027001a059c10f80a303ba00dc2848189069e0ec4010829b05320f2a01bc14507aa030c26f400d849200440138243000a13ac1df84e7097612e412589b104ca088400680d9032e142401c834f0162028c16786a9089a1a8a013c005002213ac1df84e7096e12ec12589b1049205141218265006e00ec013821f02da0e1402d80c301460312013c027044203641f7403782ae119c4cf819503250016002848904860f3a002c24304ca0924002821f0122028c01b818901320e9432a87d4806f090c1248005002f087c0518016800b013401b801107fe090c1258005007200ec02a820b016207fc1d280a300d6026c3f0837901b60df202ac3bb04150016125808d043600dc00882490496090c1dd80ad01520e7453d8055097a0e0c0ad8151000a02e41964099926a11d4467892f125a0e340f5812b0f65021e08f8265018d00de1218265006e0f4a02fc117075a1ea201bc087006e0244121826500bd021e01b80910789021646e890f019e2182026c0f7044100de1218265009a00dc02fc0a300a500de026821f0022090c124824b073a051404384bd070600dc01d8027011e0c32026c04d07890156511817c804f009c233899f0321013610d80ad015200a61cb8342804f07540fa401784ca031c1ea80c280231cdc12182490496005c10f817302e2009c01482bf058a004414080a304ca03040638509069500a6121824b0052028c13282e1141206d416b4027802e05cc10f80290486009c02683bd0b920612026c489022e09940f640278052005c10f8243049205b40b8823f0ba608640b9824b009a265c0c284d7010a288c1838509004e181c02a809902f20d2a00bc01700be05aa042c1e1070a0c7c192808480bf00a400b805f091e092c0a180bd801a0cd202fc01700be05aa046c0d9032d017e014801704860994124824b0126028c02f80bd1342009420d80b1007a023435185ba817b26ec170405f8146099402f40b988ce267c0a6818e800b117c00283e681270ef40a3839c802f090c132801707a6293c0494005834200140bd81648127024c1248243057e03dc11083230669024e014824901ee088405680d10596065c0ab89910635005e1218265049202f405c8117091205fc2578965002e0ccc0d4892b05760a4c05f896d01261dfa05fc2dd12e502e605e8249048602fc07b822101de069c00980b881ef092412184bf040a0e1402b81d507de08b40c840ef84ca026c07782e0817b090c13280bd015a02a407b8117091212bc00b8a61088503de05e80a9015a0924165899106b60cf401e815681a30e6c4d0841c817b09f41104091837a0e82042c05b01a20c22014c24304ca0924125802902ce087c0b6817302e202140d48091017a028c0cd80fb01ee00845a7829a81f70994244811081ef028c4e980210be20a5c2738311099a13cc3ac40bd847e265c148839f074a028c132814507d209940ee85050b662a5c40a81c104da1d4a048c249005205cc042824302da06a408b816704ca1cdc25780bd03360ddc1bf8505089202442d9843501f502f6124802902e60214121816d02e2087c0b3823f0522045c3e78091898e10e407b8557064d021608580290432) (ReplayFast.packedGroup 6 0x3aa00cc3f1003216d42808287097214cc54183410015006600083f106d2006452c848d00221084010841700f2008c14683c107a1008e002816880430fc458c801b124a14ca00cc3f104ae121c0054007800e0892006c34d070229bc01585648007193431883170c39000600080030835000625484a106de000400683f70cc9003604884a08007000c000800b822e1f52001c003029e105a001c019087a052420a83c1095201f450384a1001600040df8ae71566287c02d85cd04d200340a08369060e03b412380ff03a6000a00cc00b096e2d7c273400b8002002c254807d0032078c0a0806f0b990066005843f14ea0f0422281490192091c01482650e6e028c034400b804e1f52000c4a903e2008403e80010842001421e82350942002c153806103de093c090811d00310086210800114fa106c254800503e210f411a84a103e60a9c526808300c226cc011812903de093c00cc46301090006254805314d211f43328a6908fa108421e85c3149e11ac0db80710312005c54c816708f606640f4800515ce00644d883a7031a0e940598001039a10440738a630ba2151c0d940018002236c46088d3020a234200cc47d084210f42e1830708f608cc527807102ce108421e842d092a008426c83bd016e022c00088db00322302010ca4f084210f401a83c703ee052c01f400780a2001c1928113017611a401080e3008a01ca003c02f0486001c18e85cd07f20ce2028c245005e0c94585816302c20264028809d034a128204ec02f064a286a04cc243000d00be1a58245048e00ba044c137056e08e2034c1ad00d2259c177885c805700ac0448101015d025e52c809587e20a1c0f384fe812712a40c4843e804b009400280ae81230dbc2e64067848e0502020c067042e0102047c0050165008607280208087134c12e8042811b0bf417b408b8116180404f869881170b1c04e860c810f0e6c05a408582960902029c4a90942281c1b48abf087a10fc2c28035010a0f6c029841a810b0eac1ef816f046d0206002822a80e3091c0aa81a315320834357406f8242048c48a406b882a108c1ef406986020b9c42d402989aa00a455e4039807216d2032c3450471018603984a080bf01bc0fe405d857e067a02dc05b00ba124a029c07d1631002e09e813f020e0d2c18f800a806701a4019402f942200ba009c01300a6059c13c4013804e004c3e44055870206e404a4053800a1ae2009c053000a009c00984470bde04b426885350f4e07e41d1405380aa045c02f8061048a128423d805280c3045c26284a108f612a4051876680bf001452686d880ab1314355405384be1a3a027c25b13cd01360728254802b0af400a40478972025a01fc3950c5100f6530823c805b121c2428060802f00b40d84005802e08a45598004807728f4280403984ae123201bc3070e6d00ce1b484fa802f005c3ea4029882a05d200ec0e9024e04a427f4017802e0072013ca4f022d008600a832b0219007600e8005149a045a00ec2430496134400e86fd022a04b4262825300e100762688115088e1f4a009c4d10d7500461f8829d0582007449240058042001411482430022004c0b98a4f022e12bc0d7844504ca06a412583371572009c34b86510cee1e1c01f88a4804f1c5c0138648804323ec00840138486028c125800500260082013c13504e2071c2b780d50a8a05dc11882bb05b21ef2010c2290c9204d4138836b0add004e3eb801104ea13142b68b4d04cd004600282290022045c3ef80050452004412182490026045c1fa868d04b21622008c27b000a08a41218021049200444078825098e00a2008c4af0022204c2bd8696802300440144021849200141148243014609d42628021004e00cc38a855f13ae142c1008561044d008613a8020806713140c180268053206c2ac868c804f1a1c2ac880280430e1c08a4013822e1a5c38e88250cee0e42008c4c70f9d003654d84a0801701cc0c54005800a090c13282490496003400580210026004425482af053e0aac25081f3005e0da432c85cd04420c940c48027136213ac27389b7028a0e9405182a90109009e250836904860994051803305560d72008c00b001a0014124824b004e04bc0088036804f001400680210026002c1218265049607f40138143025e0cfc1d780370a76028c0a280c5024a2884142889d060e06ea013c00b000a00340108013057207f4124824b09ae06f432c84c30442056421584a108be07ba010c173087e12fc1104013804e092c005800d0042287400989b109d60514060830b09bd004e010800b143a0014124824300520824009828105d2017a014c00b001a00dc0b68028806f07141104021804e002c0068021061606f41cf4021800a009c006824b0042075c0a2824304ca0202013c00b000a04bc01382bf081205cc0cb4027800a002c097824b001a009c3278037028603040a284de806f002c0028027025e17a40cb864f00530864141402782e6035c013401784f6045a005c00d000a092412582430052002c00b84e7097608842508037061d002e254834f03e6142429d80470016065a00bc01707fe090c13280a3125e054c1eb40378c06023c1b6801305160ee42e64029800a0ffc00682430052139c25c84bb0742088459180a3010e06242544033823e031a014c0170486099439b80a30052)) (q (ReplayFast.packedGroup 5 0x2c3eb89a704b22aec0fd836304de01b408781c907d5001e55e87d7134e073c55d400380021f040fc820f0422195c2b9816701361f243c6802704fe1f52000c1f9099610140018aab041e084432b85730c4e059c04d87c90f1a009c36080010faa1db43e9804f06e604cc39b40038276156c2ae85550b5a17642b781df13c22aec3ea825104a61f5c48a86ff157a0f941d2824700ea189a000c7c1099606ac00087d7048e1bfc2ef804301a61eea000c4a9003207dc00082b101c20d941874001800e000c00084a100261cdc1e4808d00f608ba003c01903ee001c05580a714c210fc018843c800f0044003800f00120422007c01700ee2aa42224009800229340038013071e07dc1978003048e011c59d4003800a293400381f700320e3c197800307020f8c537800f049e08ec15e81390079000e1c7801303ee0b4c008801b0e6e1254526800703ee00641c7832f0002012c00484a1140e000c183801d0312024c2e38445084a118403f80148013009c0048189060e252c4aa88db115e007c4a8835501ea0cec020401180320e3c008401b8102004e00c84e50036008421f84450736128403284810952199400980dc80432d7c559401b80322acc5268005049e006c081813916162d7c25481f309420d1c03f815e80372acc5af8444800f29340028089000e093a00cc4b7059207dc21f833f00321cda007c04d001d00662548189030e0c1a009c12702522452001c0f10006185c30e863906e22532008c9cd01f1003e007824e800f017c15b8007069100360ec8a78800f001c1a8400b814a0fc4005800d027e03f429983e1097202540198096801b0fc400586a9001a05d414484b900d50036005800507e21aa407983f1001a12e41ee86030016004400286a9004a08ac05980870776074439b400d801600141f886a90512025414381e30166021c10e8055001a1232008c28d011d002e1f88011001616fc48a89cd0951002e00882ad00150046008801307e2245428084ff097214cc08e802d0015004e00883f109fe12e429981250a020f742818603122a00140108063027e01e4115803705b62bf400988d51196233441788b311b223441ab81c30232141a009c0130399004600c802107e2006c02b8059027e105c03c8023051a0f0418280390e6e004402e401b82420fc4015801b03ce0da401482628057048414384b90a6603fc0a0402180fa0084519812100cd00a65838140804301f41f884ff0a0212e40ed83dd06d2008200cc3f10002006403e8029048a28cc28081db049a078c0104029830200ea00cc00107e200641f083dd023a12e427f80cb012a0a1c54180df1386) (ReplayFast.packedGroup 2 0x4313800502361ae2000c24d00021f2400286b904be19d2000c00d0cea001435c8001080a000c2a98555133615bc0038009077a002c050878c8003001435c80010f81003602487d480170e9453c800d0aba1e342ec83bd13321f52004c7c10f76)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15583 : (runProg 6 (evenMask 217) (s15583,get4 s15583 0) p15583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h51 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u3 := (R (R (R (R Z4601 u43 43) u51 51) u107 107) u115 115)
  have u67 := (R (R (R (R Z4602 u43 43) u51 51) u107 107) u115 115)
  have u5 := (R (R (R (R Z4603 u43 43) u51 51) u107 107) u115 115)
  have u69 := (R (R (R (R Z4604 u43 43) u51 51) u107 107) u115 115)
  have u27 := (R (R (R (R (R Z5476 u43 43) u51 51) u91 91) u107 107) u115 115)
  have u32 := (R (R (R (R (R Z5620 u43 43) u51 51) u96 96) u107 107) u115 115)
  have good : Claims4 f s15583 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5853 u51 51) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2452 u107 107),Z4940⟩,⟨⟨Z387,Z6888,Z387,Z387⟩,(R u65 Z1692 65),Z2859,Z5294⟩,⟨⟨Z683,Z7367,Z683,Z683⟩,Z1837,(R (R Z3261 u125 125) u128 128),(R (R Z5556 u43 43) u107 107)⟩,⟨⟨(R u84 Z998 84),(R Z7809 u104 104),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u121 Z2115 121),Z3651,(R (R Z5746 u51 51) u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5869,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1338 u122 122),(R u121 Z2538 121),Z5019⟩,⟨⟨(R u12 Z456 12),(R Z6936 u28 28),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1740,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z5362⟩,⟨⟨(R u71 Z739 71),Z7536,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1902,Z3382,(R (R Z5658 u51 51) u115 115)⟩,⟨(R Z1049 u5 5),(R (R Z2187 u110 110) u122 122),Z3733,Z5777⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6786,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1499 u125 125),(R (R Z2610 u116 116) u122 122),Z5045⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z7085 u28 28),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,Z1760,(R u121 Z2963 121),Z5395⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z7743 u28 28) u104 104),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R (R Z1945 u46 46) u54 54),Z3519,(R (R Z5682 u51 51) u115 115)⟩,⟨Z1129,Z2285,Z3823,(R (R (R (R Z5797 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6853,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1595,Z2758,Z5262⟩,⟨⟨Z637,(R Z7158 u104 104),Z637,Z637⟩,Z1821,(R (R Z3097 u28 28) u64 64),(R (R Z5523 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),Z7773,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1996 7),Z3574,Z5706⟩,⟨(R u71 Z1171 71),(R (R Z2345 u110 110) u125 125),Z3874,(R (R Z5816 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5857,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1279 121),Z2461,Z4950⟩,⟨⟨(R u65 Z418 65),Z6892,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1700 65),(R Z2872 u115 115),Z5300⟩,⟨⟨(R Z700 u110 110),(R Z7450 u28 28),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1853,Z3326,(R (R Z5567 u51 51) u115 115)⟩,⟨⟨(R u84 Z1008 84),(R Z7823 u104 104),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2128 121),Z3675,(R (R Z5754 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6457,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1435 84),(R u121 Z2551 121),(R (R Z5025 u43 43) u107 107)⟩,⟨⟨Z476,(R Z6993 u28 28),Z476,Z476⟩,Z1746,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z5375⟩,⟨⟨(R u71 Z746 71),(R Z7648 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1911,Z3388,(R (R Z5667 u51 51) u115 115)⟩,⟨(R Z1074 u69 69),Z2254,Z3757,(R (R Z5781 u51 51) u115 115)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6816 u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u126 (R u94 Z1544 94) 126),Z2678,(R (R Z5049 u51 51) u115 115)⟩,⟨⟨(R u12 Z551 12),Z7092,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1764,(R u62 (R u57 Z2971 57) 62),Z5401⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7750 u28 28),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3531,Z5691⟩,⟨(R u7 Z1139 7),(R (R Z2293 u76 76) u107 107),Z3830,(R (R (R (R Z5802 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6859,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1604 u91 91) u96 96),(R (R Z2769 u118 118) u125 125),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R Z649 u69 69),(R Z7192 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1825,(R (R Z3120 u122 122) u128 128),Z5530⟩,⟨⟨Z882,Z7778,Z882,Z882⟩,(R u71 Z2019 71),Z3596,Z5714⟩,⟨Z1182,Z2411,Z3878,(R (R Z5830 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1311 u28 28) u30 30),(R (R Z2477 u46 46) u64 64),Z4994⟩,⟨⟨(R u65 Z427 65),(R Z6896 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1712,(R Z2876 u115 115),Z5308⟩,⟨⟨(R u7 Z716 7),(R Z7459 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1869 u104 104) u116 116),Z3351,Z5575⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2159 u46 46),Z3691,(R (R Z5758 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6741,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1469 u30 30) u61 61),Z2576,Z5034⟩,⟨⟨(R Z488 u76 76),Z7008,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1752,(R u57 Z2945 57),Z5380⟩,⟨⟨Z758,(R Z7735 u28 28),Z758,Z758⟩,(R Z1921 u69 69),Z3449,(R (R Z5672 u43 43) u107 107)⟩,⟨Z1088,(R u12 Z2258 12),Z3778,Z5785⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z6843 u28 28) u104 104),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1553,(R (R Z2691 u20 20) u51 51),Z5056⟩,⟨⟨(R u12 Z564 12),(R Z7130 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R (R Z1791 u3 3) u43 43) u51 51),(R u57 (R u27 Z3022 27) 57),Z5406⟩,⟨⟨(R u1 Z823 1),(R (R Z7757 u28 28) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,Z3550,Z5697⟩,⟨(R u7 Z1146 7),(R (R Z2316 u46 46) u61 61),Z3859,(R (R Z5806 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6867 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2827,Z5275⟩,⟨⟨Z654,(R Z7254 u28 28),Z654,Z654⟩,Z1829,(R (R Z3232 u61 61) u64 64),Z5540⟩,⟨⟨(R u84 Z904 84),(R (R Z7789 u104 104) u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2041,Z3616,Z5736⟩,⟨(R u84 Z1221 84),Z2430,Z3882,(R (R Z5838 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5865 u51 51) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1319 94),(R (R Z2503 u110 110) u128 128),Z5001⟩,⟨⟨Z436,Z6900,Z436,Z436⟩,Z1729,Z2885,Z5353⟩,⟨⟨(R u7 Z723 7),(R Z7469 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1893 u5 5),Z3359,(R (R Z5580 u51 51) u115 115)⟩,⟨Z1023,Z2171,Z3710,Z5773⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6759 u104 104),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u94 Z1476 94),(R Z2586 u54 54),Z5040⟩,⟨⟨(R Z492 u76 76),(R Z7072 u28 28),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1756,(R u121 Z2956 121),(R (R (R (R Z5385 u43 43) u51 51) u107 107) u115 115)⟩,⟨⟨(R u32 Z774 32),(R (R Z7739 u28 28) u116 116),(R u32 Z774 32),(R u32 Z774 32)⟩,Z1925,Z3498,(R (R Z5676 u43 43) u107 107)⟩,⟨(R u94 Z1107 94),(R u12 Z2262 12),Z3800,(R (R Z5790 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6848,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 (R u27 Z1560 27) 32),(R (R Z2740 u54 54) u61 61),Z5206⟩,⟨⟨(R Z621 u5 5),(R Z7134 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1817 u67 67) u107 107) u115 115),Z3071,(R (R Z5411 u51 51) u115 115)⟩,⟨⟨(R u65 Z847 65),(R Z7765 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1987 7),Z3568,(R (R Z5701 u51 51) u115 115)⟩,⟨(R u71 Z1163 71),Z2334,Z3864,(R (R Z5811 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6884,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u1 Z1663 1),(R Z2850 u51 51),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7297 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1833,Z3257,Z5549⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u51 51),(R Z7798 u104 104),(R (R (R Z940 u3 3) u20 20) u51 51),(R (R (R Z940 u3 3) u20 20) u51 51)⟩,Z2053,Z3642,Z5742⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2443,Z4927,(R (R Z5845 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5854 u51 51) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1268 121),(R Z2453 u107 107),Z4945⟩,⟨⟨(R u1 Z392 1),Z6889,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1694 65),Z2860,Z5296⟩,⟨⟨Z689,Z7435,Z689,Z689⟩,Z1838,Z3318,(R (R Z5558 u43 43) u107 107)⟩,⟨⟨(R u84 Z1001 84),(R (R Z7810 u104 104) u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2117 121),Z3663,Z5748⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5871,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z1358 27),(R u121 Z2541 121),Z5020⟩,⟨⟨Z457,Z6937,Z457,Z457⟩,Z1741,(R (R (R Z2926 u116 116) u118 118) u128 128),Z5367⟩,⟨⟨(R u71 Z740 71),Z7538,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1903,Z3384,Z5660⟩,⟨(R Z1070 u69 69),(R (R Z2188 u110 110) u122 122),Z3735,Z5778⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6788 u104 104),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u126 (R u94 Z1533 94) 126),(R (R Z2611 u118 118) u122 122),Z5046⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z7087,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,Z1761,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5397⟩,⟨⟨(R Z806 u76 76),(R Z7744 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R Z1949 u46 46) u54 54),Z3522,Z5687⟩,⟨(R u7 Z1132 7),(R (R Z2290 u76 76) u107 107),Z3824,(R (R Z5799 u43 43) u107 107)⟩⟩,⟨⟨⟨Z334,(R Z6854 u116 116),Z334,Z334⟩,(R (R Z1600 u91 91) u96 96),Z2761,(R (R Z5263 u51 51) u115 115)⟩,⟨⟨Z641,(R Z7164 u104 104),Z641,Z641⟩,Z1822,Z3107,Z5525⟩,⟨⟨(R u65 Z856 65),(R Z7774 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1997 7),Z3589,Z5707⟩,⟨(R u71 Z1172 71),(R (R Z2346 u110 110) u125 125),Z3875,Z5821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5858,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1280 121),Z2463,Z4951⟩,⟨⟨(R u65 Z421 65),Z6893,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1701 65),(R Z2873 u115 115),Z5301⟩,⟨⟨Z705,(R (R Z7451 u28 28) u116 116),Z705,Z705⟩,Z1859,Z3331,Z5570⟩,⟨⟨(R u84 Z1010 84),(R (R Z7825 u104 104) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2145,Z3677,(R (R Z5755 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6589,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2556 u115 115),(R (R Z5026 u43 43) u107 107)⟩,⟨⟨Z484,(R Z6995 u28 28),Z484,Z484⟩,Z1749,(R u57 Z2939 57),Z5376⟩,⟨⟨(R u71 Z748 71),Z7659,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1914,Z3390,Z5669⟩,⟨Z1076,(R u12 Z2255 12),Z3759,(R (R Z5782 u51 51) u115 115)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6822,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u126 (R u94 Z1545 94) 126),Z2680,(R (R Z5050 u51 51) u115 115)⟩,⟨⟨(R u12 Z553 12),(R Z7108 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R Z1787 u3 3) u43 43),(R u62 (R u57 Z2972 57) 62),Z5402⟩,⟨⟨Z811,(R (R Z7752 u28 28) u116 116),Z811,Z811⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3534,Z5692⟩,⟨(R u7 Z1141 7),(R Z2294 u76 76),Z3833,(R (R Z5803 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6861 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1605 u91 91),(R (R Z2770 u118 118) u125 125),Z5271⟩,⟨⟨(R Z651 u69 69),(R Z7248 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1826,(R (R (R Z3123 u116 116) u122 122) u128 128),Z5531⟩,⟨⟨(R Z887 u20 20),(R Z7780 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2021 71),Z3613,Z5715⟩,⟨(R u32 Z1197 32),(R Z2423 u43 43),Z3879,(R (R Z5831 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5862,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1312 u28 28),(R (R Z2480 u46 46) u64 64),Z4995⟩,⟨⟨(R u65 Z428 65),Z6897,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1723,(R Z2877 u115 115),Z5309⟩,⟨⟨(R u7 Z719 7),(R Z7463 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1870 u104 104) u116 116),Z3352,Z5576⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2162 u46 46),Z3694,(R (R Z5759 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6743 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1470 u30 30) u61 61),(R Z2581 u54 54),Z5036⟩,⟨⟨(R Z489 u76 76),(R Z7043 u28 28),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1753,(R u57 Z2947 57),Z5381⟩,⟨⟨(R u32 Z761 32),(R (R Z7736 u28 28) u104 104),(R u32 Z761 32),(R u32 Z761 32)⟩,(R Z1922 u69 69),Z3456,(R (R Z5673 u43 43) u107 107)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2259,Z3780,Z5786⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6844 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u32 (R u27 Z1554 27) 32),(R Z2692 u20 20),Z5198⟩,⟨⟨Z599,(R Z7131 u28 28),Z599,Z599⟩,(R (R Z1813 u67 67) u107 107),(R u57 (R u27 Z3031 27) 57),(R (R Z5408 u51 51) u115 115)⟩,⟨⟨(R u65 Z840 65),(R (R Z7759 u28 28) u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1981 7),Z3563,(R (R Z5698 u51 51) u115 115)⟩,⟨(R u7 Z1148 7),(R (R Z2318 u46 46) u61 61),Z3860,(R (R (R (R Z5808 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6874 u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2828,Z5276⟩,⟨⟨Z657,Z7262,Z657,Z657⟩,Z1830,(R (R Z3233 u61 61) u64 64),Z5544⟩,⟨⟨(R u84 Z905 84),(R Z7790 u104 104),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2044,Z3619,(R (R Z5738 u51 51) u115 115)⟩,⟨(R u84 Z1227 84),Z2431,Z3885,Z5839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5866 u51 51) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u94 Z1320 94),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z5007 u51 51) u115 115)⟩,⟨⟨Z440,(R Z6922 u28 28),Z440,Z440⟩,Z1732,Z2888,Z5356⟩,⟨⟨(R u7 Z725 7),(R Z7472 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1894 u5 5),Z3376,Z5584⟩,⟨Z1032,Z2177,Z3712,(R (R Z5774 u51 51) u115 115)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z6762 u116 116),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u94 Z1479 94),Z2596,Z5041⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z7073,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,Z1757,(R u121 Z2957 121),(R (R Z5386 u43 43) u107 107)⟩,⟨⟨(R u32 (R u12 Z777 12) 32),(R Z7740 u28 28),(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,Z1928,Z3505,(R (R Z5677 u43 43) u107 107)⟩,⟨(R u94 Z1110 94),Z2279,Z3801,(R (R (R (R Z5791 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6849,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 Z1563 32),(R (R Z2741 u54 54) u61 61),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R Z625 u5 5),(R (R Z7135 u28 28) u116 116),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1818,(R Z3092 u64 64),Z5413⟩,⟨⟨(R u65 Z849 65),Z7769,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3569,Z5702⟩,⟨(R u71 Z1165 71),Z2336,Z3866,(R (R Z5812 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z6885,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u1 Z1666 1),Z2853,Z5290⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7298,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1834,(R (R Z3258 u125 125) u128 128),Z5550⟩,⟨⟨(R u84 Z944 84),Z7799,(R u84 Z944 84),(R u84 Z944 84)⟩,Z2055,Z3644,(R (R Z5743 u51 51) u115 115)⟩,⟨(R u57 Z1242 57),(R Z2448 u107 107),Z4931,Z5848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5855 u51 51) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1270 121),Z2454,(R (R Z4947 u51 51) u115 115)⟩,⟨⟨(R u1 Z398 1),Z6890,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1695 65),Z2865,Z5297⟩,⟨⟨(R u94 Z690 94),(R Z7444 u28 28),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1846,Z3319,Z5564⟩,⟨⟨(R u84 Z1004 84),Z7812,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u121 Z2119 121),Z3668,Z5749⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5872,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u27 Z1363 27) u28 28),(R u121 Z2542 121),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨Z459,Z6973,Z459,Z459⟩,Z1743,(R (R (R Z2928 u104 104) u118 118) u128 128),Z5369⟩,⟨⟨(R u71 Z742 71),(R Z7591 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1905,Z3385,(R (R Z5663 u43 43) u107 107)⟩,⟨(R Z1072 u69 69),Z2242,Z3754,(R (R Z5779 u51 51) u115 115)⟩⟩,⟨⟨⟨Z286,Z6811,Z286,Z286⟩,(R u126 (R u94 Z1535 94) 126),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5047 u51 51) u115 115)⟩,⟨⟨(R u12 Z547 12),Z7088,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1762,(R u62 (R u57 Z2966 57) 62),(R (R Z5398 u51 51) u115 115)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z7746 u28 28) u116 116),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R (R Z1950 u46 46) u54 54),Z3524,(R (R Z5688 u51 51) u115 115)⟩,⟨(R u7 Z1135 7),(R (R Z2291 u76 76) u107 107),Z3825,(R (R Z5800 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6856,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1601 u91 91) u96 96),(R (R Z2766 u118 118) u125 125),Z5264⟩,⟨⟨Z644,Z7179,Z644,Z644⟩,Z1823,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5527 u51 51) u115 115)⟩,⟨⟨Z859,Z7775,Z859,Z859⟩,(R u71 Z2016 71),Z3591,(R (R Z5712 u51 51) u115 115)⟩,⟨(R u71 Z1174 71),Z2401,Z3876,(R (R Z5823 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5859,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1282 u91 91),Z2472,Z4992⟩,⟨⟨(R u65 Z422 65),Z6894,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1703 65),(R Z2874 u115 115),(R (R Z5305 u51 51) u115 115)⟩,⟨⟨(R u7 Z710 7),(R Z7456 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1865 u104 104) u116 116),Z3333,Z5571⟩,⟨⟨(R u84 Z1013 84),(R Z7828 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2151,Z3689,(R (R (R (R Z5756 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6713,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1447,Z2560,Z5030⟩,⟨⟨Z486,(R Z6997 u28 28),Z486,Z486⟩,Z1750,(R u57 Z2940 57),(R (R Z5377 u51 51) u115 115)⟩,⟨⟨(R u71 Z749 71),(R Z7688 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1919 u69 69),Z3443,Z5670⟩,⟨Z1077,Z2256,Z3762,Z5783⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6839 u28 28),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u126 (R u94 Z1546 94) 126),Z2683,Z5052⟩,⟨⟨(R u12 Z555 12),(R Z7118 u28 28),(R u12 Z555 12),(R u12 Z555 12)⟩,(R (R Z1788 u3 3) u51 51),Z3018,(R (R Z5403 u51 51) u115 115)⟩,⟨⟨(R u1 Z814 1),(R (R Z7754 u28 28) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1975 u110 110) u118 118),Z3545,(R (R Z5693 u51 51) u115 115)⟩,⟨(R u7 Z1143 7),Z2295,Z3854,(R (R Z5804 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6864 u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u32 Z1614 32),(R Z2771 u125 125),Z5273⟩,⟨⟨Z652,(R Z7251 u28 28),Z652,Z652⟩,Z1827,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5536⟩,⟨⟨(R u84 Z892 84),Z7781,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2022 71),Z3614,(R (R (R (R Z5720 u43 43) u51 51) u107 107) u115 115)⟩,⟨(R Z1205 u20 20),(R Z2426 u43 43),Z3880,Z5833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5863 u51 51) u115 115),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1314 u28 28) u30 30),Z2487,(R (R Z4997 u51 51) u115 115)⟩,⟨⟨(R u65 Z430 65),Z6898,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1724,Z2878,Z5310⟩,⟨⟨(R u7 Z720 7),Z7464,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1871,Z3353,(R (R Z5578 u51 51) u115 115)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2164,Z3696,(R (R Z5760 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6754 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 Z1474 94),(R Z2582 u54 54),(R (R Z5037 u51 51) u115 115)⟩,⟨⟨(R Z490 u76 76),(R Z7058 u28 28),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1754,(R (R u57 Z2948 57) u61 61),(R (R Z5383 u43 43) u107 107)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R Z7737 u28 28),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,(R Z1923 u69 69),Z3458,(R (R Z5674 u43 43) u107 107)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u12 Z2260 12),Z3782,Z5787⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6845 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 Z1556 32),Z2719,Z5202⟩,⟨⟨Z609,(R (R Z7132 u28 28) u104 104),Z609,Z609⟩,(R (R (R Z1815 u67 67) u107 107) u115 115),(R u121 Z3045 121),(R (R Z5409 u51 51) u115 115)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),Z3564,(R (R Z5699 u51 51) u115 115)⟩,⟨(R u71 Z1158 71),(R (R Z2320 u46 46) u61 61),Z3861,(R (R (R (R Z5809 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z6876 u104 104) u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2848 u51 51),(R (R (R (R Z5280 u43 43) u51 51) u107 107) u115 115)⟩,⟨⟨Z663,(R Z7276 u116 116),Z663,Z663⟩,Z1831,(R (R Z3234 u61 61) u64 64),Z5545⟩,⟨⟨(R u84 Z906 84),Z7793,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2047,Z3620,Z5739⟩,⟨(R Z1232 u96 96),Z2435,Z3886,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5867 u51 51) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 Z1326 94),(R (R (R Z2506 u104 104) u110 110) u128 128),Z5010⟩,⟨⟨(R u12 Z452 12),Z6923,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1735,Z2897,Z5359⟩,⟨⟨(R u71 Z733 71),(R (R Z7481 u104 104) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1899,Z3378,Z5586⟩,⟨(R Z1044 u5 5),(R (R Z2183 u110 110) u122 122),Z3713,Z5775⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6772,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1485,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5042 u51 51) u115 115)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z7077 u104 104),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,Z1758,(R u121 Z2961 121),(R (R Z5387 u43 43) u107 107)⟩,⟨⟨Z788,(R Z7741 u28 28),Z788,Z788⟩,Z1931,Z3506,(R (R Z5678 u43 43) u107 107)⟩,⟨Z1114,Z2280,Z3806,(R (R Z5794 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6851 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u27 Z1566 27),(R (R Z2744 u54 54) u61 61),Z5255⟩,⟨⟨Z632,Z7142,Z632,Z632⟩,Z1819,(R (R Z3093 u28 28) u64 64),Z5414⟩,⟨⟨(R u65 Z851 65),(R Z7771 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1993 7),Z3570,Z5703⟩,⟨(R u71 Z1167 71),(R (R Z2342 u110 110) u125 125),Z3868,(R (R Z5813 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6886,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u1 Z1672 1),Z2854,Z5292⟩,⟨⟨Z679,(R Z7353 u28 28),Z679,Z679⟩,Z1835,(R (R Z3259 u125 125) u128 128),(R (R Z5553 u43 43) u107 107)⟩,⟨⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R Z7801 u116 116),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,Z2083,Z3645,(R (R Z5744 u51 51) u115 115)⟩,⟨(R u57 Z1244 57),(R Z2449 u107 107),Z4933,Z5849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5856 u51 51) u115 115),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u121 Z1271 121),Z2459,Z4948⟩,⟨⟨(R u65 Z415 65),(R Z6891 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1698 65),Z2866,(R (R Z5298 u51 51) u115 115)⟩,⟨⟨(R u94 Z692 94),(R Z7449 u28 28),(R u94 Z692 94),(R u94 Z692 94)⟩,Z1848,Z3322,Z5566⟩,⟨⟨(R u84 Z1007 84),(R Z7813 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2126 121),Z3670,Z5752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6313,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u27 Z1364 27) u28 28),(R u121 Z2550 121),(R (R (R (R Z5024 u43 43) u51 51) u107 107) u115 115)⟩,⟨⟨Z473,(R Z6992 u28 28),Z473,Z473⟩,Z1744,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z5373 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z7593 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1908,Z3386,Z5666⟩,⟨(R Z1073 u69 69),Z2253,Z3756,(R (R Z5780 u51 51) u115 115)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6813 u104 104),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u126 (R u94 Z1536 94) 126),Z2677,(R (R Z5048 u51 51) u115 115)⟩,⟨⟨(R u12 Z548 12),(R Z7090 u104 104),(R u12 Z548 12),(R u12 Z548 12)⟩,Z1763,(R u62 (R u57 Z2970 57) 62),Z5399⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z7749 u28 28) u104 104),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1957,Z3528,Z5689⟩,⟨(R u7 Z1137 7),(R (R Z2292 u76 76) u107 107),Z3827,(R (R Z5801 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6858 u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1602 u91 91) u96 96),(R (R Z2767 u118 118) u125 125),Z5266⟩,⟨⟨(R Z646 u69 69),Z7185,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1824,(R (R (R Z3119 u116 116) u122 122) u128 128),Z5529⟩,⟨⟨Z864,(R Z7777 u104 104),Z864,Z864⟩,(R u71 Z2018 71),Z3593,Z5713⟩,⟨(R u71 Z1175 71),Z2404,Z3877,Z5826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5860,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1310 u28 28) u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z4993 u43 43) u107 107)⟩,⟨⟨(R u65 Z424 65),Z6895,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1704 65),Z2875,(R (R Z5306 u51 51) u115 115)⟩,⟨⟨(R u7 Z714 7),Z7458,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1867 u104 104) u116 116),Z3341,Z5574⟩,⟨⟨(R u84 Z1017 84),(R (R Z7844 u104 104) u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z2157 u46 46),Z3690,(R (R Z5757 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6738 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1461,Z2564,Z5032⟩,⟨⟨(R Z487 u76 76),(R (R Z6999 u28 28) u116 116),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1751,(R u57 Z2941 57),Z5378⟩,⟨⟨(R u71 Z751 71),(R Z7733 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1920 u69 69),Z3446,Z5671⟩,⟨Z1082,(R u12 Z2257 12),Z3763,Z5784⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6841 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u94 Z1547 94) u96 96),(R (R Z2689 u20 20) u51 51),Z5053⟩,⟨⟨(R u12 Z557 12),(R Z7128 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R (R Z1790 u3 3) u43 43) u51 51),(R u57 Z3019 57),Z5404⟩,⟨⟨(R u1 Z817 1),(R Z7755 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3546,Z5694⟩,⟨(R u7 Z1145 7),Z2310,Z3858,(R (R Z5805 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6865,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2825,Z5274⟩,⟨⟨Z653,(R Z7253 u28 28),Z653,Z653⟩,Z1828,Z3211,(R (R Z5537 u51 51) u115 115)⟩,⟨⟨(R u84 Z894 84),(R Z7787 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2023 71),Z3615,Z5734⟩,⟨(R u84 Z1215 84),(R Z2427 u43 43),Z3881,Z5837⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5864 u51 51) u115 115),Z35,Z35⟩,(R u94 Z1315 94),(R (R (R Z2501 u104 104) u110 110) u128 128),Z5000⟩,⟨⟨(R u65 Z431 65),(R Z6899 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1726,Z2884,Z5312⟩,⟨⟨(R u7 Z722 7),Z7465,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1879,Z3357,(R (R Z5579 u51 51) u115 115)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2166,Z3708,Z5772⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6757,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u94 Z1475 94),(R Z2585 u54 54),Z5038⟩,⟨⟨Z491,Z7059,Z491,Z491⟩,Z1755,(R u121 Z2955 121),(R (R Z5384 u43 43) u107 107)⟩,⟨⟨(R u32 Z772 32),(R Z7738 u28 28),(R u32 Z772 32),(R u32 Z772 32)⟩,Z1924,Z3489,(R (R (R (R Z5675 u43 43) u51 51) u107 107) u115 115)⟩,⟨Z1103,(R u12 Z2261 12),Z3799,Z5788⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6846 u28 28) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1557 32),Z2735,Z5204⟩,⟨⟨(R Z620 u5 5),(R Z7133 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1816 u67 67) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R Z5410 u51 51) u115 115)⟩,⟨⟨(R u65 Z845 65),(R (R Z7764 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),Z3566,(R (R Z5700 u51 51) u115 115)⟩,⟨(R u71 Z1161 71),Z2332,Z3863,(R (R (R (R Z5810 u43 43) u51 51) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6879 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1659,Z2849,(R (R Z5281 u43 43) u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z7285 u104 104) u116 116),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1832,Z3254,Z5548⟩,⟨⟨Z915,(R Z7796 u116 116),Z915,Z915⟩,Z2052,Z3635,Z5741⟩,⟨Z1235,Z2437,Z4921,(R (R Z5843 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5868 u51 51) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u94 Z1331 94),(R u57 Z2512 57),(R (R Z5016 u51 51) u115 115)⟩,⟨⟨(R u12 Z453 12),Z6932,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1739,(R (R Z2900 u54 54) u64 64),Z5361⟩,⟨⟨(R u71 Z736 71),(R Z7522 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1900,Z3380,(R (R Z5654 u43 43) u107 107)⟩,⟨(R Z1046 u5 5),(R (R Z2185 u110 110) u122 122),Z3715,Z5776⟩⟩,⟨⟨⟨Z267,(R Z6783 u28 28),Z267,Z267⟩,Z1487,(R (R (R Z2608 u116 116) u118 118) u122 122),Z5043⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7079,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1759,(R u121 Z2962 121),(R (R Z5388 u43 43) u107 107)⟩,⟨⟨Z799,(R Z7742 u28 28),Z799,Z799⟩,Z1937,Z3517,(R (R Z5679 u43 43) u107 107)⟩,⟨(R u94 Z1119 94),Z2282,Z3818,(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6852,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1594,Z2757,Z5256⟩,⟨⟨Z635,(R Z7153 u104 104),Z635,Z635⟩,Z1820,(R (R Z3094 u28 28) u64 64),Z5522⟩,⟨⟨(R u65 Z853 65),Z7772,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1995 7),Z3572,Z5705⟩,⟨(R u71 Z1169 71),(R (R Z2344 u110 110) u125 125),Z3873,(R (R Z5814 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z386 u104 104),Z6887,(R Z386 u104 104),(R Z386 u104 104)⟩,(R u65 Z1689 65),Z2855,(R (R Z5293 u51 51) u115 115)⟩,⟨⟨(R u94 Z681 94),(R Z7358 u28 28),(R u94 Z681 94),(R u94 Z681 94)⟩,Z1836,(R (R Z3260 u125 125) u128 128),(R (R (R (R Z5554 u43 43) u51 51) u107 107) u115 115)⟩,⟨⟨(R u84 Z997 84),(R Z7808 u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u57 Z2089 57),Z3649,(R (R Z5745 u51 51) u115 115)⟩,⟨(R u57 Z1245 57),(R Z2450 u107 107),Z4935,Z5852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15583 ok15583)
