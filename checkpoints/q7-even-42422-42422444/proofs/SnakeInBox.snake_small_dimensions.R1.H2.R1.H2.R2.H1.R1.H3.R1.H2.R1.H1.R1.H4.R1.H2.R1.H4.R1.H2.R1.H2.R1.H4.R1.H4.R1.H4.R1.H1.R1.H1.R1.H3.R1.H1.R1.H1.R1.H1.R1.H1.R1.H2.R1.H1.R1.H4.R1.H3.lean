import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s14340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6272613642368306118676) (lf 155653) (lf 155653)) (lf 16040468655) (lf 61029808136231) (lf 17046683702)) (node (node (lf 42334217805837) (lf 7010483408616565243930) (lf 42334217805837) (lf 42334217805837)) (lf 69823216705591) (lf 3178761) (lf 1080990368634110054)) (node (node (lf 85232590831888008332066826) (lf 7010555475006696325162) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 40136939708425) (lf 3449251) (lf 6272586614173472079880)) (node (node (lf 15235113123) (lf 999910174930747466) (lf 15235113123) (lf 15235113123)) (lf 118761551708308) (lf 1144016569262653498) (lf 909801898499457032))) (node (node (node (lf 1335443) (lf 7305793440084505690132) (lf 1335443) (lf 1335443)) (lf 16174686381) (lf 69826572574823) (lf 139651399532616)) (node (node (lf 1302667) (lf 7305649331493499338784) (lf 1302667) (lf 1302667)) (lf 12953575585) (lf 3211543) (lf 81373255860236)) (node (node (lf 10537361557) (lf 891809490222497840) (lf 10537361557) (lf 10537361557)) (lf 58829979639883) (lf 1474695) (lf 6493992579054663139336)) (node (lf 1035923583015338118) (lf 136354476007624) (lf 136354475335776) (lf 828747003226963980))) (node (node (node (lf 13221601413) (lf 828750302432985110) (lf 13221601413) (lf 13221601413)) (lf 828761849185206420) (lf 16175186096) (lf 16644833376)) (node (node (lf 10805715085) (lf 891800694129475616) (lf 10805715085) (lf 10805715085)) (lf 15235375299) (lf 3326247) (lf 6493884492663606050824)) (node (node (lf 10805829783) (lf 972888582535184458) (lf 10805829783) (lf 10805829783)) (lf 7449731143) (lf 15436177510) (lf 7453250292487068925960)) (node (lf 58827831861283) (lf 8523604059) (lf 14228357148) (lf 828755799320117260))) (node (node (node (lf 9740205138888510980100) (lf 8191210135125922136086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1581243) (lf 16711876792) (lf 136351924568118)) (node (node (lf 14161240211) (lf 855785095410728998) (lf 14161240211) (lf 14161240211)) (lf 8412634141899923931268) (lf 3440973) (lf 5682272789415183171592)) (node (node (lf 123705863938193) (lf 7969885260326791331908) (lf 123705863938193) (lf 123705863938193)) (lf 16175079569) (lf 105565197000768) (lf 7305766411889671651336)) (node (lf 97318390243469) (lf 15101321377) (lf 12483723322) (lf 909804097522712588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305649324896429572116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819226791) (lf 1108012517094375590) (lf 109964048269376)) (node (node (lf 81000834017453136398098442) (lf 7305658335394219212826) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 140200686117023) (lf 3293449) (lf 1144046260975550576)) (node (node (lf 120409073868947) (lf 101166479114282) (lf 120409073868947) (lf 120409073868947)) (lf 57730333745221) (lf 3359103) (lf 7969687068957837836296)) (node (lf 125905692565667) (lf 5973270551) (lf 1144019867797536832) (lf 5534689831825006821388))) (node (node (node (lf 1089541) (lf 8191246162823429537812) (lf 1089541) (lf 1089541)) (lf 12148170915) (lf 132507192058031) (lf 14631469146)) (node (node (lf 1433735) (lf 891813892027105312) (lf 1433735) (lf 1433735)) (lf 12953460897) (lf 3162395) (lf 104464342564896)) (node (node (lf 10537312397) (lf 972881985465417790) (lf 10537312397) (lf 10537312397)) (lf 981897982156300426) (lf 12483354682) (lf 6272640657369000624136)) (node (lf 12416589989) (lf 1558297154224209946) (lf 1080990363466727526) (lf 7969687071156861091852))) (node (node (node (lf 1105927) (lf 720658410730946582) (lf 1105927) (lf 1105927)) (lf 16711688377) (lf 1859795) (lf 16644882534)) (node (node (lf 1187977) (lf 7305658340891777351716) (lf 1187977) (lf 1187977)) (lf 125907840311491) (lf 3178801) (lf 7453115184498247565320)) (node (node (lf 12819095707) (lf 7305793463174249873470) (lf 12819095707) (lf 12819095707)) (lf 1827023) (lf 17046757502) (lf 7305703361494888349704)) (node (lf 6862972516324592599178) (lf 140202833862815) (lf 10469851164) (lf 765688909446594572))) (node (node (node (lf 1138699) (lf 7453376400973216923670) (lf 1138699) (lf 1138699)) (lf 1581237) (lf 140203773386943) (lf 139654620758070)) (node (node (lf 117110136283269) (lf 8191210143922015158310) (lf 117110136283269) (lf 117110136283269)) (lf 4899528771) (lf 3318163) (lf 6272568599774962565128)) (node (node (lf 8265006124671624773776) (lf 972885278631592004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1080987069697327248) (lf 139650057461886) (lf 8781505937789120135176)) (node (lf 1433647) (lf 15369789635) (lf 1736884) (lf 5903633724897170210836)))) (node (node (node (node (lf 1335429) (lf 7305676346494193844244) (lf 1335429) (lf 1335429)) (lf 35737416622125) (lf 1621357445551800392) (lf 16644571200)) (node (node (lf 7527046286980976582794) (lf 891813891624452122) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1144019871287689374) (lf 3244301) (lf 1117024664419172454)) (node (node (lf 8043618171440365453450) (lf 8781505956480817807402) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 13490512069) (lf 1105931) (lf 828750301493461000)) (node (lf 15369412773) (lf 6510288969) (lf 136353133191244) (lf 666609717644263436))) (node (node (node (lf 4630585349) (lf 999880488116797460) (lf 4630585349) (lf 4630585349)) (lf 837768498751226002) (lf 1144046262788341934) (lf 2031828)) (node (node (lf 1695919) (lf 7231979448788838760480) (lf 1695919) (lf 1695919)) (lf 5033730115) (lf 3211553) (lf 13288407110)) (node (node (lf 2214846487) (lf 891820490707484740) (lf 2214846487) (lf 2214846487)) (lf 13758980293) (lf 13691314252) (lf 7305658325498614562824)) (node (lf 828759099600830600) (lf 122060489244826) (lf 16644137066) (lf 7453205258689818394636))) (node (node (node (lf 581639) (lf 7010528442413815775254) (lf 581639) (lf 581639)) (lf 172627486793770) (lf 17114800375) (lf 136351522717724)) (node (node (lf 1543675923) (lf 792723701350400036) (lf 1543675923) (lf 1543675923)) (lf 125908377215173) (lf 3473723) (lf 5903624711100845686792)) (node (node (lf 14966841503) (lf 8191246185913173721150) (lf 14966841503) (lf 14966841503)) (lf 14966972615) (lf 94567328563244) (lf 855785093397463048)) (node (lf 837765199679471754) (lf 1144037465621479582) (lf 11543167020) (lf 891813890684928012))) (node (node (node (lf 614411) (lf 8781541974282720559126) (lf 614411) (lf 614411)) (lf 1482909) (lf 1148553160883421374) (lf 1144039662160953402)) (node (node (lf 7822230220957683957892) (lf 7969885243834116915238) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 927851487757353094) (lf 3309929) (lf 7231799291609604079624)) (node (node (lf 2886000675) (lf 909835983359918150) (lf 2886000675) (lf 2886000675)) (lf 14295916739) (lf 119856096297014) (lf 8191237149027105013768)) (node (lf 3154468903) (lf 15369781444) (lf 15436513382) (lf 675621314945531924)))) (node (node (node (node (lf 1597575) (lf 101165002719252) (lf 1597575) (lf 1597575)) (lf 11216124826914795126800) (lf 199018987479082) (lf 119860189937736)) (node (node (lf 1187975) (lf 7305793443383040573466) (lf 1187975) (lf 1187975)) (lf 1581121) (lf 3260687) (lf 1144050660901109872)) (node (node (lf 18143888236557) (lf 909820590197129258) (lf 18143888236557) (lf 18143888236557)) (lf 14564270217) (lf 10470088732) (lf 7453205256490795139080)) (node (lf 56628540203047) (lf 136904298930377) (lf 119856096428122) (lf 7305586270103599759372))) (node (node (node (lf 10000343173) (lf 7010456384819777716246) (lf 10000343173) (lf 10000343173)) (lf 12416622757) (lf 1974385) (lf 139652607492186)) (node (node (lf 3288473613) (lf 8191237162221244547104) (lf 3288473613) (lf 3288473613)) (lf 14161584323) (lf 3162407) (lf 5903588682303826657288)) (node (node (lf 4228112411) (lf 909835988728627270) (lf 4228112411) (lf 4228112411)) (lf 5302214727) (lf 15033491552) (lf 6494019600652427411464)) (node (lf 101166882275464) (lf 6510338139) (lf 94568469331996) (lf 738667311682322444))) (node (node (node (lf 1630343) (lf 999900282413105174) (lf 1630343) (lf 1630343)) (lf 12819325083) (lf 136905775325369) (lf 136353133527116)) (node (node (lf 10403094675) (lf 972867686445547556) (lf 10403094675) (lf 10403094675)) (lf 125907840311429) (lf 3162439) (lf 7305577260705321746440)) (node (node (lf 10625756950164884652048) (lf 972881980096708670) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16174915785) (lf 1035922481624170540) (lf 972878683709308936)) (node (lf 24741897609229) (lf 193520556818520) (lf 123156845821996) (lf 7969885229540465754124))) (node (node (node (lf 1663115) (lf 999881587628425238) (lf 1663115) (lf 1663115)) (lf 35738356244535) (lf 3252619) (lf 136354744303688)) (node (node (lf 10134634630) (lf 909818391173873702) (lf 10134634630) (lf 10134634630)) (lf 1035941177349128326) (lf 3342703) (lf 8191029983444245594120)) (node (node (lf 15235063971) (lf 8781623065464292442182) (lf 15235063971) (lf 15235063971)) (lf 119311307530389) (lf 864793392365174842) (lf 8191246156226359771144)) (node (lf 7449468967) (lf 1892455) (lf 17047126142) (lf 7010456383720266088468))))) (node (node (node (node (node (lf 286725) (lf 7010483405318030360596) (lf 286725) (lf 286725)) (lf 11745452199) (lf 1108016365720846534) (lf 105565599039546)) (node (node (lf 80999653353768227677749252) (lf 7305631313796454940698) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 96111964126363120197550110) (lf 3211529) (lf 1144040763417411686)) (node (node (lf 85232590957989897410068490) (lf 792726999885283370) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 57730333745223) (lf 3187075) (lf 6493947543058389352456)) (node (node (lf 1315075282931302404) (lf 1071967769371410506) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 117112082825364) (lf 1035933476740448320) (lf 8191327221019652587528))) (node (node (node (lf 1597587) (lf 882786897804951572) (lf 1597587) (lf 1597587)) (lf 16174817457) (lf 69826438324327) (lf 14228750412)) (node (node (lf 1433739) (lf 7305658338692754096160) (lf 1433739) (lf 1433739)) (lf 106115691389089) (lf 3227927) (lf 87970325725196)) (node (node (lf 10537361549) (lf 909823888732012592) (lf 10537361549) (lf 10537361549)) (lf 99739700883462732043010058) (lf 1474699) (lf 828752500516749320)) (node (lf 11879637157) (lf 1794139) (lf 1144037459983581280) (lf 7010456379322219577356))) (node (node (node (lf 11074183301) (lf 7010483406417541988374) (lf 11074183301) (lf 11074183301)) (lf 34638307581975) (lf 2023651) (lf 139653010145376)) (node (node (lf 11879456909) (lf 909815092638990368) (lf 11879456909) (lf 11879456909)) (lf 1613893) (lf 3195179) (lf 828739306377019400)) (node (node (lf 12819112095) (lf 111063023288394) (lf 12819112095) (lf 12819112095)) (lf 7449862223) (lf 1138794) (lf 7969759126551875895304)) (node (lf 90067113590792198824411146) (lf 123710025195727) (lf 119857237147676) (lf 7010528436916257636364))) (node (node (node (lf 1188989885118226438) (lf 7305793441184017317910) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1532085) (lf 210015244632158) (lf 125357210992694)) (node (node (lf 7748434236364146507923) (lf 972878685722574886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8412670170696942895236) (lf 3457357) (lf 5903633718300100444168)) (node (node (lf 864779649745649808) (lf 8191246189211708604484) (lf 864779649745649808) (lf 864779649745649808)) (lf 1080987069697327304) (lf 126455917895782) (lf 7453340364479616499720)) (node (lf 11879686285) (lf 15101272225) (lf 12886376512) (lf 972854492306014220)))) (node (node (node (node (lf 1106053) (lf 7305658332095684329492) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 1108016365720617126) (lf 15302393920)) (node (node (lf 6346382602072256233604) (lf 828755800259641370) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 140200551866527) (lf 3326217) (lf 136354878750822)) (node (node (lf 6862900449933387776138) (lf 7305766430581369323562) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 48933166948361) (lf 3383707) (lf 693629116385280008)) (node (lf 12148121765) (lf 6375923735) (lf 1035937874518523976) (lf 6272559594774731063308))) (node (node (node (lf 872488965) (lf 891794097059708948) (lf 872488965) (lf 872488965)) (lf 12148170899) (lf 140203907735759) (lf 15034122336)) (node (node (lf 1695879) (lf 972878685319921696) (lf 1695879) (lf 1695879)) (lf 106115288670369) (lf 3195163) (lf 108862389141536)) (node (node (lf 720662262378037388) (lf 999903583229689918) (lf 720662262378037388) (lf 720662262378037388)) (lf 981896882577490058) (lf 12483387450) (lf 6494001586253917896712)) (node (lf 11879620745) (lf 122610245066907) (lf 1080990363735162982) (lf 6272613637970259607564))) (node (node (node (lf 73735) (lf 738672809240461334) (lf 73735) (lf 73735)) (lf 136352328261812) (lf 1859763) (lf 2031722)) (node (node (lf 11879587985) (lf 7010528450110397169700) (lf 11879587985) (lf 11879587985)) (lf 125908377182403) (lf 3211569) (lf 7969624018563054534664)) (node (node (lf 14966579355) (lf 7969876249829001691198) (lf 14966579355) (lf 14966579355)) (lf 1958095) (lf 17046790270) (lf 7453277314084833198088)) (node (lf 783720904639398026) (lf 140202699612319) (lf 16644276252) (lf 7010555458514021908492))) (node (node (node (lf 106507) (lf 7969885235038023893014) (lf 106507) (lf 106507)) (lf 1581229) (lf 140204243271902) (lf 1026926280639512634)) (node (node (lf 810733704834072708) (lf 7305793449980110340134) (lf 810733704834072708) (lf 810733704834072708)) (lf 5302198343) (lf 3490145) (lf 6493929528659879837704)) (node (node (lf 1008911880453079184) (lf 8781623064364780814404) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1080987069697294480) (lf 102263909990454) (lf 7305793433487435923464)) (node (lf 3288719403) (lf 15369789603) (lf 14631207002) (lf 7010438369321756573716)))) (node (node (node (node (lf 1597573) (lf 7305703368091958116372) (lf 1597573) (lf 1597573)) (lf 62126769446957) (lf 197919610052680) (lf 139650862661696)) (node (node (lf 7527046286980775231620) (lf 999900282681540634) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9371810785588751483038) (lf 3162383) (lf 1144050660230021222)) (node (node (lf 8043618172539877081226) (lf 7969876238833885413418) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14564270279) (lf 94567060045835) (lf 7010483398720960593928)) (node (lf 15369281669) (lf 123709622493385) (lf 119860995612762) (lf 5682272791614206427148))) (node (node (node (lf 1409392645) (lf 1071938082557460500) (lf 1409392645) (lf 1409392645)) (lf 12148170917) (lf 1080995317645164718) (lf 123159932829786)) (node (node (lf 7600842271574581133446) (lf 8191210140623480274976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 5033746499) (lf 3244321) (lf 5460866824533992112136)) (node (node (lf 4228128799) (lf 909834889216999492) (lf 4228128799) (lf 4228128799)) (lf 13758980237) (lf 1736839) (lf 7453232278088559411208)) (node (lf 101166882275492) (lf 122060489179290) (lf 139647305891946) (lf 8191075021639542636556))) (node (node (node (lf 1122439) (lf 7305676347593705472022) (lf 1122439) (lf 1122439)) (lf 172627486793754) (lf 16712130791) (lf 125358554054700)) (node (node (lf 1812111379) (lf 7969885242734605287460) (lf 1812111379) (lf 1812111379)) (lf 117111478853765) (lf 3309887) (lf 6124985639985762959368)) (node (node (lf 8191210140627843104918) (lf 891817186803892286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16040714439) (lf 837764098019508268) (lf 882806691161735176)) (node (lf 1417261) (lf 1144037465621381278) (lf 102266124582956) (lf 101164465848332))) (node (node (node (lf 1155211) (lf 909809595080851478) (lf 1155211) (lf 1155211)) (lf 1417373) (lf 3187075) (lf 1144050657277231162)) (node (node (lf 10256632915856606773254) (lf 8191246172719034187814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8486430125394151096454) (lf 3342697) (lf 7305586267904576503816)) (node (node (lf 11208532131) (lf 8781560015069509140550) (lf 11208532131) (lf 11208532131)) (lf 14295916691) (lf 126453166161974) (lf 882780300735184904)) (node (lf 4228243499) (lf 15369781412) (lf 1474666) (lf 6125012668180596998164)))) (node (node (node (node (lf 1204363) (lf 7305766418486741418004) (lf 1204363) (lf 1204363)) (lf 11879702701) (lf 1957999) (lf 123158724870216)) (node (node (lf 1302673) (lf 7969876230037792391194) (lf 1302673) (lf 1302673)) (lf 35738356162593) (lf 3293455) (lf 82472499068936)) (node (node (lf 15944730714125) (lf 972870984980430890) (lf 15944730714125) (lf 15944730714125)) (lf 972888033719779464) (lf 10470121500) (lf 7969714090555602108424)) (node (lf 10846928735012479320070) (lf 1117015867454554312) (lf 136354072715354) (lf 675616916899020812))) (node (node (node (lf 11074084997) (lf 7305604289999667413014) (lf 11074084997) (lf 11074084997)) (lf 12416622741) (lf 62129856913457) (lf 15302656096)) (node (node (lf 2214731785) (lf 7453376406470775062560) (lf 2214731785) (lf 2214731785)) (lf 15235326147) (lf 3211559) (lf 6051162634893771505672)) (node (node (lf 4228112407) (lf 972886383511928902) (lf 4228112407) (lf 4228112407)) (lf 6375989323) (lf 15033524320) (lf 828755799051681800)) (node (lf 101166882259080) (lf 69825498701915) (lf 12080873500) (lf 6272640659568023879692))) (node (node (node (lf 1122313) (lf 101165136936982) (lf 1122313) (lf 1122313)) (lf 12550824091) (lf 16712122584) (lf 16644735156)) (node (node (lf 12013707411) (lf 999889284209819684) (lf 12013707411) (lf 12013707411)) (lf 125908377182341) (lf 3227975) (lf 7969660047360073564168)) (node (node (lf 10625756967207516225552) (lf 8781650082664010203198) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 16175079629) (lf 94567328989228) (lf 999900281473581064)) (node (lf 26941055082509) (lf 1585320401457315872) (lf 16644407340) (lf 8191246158425383026700))) (node (node (node (lf 1155085) (lf 6125039693076896153626) (lf 1155085) (lf 1155085)) (lf 69823350956091) (lf 3260675) (lf 15302557802)) (node (node (lf 10604437638) (lf 8781559997477323096102) (lf 10604437638) (lf 10604437638)) (lf 1646665) (lf 3375473) (lf 675614717875765256)) (node (node (lf 11476983971) (lf 999907975907491910) (lf 11476983971) (lf 11476983971)) (lf 117112149942421) (lf 981886982677020730) (lf 891787499989942280)) (node (lf 11879702699) (lf 61029942616135) (lf 12482723894) (lf 7305604288900155785236))))) (node (node (node (node (node (lf 548869) (lf 7305631310497920057364) (lf 548869) (lf 548869)) (lf 12819226795) (lf 1108016365720846502) (lf 16644522042)) (node (node (lf 81000833945388945089052676) (lf 7305649328194964455450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 140200686117051) (lf 3227913) (lf 131955623329898)) (node (node (lf 120407060603027) (lf 855785095679164458) (lf 120407060603027) (lf 120407060603027)) (lf 48933166964745) (lf 3219847) (lf 7010456377123196321800)) (node (node (lf 12148056227) (lf 999917871512141912) (lf 12148056227) (lf 12148056227)) (lf 6376071239) (lf 105562445267008) (lf 972852293282758664))) (node (node (node (lf 1597603) (lf 7453376399873705295892) (lf 1597603) (lf 1597603)) (lf 16174686353) (lf 110620845065368920025317422) (lf 126457528238156)) (node (node (lf 1695883) (lf 7453232291282698944544) (lf 1695883) (lf 1695883)) (lf 12953526449) (lf 3277079) (lf 108861046964236)) (node (node (lf 10805813397) (lf 972874283515314224) (lf 10805813397) (lf 10805813397)) (lf 8043708269824413548682) (lf 1105974) (lf 7305649318299359805448)) (node (lf 12416508069) (lf 52232909840411) (lf 126452897759334) (lf 7305604284502109274124))) (node (node (node (lf 13221666949) (lf 7305631311597431685142) (lf 13221666949) (lf 13221666949)) (lf 12953526453) (lf 2023635) (lf 2031844)) (node (node (lf 1187981) (lf 972865487422292000) (lf 1187981) (lf 1187981)) (lf 117111478853827) (lf 3260715) (lf 7010393326728413020168)) (node (node (lf 14966595743) (lf 999917876880851032) (lf 14966595743) (lf 14966595743)) (lf 1695947) (lf 2031751) (lf 828759097586614280)) (node (lf 90068884478223274941366282) (lf 140202833862875) (lf 15302098972) (lf 7305676342096147333132))) (node (node (node (lf 13490004101) (lf 7969876227838769135638) (lf 13490004101) (lf 13490004101)) (lf 1532077) (lf 210015244501054) (lf 136352327270454)) (node (node (lf 1220629) (lf 999900283486847014) (lf 1220629) (lf 1220629)) (lf 8412670172895966150788) (lf 3424599) (lf 6051207670890045292552)) (node (node (lf 1008894837821505680) (lf 891820485338775620) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1008919579920498832) (lf 12080734314) (lf 7969849198544423469064)) (node (lf 11611185293) (lf 123709958062240) (lf 13423247432) (lf 999876090070286348)))) (node (node (node (node (lf 1138821) (lf 747678908983590932) (lf 1138821) (lf 1138821)) (lf 16040583343) (lf 62129454243913) (lf 126456722931776)) (node (node (lf 7526974222789667537028) (lf 7305676349792728727578) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 864796144299262110) (lf 3178765) (lf 136355549839472)) (node (node (lf 8043492070650799079562) (lf 7453340383171314171946) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57729259970569) (lf 3408255) (lf 6051252706886319079432)) (node (lf 15369347237) (lf 188022797303878) (lf 136352864755784) (lf 7010429357724455305228))) (node (node (node (lf 1409359877) (lf 909808495569223700) (lf 1409359877) (lf 1409359877)) (lf 12550824099) (lf 140203907735727) (lf 15436775526)) (node (node (lf 1433759) (lf 999900283084193824) (lf 1433759) (lf 1433759)) (lf 869299194036617376) (lf 3277083) (lf 104465013653546)) (node (node (lf 1302559) (lf 104465953521726) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 12886007872) (lf 828753600028393480)) (node (lf 12416491657) (lf 122610245001371) (lf 136354878021734) (lf 7010483400919983849484))) (node (node (node (lf 188423) (lf 7305658333195195957270) (lf 188423) (lf 188423)) (lf 1531963) (lf 1728691) (lf 16644964464)) (node (node (lf 1319057) (lf 765702103586127908) (lf 1319057) (lf 1319057)) (lf 117111747322053) (lf 3359035) (lf 5534689829625983565832)) (node (node (lf 12819095703) (lf 882809987549134910) (lf 12819095703) (lf 12819095703)) (lf 14966972619) (lf 774704907143184412) (lf 7969786148149640167432)) (node (lf 837765199746654346) (lf 1144037465621479630) (lf 139648446742556) (lf 7453277316283856453644))) (node (node (node (lf 221195) (lf 8191246163922941165590) (lf 221195) (lf 221195)) (lf 1581213) (lf 140204243271870) (lf 1116998273186922554)) (node (node (lf 954848892909928580) (lf 7969876236634862157862) (lf 954848892909928580) (lf 954848892909928580)) (lf 6912811079) (lf 3514795) (lf 828744803935240200)) (node (node (lf 1008911880453062800) (lf 999906876395864132) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1080987069563076752) (lf 105562444922934) (lf 7453367386077380771848)) (node (lf 3288719399) (lf 1035953273856082082) (lf 15033860192) (lf 7305586274501646270484)))) (node (node (node (node (lf 1204359) (lf 792714905257377812) (lf 1204359) (lf 1204359)) (lf 62125695672337) (lf 61030076604459) (lf 112163608428616)) (node (node (lf 81605370723245044590002182) (lf 7305766421785276301338) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1144019871287591070) (lf 3211535) (lf 136355548889194)) (node (node (lf 1286173) (lf 891806191687614506) (lf 1286173) (lf 1286173)) (lf 13490495625) (lf 123154362793995) (lf 7231844327605877866504)) (node (lf 8412526040113556504708) (lf 136904298930389) (lf 16644735115) (lf 5903633720499123699724))) (node (node (node (lf 2483134469) (lf 5903651740395191353366) (lf 2483134469) (lf 2483134469)) (lf 12148170901) (lf 1144046262788145326) (lf 126458467762266)) (node (node (lf 1140957193) (lf 7305793446681575456800) (lf 1140957193) (lf 1140957193)) (lf 13356277955) (lf 3277089) (lf 5534653800828964536328)) (node (node (lf 6375612447) (lf 972885284000301124) (lf 6375612447) (lf 6375612447)) (lf 13758931085) (lf 14630838362) (lf 7969741112153366380552)) (node (lf 96768164659336) (lf 120410617757850) (lf 136355549110384) (lf 7010501415318493364236))) (node (node (node (lf 1237127) (lf 891813891356016662) (lf 1237127) (lf 1237127)) (lf 12819325107) (lf 17114783975) (lf 1117012565898772524)) (node (node (lf 1812127763) (lf 8191246171619522560036) (lf 1812127763) (lf 1812127763)) (lf 125908377247941) (lf 3350935) (lf 828743704423596040)) (node (node (lf 1318945) (lf 8781541996272953114686) (lf 1318945) (lf 1318945)) (lf 16040845519) (lf 864785695783780396) (lf 891813890416492552)) (node (lf 26941055131685) (lf 1144036915530023070) (lf 14228488236) (lf 7305766414088694906892))) (node (node (node (lf 1269899) (lf 8191327228716233981974) (lf 1269899) (lf 1269899)) (lf 864793395117523100) (lf 3195139) (lf 1144039662563606592)) (node (node (lf 86871553228934) (lf 891803992664358950) (lf 86871553228934) (lf 86871553228934)) (lf 1035937878814244998) (lf 3457387) (lf 7453160220494521352200)) (node (node (lf 11476967587) (lf 8191327255104513048646) (lf 11476967587) (lf 11476967587)) (lf 14698569875) (lf 16644137014) (lf 7453376393276635529224)) (node (lf 7449468971) (lf 125909249589412) (lf 16107602032) (lf 6272586620770541846548)))) (node (node (node (node (lf 1335435) (lf 8191210134026410508308) (lf 1335435) (lf 1335435)) (lf 16174686383) (lf 62129856929895) (lf 13422641224)) (node (node (lf 1433745) (lf 7453376403172240179226) (lf 1433745) (lf 1433745)) (lf 175926223028272) (lf 3326223) (lf 91268592222216)) (node (node (lf 18143888187405) (lf 7969876242132420296752) (lf 18143888187405) (lf 18143888187405)) (lf 50033081294923) (lf 11543830572) (lf 6125057697579801018376)) (node (lf 10847144907794593103878) (lf 123159866671304) (lf 1144034161448697946) (lf 6125012663782550487052))) (node (node (node (lf 13221568645) (lf 7969687076654419230742) (lf 13221568645) (lf 13221568645)) (lf 101716973625493) (lf 202317723713640) (lf 126458870415456)) (node (node (lf 3288473609) (lf 7969885240535582031904) (lf 3288473609) (lf 3288473609)) (lf 14161600707) (lf 3260711) (lf 6124949611188743929864)) (node (node (lf 6375596055) (lf 999907981276201030) (lf 6375596055) (lf 6375596055)) (lf 7449731147) (lf 1867915) (lf 7010528434717234380808)) (node (lf 58827831877675) (lf 8523620447) (lf 102265050841116) (lf 7305658327697637818380))) (node (node (node (lf 1188959098322862084) (lf 7305766419586253045782) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550758555) (lf 16712122552) (lf 136354073051226)) (node (node (lf 14161191059) (lf 7305676356389798494246) (lf 14161191059) (lf 14161191059)) (lf 8412670172896167502018) (lf 3162443) (lf 8191020976244990836744)) (node (node (lf 123705863954589) (lf 1071961172301643838) (lf 123705863954589) (lf 123705863954589)) (lf 16174915729) (lf 136350985707564) (lf 101164197412872)) (node (lf 97318390292645) (lf 15101321433) (lf 139649520484396) (lf 891789699013197836))) (node (node (node (lf 42334217707533) (lf 6272613645666841002010) (lf 42334217707533) (lf 42334217707533)) (lf 35738356211759) (lf 3318163) (lf 16644866260)) (node (node (lf 50031738724379) (lf 8191327237512327004198) (lf 50031738724379) (lf 50031738724379)) (lf 48933166964805) (lf 3482023) (lf 5903651732698609958920)) (node (node (lf 12013854883) (lf 1071965570348154950) (lf 12013854883) (lf 12013854883)) (lf 119311307415701) (lf 1035930178205564986) (lf 8781541966586139164680)) (node (lf 11879702695) (lf 61029942616103) (lf 12885426230) (lf 7969687075554907602964))))) (node (node (node (node (node (lf 286739) (lf 720657311219318804) (lf 286739) (lf 286739)) (lf 16040452267) (lf 1071983720075411622) (lf 139650460008506)) (node (node (lf 81000834017446539126980612) (lf 7010510430214329516058) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 140200686117039) (lf 3260681) (lf 139652204839018)) (node (node (lf 102815008776339) (lf 909828291207708714) (lf 102815008776339) (lf 102815008776339)) (lf 57729259986953) (lf 3416479) (lf 7305604282303086018568)) (node (node (lf 15369281699) (lf 1071975465952804952) (lf 15369281699) (lf 15369281699)) (lf 6376071191) (lf 136352327884864) (lf 999873891047030792))) (node (node (node (lf 7158066364012550996100) (lf 7969885233938512265236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8855301943827497320592) (lf 140203907735783) (lf 16644669516)) (node (node (lf 1302663) (lf 855785095008075808) (lf 1302663) (lf 1302663)) (lf 12953526433) (lf 3293463) (lf 93468823470106)) (node (node (lf 10805813389) (lf 891817192172601406) (lf 10805813389) (lf 10805813389)) (lf 927853687049044106) (lf 1138742) (lf 7453223270889304653832)) (node (lf 11208532105) (lf 190221820584010) (lf 126453166194790) (lf 7453178237092054122508))) (node (node (node (lf 13221798021) (lf 8191075027137100775446) (lf 13221798021) (lf 13221798021)) (lf 16711622837) (lf 2023603) (lf 15435907174)) (node (node (lf 11879456905) (lf 999887085186564128) (lf 11879456905) (lf 11879456905)) (lf 117111747289283) (lf 3309867) (lf 7305541231908302716936)) (node (node (lf 10671579287) (lf 118759604682840) (lf 10671579287) (lf 10671579287)) (lf 1695943) (lf 2031755) (lf 7010555456314998652936)) (node (lf 90068884532267569981440010) (lf 123710025195679) (lf 126454307012636) (lf 7453250294686092181516))) (node (node (node (lf 900799099506311300) (lf 882787997316579350) (lf 900799099506311300) (lf 900799099506311300)) (lf 1532061) (lf 1720444884026638398) (lf 139653278580790)) (node (node (lf 117110136283283) (lf 101166210678822) (lf 117110136283283) (lf 117110136283283)) (lf 8412670172896167501956) (lf 3473755) (lf 6124994647185017716744)) (node (node (lf 1008911880453079196) (lf 8781541999571487998020) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1080977173958426768) (lf 16644472971) (lf 855758702970912776)) (node (lf 792728653582860428) (lf 15504023779) (lf 13691682892) (lf 5682272796012252938260)))) (node (node (node (node (lf 1204357) (lf 828755799856988180) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 197919610052710) (lf 12885770304)) (node (node (lf 7527046280383705464964) (lf 7969786158045244817434) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1144019871287689390) (lf 3195149) (lf 136354877751398)) (node (node (lf 8043618172539944263818) (lf 8191210146121038413866) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 57730333745161) (lf 3506559) (lf 6493974564656153624584)) (node (lf 12148056197) (lf 1777753) (lf 1144024265575612488) (lf 7305577262904345001996))) (node (node (node (lf 2483101701) (lf 972858890352525332) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 1144046262788341966) (lf 16107864176)) (node (node (lf 1695903) (lf 101165808025632) (lf 1695903) (lf 1695903)) (lf 1597507) (lf 3178785) (lf 108864805060676)) (node (node (lf 2214846491) (lf 1071961177267748926) (lf 2214846491) (lf 2214846491)) (lf 182524098199620) (lf 13422878792) (lf 7010510420318724866056)) (node (lf 12416589961) (lf 122060489244874) (lf 1144040758518464614) (lf 7305631306099873546252))) (node (node (node (lf 319495) (lf 8191102048734865047574) (lf 319495) (lf 319495)) (lf 34638576050203) (lf 135255098540210) (lf 17047683198)) (node (node (lf 1450129) (lf 7010555471708161441828) (lf 1450129) (lf 1450129)) (lf 125907840344261) (lf 3391803) (lf 5682263782215928414216)) (node (node (lf 14966579351) (lf 7969885257028256448574) (lf 14966579351) (lf 14966579351)) (lf 16040714443) (lf 136349911965724) (lf 792708308187611144)) (node (lf 837764100167843978) (lf 1008928926708908190) (lf 12081004588) (lf 792710507210866700))) (node (node (node (lf 352267) (lf 891795196571336726) (lf 352267) (lf 352267)) (lf 1482925) (lf 140204243140798) (lf 125358554169402)) (node (node (lf 954862087049461892) (lf 7453376409769309945894) (lf 954862087049461892) (lf 954862087049461892)) (lf 98531217785703672605851654) (lf 3228009) (lf 7010438362724686807048)) (node (node (lf 2617548835) (lf 7969903275824812474438) (lf 2617548835) (lf 2617548835)) (lf 14698586323) (lf 109960223064118) (lf 7969876220142187741192)) (node (lf 4228259887) (lf 125909316706469) (lf 1867956) (lf 8191029990041315360788)))) (node (node (node (node (lf 1335431) (lf 891813891221798932) (lf 1335431) (lf 1335431)) (lf 11215908654132681342992) (lf 199018987479114) (lf 14228717640)) (node (node (lf 1187979) (lf 7969849208440028119066) (lf 1187979) (lf 1187979)) (lf 1144019321196232862) (lf 3244303) (lf 139654620758122)) (node (node (lf 18143888236565) (lf 8781541985277836836906) (lf 18143888236565) (lf 18143888236565)) (lf 119310502109321) (lf 16644136967) (lf 7305631303900850290696)) (node (lf 30239724199971) (lf 136903762026697) (lf 1008926172627337306) (lf 828744804203675660))) (node (node (node (lf 4630618117) (lf 828747003898052630) (lf 4630618117) (lf 4630618117)) (lf 99517816152213) (lf 1144045712428351662) (lf 16644784218)) (node (node (lf 2214731789) (lf 7969876233336327274528) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 3195173) (lf 5682227753418909384712)) (node (node (lf 2080595991) (lf 107764488405060) (lf 2080595991) (lf 2080595991)) (lf 112713499443340) (lf 14630871130) (lf 8781397851398063046664)) (node (lf 101166211170440) (lf 1826911) (lf 139654620864638) (lf 7305649320498383061004))) (node (node (node (lf 1368199) (lf 972878684648833046) (lf 1368199) (lf 1368199)) (lf 12819325099) (lf 139654621749478) (lf 136351925567546)) (node (node (lf 10134659219) (lf 891802893152731172) (lf 10134659219) (lf 10134659219)) (lf 117111747289221) (lf 3375425) (lf 7010429355525432049672)) (node (node (lf 53330676293661) (lf 8191327250706466537534) (lf 53330676293661) (lf 53330676293661)) (lf 16175079631) (lf 981879286095626284) (lf 909828288926007304)) (node (lf 26941055131661) (lf 1843297) (lf 119858310889516) (lf 7453376395475658784780))) (node (node (node (lf 1400971) (lf 972859989864153110) (lf 1400971) (lf 1400971)) (lf 1564735) (lf 3227907) (lf 1144050657679884352)) (node (node (lf 86871553228934) (lf 8781541983078813581350) (lf 86871553228934) (lf 86871553228934)) (lf 1035941177416278150) (lf 3285391) (lf 7969669054559328321544)) (node (node (lf 12013838499) (lf 972886378143219782) (lf 12013838499) (lf 12013838499)) (lf 119311307530437) (lf 139647305891894) (lf 7969885227341442498568)) (node (lf 4228243495) (lf 15369535652) (lf 2031796) (lf 828747003763834900)))) (node (node (node (node (lf 1597579) (lf 855765300040679444) (lf 1597579) (lf 1597579)) (lf 12953460909) (lf 69826572574827) (lf 16644636744)) (node (node (lf 1695889) (lf 972862188887408666) (lf 1695889) (lf 1695889)) (lf 12953575609) (lf 3162391) (lf 108860778528776)) (node (node (lf 10805813403) (lf 7969885249331675054128) (lf 10805813403) (lf 10805813403)) (lf 58829979623499) (lf 11543863340) (lf 6272631650169745866760)) (node (lf 15503581351) (lf 136354006204616) (lf 1035951068658057312) (lf 6272586616372495335436))) (node (node (node (lf 11074117765) (lf 693636812966674454) (lf 11074117765) (lf 11074117765)) (lf 12148056213) (lf 16175194289) (lf 15033253984)) (node (node (lf 3288604689) (lf 8191246169420499304480) (lf 3288604689) (lf 3288604689)) (lf 15235342531) (lf 3309863) (lf 6272523563778688778248)) (node (node (lf 10805829787) (lf 108864000032838) (lf 10805829787) (lf 10805829787)) (lf 6375989319) (lf 15436144742) (lf 7305676339897124077576)) (node (lf 58827831894059) (lf 6376087631) (lf 109961632350236) (lf 7453232280287582666764))) (node (node (node (lf 9740205138888510980100) (lf 7969849206241004863510) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 855786745484361882) (lf 136905708208312) (lf 125356808290358)) (node (node (lf 10403111059) (lf 8781415882289246978086) (lf 10403111059) (lf 10403111059)) (lf 7822338331541218279556) (lf 3342667) (lf 666607518621007880)) (node (node (lf 123708011454623) (lf 7453376426261984362564) (lf 123708011454623) (lf 123708011454623)) (lf 16175079625) (lf 1144008872681259052) (lf 7231979435594699227144)) (node (lf 11611234445) (lf 123710025179297) (lf 1474614) (lf 8191264172823892541452))) (node (node (node (lf 42333143932933) (lf 828750302701420570) (lf 42333143932933) (lf 42333143932933)) (lf 69823350956087) (lf 3383707) (lf 126458065141862)) (node (node (lf 85231410240267290920763402) (lf 972868785957175334) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 57729259987013) (lf 3252619) (lf 6125012661583527231496)) (node (node (lf 15235080355) (lf 972888577166475338) (lf 15235080355) (lf 15235080355)) (lf 118761551708356) (lf 136351925231674) (lf 8191264170624869285896)) (node (lf 12819243183) (lf 57731273252903) (lf 13422362678) (lf 693635713455046676))))))
set_option maxRecDepth 524288 in
private def p14340 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20d408e87928f3b01cc03a887b0fe604743ce46a780ee01d435344d189e213423cfc07300ee01d43cf887d023a1fd23d6c2810b1115c62ce82810ae10a6e19c829a8f4701cc03a878d8f461e34401811b0f591e8e3d188808f4301cc03a887f0f4204743fb419585aa06523fcc01b014203da3d1c7f9023a1e8a3c6c11702321e3223fc06f03d611fa047c08f04e602324eac071067611f205fc0b9017e1ae24e9c0cb13a3050c05949cf86a60bda4e6c1fb03ba05d40e4403b8076019a3ddc1eb03da1eea4d7c13701aa03fa177c0b500560bbc1f08365022a26ba0a3c047004d037e0a380df01ed272e0de841f122113ae275850e9393092423049c781b2042a0bfc36f02fd0b9e1b7837e85bb0b7400982e6811f031404749c588b6270e22183f293830dbc1c049bf844611024dec44907e60fc402382b905bd26ee16a83f4935b0fac1f4802682c30dbc1d7415d82c2057405949a785a20dfa271c4e309cd26261a483610165134e038833d08f912fe020808c85df03344d6429b85660c1c177428383de0a6c23f84d305050bbe17784bf00bd2476180830512391ec64c48719016a1ec24c4c0bb016e1b221d5c3ab1311129e04f809d0869020e04189a702b10afe09d824301e50386085810f01c20eba15ec2bf057a113a252c24301a2129c25280f293730aec16f49b784ce0a324dac42b08d526ce221845c838f07c40b8806f009e11fc26381c6936302b40b149af865a02124d6c3e102d113660ff815109b10f3e0a883ce9353056404289a7891e12c21e7c20d079d0d461a882f6934b13240ac49a1805601724c6c3471319267e1a382f0931b0ad41784505804a0b82281c47d1349140608a80ea838f071c126828c818311a4149403f807e03040f28127011513fe234820d052913f60628335011d13e624884f7890a017215dc2bb0572113a27ac4eb07b107de02781f688e702dc239400583da0012279c131135113be098898c838b07c40e2405f8096017a07fc06d01fd021e0358086820301b4080410380da040a177c05105dd020e035808281e70134079432380e20c8a042c06b010902260358088838f01bc0e344e58a02139223bc4ff08ed13b627f84ee88fb140c23e44dd8a061372275c4ed09d513c627e84f489c713f427144d589aa13e2274c4d509e512de27484f0896b13dc25a44758a0a11d223dc505096d002623d800888ef11dc004447588ea0022253c04f094d060603b8180840b01dc1024237808608da049c0730125023e039808e864f01e4193432b80f20caa0d0c0570341074603b81d0839301dc0e441cb80ee072a0e6c077039905ee03b817a839f01dc0e7406780a6019a046c0730119022e039808a812301cc04840f780aa03da4c4c0751311043603a810c821701d4085411180ea044217ac05905e90bde02c82f68977114c22d40f980aa03e20a0c0bd097503ee02a814101f5126e09c804f0486126a0a2c3e102890176025805c85f3016417c44d389d2134a26fc4d509bd12a628184a8931b034407942e580460b924c5c0750296136218ac023001e0c54171450780ee262a24cc03d13190676027819c86db10341b640958932025226cc0cf069202ca267c21d016512fe26c8480894f07c44cf432980f20ca224ec34907a900061218000800b02f419f83ff0009124e24e8094800b0c1c025800488fb124c04a41f788fa0672001c2430005066e025819a80c7012c031419b805e0172003c04b0521000e0fb80018096000427484bf0336001c00189a08003012c24484a7000112f604a84bd02b513360048095134e11d2263c4e9098d03d606b80f4892b125404a449b81aa03ca0e1c06f0385125e28681e18a0e133a061c0730186078424b447f8936025214ec29d08fe133226dc3bd08c905361a580b281eb01540a680f4899312cc242c4ff090912ee02784ba898703341f1816a897700b402e448f8a0a123a10cc4c90431125e01f808a838b01bc0278171135a071425d84798a0a130a239c12f0232025404284930a061232030c4970129001604a8493092e11cc23c848109b6001403049ad82e206724d5c14d0997015407d400180ba00040794217842e123c28284ca894713fc2514005800a0bba24fc503093d26a6026802f01760a4602e809505221202256c4f7095912e628184b88957141425544d98a0613624d3c5050929269625781589347025425ec291095d043e03a810e894b129427b84bc934303cc02e849f0a06120223ec4bf012a11f424d499f82e2066a4cec2170993025426482918a06124a089c07502250a3e14880ad051d266e213846c82ff0b341bf417d82fa05fc227499990e221341fe886e932f1144285c24908b9135e1cb845a82ef05dc013447f88fe135a284c45108d906060c082070395081610281c889f7110c21ec39508b50db6231843d0a12142c27d436386c6027c1b64995801e008c16f4237846e036c075499381ae03aa178c05905e105e605280ab004d05de0bb8179089d264611e80ea879f0d540594145869205141e7416d8132029c0b4416782da026c0b3498f873211821e8c19107ed0c9603c82b706490bce1a3805906220ad417943cd87a202bc1e6498d80a6032418a8066864b0cc41a283249317081c0e6417b82f607224c4c0e10219256e13c825091d3256c4a8840111d1) (ReplayFast.packedGroup 6 0x2c220870d0d720304383812101d5030605b805300b20154379813100ae1cc405480a70232056425984b1094612ac24d89af0ec20934060470d80ae1e822b1c21700b2014c3bd805500a60e2437d42fd8ef60bf43b9421780a6026417d80ab06ce0654365878504760054005859d00ae014c39a80590eee0ffc1f0871b0e1a085c21f84070ac51c3602b80530e6a01643bb80b700d6015437b81310152005c0f6870d03ae072c3a1470d887201241758218832b0264005808e806b1d4c02c8053006a0654372c7770a271dbc17f8784825302640058128832b00d402c8053032a1dac184877a832b014c17e83030ee500d6148823b006a005400580170a1e065407540358f560a443c587530f820cb41988335006a08ec1ad80a9013200540058513042e089c2cec27301d5085e02c8053042d144e02b80530b3900d61f082610a2600d435cc23d002a002c3d2451380b2014c15282178e9e1d24181874c806b0a6413587f300a602fc054805900aa012400b81c90a261ae43dd80350e4a1b9438687270262200c19c89a2806b00d410b8086900704c40ad47bb80ae014c0f681eb0e511ae602980bf00b2015c02a80490d8e1ae436486b50f7604c419c899c8fe702a4029801703a607243f986bb03aa1afa3f9c1d703b61c7a3e0c05900a61e0c3bc83030f0d1d4e3c5829100b2014c3a983dd0ef21e1c17f87910ee11d4e3c5875306020c3402c83dd12f51d4e3c587ab05220f743a9879107c622e23c8c37d0a1d1d4e02c8055002a002c05d875312c624f4436837d026203bc076823d022a168446a4753860e143c1be896c8b4326940cd459f8eba0bfc3a9440b861a25da148c2910f56102a28ac0590ff6201409587f30f1d102e02980590db220a4415830f104e0f7403185a085231eac17d80ab0132015c02a87c106020c1c182882f104620343f8883107ba14541b5836506620cd441687910672102c01580b50b3e100414888328b2f04642cb47f3823214623e0c0530dba0bec3e0806306360e8436d47c180a60154366838907ba1b6a3d5c3d70f151e9613680ea832b09cc0ca47a387ce0fca3d0c05303691e4e03884f28f17018c2a24291887e20540f6829102ca201a148c04902620a42205c0ab014e10441e944078816110c203416b814e02640b546fd80560a4237cc8170da30c1c40c46b380b21a9e353830f060a24fa353c93b060e251a2dac5b5061a0c0449f45b592620c1c49b41298252022a078c0a7002a002c09084f104c603c22cbc02b09f20212294c5291106046c3d74529823a045c3d2441188aa165a089c0a7002a0434133811286d302a4053829f05290b3613b86d10d660464367427784ee1ae408d86fc84ef047408b86b68333066c240819908f9018e03182cd04ee116a18dc539072214ba166c0ab014e14a2031c5b5049209dc02b806311fa015443a80a9014e149412186f912ad018e13b878b0f261a9c02a805910da0c14053809902d6211c05d852f0a66015402c886d00ae213c055809900a6018c18d887909120b341ff84b706d210e42084793849216d23c5c5b504920e2413b8059014e015c47980a90a4a090c4a886f98a860a52353c05900aa014c3c186f907121de22dac2770b6a015402c8945127a0e2442c45b58156029c22f852988a20f4a287c015001603b413880ee82cb029c04c816b04da059213bc5b5071e02ac05385390a92148429286a707a614a413b850e8a5324ac14082610a511a9e29285390b6a15241c7852d04fe143e23284f589ea143a2dac7f70a43091c290459d841e06d22cbc05900ae109c20545718ae20b8a2cac53f05da14ba2b8c05900ae13561f38408898307b40fb419d82de07e40ce442581a6046c080421584ce022a0e2c40100e210540b881f7033a0714260821509aa1092278c121138d0d3e1a782c1064d139e27884e68a87114422d4435884e115423543df87ce0fc2172c00f05c9024e0208092843f09140398077043e062c0f342458a56149c2ca84350a3e09b428d824504da0294050807507be0e8c07e854308be11441ea88930ae206f41e085b28ae301dc03a888a8a87006c006839501da0f8c3d043df848a1fe41ef85430b2d0f7e14083df0f3e152a1efc2770f4609b42b884510f16117c1ef846e8b2f028c0508077120a0a5c3cf8536886b16541368527048a029405180a100ee15742a7859706b616d42ce859b0f3e0a5c2db84350f2616c22cec55d04da153c07e87ab0b61165e2c880810fe601cc03b87c08b2b165c2ca85b10aba06f43ce859b0d4e03f42ce45958b2e1652400c45513351676136854e8b2f09142ce83b710021fdc2cb480180f201d41d9459d848a149c2ce87f788a211722cec245014a028c050829707a616723d1c0a3003a06842d1c45308b9167649582810a95165e2d18597077a16722d1c3b90782168a3c5c01b001a1e2c13480ea8f270a044e54245848a09ac28f478b8f161e8c12787928feb06340f342458a5609b4153851b048a006c00680eb0f16150e0de85428f2701cc03a87930f451f2e0ec81d50f951ed63da81d7119d1eae0de86a68f3f01e403a83c507651e2e03b879f0f16046408d88008f171e7c03980770f16045c3d547e9863e0e9a3cec07900ea1e723c4c7e70f1204643f447f3837a16c23cec36f07691e4e3ce82430fce)) (q (ReplayFast.packedGroup 6 0xb40cd828389ee12ca0cdc3d70062000405d80a700b2015c02a801502b2045408e819b0f7a14a43cc810b04b209743ea84a50f89066e08a80990016023419a833301320454005808b022e02ec01680a700b2015c02a8049002a077c0f2826502162274442888d1132222441d82b1033603440c18482833b0ac40c14129823a04a20c1c06f02e211d2094c0b7010903c60538015023e096408540318062000407280f10a8a0e5429940f18a8a14cc22d80c1888a0e0201bc449070500c600082fb00b2014c18d87770742018c1db839d01ca02ac04c83650a720ee429a836f075e0cc41c1400185f602ac054809900b2015c02a8053009200540058017000203c401880c106ca0cb40c182830ed61bcc39886d9027a059438b823b0252067407586c7022a099c090806b016e00dc04281c90e0e123439f80d5095207c408083bf08e5060e01880f100b2014c0c140c1806203c402c80530182060e2cf8754818300c4060805900a60c240c186d8825306740944309800203c401882838716015402986f103c70bfc37d418384760d0c287826d072a092a018c1e300620c340c180c10002029c02c828307ae0f8c18480bb026a0d0440b830b0686098c13784f1025208f444881190fa10d0e00a800b01d50c2e05d830a868302ec1eb8059002a002c415823b01d60c2e08a823c86130164460428383c60c340c180f10182000402c85b500b220ac1db8015001614e4287837904760ee4075853502420ec211ec9a500b9078e02c80f1030624c4060882100b2015c475805510c602a405380150016151422c850b048e03ac2928243136e25220cac05510cd060e1838301000203c402a838b10cd03c6060879100a603c4000805507161b3418387f081e303c4060800105f606543c8805907c6029c04c8019002a002c4028183011e0b7c3c783950a2a14c40e2851902160204132851c838b09b4138824a8307014c02c86d900aa1fb405d813d07ae0edc053832d06620cd41ad88250f1e01c419d802b03061fec0e280e1022a26a20e2c05300b21b6405d80550fda015c40580a901320124126826104ca0964113881b1026090c141419581820bec00083b7015602641b2879106620e741bb83af066a044c0b2851481e30bec00080590032002c0ca82df0662071440b80f100b224e41db889107660e942c941c580a6000402a81c507161bb20e2c0c10f221b420cac053018201641be86f90da9060e05d8596818300040e28183032a078c11e8307060a0edc060882e847b060c02c8055047a0a46435830f10dd095e48f830f124108f60c18001038a06540f183b7070e0164060882683c7078c17d80ab01320d94196805700aa014c02480150016095c1838003105e249447f887706620cd405e81ed027a25fc3f189d5005606d42468085047a140212bc1e305f602ac04c8365065a0dac21c805900ae015402480150016209c48f886b11e200d405e813d03da0cc419a896f0fb201c419d89d500560864246808503b604544c888d283c70bec18d41958d66060e02c80530306000417d81e30636016402a8053032a1dda0f1c001076e03040f1421786060c243b540c181820f920f1c05900a6078a0e3c2a707c9071602c8053038a071c0f1c6d90db60c0c36f41c7838a071c1838305105d071e02c8827061e20aa0e2c00100b2071435383b705f602ac04c8055035203041f2836b06ca10fc0e38307060a0e2c43b41c780b2015c02a80350662078c18788d3117a21ac4788979038e25ba0f1c05900ae01544be88d711ea21bc4608971038f0d0c0fc8792838b016402a8053038a1ddc1c386f2838b01540298385032b0e2c37b41838eaa1d64181875c806b00d44b0830f12c900d6185840a80070c04183830512d100063d582910f161d4c01a800300020c14183805903060654353419d802a002c137859c832b02a4053809900ae015415281a911b2231447f8877005e02ec098805d0902121c25c84b502b20654113843f130e10040ce419584ca078c27887e30232227a000c2910f161d4c01a8003060a0c0405480a700ae01540c183e5032a22dc49a886511da247405d813103da00044a58369053e0a34234825904ae25ac44d891306821004036817103ed0656148878b0ea600d4001830503060f9418380a9014e016402b80550d4e231447f8877124a02ec09881ed000225641b4829f051a0f142348257064a261c48d897f068207120c1c3e101822512001c78b0ea600d40ca80a700b2015c02a83e1000624ec43588f1117a02ec09889770306247c0f68001129e0a7c27f8441080e25e41fe843b0b51060e02c82a50352234c017805900ae23c4054809900ba120424184b908f6060c113843f12f20ff40ce418382de074c0c140038ea600d402c86a7006a0c3c185878b0ea606541f0805900aa23044378965017604c4001895306d2071c1e2832512e1000e02a805910de04c405d8057000623d20e3c05700b223d405480a7053e0a3427f825712fa245419e8415038d065602c8975061e25ea092c13b0001030600a800b0476049407540358ea6016402a8053006a1d5437683890eb100d63c582910ea61f043d582fb0156026402c805700a600d41b382170ac60c0c39881950d8e030421f84070efa0ff429f449b84ca042a060c05300b208ec1f08717002a) (q (ReplayFast.packedGroup 6 0x47e1f3811e82531084231411b82361a12092c39d08c1047e22984028237108433f4117883e108c3404113883a1a0a07fc13f016503c620d844081cb06341fb40d3840e110205fc45108dd020e05b808280931f2c3da403588960122001c003006902f60ff89d2815702f405f408f818a023a04cc14b0755021e101817a810b0d141934053888a117a024c25f04ca0602019c0c5012100c6206868a80330dbc1d840178296271a00ac29704c20a52005c1730341002621780b10861000602a8015001200040058305060e21da005c05500a61bdc18186fa8003002400a805500a6000418081e2800300640b2805500a6002400a800105f602ac054809900ae012400b80310dce1b8c00586f106ca021419683310d6a1bd4019811d06720acc094848d0952137419183a302261b84069812f08e603fc0f8824d03a21ba2018c30700aa08540ca884905f6015404280ab01320d941968307005a02ec0ce879a8033002400a800100320c1c1ee83e300aa00c4043813510f1021e02a884880630c1c1f1805510920c1c18080550062219c02a80850f3500c605d802d07ae047411e401980a6002402a869a801702a402a8053002e01bc035806d0dd21ad437081df04ba0722004c01500120bec00c8031002a0c1c180800b00120f7404340318012005417d8031003300641d040318016002400a805307ba0e2c3b882ff0f0d002e00482fb00160f5c1d0800b07ae005400cc38b00c5002e0048031002a0bec00c800b0a72151422c83950ae21652045c1c3098e11fa043c38b12d900260048015060e0c041828969002a00040048087060a0c1c04288c501ca022c08989c10a65022e072812b0a32047408b87a8810f021c00a800907c20e2c00a8307060a2612043c01507161e2a004c00907120052004c05300020394004871b00ae1cd401880150a4a090c3b2878505fe1dbc04286cb023a1464095829f03e9002601882a700a6005405380990002021c0b4808b0d9601ac01980570e6a03440548049002e03c43c181450746047c13982670e12072409b84250e8612b40b882e9001103c61c580148117014c0428512810f014c1f0838b0f0500c60298031002a167c000805300aa00c437680d1002a0214361803302360cb419887570566021c250808a810f01ac02b80530e5a02a40248017091e11d40c1816f0e761c8c0e581d303ba021c05c8744811700c402980490002015c39680550dda0bec04286c302360cb400a83310eae0ce415980f30e22022c06882bf0ea20e241c587590eb6018c0a2839b06de03c41da40f3806601ac0688131025202dc248848d094611dc23e819701e5046e17d80ab01320d94045c05300aa00c4376801507121d641c583dd0eb5021604c800b066a023a018c01505f602ac04c8059060e00c405a80bb0b6a1a9c3e988af066a0f8c1b24031800200b402e8015060e000401682fb015602a404c805900ae015402480170906123c2da86a711ce216c01883e301a20d941968331066a250c3e982b3010e060c0e981cb121100c6240849f090600040168015060a039417d805700aa012428880851156215c471832509de04c4068894106720acc0188474810b000402a82fb0906123c01680ab0132022c1b2832d066a046c04283b70f15046e42081290f2d022e24384b5000201541eb83dd010a210442c813502b2047408b8797011620da042c511002a02141c588ac810b00040688481093e120c016801500ae0124277813105d20e2c175847511ca00c60cb847c802b016401881250b6a0504018800100b204940cd802d05f602ac0538099002a0f8c1b2832d066a1f4405a805d0906123c0428115023605b444882610215050601880590d4e04960cd8031000201640b5830904ae0c24149819b000200c409280590132002c0fc808e824b0a4406880bd01ca0bec05580a70132016402b804906360c94092830f11ea25c40f681410902120c24f848f057e254c15182ef061625ea092c0bd0156029c04c805900ae0124478812512de07b40a082a30902120c24782ef061625d2192c01900160cc419289c105bd0c6e3ee830f0fb10c2e09e89d48523016402a8290861308540cd42b1827a03ca149c19b0062016401a821587c60592092c0bd00b2015c02a886b11e2253c0f6812482d7016407282fb0032002c10a816b006a0b7c1708381089209660d483f2842b0aac053809902c609cc15580a90132089c1ad816482d70aac1f1816a83f30cd401a419b8336016435541f58152029c12c828c824704c405d823c8117029c04c80150016048c24d808a83370bec05580a9014e026402c805700aa005400b819b026204bc099813510aa20ec42e886d02260a7c12c83ad0526042c4348469078a09cc438836b0392214c20a8411133216920cec4f90251066e0ce82fb015602640cd8365065a00c400080bb005a016402e8483091e04a4352419d8156026417d819b06d60d940188001017600b402c80a90016005c19a833300ba120424181f503ca08540e486af005a016402b805500920c3447a886f12e22454068819c83eb02ec02c80a90132012400580170e1a088421f8215039207d40fc82b109a6257c18689708563259c186897c83f307e40f8891683eb016402b8055109a23bc46e88c911ee01c40fa833d09e5066e01880010176) (ReplayFast.packedGroup 6 0x1afc38f81db0e71093e127876086231df41fe8730823f01dc39f80790eea1df420a85b1023e169a01bc2d5006e26ea185c3b508d20eba182c26b048903160628335097d06c60d081b0860710b4220414d8852053217dc3410616190a17bc31f06590bae06e84408597239c42d82431259005e1da8017075d0b1e0088504853f06341f9405185aa0dfa026c04b009a014437940dd82de136428440d981b203741d8429d924e0ffc4704287816a017a141c00908660d542374207840e07420f7c34705ed07964ad827905390676143846e82ab03341f24133825a23e44b88401130504b609688ef07f623ea096c3ff07fa25ca08cc78f100a04643fd40f583ca0daa03dc07b04da09a42dd40e1803e0b8206bc3310339026607a87f080f7055408a8119023a0a7c17d807b131a035c07080990ffa0c143fd40e181ae0a7c17d807b131a046408e83d707ba0b1c08e80df01c204d409887ee81eb20c41c5882a81c30a6401580b70505035e14f82fb00f626340aa8499022a046408e86d90d9e037c366809907ba0cfa03dc26102aa0df41f28115002e0a7c17d80b70932046403d829907ae03d406b813102b612cc242898d13420c0c38340d7907a1b84187883e80f70a7c24c815501ae098403d837d07ca045400b837d05f604644c68303112101ee0aa811d023202dc24c807b05320f5c07086cf0f1a00ac099828281c304540aa80e101330f9404c838081c3055406f829f05f6263408e80d704c209ac156811505320ddc1ee81cd059603840858111075e0cc40f740e185f602dc03583d7001e008c170833101c204b40ad84af102e014418882eb08fa07cc4074311903a0e2c3f542cb822a0a7c17d815501ae0ab413083dd05aa067407081ef844611d206bc2a502aa035c1f283d7016e126414f837d05f6263416580df023a0a64188813303de1b64015828283df07bc239c6cd067f0e2c36e41ef80a204cc05b806b060e20c440a833f03de12f2188c6d710360c1c40f42cb8232047436782c78ff60c1c3ff42838506056a06bc29f05f6047408c811509320f7406b8381131a02643fd86cf060a1ff206bc11504c2005c24c811502320a7c1ee82fb04d2035c1638303059601144c9831100560b2c14f82fb023202dc24c829907ae0c4427b84b302b6200c231c13310710c464cf8706858f011417d82e1004603aa06bc045053e126408a8119054a09a414c82c701ae03aa181c311060a0c0c38543118e120c1c44f40d787ba0bec1eb80d7133e02dc0358311009a04c40ad84b3096a1214231838905d6225c44781ef0129118e4d0870686231b8441e830510750ae6188898c853f055415c837d07ca011408c8115016e126414c83d704c2005c1348477062211e4231829f100612cc242847307121c1a23cc11513250a7e14c8119022a02dc3708473090e12d40ad8133106e0a7c4c9883888ef09a42f244738056017a231c0b70e1220f4015813108c6056a15cc47307020e4c15c4475813602bc1b3447382aa02dc24c811d0232045403d829907ae0ddc1b983e501321b3c015805f090e12d4401815b0f1204b407b42b9823a046408a81550c3e0e541f28381029e0ae404c899f0ff61f9c1c487fc88cf003c23344698296042a0a7c14f0995119e01182e084630094011823105750dd6309864302ae17321a2c3c3068a0eba191c247032226cc1f94199808e0dd2044c2b30672014403881370926125426f8479091e0c8c0e180fd0111018e0cc806288cb152429c83bd0f15118e264805e83330ef42a4404f809e066221dc0bb0b4110d6228846b041a02fa218c18d0f4510be01c80668513011416f414d819a0532143c289050e02ca1ddc3bb08c9109613885f6866f01cc03c8336882f01d403c83b48817000c372425785b2095a202c3e905960fc21edc3f707e60fa416f43b385b6095a1d6c27b0bf505e60bc867687570fac1f94049809224043e181db11950dd603c837483f726f40b683ae839b07ec0e643a983f607221d1c04707e10dd615b802686570cac1f482b707e9027e04d809e86cb083421b41798ce609e4334410586ea04140bc8297852e0ed20bcc3af07620c9c0828178867b0cf41b2439b845208ac013436b808213f21b4c6fb07161dea1b2c66d050219921a9c3c10bd50d0e13c860686830ef41e08632867b09fc13d8660866709ec128849708cd036e06d80dd089d0cbe15a82f4813f027c1ea432d882e139c1d44329858e0e0a0c7c185031e009a192c427086a1364220408b83d6022a18dc4e3065d0c2e1dc86388613139c20b42ef848e1fda174c3910c2d085610a83b4859f0c7c31342c1869a0ca215fc7a308ba011c1f382df056a069420442a3888e117214bc34d064d0a4e18f832e8523004401282de807b00f40da425783260fda11ec097014a0daa116c0010a5d08561a683d284070e442f241f9845a08bc01341f5834a11720f6c44506ee116a0f1c409080a0d4c17841df856e0caa0eec15707b5067615b808483370fac0c383f283130fac0c483f2832f111c20440f3809e03ca0cac3bd08c5018627680608307096422e417b84fe136a0b9c225099d05be228846a82db04fc04240d381a6072a0b5c13f064d05a60ab863a82cb019c0da414582ae17220a0c3a1070104fe160813e81a707ec069413f856e0fc2095c2cf01c9)))) (q (q (ReplayFast.packedGroup 6 0xa04335409584fe09ec32f408b80d20d0c309406980d21802044c33d02f101a61d685fc80b70c1c0444049819210ba00dc3e7084e115400d8402806b0b5419b4015802a151a00ec31f06120e9a00ac015014a007c17c8015014a007c1788015062612ea00dc0a5003e0d7c1784015812a148c13180a3014200740d08049051a00542bf85790afa091c3fb858100d20a7200ac5230092025400a805b006a161c00d85828093098c10f4035812a148c00a805b0532022c2a3801b81460284131828d003a0684052807900ee01d412387f7036e02ac0c5804908ba0d541ea84370266006c47483a5006a155a045c0a30142148c1318299051a025400e81a1002a016c2d68573048e09e40db808b031615640de85a6812b148c04a80b7848e168a055c0ab0f5a15b2055c06904f215da045c07300ee022a04ac3f90a46098c00a807300ee15fc2ba826f048a15740cb858704f216c40de808b8f8600ac05a807900ee243414d890a811300ac209828700ff13a4245406984f609fc2b54049912a0ffc44340358af606f42cc401b80360ff41fd88dc8037245c1ff88de802b14f400a801b006a06ac3d1403587ce0a7c0248261006a1e8c0d1809480930f9c024829f048901261f380a301420a3414f80358146025c11387a3100206a40fa85750b0e0cd42db401b802a14f4051807300ee00740d08035009202dc00d819700fe01a40d48089037e022c05581d90aa2154c203855481571c941ff871c81171cfc1ff87288113065c03b857d0ae6160c2d38559037a09e439e407f8092006c0cb853d002a00d405280a3086e0c44096811e803714f400a803500ee01d400d834104be111c2258182803714f404b80a30092005405b826704c600d400e81a10142006c006829500d206a407581630a8201cc03b8075037e02241ff873f0e4a01fc36c408980e601dc03a87290e3a1b4c03fc1d904ee1532034c53d002a00d4051801d03421fdc2d6872d07fe1d52024c53d002a00d405280a3014209ac14f8221088610cc132828d08da0c442008582806b00d4135829f035e110c1328068806b028c00e81a1035606bc01a832304c615d42bf85ad032e09140248586806b02dc1f9844b088600d4034c45d01460284146801d034215d42c3857f0b5a012613c829c806b028c050807700ea097c0448294802b14f405180a1006a069c0248069050a0052034c1a704c6028c0508295068e159a030c5290231012601a81a704c6159c29e8377006a01240d3807f050a040412680a3003a0684050807900d2006c03b80750a8603dc05580d50ab2040c03087490e961ce4381872b0dd60ce40f88171026e07da030c04d00f201a403b80750422075c109808b0e021d04374840f026e0ce4030410380f201cc034807700ea1afc36486c70d6e1b0435e86b502e20ce409b84c081ab01cc08180d5037f1b1c1ff86bc82071d241ff872a81ab013405280a300f201a403b807501160fec1ff87290e661bfc373873703ae07ac19c8137086610e410c408b809a01e403b80750eea1cfc38387310de607c40b881d7026e03542ad81c30116131419084ad0205069e05180a1051a09ac0cb4101806a098c03f82850ac101fe19f8034809300d429e80a3014201fc04a8377034e00540cb82850b0e15543fb81a50091025605180a109aa115400a40898fee159a03fc53d006a028c0508299051a098c0fa8566809301cc03b832d00921aec0ea86c08093075c0ec8720806b14f403c807300d201dc03a80b700920ccc28b85750b62161c1a080350ff215fc12782790e0a1cf436287630e8e1bbc0df81bd038202e419c82b3026e03540448095099a0c7c256807f020100d6039807704ca00d42ae87a3034a1cec36181d70e890d06051801d0b5a06841a04407849e09e41ff872e86831a7c1ff869c8623028c0528437003a06841a083108803028c05284370b5616bc2b985a7083e09fc3b44333866614f2096c12d0682169a127c07700ea1cfc127870686830ffc1a041f587ce114c20481f50f450cce1918522809301241998347868e1fda199c333080201dc203827b08520c8c2b28469837a1ab2214c3770a3d101e2bb840706ee157a203c2790b6601cc03b81bd0f8624040ed88cb032215a2200c4010a550d1e04b800d068d0cce20080b7066615e2200c07700ea097c223844b08ba06b41f94333816e15b41bb85850aaa06f404b800d06660d1e0d68067138a0c5c1fb43338b0a029405180770fee11742c4845305020d1c2c140498146007402481a1034f069c3d1404986ee157405b85870b6215d403b80490b5a0f9c01a840708121fe42bf841b08aa09e40de85b7121621441c583328093161c03b80750802012413c857f04be112c1f944018322159a1bbc07300ee1fd2024c07300ee0a740d68048832f028c0508245051901260f380490ab900d6203807700ea097c01a819686d70c64230435580f201d422283b4868f10dc21189108683028c0528437014600740d080790e6601dc1a3873707f6169a096c7f9014600740d080a500ee10dc0968341068e0ffc2b985af050215f21a3c729082a1cda1a0c73d082a1da2096c0a3003a068403c87630dea1ccc09682430ae50cfe05180a100290cd613f8750816f09ac13082448157028403980b70d82130c05540b7817202dc261870e865b) (q (ReplayFast.packedGroup 6 0x9a40cf803104c60a3c13882d102d302240b4419f80620126134826304e20f44024898f010f01a4147816880a7022414781b70376067c04381ab044d01261e88644806309a4131828f04de076c0c281910062073c024403183b6064411f809b0062098c13481eb072a014c0ea41eb80120a3c14041db842607ac018821303b60c8c138818b042b004c12641db842607ac10981db013600c41098271032e004407b41db83b611820cbc395032e0dfa109c09b04d2098c14781ae8357129c10b409b816e093c3d180b70c89011e0968382806309a41318271006206440234049812a0892023c069051e059c13c403186c608f402482410896084c024824106c608f4023809b0012111c1318269051e025422e8030813702dc3d1867c809309fc134828304c609bc138801103560e7402486310136091422f89c7088a0852122c28f04890a0e1b1826904c60a3c138803500d205a2140c089006109fe05b87a304d2098c14783a1045a025449441eb8546090208dc4610c61045e4ae8955060e1da2089c113022e046a089c68902261a1a018c03103d5089635682250cf508a611480f7837603dc0db427b8aba06f42bf42178c96181432685db1396193a0d8c069051e059c1e682fb042e22cc48781bd020905a60b381690d51026e056809b036109e60b488a683071e740c1427792961d941868958835f002404481af125d060e293853b0a9614ac28d81830a6d094e039807500d21e3428d4251851e059c034878d0b81093e0c8864482f70e3c30485ff0c3618840bd85be848b01a4122415782ae1832122c3cd05f6255a0d8c2270361085610a83b0842f17442dc85d30bb2175c0c185dc8007102c00182170489035622b80d4845b08b430f424d808a0b8a121c92b10b2090c47240138046004c076415b8176056a122c00305f908be4be8971082a2452116c3910c8108ae1a889cf02dd053e4d5814f08dd089633781bd0ca50886105846c842708ac11483f505920b64013421186de0a5c00c420785aa0fda01bc2ed122900d64dd8035042200da0b4c5c502d2182a00dc01b02010086011802080db0fa4109406b80da01aa08fc371065102e605c811e831f254c3b383011299005e00b8327015e271c103412d889a0dcc1b881710481011e22683290452011c096818e82ff0e4c173817f06de0d1407882c5064d087e16883f68433170c18f85c8820f08bc145810704bd06e6111800b837606e4005820b0881083e16982c5031d018e221806281e3005c4e040a3841e03c2031c449078a028c031421385920fc20f1c3e709aa0ad40f141878326061c013421187d20fac0234043801e0b6c1048405002a0fc422484430085055e2e381570c79082600a83f707e60b6c0fb420780320d3400bc36f002d011e07482068087010c1c1403d808e00f2103c0e7004d060e14083bb01fa060a017c02f024507f60ab80810d45029e13c80a6817f0f2c05f8149003107e6141846c8367038c096802681ff02741058164818f06dc0d980c700cd000600080fe80870004021408b8002022a0b9c00102e5035600080d4833300040cc40c9800203220fbc00113590676000819c81bb000406e41f580020baa0a6c0010299063e000839a82e300040c7415d800207e205ec00101790566000815c827300044c440c180020f3a059c001131502a600080b2804f000401340a7837a05c2031c3c508d500060008545049208b403181f50a89018e2a2839908c2151202cc43d072a0302000c5450a42000202bc13910c10006000854480ab04d40ac40018fee00044c780630a71000605480a70fee0a5429687f700b2015c000856f0b1e09fc02a845d08a60a742c541f58fee119202ac05700aa0b2a0f8c13910bd07ae0d7895c83cf042413a41e1888a0e5c4d341dd92e204ee1c5887281ff01d407f406b80d601c43d3406f80de01ac03887c6827304e41c58387129d04e64a8838912ad04de23683d4825f0da43c3405f80be04dc098813b1101017e02f812f0272210a02fc463106900ae02f802b005a1a820e1c135027a21220e0c02d017601720d7c1c30381039605d80b50f5d03861c2838710b90316110844104e6063406280e4801b00340704177831a08841fb8441018b062406281ae828b05540b183e4820b051431f40a3869e0eba04ac095014503361e0838c81170334045402180420412080c1771001033e0678100805700ac14341db86320122082c00f020905de20883248087010c0bb41478886112c0a34145828a183a0bdc3bd02f613ac0ee41d5872a0e0206bc2e701ae0582045c34b011507460aa83668387070c34884230d29070e20f84210d1d07063498699083a1a5a0dfc06b009602d437e41af83ce099410341ab85d218aa077c04506fa265407741a7841206820cbc4450476117a0c5c39508c1060e28681e104a5042e085811102960eba008c011004203b20bcc09d136105c620c84d104a1051e15e82f4806319e4018868c82670874181412d85ae0e0a081c1030f9e1ee40ea87c8823f01ac0f581d70431046618f831b0fd1022e10689d080d301a4045827f0502180a081c10312060764468410383b6075c4664101840210fc11340f783fa0682075c1d104ca072a06ac2bb028d03260598349136902ae11280c90375028e333867504f219c204ac0950cc6) (ReplayFast.packedGroup 6 0x99c1328179006e000412f844d046e0e04318406980ae009411c82a70495015e1f184bb06ae150c03a846107c2071c12c844100a60d941f882b9028a03ec133806900ad01d622183e308b5009601283e3138900e606b81fa804b01d401282ab00ed0096044807501961e8c1af8357087e0f841f983f70896110c1f582f308d6109401c8179017a0004075825f03420092044c22300eb01d415383f7093206ea03ac4410f4601d4215842d013a099c093815904e6141c00a8088813b0d843d1807502c60f240a189c308dd01d6212836100a6058a036c77906761dd201bc17501a500460df80a500ea03d43d740098bea17dc2ef85ef006e114428585e30be61104216852306ba0324004806d0336173c0e581070022178201bc5f70a4600da049c453057e0f7a044c1030ab900963248089053a24b2008c1bd03ca028c053400d8a0e0032004c273086205dc0c6812b03120a7c1fb820708860b641358265015602b400480110c5e0094316840d0c2d0096147811300d22572008c0110126027410d8164801300240128010815b081c31840ab831a04ac14f8443040e002c1ce845b0cb5029605d850280af015c0f8409b877a13d40ca4097806a17ba04ac0970016092c0d2809508a20eac0494097801609242fb4095801617ba043c0c102a20d841e9408181a20ac203cc15d04bd01de005824a80eb01d417f830d0e2d015e070805680eb22d41838714806f10fc06e401188a201d405783c90021007e052801f05f2005403b85ad0b1a020401b4039814a007c17c801500f201dc2d885ad00721632040c27b0b610046008816e803b0ee400e40138cba194432c8657002617ca036c19b04ae01b40134067877a0f64275812880c710841b640478bb6011c3024053815a02bc21b40498212009a022c081063e1f8201ac1e109ad009610080fe802f03c44e082e7056e005a00cc2cf0c6d004e07e82f68017026c00582470fee0112005c6450016064401a8630802310d4219400b84e2098c031800b05de09a4008826f0066021a008c0530092018c1e2879f01b200640098171002100661e28063002e05fc0748019004a271c05681a1047e031a029c2ef0c8a018c029404980c61fdc3228049064618c2024c1910646018c134826f00a60fcc1fb83b3043e270c0cd849903de039c195820900ce07dc2c685b10b5a012401cc2ed045d004600883c501b203b401c80f680c709c403140938342069c1104063848e018c322406580c20c1c1664063847606441f980450886053c12382630c620fcc221844b08920ecc10f83810742018c03280e30a8e07da043c1670c22176c31385cb03fa190203ac28d03f1019e0e48205030202b4058813708e101960878149029611ba024c0cf0375011613782690016091c13180450112066c14781cf0c0a176c234864a808f06f432540458016091c3224031823a048a006c1cd0881002e018804500a600341ac8047008a026c018800b0092049424c808700cd0126318800b80620114029800d008e026c134826304de09c4024845d0932002c033821d0186068c4e6818500d20a3c0c581670306111c0f6811f00ca06cc059828f066205840d882fb048617ea032c0df0f1a1712024c031008a014c006835b04c60114138804880a706441f9844b04810036006826f04e2011c0498045013609a4131805305ca01944c7846108ba0c5c2228067030a0664085825080cb00c4006835f00a6011c172849904d209c40b38047008a026c131828f04a6019c0c2806480cf08a41204053813600c40068141008a115c138835f008e0b141318183041e04b4120844f030a0fb2006c0470136126400682dd0522064407b400d8062026c0238499001609bc1388093008a09a4131828f00a600341638467025a03dc1d481990616042c033818b02ce01a40d8878d0b79019e02380310136014c0068499058e03dc233806584660352029c1910766019a024c18300a5011e024803107a2011404d826304d2011c22e8445088e0e0c120812503de0254039828f00c901ce1b0803a80cb24b430b80650ebe0c1c4a44065861a0bfc3b040478c6201141348263051e09c4023807500e6025c05080890a9e058c3c64045813608fc03280450336126407b404584e20194022823f013602ac00880ed062a03da055c0650932026c03280ab016e0dec11f81b701ee115c0be40ab80ca011411f809b006209c4033821506fa1184018809b047e0194022806701b608d4022845705760d6c1704067833602ac03380f681b709a4131828f04e205a2032c03100ca0d7c11f803101b600e4055806681b708fc13881050022026c07b406584e204140088013047e0fdc04d811701ee019407683ed01b60dac22b4117873a046a082c23f0062026c074810506be065c30f84570156031c03380f7004a05f417a83790005041611f83f7020a0504322410584d200c411f80ab04e2059c074809b04c60a3c03381bb01ee00940cf846105ea05ec034843f031e045c0d5810506ea108c0ab41ab91620c34389419f851e08b430f8089074209da0a0c39708c1021e0c8835b05b9014e0968140806300c41348263051e021c4c781af04d200c40cf80870932263c1378263049e263c029408784e2098c13481ab0646021a05bc461072e02dc138823f00220c5c07b41ab8c62))) (q (ReplayFast.packedGroup 6 0x17a2003c40d000d00362f4800d012e17da006c00d0bda00042f7400d8bf2080c2f785f7000a17c42f984230135001e2f8800587ce114c1f983df03c606942d14003806a0e5400185e5000a01441b7835300c500162f2843900c60edc1a981d106de0d12001c4bb0be100061af8007000a0d6c00683af078a00141ad800d000e00440008023080a0c2c13185e8800300141ad800d000e0ebc1e183c7076a105c008800105e2002c0cd80c502e611041ee8139010e082c00b80150026003c084899507b609d400181ad0559004e0cd8013007a009a00bc3b30092005a00ac00506b6003420b8007075e0f1c1e181730272110410583dd06c20ed40088015093200ec1fb4015818a002c0da8187021209d44e4861e800f04fc003401387ee0fc41f4818680230014138835b06be0d5c212816b001a0ed409080590bd100361b789bc800f0d6c0424005802600040028007072a0f92003c35f00320d6c0068015000e0d6c00c81df0586001400f835f0022009418382ed0c8e18d43128119063e006a012c35f0c2d0056003835b0032077c161800506be004c008802f00b2003400a80390276260200ac2ed0c8e18d43128119063e04ea006c99501f1001e1ad801903be001c002835f002207bc4b8802f00b2002c006401186b60042003c00506b60d7c003801189760e540494007802600041f28007004a0d6c0098001011e0d841ab835f000a007c0f7802f00b226f40148019132a00c422c844f00160b7c157801507e6077c21c83d701f208c4026826704aa096c132861700be054c03585290baa02a40d281e900221b1c38b806d0de61cc4079807d0a050046026802d01ca00440158623063a170a018c01f000e00941ad800107ae22a43aa80f9005a215404780310fa100be00c835f00260d6c000800b01de0f92014c00506be07bc003802506b600640ef8013000201644128829102e26f44ca82df001603e43f68387104e11642278231011e099c12d80610432188a003c35b003200141af84fb132a03e40198019000a13ec1ad844b06be110c4dc8041132a0fa414483e7028e0fbc00f801300020f5c01b80070d4200a4239843900b500a635083d70db220a440287ed10120cec09a8039037e00bc08a8065022204340a4881b04ba07cc408400787ae00041ad8013003e00141f583e700320fbc1af814708860fa427d8289089626e40148041006600dc00589950072001c01f82ed0c8e18d418f8624807f1b1c38b86f30e4a0474098808303a60764069873e800f01c421c803f000e0c1c0218047005e047431485f30fb60c84022404780621eda022c131060e070401784f30902121c08a8065023a127c25a810d02921f54040827d02b5010e3cc811d0382121443684b300a900e630c861d063e1852003c03f0072010c003805b1089010e02d88be800f01c419d838b027a2284003805d03d21204244849f096e0204207804f0342228a01cc7b300721eba01fc0e5017602d43d9803987161e5201bc12f013200dc46387e510f200e446d4037838600dc1c587dd1182235c01cc11d005d00de3cd88491096047421d4033800a0d7c221801909f60d6c22589b9008200a44ca83e905120f9c0a381df003e004c00083d701f200cc0ee898080671ec421c80330056185c18388bb104a04743eb402b806e0c1c015807f082500de45d812310d100ce3bf877500370e2c37a4019800a0fc400584fb0bd100362f38629063e17ca002c00b06b605b4002826704da09cc006824b0032011c483400586b60064318801f06b605b400280010e321d5c019836100160d7c2028043133e02343ba86c90c3e0bfc3b6807b049500161ad835f0066001430f864b0c4e18dc327830d060e0c3c14984e109ca0332002c03306b605b41af801b000a187c186830712660cbc49c400580361924019835b02da0d84005835f0002092c13581ef033604cc04881a1000a22ec1ff88a4800b00cc00a83610016092c1af801300020d5c1f2839f033a110c1f8826b06b605b4002807b0fbd001609a801b006600541ad816d06c20d5c1af80130002067422181ef04c20a940cd813307e2073c1f281a100de0e7c03d87cd0fae00143df403386b605b41b0801f0026000421c8033006e26044618781026a012c0e28039033605dc11180d30122248c48c87e103ae02e41df8654807301dc019403786b60062019c35b02da250c00cc0190c9500961d183f2803f0d7c039849907ed004e1af835b05820f74009801f02ee04cc2a183c9027200cc022401f879204cc00d854304ce09cc00f813880270f7424e8013084a11844e284bb03520092009c49d02a2052c00983dd0336002c0bb80d3007200dc029811b0882096413a844b04bd00de0cd817701a6004c00583b3080a1274050814b02a200da01cc09f06b605dc048819b01a6004c1ee800b05821e8c25d8193008a12740a581510c62101401bc07904e9004e1ee800b06b60edc4e489bf084a106c1308012804b014c220400187c60f841ad835f02da00e40008143054200dc045820d136e009401f8057008a09bc2b34045802a15742a785b10b2201142cd403780020a840a1844103fe0a341338144800301a41af8155004a00ec000815f055209842208305029a06e2000c025031a000401b800b04e900de02b8424800300940aa835700ae) (q (ReplayFast.packedGroup 2 0x17dc2918003000a17d408080010bda179c0fa87f70be617a420d842b080a00742f580bf0422265c062809502e6004c01081e6800b000c21c85f708a217a401a843d06c5000e00885f7000617c400285ee800717e4008800d0bea000c2f6820300cd000e2f785e90bee00342fa80030bf100462fb800f812e) (ReplayFast.packedGroup 1 0x2c2fb800f000a00042f285ef000617a416a83df045617c417686b0800b17942f780030002001c00440018bde)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14340 : (runProg 6 (evenMask 217) (s14340,get4 s14340 0) p14340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s14340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7070,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1165 71),Z2632,(R (R (R Z4812 u12 12) u76 76) u91 91)⟩,⟨⟨Z267,Z7298,Z267,Z267⟩,Z1566,Z3351,(R Z5780 u42 42)⟩,⟨⟨Z621,Z7634,Z621,Z621⟩,Z1822,Z3861,Z6767⟩,⟨⟨(R u65 Z856 65),(R Z7840 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2185 u110 110) u122 122),Z4420,(R Z6872 u116 116)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1221 84),Z2830,(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R u71 Z324 71),Z7404,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u94 Z1635 94),Z3424,(R u58 Z6029 58)⟩,⟨⟨(R u94 Z684 94),(R Z7716 u116 116),(R u94 Z684 94),(R u94 Z684 94)⟩,Z1885,(R (R (R Z3986 u12 12) u26 26) u76 76),Z6795⟩,⟨(R Z969 u91 91),(R (R Z2293 u76 76) u107 107),(R Z4666 u60 60),(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7192 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1338 u122 122),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z4887 u12 12) u60 60) u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z7472 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1704 65),Z3506,Z6720⟩,⟨⟨(R u71 Z736 71),(R Z7755 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1996 7),(R (R Z4032 u12 12) u76 76),Z6823⟩,⟨Z1041,(R u43 Z2413 43),(R (R (R Z4741 u12 12) u42 42) u76 76),(R Z6972 u28 28)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7262,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u126 (R u94 Z1530 94) 126),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z5429 u60 60) u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z7588 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1761,Z3674,Z6748⟩,⟨⟨Z799,Z7799,Z799,Z799⟩,(R u104 Z2076 104),(R Z4264 u26 26),Z6849⟩,⟨Z1114,(R u104 Z2489 104),(R (R (R Z4785 u12 12) u26 26) u76 76),(R Z7025 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7088,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1172 71),(R Z2663 u116 116),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨Z271,Z7325,Z271,Z271⟩,Z1589,Z3357,(R Z5787 u42 42)⟩,⟨⟨Z644,(R (R Z7650 u28 28) u116 116),Z644,Z644⟩,Z1832,Z3880,Z6775⟩,⟨Z897,(R u43 Z2198 43),Z4468,Z6884⟩⟩,⟨⟨⟨Z35,Z7155,Z35,Z35⟩,(R u121 Z1270 121),Z2858,(R (R (R Z4860 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z328 71),(R Z7446 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1646 94),Z3441,(R u58 Z6313 58)⟩,⟨⟨(R u94 Z695 94),(R Z7737 u28 28),(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1921 u117 117),(R (R Z3994 u12 12) u76 76),Z6806⟩,⟨(R u84 Z1007 84),(R (R Z2319 u46 46) u61 61),Z4698,Z6928⟩⟩,⟨⟨⟨Z88,(R Z7200 u116 116),Z88,Z88⟩,(R u84 Z1438 84),(R u121 Z2961 121),(R (R (R Z4896 u12 12) u60 60) u76 76)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z7494,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,Z1744,Z3545,Z6725⟩,⟨⟨(R u71 Z745 71),Z7769,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u104 (R u71 Z2012 71) 104),(R (R Z4046 u12 12) u76 76),Z6832⟩,⟨Z1070,Z2437,(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z6980 u116 116)⟩⟩,⟨⟨⟨Z194,Z7272,Z194,Z194⟩,(R u126 (R u94 Z1539 94) 126),Z3257,(R (R Z5508 u60 60) u91 91)⟩,⟨⟨Z486,Z7602,Z486,Z486⟩,(R u43 Z1767 43),Z3756,Z6752⟩,⟨⟨Z808,(R Z7813 u116 116),Z808,Z808⟩,(R u104 Z2080 104),(R Z4312 u26 26),Z6855⟩,⟨Z1129,(R u121 Z2541 121),(R (R (R (R Z4789 u12 12) u26 26) u42 42) u76 76),Z7038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7111,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,(R (R Z2691 u20 20) u60 60),(R (R (R Z4836 u12 12) u60 60) u76 76)⟩,⟨⟨Z297,(R Z7355 u28 28),Z297,Z297⟩,(R Z1602 u91 91),Z3375,(R Z5866 u60 60)⟩,⟨⟨Z650,Z7659,Z650,Z650⟩,(R u104 Z1845 104),(R (R Z3895 u12 12) u76 76),(R Z6783 u28 28)⟩,⟨(R u84 Z905 84),(R u43 Z2247 43),(R Z4548 u60 60),(R Z6899 u116 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7170 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1282 u91 91),(R Z2873 u117 117),(R (R (R (R Z4866 u12 12) u42 42) u60 60) u76 76)⟩,⟨⟨(R u71 Z332 71),Z7453,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u1 Z1666 1),Z3470,(R (R u58 Z6645 58) u116 116)⟩,⟨⟨(R u7 Z710 7),(R Z7741 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u104 Z1951 104),(R (R Z4006 u12 12) u76 76),Z6811⟩,⟨(R u84 Z1017 84),(R (R Z2344 u110 110) u125 125),(R (R Z4716 u60 60) u117 117),Z6940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7229,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u121 Z3045 121),(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R u1 Z389 1),(R Z7520 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1752,Z3594,Z6733⟩,⟨⟨(R u71 Z751 71),Z7779,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2021 71),(R Z4196 u91 91),(R Z6839 u28 28)⟩,⟨(R Z1075 u117 117),(R Z2450 u107 107),(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z6994 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7277,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 (R u94 Z1545 94) 126),(R Z3263 u125 125),(R Z5576 u50 50)⟩,⟨⟨Z491,Z7614,Z491,Z491⟩,(R Z1813 u107 107),Z3799,Z6756⟩,⟨⟨(R u1 Z823 1),(R Z7821 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2117 121),(R Z4340 u91 91),Z6860⟩,⟨(R u7 Z1141 7),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4794 u12 12) u26 26) u76 76),(R Z7051 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7135 u28 28) u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1205 u20 20),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u71 Z319 71),Z7370,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1606,Z3386,(R Z5872 u60 60)⟩,⟨⟨Z654,(R Z7676 u116 116),Z654,Z654⟩,(R u104 Z1862 104),(R (R Z3974 u12 12) u76 76),Z6787⟩,⟨Z935,Z2285,(R Z4636 u117 117),Z6910⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7179,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1325 94),Z2878,(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u7 Z337 7),Z7465,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1694 65),Z3498,Z6716⟩,⟨⟨(R u7 Z719 7),(R Z7748 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1990 7),(R (R Z4022 u12 12) u76 76),Z6818⟩,⟨(R (R u84 Z1021 84) u116 116),(R u43 Z2402 43),(R (R Z4734 u12 12) u76 76),(R Z6957 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7254 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1476 94),Z3107,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R u65 Z418 65),(R Z7562 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1757,Z3642,Z6741⟩,⟨⟨(R Z780 u12 12),(R Z7792 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u104 Z2068 104),Z4236,(R Z6844 u28 28)⟩,⟨Z1082,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z4777 u12 12) u76 76),Z7018⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7290 u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1554,Z3322,(R (R Z5696 u50 50) u60 60)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z7621 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,(R Z1817 u107 107),Z3825,Z6761⟩,⟨⟨(R u65 Z847 65),Z7829,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2166,Z4372,Z6866⟩,⟨(R u7 Z1148 7),Z2613,(R (R (R Z4798 u12 12) u26 26) u76 76),Z7059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7073,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),(R Z2660 u116 116),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z268,Z7300,Z268,Z268⟩,Z1574,Z3352,(R Z5782 u42 42)⟩,⟨⟨Z625,(R Z7641 u116 116),Z625,Z625⟩,Z1826,Z3866,Z6768⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z7842 u116 116),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R (R Z2187 u110 110) u122 122),Z4452,Z6878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7150 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1226 84),Z2836,(R (R (R Z4849 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z325 71),Z7416,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1638,Z3425,(R u58 Z6041 58)⟩,⟨⟨(R u94 Z686 94),(R Z7721 u116 116),(R u94 Z686 94),(R u94 Z686 94)⟩,Z1893,(R (R (R Z3988 u12 12) u26 26) u76 76),(R Z6796 u28 28)⟩,⟨(R u84 Z997 84),Z2295,Z4672,Z6923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7193,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1358,(R u121 Z2955 121),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u71 Z363 71),(R Z7477 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1712,Z3519,(R Z6721 u28 28)⟩,⟨⟨(R u71 Z739 71),(R (R Z7757 u28 28) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1997 7),(R (R (R Z4036 u12 12) u76 76) u117 117),Z6825⟩,⟨Z1044,Z2429,(R (R Z4743 u12 12) u76 76),Z6973⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z7265,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u126 (R u94 Z1533 94) 126),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5437 u50 50) u91 91)⟩,⟨⟨Z436,(R Z7593 u28 28),Z436,Z436⟩,Z1762,Z3675,Z6749⟩,⟨⟨(R Z805 u76 76),Z7800,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u104 Z2077 104),(R Z4294 u26 26),Z6850⟩,⟨(R u94 Z1116 94),(R u104 Z2498 104),(R (R (R Z4786 u12 12) u26 26) u76 76),(R Z7032 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7100,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1174 71),(R Z2664 u116 116),(R (R (R Z4832 u12 12) u50 50) u76 76)⟩,⟨⟨Z294,(R Z7333 u28 28),Z294,Z294⟩,Z1595,Z3359,(R (R Z5855 u50 50) u60 60)⟩,⟨⟨Z646,Z7653,Z646,Z646⟩,Z1833,Z3881,(R Z6777 u116 116)⟩,⟨(R u84 Z901 84),(R u43 Z2207 43),Z4494,Z6889⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7156 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1271 121),Z2859,(R (R (R Z4861 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z329 71),(R Z7449 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1649,Z3443,(R u58 Z6321 58)⟩,⟨⟨(R Z700 u110 110),(R Z7738 u28 28),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1922 u117 117),(R (R Z3996 u12 12) u76 76),Z6807⟩,⟨(R u84 Z1008 84),Z2334,Z4700,Z6934⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7213 u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1443 u76 76) u91 91),(R u121 Z2962 121),(R (R (R (R Z4899 u12 12) u60 60) u76 76) u117 117)⟩,⟨⟨(R u71 Z368 71),Z7503,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1746,Z3546,Z6727⟩,⟨⟨(R u71 Z746 71),Z7772,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u104 (R u71 Z2013 71) 104),(R (R Z4048 u12 12) u76 76),Z6833⟩,⟨(R Z1072 u117 117),Z2443,(R (R (R Z4749 u12 12) u60 60) u76 76),Z6983⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7274,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 (R u94 Z1541 94) 126),(R (R Z3258 u125 125) u128 128),(R Z5515 u50 50)⟩,⟨⟨(R Z487 u76 76),Z7605,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u43 Z1770 43),Z3762,Z6753⟩,⟨⟨(R Z809 u76 76),Z7814,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u104 Z2081 104),(R Z4316 u91 91),Z6856⟩,⟨(R u7 Z1132 7),(R u121 Z2542 121),(R (R (R Z4791 u12 12) u26 26) u76 76),Z7044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7121,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1197,(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z298,(R Z7359 u28 28),Z298,Z298⟩,Z1603,Z3382,(R Z5868 u60 60)⟩,⟨⟨Z651,Z7663,Z651,Z651⟩,(R u104 Z1849 104),Z3907,Z6784⟩,⟨(R u84 Z906 84),Z2279,(R Z4558 u42 42),Z6901⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7172 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u94 Z1319 94),(R Z2874 u117 117),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u71 Z333 71),Z7458,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u1 Z1672 1),Z3471,Z6713⟩,⟨⟨(R u7 Z713 7),(R Z7742 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u104 Z1954 104),(R (R (R Z4010 u12 12) u42 42) u76 76),Z6812⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z2345 u110 110) u125 125),(R Z4720 u117 117),Z6943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u121 Z3046 121),(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R u1 Z392 1),Z7548,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1753,Z3611,Z6735⟩,⟨⟨Z754,(R Z7780 u116 116),Z754,Z754⟩,(R u71 Z2022 71),Z4200,(R Z6840 u28 28)⟩,⟨Z1076,(R Z2452 u107 107),(R (R Z4770 u12 12) u76 76),(R (R Z6999 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7281 u116 116),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 (R u94 Z1546 94) 126),Z3318,(R Z5586 u60 60)⟩,⟨⟨(R Z514 u12 12),Z7615,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1814,Z3800,Z6757⟩,⟨⟨(R u65 Z840 65),Z7822,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2119 121),(R Z4352 u91 91),(R Z6861 u116 116)⟩,⟨(R u7 Z1143 7),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R (R Z4795 u12 12) u26 26) u76 76) u117 117),Z7055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7138,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1209 84),Z2825,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u71 Z320 71),Z7373,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1614,Z3388,(R u58 Z5961 58)⟩,⟨⟨Z657,(R Z7683 u116 116),Z657,Z657⟩,(R Z1868 u116 116),(R (R Z3976 u12 12) u76 76),Z6789⟩,⟨(R Z938 u20 20),(R Z2289 u107 107),(R Z4644 u60 60),(R Z6915 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7181,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 Z1326 94),Z2885,(R (R (R Z4883 u12 12) u50 50) u76 76)⟩,⟨⟨(R u7 Z339 7),Z7468,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1695 65),Z3500,Z6717⟩,⟨⟨(R u7 Z722 7),(R Z7750 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1992 7),(R (R Z4024 u12 12) u76 76),(R Z6819 u28 28)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2404,(R (R (R Z4735 u12 12) u26 26) u76 76),Z6959⟩⟩,⟨⟨⟨Z141,(R (R Z7255 u28 28) u116 116),Z141,Z141⟩,(R u94 Z1479 94),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R u65 Z421 65),(R Z7564 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1758,Z3645,Z6744⟩,⟨⟨(R Z783 u12 12),Z7795,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u104 Z2070 104),(R Z4240 u117 117),(R Z6845 u28 28)⟩,⟨Z1088,(R (R Z2477 u46 46) u64 64),(R (R (R Z4782 u12 12) u60 60) u76 76),Z7019⟩⟩,⟨⟨⟨Z247,Z7294,Z247,Z247⟩,Z1557,Z3323,(R (R (R Z5775 u42 42) u50 50) u117 117)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z7622,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1818,Z3826,(R Z6762 u116 116)⟩,⟨⟨(R u65 Z849 65),(R Z7830 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2171,Z4392,(R Z6867 u116 116)⟩,⟨(R u71 Z1158 71),Z2619,(R (R (R Z4799 u12 12) u76 76) u91 91),Z7061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7075,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),(R Z2661 u116 116),(R (R (R Z4824 u12 12) u60 60) u76 76)⟩,⟨⟨Z269,Z7313,Z269,Z269⟩,Z1583,Z3353,(R (R Z5783 u42 42) u117 117)⟩,⟨⟨Z632,(R Z7643 u28 28),Z632,Z632⟩,Z1827,Z3868,Z6770⟩,⟨⟨(R u84 Z892 84),(R Z7849 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u43 Z2194 43),(R Z4456 u117 117),(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7152,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1227 84),Z2848,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u71 Z326 71),Z7417,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u94 Z1643 94),Z3427,(R u58 Z6073 58)⟩,⟨⟨(R u94 Z690 94),(R Z7728 u116 116),(R u94 Z690 94),(R u94 Z690 94)⟩,Z1919,(R (R (R Z3990 u12 12) u76 76) u91 91),Z6799⟩,⟨(R u84 Z998 84),Z2310,(R Z4694 u117 117),Z6925⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7195,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1431 84),(R u121 Z2956 121),(R (R (R (R Z4892 u12 12) u50 50) u60 60) u76 76)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z7484 u116 116),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,Z1740,Z3522,Z6722⟩,⟨⟨(R u71 Z740 71),(R Z7763 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u104 (R u71 Z2007 71) 104),(R (R (R Z4042 u12 12) u60 60) u76 76),(R Z6829 u28 28)⟩,⟨Z1046,Z2430,(R (R (R Z4745 u12 12) u50 50) u76 76),Z6975⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7268,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u126 (R u94 Z1535 94) 126),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5441 u60 60) u91 91)⟩,⟨⟨Z440,(R Z7594 u28 28),Z440,Z440⟩,Z1763,Z3719,Z6750⟩,⟨⟨(R Z806 u76 76),(R Z7801 u116 116),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u104 Z2078 104),(R (R Z4300 u26 26) u117 117),Z6852⟩,⟨(R u94 Z1119 94),(R (R Z2503 u110 110) u128 128),(R (R (R Z4787 u12 12) u26 26) u76 76),(R Z7034 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7105 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1175 71),Z2672,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z295,Z7336,Z295,Z295⟩,(R Z1600 u91 91),Z3372,(R (R Z5860 u50 50) u60 60)⟩,⟨⟨Z647,Z7654,Z647,Z647⟩,Z1834,Z3882,Z6779⟩,⟨(R u84 Z903 84),(R (R u43 (R Z2210 u41 41) 43) u59 59),(R Z4508 u60 60),Z6892⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7161 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1279 121),Z2860,(R (R (R Z4863 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z330 71),(R Z7450 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1657 u128 128),Z3446,(R u58 Z6457 58)⟩,⟨⟨Z705,(R (R Z7739 u28 28) u116 116),Z705,Z705⟩,Z1924,(R (R Z3998 u12 12) u76 76),(R Z6808 u28 28)⟩,⟨(R u84 Z1010 84),Z2336,(R Z4704 u60 60),Z6937⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7220,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1447,(R u121 Z2963 121),(R (R (R Z4901 u12 12) u60 60) u76 76)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z7510 u116 116),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1749,Z3589,Z6731⟩,⟨⟨(R u71 Z748 71),(R Z7774 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2018 71),Z4056,Z6835⟩,⟨(R Z1073 u117 117),(R Z2448 u107 107),(R (R Z4750 u12 12) u76 76),Z6986⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 (R u94 Z1542 94) 126),(R (R Z3259 u125 125) u128 128),(R Z5519 u60 60)⟩,⟨⟨(R Z488 u76 76),Z7608,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u43 Z1773 43),Z3763,(R Z6754 u28 28)⟩,⟨⟨(R Z810 u76 76),(R Z7815 u116 116),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u104 Z2082 104),(R Z4320 u91 91),Z6857⟩,⟨(R u7 Z1135 7),(R Z2556 u117 117),(R (R (R Z4792 u12 12) u26 26) u76 76),Z7046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7126 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1198,Z2735,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u7 Z317 7),Z7363,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1604 u91 91),Z3384,(R (R Z5869 u60 60) u117 117)⟩,⟨⟨Z652,(R Z7671 u116 116),Z652,Z652⟩,(R u104 Z1857 104),Z3947,Z6785⟩,⟨Z915,Z2280,(R (R Z4584 u42 42) u60 60),Z6902⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7173,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u94 Z1320 94),(R Z2875 u117 117),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R u7 Z335 7),Z7461,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1689 65),Z3472,Z6714⟩,⟨⟨(R u7 Z714 7),(R Z7744 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u104 Z1963 104),(R (R Z4018 u12 12) u76 76),Z6814⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2346 u110 110) u125 125),(R Z4724 u60 60),Z6950⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7250 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1474 94),(R u121 Z3055 121),(R Z5290 u60 60)⟩,⟨⟨(R u1 Z398 1),Z7549,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1755,Z3613,(R Z6738 u28 28)⟩,⟨⟨Z758,Z7781,Z758,Z758⟩,(R u71 Z2023 71),Z4204,(R Z6841 u28 28)⟩,⟨Z1077,(R Z2453 u107 107),(R (R (R Z4774 u12 12) u42 42) u76 76),Z7002⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7287,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u94 Z1547 94),Z3319,(R Z5642 u50 50)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z7616 u116 116),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R Z1815 u107 107),Z3806,Z6758⟩,⟨⟨(R u65 Z843 65),Z7827,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2128 121),(R (R Z4364 u60 60) u91 91),Z6863⟩,⟨(R u7 Z1145 7),(R (R Z2611 u118 118) u122 122),(R (R (R Z4796 u12 12) u26 26) u76 76),Z7056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u84 Z1215 84),Z2826,(R (R (R Z4845 u12 12) u76 76) u117 117)⟩,⟨⟨(R u71 Z321 71),Z7377,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3390,(R u58 Z5977 58)⟩,⟨⟨Z663,Z7708,Z663,Z663⟩,Z1873,(R (R Z3982 u12 12) u76 76),Z6793⟩,⟨(R Z940 u20 20),(R (R Z2290 u76 76) u107 107),Z4648,Z6919⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7184,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1328,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),Z7470,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1700 65),Z3503,Z6718⟩,⟨⟨(R u7 Z723 7),(R Z7751 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1993 7),(R (R (R Z4028 u12 12) u50 50) u76 76),Z6820⟩,⟨Z1032,(R u43 Z2407 43),(R (R Z4737 u12 12) u76 76),Z6964⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z7258,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u94 Z1481 94),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R u65 Z422 65),Z7571,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1759,Z3661,Z6745⟩,⟨⟨Z788,(R Z7796 u116 116),Z788,Z788⟩,(R u104 Z2072 104),(R Z4248 u60 60),(R (R Z6846 u28 28) u116 116)⟩,⟨Z1103,(R u104 Z2485 104),(R (R Z4783 u12 12) u76 76),(R Z7020 u116 116)⟩⟩,⟨⟨⟨Z263,Z7295,Z263,Z263⟩,Z1558,Z3326,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨⟨Z609,Z7627,Z609,Z609⟩,Z1820,Z3830,Z6764⟩,⟨⟨(R u65 Z851 65),(R Z7832 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2177,Z4404,Z6868⟩,⟨(R u71 Z1161 71),Z2620,(R (R (R Z4800 u12 12) u76 76) u91 91),Z7064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7080 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),(R Z2662 u116 116),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨Z270,Z7323,Z270,Z270⟩,Z1588,Z3355,(R (R Z5785 u42 42) u117 117)⟩,⟨⟨Z637,(R Z7646 u28 28),Z637,Z637⟩,Z1828,Z3875,Z6772⟩,⟨⟨(R u84 Z894 84),(R Z7851 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u43 Z2196 43),(R Z4464 u60 60),(R Z6881 u116 116)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7154,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1232,Z2856,(R (R (R Z4857 u12 12) u60 60) u76 76)⟩,⟨⟨(R u71 Z327 71),(R Z7444 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1644 94),Z3428,(R u58 Z6245 58)⟩,⟨⟨(R u94 Z692 94),(R Z7734 u28 28),(R u94 Z692 94),(R u94 Z692 94)⟩,(R Z1920 u117 117),(R (R (R Z3992 u12 12) u76 76) u91 91),Z6800⟩,⟨(R u84 Z999 84),(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z4696 u117 117),Z6926⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7199,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1435 84),(R u121 Z2957 121),(R (R (R Z4894 u12 12) u76 76) u117 117)⟩,⟨⟨(R u71 Z366 71),(R Z7486 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1743,Z3524,Z6724⟩,⟨⟨(R u71 Z742 71),(R (R Z7764 u28 28) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u104 (R u71 Z2010 71) 104),(R (R (R Z4044 u12 12) u60 60) u76 76),Z6830⟩,⟨Z1049,Z2431,(R (R Z4746 u12 12) u76 76),Z6976⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z7270 u116 116),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u126 (R u94 Z1536 94) 126),(R (R Z3235 u61 61) u64 64),(R (R Z5498 u50 50) u91 91)⟩,⟨⟨Z476,(R (R Z7595 u28 28) u116 116),Z476,Z476⟩,Z1764,Z3738,Z6751⟩,⟨⟨(R Z807 u76 76),Z7802,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u104 Z2079 104),(R (R Z4308 u26 26) u60 60),(R Z6854 u116 116)⟩,⟨(R Z1125 u118 118),(R u121 Z2535 121),(R (R (R Z4788 u12 12) u26 26) u76 76),Z7037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7108 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R (R Z4834 u12 12) u76 76) u117 117)⟩,⟨⟨Z296,Z7349,Z296,Z296⟩,(R Z1601 u91 91),Z3373,(R (R Z5864 u60 60) u117 117)⟩,⟨⟨Z649,Z7657,Z649,Z649⟩,Z1838,Z3885,Z6782⟩,⟨(R u84 Z904 84),Z2242,Z4510,Z6894⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7168 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),(R Z2872 u117 117),(R (R (R Z4865 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z331 71),(R (R Z7451 u28 28) u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1659,Z3469,(R u58 Z6601 58)⟩,⟨⟨(R u7 Z707 7),(R Z7740 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z4002 u12 12) u76 76),Z6809⟩,⟨(R u84 Z1013 84),(R (R Z2342 u110 110) u125 125),Z4708,Z6939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1461,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4903 u12 12) u60 60) u76 76)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z7513,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1750,Z3591,Z6732⟩,⟨⟨(R u71 Z749 71),Z7778,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2019 71),(R Z4116 u60 60),(R Z6837 u116 116)⟩,⟨(R Z1074 u117 117),(R Z2449 u107 107),(R (R (R Z4768 u12 12) u26 26) u76 76),(R Z6990 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7276 u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 (R u94 Z1544 94) 126),(R (R Z3260 u125 125) u128 128),(R (R Z5545 u42 42) u50 50)⟩,⟨⟨(R Z490 u76 76),Z7612,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1788,Z3795,Z6755⟩,⟨⟨(R u1 Z814 1),Z7819,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2115 121),(R Z4322 u91 91),Z6859⟩,⟨(R u7 Z1137 7),Z2596,(R (R (R (R Z4793 u12 12) u26 26) u50 50) u76 76),Z7050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7130 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1203 u20 20),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z4839 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z318 71),Z7366,(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1605 u91 91),Z3385,(R (R Z5871 u60 60) u117 117)⟩,⟨⟨Z653,Z7672,Z653,Z653⟩,Z1859,(R Z3966 u60 60),Z6786⟩,⟨Z928,Z2282,Z4624,(R Z6907 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7178 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1322,(R Z2877 u117 117),(R (R (R Z4881 u12 12) u60 60) u76 76)⟩,⟨⟨(R u7 Z336 7),Z7464,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1692 65),Z3489,Z6715⟩,⟨⟨(R u7 Z716 7),(R (R Z7746 u28 28) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1975 u110 110) u118 118),(R (R Z4020 u12 12) u76 76),Z6817⟩,⟨(R (R u84 Z1020 84) u116 116),Z2401,(R Z4732 u60 60),Z6952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7253 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1475 94),(R (R Z3069 u91 91) u107 107),(R (R Z5338 u26 26) u60 60)⟩,⟨⟨(R u65 Z415 65),(R Z7550 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1756,Z3614,Z6739⟩,⟨⟨Z774,Z7791,Z774,Z774⟩,(R u104 Z2064 104),Z4224,(R Z6842 u28 28)⟩,⟨Z1079,Z2454,(R (R Z4776 u12 12) u76 76),Z7016⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7288 u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1553,Z3321,(R Z5652 u60 60)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z7617,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R Z1816 u107 107),Z3823,Z6760⟩,⟨⟨(R u65 Z845 65),(R Z7828 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2164,(R Z4368 u91 91),Z6865⟩,⟨(R u7 Z1146 7),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R (R Z4797 u12 12) u26 26) u60 60) u76 76),(R Z7058 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7143 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1219 84),Z2827,(R (R (R Z4847 u12 12) u60 60) u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z7393 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1633 94),Z3422,(R u58 Z6001 58)⟩,⟨⟨(R u94 Z681 94),Z7714,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1879,(R (R Z3984 u12 12) u76 76),Z6794⟩,⟨(R u84 Z950 84),(R (R Z2292 u76 76) u107 107),Z4654,Z6920⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7186 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 Z1331 94),(R u104 Z2914 104),(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z342 7),Z7471,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1701 65),Z3505,Z6719⟩,⟨⟨(R u71 Z733 71),(R (R Z7752 u28 28) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1995 7),(R (R Z4030 u12 12) u76 76),Z6822⟩,⟨Z1038,(R u43 Z2412 43),(R (R Z4739 u12 12) u76 76),Z6965⟩⟩,⟨⟨⟨(R Z163 u12 12),Z7261,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1499 u125 125),(R (R Z3120 u122 122) u128 128),(R (R Z5425 u50 50) u91 91)⟩,⟨⟨(R u65 Z424 65),Z7577,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1760,Z3670,(R Z6746 u116 116)⟩,⟨⟨Z794,Z7797,Z794,Z794⟩,(R u104 Z2073 104),Z4252,Z6848⟩,⟨(R u94 Z1110 94),Z2487,(R (R (R (R Z4784 u12 12) u26 26) u76 76) u91 91),Z7024⟩⟩,⟨⟨⟨Z265,(R Z7297 u28 28),Z265,Z265⟩,Z1560,Z3341,(R (R Z5779 u42 42) u117 117)⟩,⟨⟨Z620,(R Z7628 u116 116),Z620,Z620⟩,Z1821,Z3854,Z6766⟩,⟨⟨(R u65 Z853 65),(R Z7838 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2183 u110 110) u122 122),(R Z4416 u60 60),Z6871⟩,⟨(R u71 Z1163 71),Z2623,(R (R (R Z4801 u12 12) u76 76) u91 91),(R Z7066 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14340 ok14340)
