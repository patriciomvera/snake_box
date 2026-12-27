import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274648551468) (lf 57349) (lf 57349)) (node (lf 12148056227) (lf 9150503889449974857772) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 125351439925334) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 6124994647185017716744) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 1008926169741606919) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299260428) (lf 1116991671688151092) (lf 26391299260428) (lf 26391299260428)) (node (lf 120410416455883) (lf 137997836943368) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175186156) (lf 828744804203675660) (lf 16175186156) (lf 16175186156))) (node (node (lf 1728659) (lf 954868679756480536) (lf 1728659) (lf 1728659)) (node (lf 16174686353) (lf 981890277923536960) (lf 16174686353) (lf 16174686353)) (node (lf 981901281160872082) (lf 1103473178908606496) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7919747166) (lf 891813892027105312) (lf 7919747166) (lf 7919747166))) (node (node (lf 12684894365) (lf 8855247889082935050268) (lf 12684894365) (lf 12684894365)) (node (lf 3959832618) (lf 8486457149184428113996) (lf 3959832618) (lf 3959832618)) (node (lf 53332690034775) (lf 1130514568956166192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 1071961172301643838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 1116994970222804999) (lf 1597573) (lf 1597573)) (node (lf 1324114368157466630) (lf 8486529189186280128556) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14295867525) (lf 1117012562409242714) (lf 14295867525) (lf 14295867525)) (node (lf 62129454227529) (lf 738665112659066888) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647185) (lf 1080989262411497483) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 8855473082258443518004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480269) (lf 137998105182220) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 1035940071326973976) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 8855473088855513284672) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 1103473179177041956) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 828755801064947750) (lf 3227913) (lf 3227913))) (node (node (lf 14966595743) (lf 8265096193911231774748) (lf 14966595743) (lf 14966595743)) (node (lf 12685058205) (lf 1008918473831350348) (lf 12685058205) (lf 12685058205)) (node (lf 122610177917086) (lf 16443179112) (lf 122610177917086) (lf 122610177917086)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 109960223342664) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 9150449850652492824628) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848774) (lf 1117019159479009382) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906480301) (lf 7453376393276635529224) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 1008892084880637976) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 8412670162993851039802) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1130507970007253012) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 101165002719252) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 136347495612440) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416606375) (lf 8855392028460266979400) (lf 12416606375) (lf 12416606375)) (node (lf 53332287332377) (lf 1130496976098770982) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 101166479114282) (lf 3195157) (lf 3195157))) (node (node (lf 87046201075363972919820304) (lf 9150593952646429409308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575583) (lf 116555346788436) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 134703462809670) (lf 6913040483) (lf 6913040483)) (lf 3252619))) (node (node (node (lf 1368199) (lf 1026937269984591879) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 8855355988668131672116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 1103478674856214536) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957436235982) (lf 6051198665889813790732) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456909) (lf 98961818288152) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1116994970223198266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298487312) (lf 1130496975025029142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905775325369) (lf 747680006884605974) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373277) (lf 1117019159478976536) (lf 14698373277) (lf 14698373277)) (node (lf 1107989973884518550) (lf 1008916274808094792) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136354476007636) (lf 1103478677137915946) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211559) (lf 999907981276201030) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 837764095804915756) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171377) (lf 9150621005030519259220) (lf 106115557171377) (lf 106115557171377)) (node (lf 6980149284) (lf 1103512765085892696) (lf 6980149284) (lf 6980149284)) (lf 125353386082328)))) (node (node (node (node (lf 548869) (lf 1008905281637974068) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 8412670155297269645356) (lf 12148121765) (lf 12148121765)) (node (lf 14295834819) (lf 1080990361923141718) (lf 14295834819) (lf 14295834819)) (node (lf 1108016365720846502) (lf 675614716265152520) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136398098442) (lf 1117012563415990362) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059301) (lf 8855419039062914973748) (lf 103915460059301) (lf 103915460059301)) (node (lf 113263389532354) (lf 1130484879725854732) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175169712) (lf 101164465651724) (lf 16175169712) (lf 16175169712))) (node (node (lf 46731190542357) (lf 105560230330392) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 1080969471202082880) (lf 3959857203) (lf 3959857203)) (node (lf 5704925204) (lf 1130500274231050272) (lf 5704925204) (lf 5704925204)) (node (lf 3162371) (lf 891800692518862880) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 9150422815860589019164) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325107) (lf 981896874993303628) (lf 12819325107) (lf 12819325107)) (node (lf 53332690001951) (lf 134701986414640) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 108858631127110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 900825483422728203) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 8855473077860397006892) (lf 1433767) (lf 1433767)) (node (lf 954875284611940484) (lf 1035951066711900256) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 13282196226605860044872) (lf 6494019600652427411464) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 385055) (lf 1080990361923141643) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 9150666023434607001652) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103464382010146836) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248530) (lf 1008922871206674456) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557179412) (lf 9150666030031676768320) (lf 3557179412) (lf 3557179412)) (node (lf 53332287348821) (lf 1103478676735262756) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 8855392004271011168284) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 1026932872340865100) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 1130514569895690302) (lf 53332287299617) (lf 53332287299617)) (lf 3342681))) (node (node (node (lf 11074117765) (lf 112159246434380) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275492) (lf 8043681235024925491252) (lf 101166882275492) (lf 101166882275492)) (node (lf 927851487757353094) (lf 1130480481410842632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584211051) (lf 891787499989942280) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957193) (lf 1116978477548142616) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1008908577555529786) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 134700107169812) (lf 53331750412361) (lf 53331750412361)) (node (lf 974951) (lf 891794097059708948) (lf 974951) (lf 974951))) (node (node (lf 48930482233367) (lf 119853881704472) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416508055) (lf 1026930672914841672) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769417) (lf 1103486373450989606) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 101166881570864) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454623) (lf 1035913683316555804) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 981901274113589332) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 138002265931850) (lf 7181459491) (lf 7181459491)) (lf 9060401163))) (node (node (node (lf 79791760533807327459983364) (lf 1117009264881107028) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95669055742114) (lf 8265096207105371308084) (lf 95669055742114) (lf 95669055742114)) (node (lf 468422745127460934) (lf 1103486371437723656) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 1080995317645164718) (lf 828743704692031500) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 792721505079361672) (lf 98963160465432) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11216124835161333661712) (lf 8265042170506912530496) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5839167571) (lf 138001058545686) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 972878684648833046) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 119857371906194) (lf 6641602571436743295004) (lf 119857371906194) (lf 119857371906194)) (node (lf 1581241) (lf 1026930673317609544) (lf 1581241) (lf 1581241)) (node (lf 1794139) (lf 1130512369530224682) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 118759604551760) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118384) (lf 1008926169741606998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (lf 136348502523928)))) (node (node (node (node (lf 548875) (lf 98963160465419) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 9150539918246993887276) (lf 15369412773) (lf 15369412773)) (node (lf 15369674947) (lf 8412724223781565628506) (lf 15369674947) (lf 15369674947)) (node (lf 9076870067985174806694) (lf 828750301493461000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 123154362876000) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 1008905279691817012) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 891789697402585100) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 981894675969933336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 9150566950839874437184) (lf 1482931) (lf 1482931)) (node (lf 14564368533) (lf 1130514567882424352) (lf 14564368533) (lf 14564368533)) (node (lf 3252619) (lf 8191327234213792120864) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 9150449837458353291292) (lf 4228128799) (lf 4228128799)) (node (lf 12953559227) (lf 1080976068271849548) (lf 12953559227) (lf 12953559227)) (node (lf 6376054863) (lf 134703463465030) (lf 6376054863) (lf 6376054863)) (node (lf 3195211) (lf 972888576092667978) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 9150666019036560490540) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964864132) (lf 1117015860944126048) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 60480320978986) (lf 792708308187611144) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187975) (lf 136347495776267) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 7822320309438543102010) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1103472078591655956) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 828755799856988180) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1080980466318344216) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8265060189303468556360) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1130507971080994852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 101166210678822) (lf 3326221) (lf 3326221))) (node (node (lf 35736342749213) (lf 1026906483659030556) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 9150621000632472748108) (lf 4362592287) (lf 4362592287)) (node (lf 53332220182560) (lf 134702925938750) (lf 53332220182560) (lf 53332220182560)) (lf 3342687))) (node (node (node (lf 1351813) (lf 112157300195339) (lf 1351813) (lf 1351813)) (node (lf 101166882259080) (lf 900818888634728500) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035941177349128326) (lf 1130485978969063432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 999873890375827464) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731785) (lf 954857684640038936) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 9150566947541339553850) (lf 16040583343) (lf 16040583343)) (node (lf 44535388905489) (lf 134700107366420) (lf 44535388905489) (lf 44535388905489)) (node (lf 2040055) (lf 828750302432985110) (lf 2040055) (lf 2040055))) (node (node (lf 48929945329673) (lf 1035951066443415576) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819161239) (lf 1117002666804428872) (lf 12819161239) (lf 12819161239)) (node (lf 103971162662587912732344344) (lf 1130514568285077542) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326231) (lf 7305766433879904206896) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454609) (lf 7527082324569524437036) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738289045536) (lf 8486511196778003169364) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (lf 105562176487448))) (node (node (node (lf 13490004101) (lf 123151745466379) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 8855392017465150701620) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 1103492968507588616) (lf 14564270217) (lf 14564270217)) (node (lf 62129856913457) (lf 666609716033650700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 954865381221548056) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 918839884214009920) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 134700241387542) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 891795194960723990) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 8855473093253559795784) (lf 136902151184565) (lf 136902151184565)) (node (lf 6308978762) (lf 134701583761450) (lf 6308978762) (lf 6308978762)) (node (lf 3309867) (lf 118759604682840) (lf 3309867) (lf 3309867))) (node (node (lf 15235113123) (lf 9150449846254446313516) (lf 15235113123) (lf 15235113123)) (node (lf 869298094524989600) (lf 1080983764853276758) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 65428391780423) (lf 7305541231908302716936) (lf 65428391780423) (lf 65428391780423)) (lf 1035913683047514123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1116987273641639980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674953) (lf 9150593986731289870426) (lf 15369674953) (lf 15369674953)) (node (lf 66528037642343) (lf 8191075019440519381000) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891648401540) (lf 1035953267681312868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 1026919678201331764) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167988748) (lf 1130500272888872972) (lf 5167988748) (lf 5167988748)) (node (lf 2023669) (lf 7969669061156398088212) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 1080973869248479256) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 8486529200181396406336) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 1130525562998865952) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 101166076461092) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 12953559221) (lf 8855419052257054507084) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708908190) (lf 16845832272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 1071978764487606352) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 109960223178824) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 8043645206227906461748) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 1080989262411546724) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177933) (lf 999900281473581064) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 774704900767711256) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 9150485882748046737466) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1103478675661520916) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 909828289731313684) (lf 2040053) (lf 2040053))) (node (node (lf 10256777027746147745798) (lf 125351037157400) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 954873077937373256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 134701181108260) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 891803992664358950) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 8265123215508996046876) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 981901273039814740) (lf 12953575611) (lf 12953575611)) (node (lf 15101313184) (lf 138001997496390) (lf 15101313184) (lf 15101313184)) (lf 3244399))) (node (node (node (lf 319495) (lf 1117004865827602443) (lf 319495) (lf 319495)) (node (lf 58826892337187) (lf 8265060178308352278580) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453641) (lf 1103473177297993736) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960495) (lf 999873891047030792) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436088337) (lf 1080958476085461016) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1035930175990972474) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 1103469879702585366) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528373178456) (lf 6272631657866327261206) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12550660253) (lf 1080989262411497496) (lf 12550660253) (lf 12550660253)) (node (lf 1107989974287270054) (lf 8855419050058031251528) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136903762026697) (lf 134701315325990) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277089) (lf 972881985465417790) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079184) (lf 8412526040109193527340) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 8486529211176512684116) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139264549) (lf 16845176912) (lf 57731139264549) (lf 57731139264549)) (lf 9060401176))) (node (node (node (lf 352267) (lf 131950455947350) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1026919677798563892) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 1103500665089097736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796400) (lf 8781316788803793485836) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1237139) (lf 1026922976333217816) (lf 1237139) (lf 1237139)) (node (lf 132504104607917) (lf 8265096213702441074752) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 134700241584150) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 82470352060438) (lf 1941693) (lf 1941693))) (node (node (lf 1946320908) (lf 7822230220953321111580) (lf 1946320908) (lf 1946320908)) (node (lf 34638576115755) (lf 9150666034429723279432) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070923) (lf 138001058758704) (lf 14967070923) (lf 14967070923)) (node (lf 3260721) (lf 130854232637544) (lf 3260721) (lf 3260721))) (node (node (lf 55528894341157) (lf 8855337969871575646252) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 123152416637014) (lf 1663171) (lf 1663171)) (node (lf 131407143526599) (lf 666607517010395144) (lf 131407143526599) (lf 131407143526599)) (lf 954857684640038923))))) (node (node (node (node (node (lf 90117) (lf 1116987273641295883) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 954857684774584364) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 1080989262411497558) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 828744803935240200) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 1008926172358901850) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8265123228703135580212) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1103512759717183496) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990128) (lf 8191075021639542636556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1220629) (lf 105558888153112) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 1008911876090413120) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 1130494776672829472) (lf 1744981) (lf 1744981)) (node (lf 7919747134) (lf 972878685319921696) (lf 7919747134) (lf 7919747134))) (node (node (lf 10537312397) (lf 9150395794262824747036) (lf 10537312397) (lf 10537312397)) (node (lf 105016045559979) (lf 954875278302806092) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338139) (lf 134701986218032) (lf 6510338139) (lf 6510338139)) (node (lf 3162439) (lf 909835983359918150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 1116994971229945914) (lf 1204359) (lf 1204359)) (node (lf 1324114368627269638) (lf 1026915280154820652) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15369609349) (lf 9150666044325327929434) (lf 15369609349) (lf 15369609349)) (node (lf 66527500738633) (lf 828753600028393480) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 1117018059967332363) (lf 253963) (lf 253963)) (node (lf 8707709976289488486540) (lf 9150620987438333214772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756131049612) (lf 134699570495500) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056439) (lf 8191075026037589147668) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 1117004865827602456) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 9150620994035402981440) (lf 1482805) (lf 1482805)) (node (lf 4353854988144777773126) (lf 1130494776941264932) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681))) (node (node (lf 1302679) (lf 8412670146501176623132) (lf 1302679) (lf 1302679)) (node (lf 12684992669) (lf 8855446073854818779212) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297)) (lf 3178841))) (node (node (node (lf 11074084997) (lf 1117002666804314119) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 7527172400960118521908) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 9150666050922397696102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994217999302828) (lf 891787498379329544) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695919) (lf 1026906483658555416) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8855392020763685584954) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1103490770289606676) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 1071957876316946452) (lf 991351) (lf 991351))) (node (node (lf 13745439023113) (lf 1008926169741606936) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819308711) (lf 9150539933640156676168) (lf 12819308711) (lf 12819308711)) (node (lf 66526426865737) (lf 1130500274633703462) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 1071957877793341482) (lf 3227925) (lf 3227925))) (node (node (lf 87046201075363972919787536) (lf 8486529180390187106332) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325103) (lf 1080980466318360660) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 138001997692998) (lf 7181475939) (lf 7181475939)) (lf 3187075))) (node (node (node (lf 1630343) (lf 1026937269984591883) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 9150503893848021368884) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 1130500272620437512) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957436235950) (lf 6124985642184786214924) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10805715081) (lf 1008905279020367896) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 9150666026733141884986) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298454544) (lf 1103478675795738646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905708437720) (lf 7969741119849947774998) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14698373279) (lf 131948912394264) (lf 14698373279) (lf 14698373279)) (node (lf 12953526453) (lf 8855446071655795523656) (lf 12953526453) (lf 12953526453)) (node (lf 136354006204616) (lf 1130500274902138922) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 108864000032838) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 9150422824656682041388) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 1080980466318524500) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789605) (lf 134705073422430) (lf 15369789605) (lf 15369789605)) (lf 126452897726488)))) (node (node (node (node (lf 286727) (lf 1026919677798285323) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 8486457131592242069548) (lf 11611185285) (lf 11611185285)) (node (lf 15369576643) (lf 1117019159478976598) (lf 15369576643) (lf 15369576643)) (node (lf 1071983720075411622) (lf 7969669054559328321544) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017453136196747268) (lf 1117012562409111563) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 9150566944242804670516) (lf 95119232770189) (lf 95119232770189)) (node (lf 119860593524939) (lf 1130491476795719692) (lf 119860593524939) (lf 119860593524939)) (node (lf 974947) (lf 972878683977744396) (lf 974947) (lf 974947))) (node (node (lf 29138736029701) (lf 1116998268757737496) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187619) (lf 1116998268757917760) (lf 3557187619) (lf 3557187619)) (node (lf 5906276372) (lf 134702523744288) (lf 5906276372) (lf 5906276372)) (node (lf 3187075) (lf 8191246169420499304480) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413179532) (lf 7379562406379015110684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325099) (lf 1008918473160179788) (lf 12819325099) (lf 12819325099)) (node (lf 6510338127) (lf 138000521297968) (lf 6510338127) (lf 6510338127)) (node (lf 3293511) (lf 972886378143219782) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 105562176667712) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 9150620983040286703660) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649868420) (lf 8855473106447699329120) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61030076604459) (lf 7305676339897124077576) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 1117019160485757030) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8043645209526441345082) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1130485979774369812) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 828752501322055700) (lf 2056419) (lf 2056419))) (node (node (lf 954862087049461892) (lf 1026937269984591896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140413874196) (lf 7822338331533634011208) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106603593) (lf 1130500274499485732) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 101166210482214) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 9150539909450900865052) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 8855464088253328293964) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332622901328) (lf 134702925742142) (lf 53332622901328) (lf 53332622901328)) (lf 3244383))) (node (node (node (lf 1155205) (lf 981896878013235276) (lf 1155205) (lf 1155205)) (node (lf 96768164659336) (lf 8265042163909842763828) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486430125394151096454) (lf 1103463281693196296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 8781541966586139164680) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 810742494416699416) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1026922976333447226) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 137998642053140) (lf 62127843434569) (lf 62127843434569)) (node (lf 974935) (lf 7969903248337021779988) (lf 974935) (lf 974935))) (node (node (lf 48929945346057) (lf 1080983764853276696) (lf 48929945346057) (lf 48929945346057)) (node (lf 16577405095) (lf 1035937872303800392) (lf 16577405095) (lf 16577405095)) (node (lf 53332287234073) (lf 1130507971215212582) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227927) (lf 972878686393663536) (lf 3227927) (lf 3227927))) (node (node (lf 106113677893777) (lf 9150620974244193681436) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 8855419056655101018196) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (lf 94567060045848))) (node (node (node (lf 9740205138888510980100) (lf 1117009263874179083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102266259734699) (lf 8412670159695316156468) (lf 102266259734699) (lf 102266259734699)) (node (lf 14564270279) (lf 1130507969201946632) (lf 14564270279) (lf 14564270279)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 1080962874132037656) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8486403099391829803072) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 1130507970141470742) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 999900282413105174) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 119859250970780) (lf 7084324429206577840156) (lf 119859250970780) (lf 119859250970780)) (node (lf 16711688377) (lf 8855464086054305038408) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905995) (lf 1130514568553513002) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 12348883024) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118368) (lf 1026940568519524438) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 6051162634893771505672) (lf 61029942616135) (lf 61029942616135)) (lf 136347495104523)))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1008900880974135340) (lf 15369281669) (lf 15369281669)) (node (lf 14295867593) (lf 8486511200076538052698) (lf 14295867593) (lf 14295867593)) (node (lf 62129454243941) (lf 7305631303900850290696) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552966797) (lf 1080987064931844192) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 8855446060660679245876) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 1103475376589717516) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 891789699013197836) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1008916274136809496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 8486511185782886891584) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109332) (lf 134700912476192) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 7822320292945868685340) (lf 6375612447) (lf 6375612447)) (node (lf 12685107381) (lf 1117004865827684428) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 134703731900490) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 999917870841004112) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 1116998268757737483) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 837768493851426868) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 60480320782378) (lf 891813890416492552) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1302673) (lf 1117024657037197319) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 8265042167208377647162) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1103473178103300116) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 828759098391920660) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1117009263874179096) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 918844282260521032) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 1103490771363348516) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 85769021210652) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341807) (lf 1080976068272013388) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179297) (lf 1130534361105285182) (lf 123710025179297) (lf 123710025179297)) (lf 3228009))) (node (node (node (lf 1105927) (lf 1080976068271767563) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9150485879449511854132) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1103469878763061256) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 74773770665992) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473609) (lf 94563771711512) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 9150593969139103825978) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 137998642249748) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 7969714098252183502870) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233353) (lf 1080987063388209176) (lf 48930482233353) (lf 48930482233353)) (node (lf 16577454247) (lf 8265123239698251857992) (lf 16577454247) (lf 16577454247)) (node (lf 103972048137830297584074776) (lf 134701315129382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178785) (lf 891809488611885104) (lf 3178785) (lf 3178785))) (node (node (lf 864779649745649808) (lf 7822230229749414133804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738289045536) (lf 1008922871877861460) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007331) (lf 138003205521488) (lf 15504007331) (lf 15504007331)) (lf 109960223064088))) (node (node (node (lf 13490069641) (lf 125353386082390) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303624) (lf 1130514566271811592) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856716849) (lf 7969660049559096819724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220755) (lf 102260353220632) (lf 1220755) (lf 1220755)) (node (lf 12953460909) (lf 9150503900445091135552) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 137998776270870) (lf 5839151171) (lf 5839151171)) (node (lf 2056381) (lf 7969885235038023893014) (lf 2056381) (lf 2056381))) (node (node (lf 18143888187405) (lf 8486276978811053899804) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 9150620998433449492552) (lf 16711622837) (lf 16711622837)) (node (lf 6107578442) (lf 138000118644778) (lf 6107578442) (lf 6107578442)) (node (lf 3178801) (lf 1071975470918910040) (lf 3178801) (lf 3178801))) (node (node (lf 8338730055520019054755) (lf 900814489246040108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1117012562409111638) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 630578721601978376) (lf 61029808136231) (lf 61029808136231)) (lf 1116978477548142599)))) (node (node (node (node (lf 1106053) (lf 900822189115768890) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 14295834757) (lf 9150612001129799385178) (lf 14295834757) (lf 14295834757)) (node (lf 62129454243913) (lf 720650714149552136) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918828892453732493) (lf 1035953265466703883) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130303739076749) (lf 8855464075059188760628) (lf 130303739076749) (lf 130303739076749)) (node (lf 5369339916) (lf 138001058463756) (lf 5369339916) (lf 5369339916)) (node (lf 2056437) (lf 8191029990041315360788) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283283) (lf 1117002666804314136) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466531) (lf 1026926275271098432) (lf 1466531) (lf 1466531)) (node (lf 52232641470487) (lf 134700912672800) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 1071957877390688292) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 8412634117704157593628) (lf 1319071) (lf 1319071)) (node (lf 12953559213) (lf 9150566957436944203852) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373598) (lf 134704671424600) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244369) (lf 130849266532432) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 981894678989979720) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8265006135112823734324) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 1117018059967381604) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177901) (lf 101164197412872) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 900805692213133336) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 9150503897146556252218) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1130500273425743892) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 101165002522644) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044682629126) (lf 126450683002904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 8043735289215570313288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 137999715991588) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 828759099868315690) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 8855419025868775440412) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405487) (lf 1008922871206690900) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958062240) (lf 1103500669249847366) (lf 123709958062240) (lf 123709958062240)) (lf 3285391))) (node (node (node (lf 581639) (lf 116557292945492) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 8412634130898297126964) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 110620845065368920025317422) (lf 1071931485487693832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 1116987273641295896) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 8855473085556978401338) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 1130491477466808342) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121139304) (lf 6493992586751244533782) (lf 8121139304) (lf 8121139304))) (node (node (lf 14698143901) (lf 1117018059967332376) (lf 14698143901) (lf 14698143901)) (node (lf 1107989974287270038) (lf 9150566955237920948296) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136904298930377) (lf 137999850209318) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326241) (lf 104465953521726) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453062800) (lf 810742498040643628) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389105) (lf 8855464092651374805076) (lf 106115691389105) (lf 106115691389105)) (node (lf 6980149346) (lf 134706147213392) (lf 6980149346) (lf 6980149346)) (lf 123151744958471))) (node (node (node (lf 614411) (lf 136347495612423) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 1035926877187522612) (lf 26391299309604) (lf 26391299309604)) (node (lf 99740291179273090748661770) (lf 1130522262853320712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129789599792) (lf 6051207673089068548108) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12013723795) (lf 1035930175722176536) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8412670166292385923136) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 137998776467478) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968316) (lf 8191327228716233981974) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 17594132365324) (lf 8043591149838238384156) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 8043735291414593568844) (lf 34088820293674) (lf 34088820293674)) (node (lf 14698569931) (lf 1130507971886301232) (lf 14698569931) (lf 14698569931)) (node (lf 3309873) (lf 891817185193279550) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275589) (lf 9150485875051465343020) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728707) (lf 1080987063388209238) (lf 1728707) (lf 1728707)) (node (lf 131407143526567) (lf 7969660047360073564168) (lf 131407143526567) (lf 131407143526567)) (lf 1035922479140667399))))) (node (node (node (node (node (lf 155653) (lf 954862086109429812) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 8043735273822407524396) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7305586267904576503816) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 1035947767908483083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8412697181293080428596) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439491) (lf 1130534357481406472) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507124990128) (lf 828753600296828940) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004465171) (lf 1008911876090232856) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855301943827497320592) (lf 1026926274868330560) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5906276434) (lf 1130496975696117792) (lf 5906276434) (lf 5906276434)) (node (lf 7919616062) (lf 999900283084193824) (lf 7919616062) (lf 7919616062))) (node (node (lf 12684861589) (lf 8043618171436002656284) (lf 12684861589) (lf 12684861589)) (node (lf 12685107379) (lf 8855392030659290234956) (lf 12685107379) (lf 12685107379)) (node (lf 53332690001999) (lf 138000521101360) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 972886377069412422) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 1116994970222805003) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 9150611975841031946284) (lf 1368227) (lf 1368227)) (node (lf 15369674885) (lf 1026943867457142880) (lf 15369674885) (lf 15369674885)) (node (lf 66528037642313) (lf 7305658325498614562824) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385035) (lf 126450951569419) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 1080962874132480052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 137998105378828) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 720657311219318804) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 116554004594712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140480991253) (lf 1080969471202246720) (lf 29140480991253) (lf 29140480991253)) (node (lf 4353854988144777773078) (lf 1103475378200330276) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 1564831) (lf 8486457122796149047324) (lf 1564831) (lf 1564831)) (node (lf 7084401006900703232156) (lf 9150593979034708475980) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690018385) (lf 138004682702958) (lf 53332690018385) (lf 53332690018385)) (lf 3227993))) (node (node (node (lf 1122437) (lf 1117002667811340360) (lf 1122437) (lf 1122437)) (node (lf 12416589961) (lf 7822320306140008218676) (lf 12416589961) (lf 12416589961)) (node (lf 127007083520195) (lf 1117024657037197418) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318982) (lf 85769020735512) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 9150539925943575281722) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130512368053829652) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 891794095449096212) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 1026940568519524376) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819308695) (lf 981894675970048072) (lf 12819308695) (lf 12819308695)) (node (lf 48933972287513) (lf 134702523793446) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326229) (lf 891806190077001770) (lf 3326229) (lf 3326229))) (node (node (lf 106113677910173) (lf 1026906484061798428) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1117009263874195540) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 1103512763877933126) (lf 7181492323) (lf 7181492323)) (lf 3219847))) (node (node (node (lf 1122313) (lf 1035944469373550603) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 954862082821095476) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874249) (lf 134702523547656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317645164718) (lf 6272559594774731063308) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 1026919677798285336) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 900825484362317888) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461164236816) (lf 1130500273559961622) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905708437688) (lf 6494019608349008805910) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698373267) (lf 136347495776280) (lf 14698373267) (lf 14698373267)) (node (lf 1515701) (lf 9150593976835685220424) (lf 1515701) (lf 1515701)) (node (lf 136354476007624) (lf 138001058709546) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260711) (lf 1071965575314260038) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 7379562415175108132908) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 1117009263874359380) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 1130534363252768862) (lf 15906676901) (lf 15906676901)) (lf 126450682494987)))) (node (node (node (node (lf 155659) (lf 1035926877187244043) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 954857686116761644) (lf 15369347237) (lf 15369347237)) (node (lf 14295867587) (lf 136347495776342) (lf 14295867587) (lf 14295867587)) (node (lf 1108012517094375590) (lf 8191029983444245594120) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293082253) (lf 1035951068658057312) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 8412724202890844700724) (lf 130303739125925) (lf 130303739125925)) (node (lf 119860459299010) (lf 1103472078054785036) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 101164465848332) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 954873077803057176) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 981890278997311552) (lf 3557187603) (lf 3557187603)) (node (lf 14564368595) (lf 138001058627616) (lf 14564368595) (lf 14564368595)) (node (lf 3195139) (lf 891800694129475616) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 8043645193033766928412) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 1026932871938097228) (lf 12550824107) (lf 12550824107)) (node (lf 6510338079) (lf 1130534360165761072) (lf 6510338079) (lf 6510338079)) (node (lf 3342663) (lf 999907975907491910) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 1035933474257109003) (lf 1597603) (lf 1597603)) (node (lf 1892519) (lf 1080958476085968940) (lf 1892519) (lf 1892519)) (node (lf 1026937276696379524) (lf 9150621011627589025888) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 58830516477995) (lf 765686710423339016) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647215) (lf 1117019159478976523) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 864793390150582330) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1103469879568367636) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 828753600833699860) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 1035944469373550616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557064724) (lf 918844280918343752) (lf 3557064724) (lf 3557064724)) (node (lf 66526426882133) (lf 134702523777060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 972878685722574886) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 981870486714236956) (lf 14966841503) (lf 14966841503)) (node (lf 4362592315) (lf 9150611993433217990732) (lf 4362592315) (lf 4362592315)) (node (lf 53332622901280) (lf 138001460625470) (lf 53332622901280) (lf 53332622901280)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 1008918475777507404) (lf 11074183301) (lf 11074183301)) (node (lf 101166211170440) (lf 8412616116499787612212) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035937878814244998) (lf 1130484879457419272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211047) (lf 909801898499457032) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 837764092583575576) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1080966172667199546) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 1103500665894404116) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 81370840432660) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 1117012562409111576) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819259559) (lf 109958277021768) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769369) (lf 1103490771497566246) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 101166881767472) (lf 3277079) (lf 3277079))) (node (node (lf 123705863938193) (lf 1116978477548781596) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362584112) (lf 9150566961834990714964) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 134703731245130) (lf 15369789635) (lf 15369789635)) (lf 98965106622488))) (node (node (node (lf 9740205143287027277830) (lf 119855827861590) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102266125508770) (lf 8486457135990288580660) (lf 102266125508770) (lf 102266125508770)) (node (lf 13490512009) (lf 1103490769484300296) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1116991671687872536) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 9150485886046581620800) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 1130512368188047382) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 101165136936982) (lf 2056411) (lf 2056411))) (node (node (lf 119859250954386) (lf 7527046286976412385308) (lf 119859250954386) (lf 119859250954386)) (node (lf 2039993) (lf 9150611991234194735176) (lf 2039993) (lf 2039993)) (node (lf 51683154083914) (lf 138000118448170) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195179) (lf 130854232637520) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 8486367059599694495788) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 1035947767908483158) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 6272523563778688778248) (lf 61029942616103) (lf 61029942616103)) (lf 954848891969896476)))) (node (node (node (node (lf 548883) (lf 1116991671687872519) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1035922479141011500) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609417) (lf 1008926170412744794) (lf 15369609417) (lf 15369609417)) (node (lf 66527500755045) (lf 720650712538939400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523460) (lf 1117015861950873696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915728511117) (lf 9150593965840568942644) (lf 103915728511117) (lf 103915728511117)) (node (lf 5369339978) (lf 1130496974353940492) (lf 5369339978) (lf 5369339978)) (node (lf 679987) (lf 828744804740546580) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 1026930672914726936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 1008911876761583680) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 137999447359520) (lf 52232775721031) (lf 52232775721031)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 8265042150715703230492) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 8265123241897275113548) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 138002266783818) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342667) (lf 118754235842640) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 918844284206678088) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 9150422829054728552500) (lf 12416508069) (lf 12416508069)) (node (lf 47834058006599) (lf 8855473108646722584676) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830449360938) (lf 101164197216264) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433745) (lf 1117024658043895920) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 8412616119798322495546) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 119852807929880) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9002857885867424759972) (lf 8855355999663247949896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1130514568150859812) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 855775194034716710) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 1080949679992782876) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341791) (lf 1117004865827848268) (lf 4228341791) (lf 4228341791)) (node (lf 15101313240) (lf 1130514570432561222) (lf 15101313240) (lf 15101313240)) (lf 3309929))) (node (node (node (lf 73735) (lf 1117004865827602439) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 7822338320538517733428) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852103) (lf 1130491476527284232) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 8191327221019652587528) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957257) (lf 1008900880973791256) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622125) (lf 1026922976736215098) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 1103512760522489876) (lf 53331750395921) (lf 53331750395921)) (node (lf 2039929) (lf 8191075027137100775446) (lf 2039929) (lf 2039929))) (node (node (lf 396334361072549908) (lf 1117015860944044056) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 16577454231) (lf 8412697192288196706376) (lf 16577454231) (lf 16577454231)) (node (lf 123709622493385) (lf 137999850012710) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211553) (lf 891809490222497840) (lf 3211553) (lf 3211553))) (node (node (lf 1008894837821505680) (lf 8043591158634331406380) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362469408) (lf 8855446078252865290324) (lf 4362469408) (lf 4362469408)) (node (lf 1035953273856082082) (lf 138003608223824) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 112159246352408))) (node (node (node (lf 900799099506311300) (lf 126452897726550) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 981883680853770292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 134699301863432) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 8191020978444014092300) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 981886979388424216) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 954868679890862144) (lf 16174686381) (lf 16174686381)) (node (lf 5839151123) (lf 1103500666028621846) (lf 5839151123) (lf 5839151123)) (node (lf 2007277) (lf 891795196571336726) (lf 2007277) (lf 2007277))) (node (node (lf 2147721236) (lf 774704904928591900) (lf 2147721236) (lf 2147721236)) (node (lf 16711688377) (lf 1080973869248757832) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1130534359763107882) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 122058139566174) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 8043681230626878980140) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1026943867054456918) (lf 5033746499) (lf 5033746499)) (node (lf 4353927054535982596166) (lf 828743704423596040) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204357) (lf 102263641784378) (lf 1204357) (lf 1204357)) (node (lf 1324083581831888902) (lf 1008900881645305900) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15369576581) (lf 9150621008329054142554) (lf 15369576581) (lf 15369576581)) (node (lf 66527500755017) (lf 6272631650169745866760) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828892453707908) (lf 125351439925259) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6936768500368374268044) (lf 9150611980239078457396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906480331) (lf 1130507969470382092) (lf 15906480331) (lf 15906480331)) (node (lf 2007267) (lf 675621314945531924) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 954875276826345496) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466515) (lf 9150611986836148224064) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 137999447556128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 891802891542118436) (lf 3178761) (lf 3178761))) (node (node (lf 10805829783) (lf 9150503880653881835548) (lf 10805829783) (lf 10805829783)) (node (lf 12953559197) (lf 8412724216084984234060) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 138003206307928) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260753) (lf 1071975465952804952) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 1008916276754251848) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 8412580087702768582708) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 9150666049822886068324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 1071957875511640072) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 918820090991050776) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 954865381355978810) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 134702523645972) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 972878684514615316) (lf 2007253) (lf 2007253))) (node (node (lf 10671546515) (lf 7114244120) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 8265096218100487585864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 1103512761596231716) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 7305703380186586021930) (lf 3326223) (lf 3326223))) (node (node (lf 87045020344130017658339344) (lf 9150566931048665137180) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405471) (lf 1026937269984608340) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101264032) (lf 1130522267014070342) (lf 15101264032) (lf 15101264032)) (lf 3309935))) (node (node (node (lf 1122439) (lf 981901276059746388) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 8486421107193269551156) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964745) (lf 1103475376321282056) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192058063) (lf 5534689831825006821388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 900818886352863256) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 9150620990736868098106) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 1103473178237517846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121139288) (lf 828753600967917590) (lf 8121139288) (lf 8121139288))) (node (node (lf 12550643859) (lf 126450951569432) (lf 12550643859) (lf 12550643859)) (node (lf 1107986675349635222) (lf 8412724213885960978504) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117015867454554312) (lf 1103512761730449446) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227941) (lf 108863999836230) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 9150611997831264501844) (lf 106115691389089) (lf 106115691389089)) (node (lf 57181383442468) (lf 138004682096720) (lf 57181383442468) (lf 57181383442468)) (lf 123154362794008))) (node (node (node (lf 1155085) (lf 136348502523990) (lf 1155085) (lf 1155085)) (node (lf 26391299309580) (lf 98963160743988) (lf 26391299309580) (lf 26391299309580)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129386946608) (lf 6272568601973985820684) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14161207443) (lf 1080966172666970136) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 954868681233039424) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 1130534358420930582) (lf 14698569923) (lf 14698569923)) (node (lf 7986733119) (lf 828753601639006240) (lf 7986733119) (lf 7986733119))) (node (node (lf 10805813397) (lf 8412526031313100505116) (lf 10805813397) (lf 10805813397)) (node (lf 4161232946) (lf 8265096220299510841420) (lf 4161232946) (lf 4161232946)) (node (lf 1126021967331868874) (lf 1103490772168654896) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326257) (lf 891817186803892286) (lf 3326257) (lf 3326257))) (node (node (lf 10773132750418740527108) (lf 918828887755554860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1859779) (lf 1117015860944044118) (lf 1859779) (lf 1859779)) (node (lf 127008828350631) (lf 8191020976244990836744) (lf 127008828350631) (lf 127008828350631)) (lf 94565113888779))))) (node (node (node (node (node (lf 286725) (lf 98965106901044) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 8265096202707324796972) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 126450951569494) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 7453160220494521352200) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017446539126980612) (lf 1117012562409111559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 981883681927544884) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300482) (lf 1103463281961631756) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175186096) (lf 828755799320117260) (lf 16175186096) (lf 16175186096))) (node (node (lf 29139004497941) (lf 1026926274868150296) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 105560230510656) (lf 1466419) (lf 1466419)) (node (lf 48384216547348) (lf 1103478676466827296) (lf 48384216547348) (lf 48384216547348)) (node (lf 7382745150) (lf 101165808025632) (lf 7382745150) (lf 7382745150))) (node (node (lf 88521223348365) (lf 8412553052910864777244) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 9150539935839179931724) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338135) (lf 1130525564072607792) (lf 6510338135) (lf 6510338135)) (node (lf 3227975) (lf 999907975236288582) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 900825487650652224) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1035922479409578028) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964864194) (lf 9150612004428334268512) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 13282160193960349040712) (lf 747672311913824264) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 647179) (lf 1080990363466727526) (lf 647179) (lf 647179)) (node (lf 8707709976289488437388) (lf 1116991671688314932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 1130534357749841932) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 6272631656766815633428) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 981901273039798296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557179428) (lf 1116998268758081600) (lf 3557179428) (lf 3557179428)) (node (lf 1777753) (lf 1130496975964553252) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 891813892429758502) (lf 3326217) (lf 3326217))) (node (node (lf 1826975) (lf 954848890023739420) (lf 1826975) (lf 1826975)) (node (lf 1564735) (lf 8486529206778466173004) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1130512370872401982) (lf 53332689952801) (lf 53332689952801)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 954875280248963148) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 900818887292551220) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007486189767) (lf 1103458883646619656) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929895) (lf 8191246156226359771144) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 1080949679992307736) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 981886979388653626) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 1130514567077117972) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 8191246162823429537812) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 1035947767908483096) (lf 18143619768329) (lf 18143619768329)) (node (lf 16577454265) (lf 1008916274136924232) (lf 16577454265) (lf 16577454265)) (node (lf 66526426865689) (lf 138001058676774) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 891806191687614506) (lf 3162391) (lf 3162391))) (node (node (lf 123705863954589) (lf 9150611967044938924060) (lf 123705863954589) (lf 123705863954589)) (node (lf 864796144299262110) (lf 8265123246295321624660) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459523) (lf 1130534361642156102) (lf 7181459523) (lf 7181459523)) (lf 9059893259))) (node (node (node (lf 9739988966106397196292) (lf 116557293109332) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 8043735278220454035508) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333745161) (lf 138001058430984) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957436039342) (lf 6493920523659648335884) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879587985) (lf 1035926877187244056) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 8043681241621995257920) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 134702523662358) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 891813891356016662) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102265185861778) (lf 1117024657037197336) (lf 102265185861778) (lf 102265185861778)) (node (lf 16711622837) (lf 8486529204579442917448) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554312) (lf 1130507971483648042) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309863) (lf 972888582535184458) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 7527136367765052981292) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 9150666041026793046100) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 134706147213416) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 131950455947288)))) (node (node (node (node (lf 286731) (lf 98965107064884) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 8855392013067104190508) (lf 12148056197) (lf 12148056197)) (node (lf 15369609411) (lf 1117024657037197398) (lf 15369609411) (lf 15369609411)) (node (lf 1108016365720617126) (lf 675614717875765256) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552868493) (lf 1035951066443415563) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 8486511179185817124916) (lf 130303739125901) (lf 130303739125901)) (node (lf 119860593516738) (lf 1103473177566429196) (lf 119860593516738) (lf 119860593516738)) (node (lf 974899) (lf 1071957875780075532) (lf 974899) (lf 974899))) (node (node (lf 29139004465157) (lf 109956934729752) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959840787) (lf 8855419045659984740416) (lf 3959840787) (lf 3959840787)) (node (lf 14295916693) (lf 1130507970812559392) (lf 14295916693) (lf 14295916693)) (node (lf 3219847) (lf 972865486348484640) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 8412580074508629049372) (lf 2214846487) (lf 2214846487)) (node (lf 9224227824150620029098) (lf 112157300277324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087639) (lf 138001461477438) (lf 6376087639) (lf 6376087639)) (node (lf 3162443) (lf 1071965570348154950) (lf 3162443) (lf 3162443)))) (node (node (node (lf 873787397950718084) (lf 1116998268757737479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 1116987273641803820) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964814980) (lf 1080987063388291168) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 60480320979018) (lf 7305703361494888349704) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81605370723245044590002182) (lf 136348502524010) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 9150449853951027707962) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130491477332590612) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 6494019607249497178132) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519248516) (lf 116555346771992) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99517816152213) (lf 8043699260418551283784) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 1103486373316771876) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 999900283486847014) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1008892084881113116) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 8855473095452583051340) (lf 4362592303) (lf 4362592303)) (node (lf 53332622835744) (lf 1130525565012131902) (lf 53332622835744) (lf 53332622835744)) (lf 3318163))) (node (node (node (lf 1220741) (lf 1026932871938015243) (lf 1220741) (lf 1220741)) (node (lf 101166882275464) (lf 8486403092794760036404) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177416278150) (lf 1103464381204840456) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856897071) (lf 972852292208951304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957261) (lf 918828887084204056) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 1116994970223034426) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 1130525562193559572) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 8191327227616722354196) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233365) (lf 1026943867054456856) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819259543) (lf 1080973869248593992) (lf 12819259543) (lf 12819259543)) (node (lf 66526426767385) (lf 1130512369261789222) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 1071957878195994672) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454621) (lf 9150666010240467468316) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362584096) (lf 8412724220483030745172) (lf 4362584096) (lf 4362584096)) (node (lf 15369789603) (lf 138002266128458) (lf 15369789603) (lf 15369789603)) (lf 102263641554968))) (node (node (node (lf 9731907717) (lf 123154362794070) (lf 9731907717) (lf 9731907717)) (node (lf 102266259726498) (lf 954862084163272756) (lf 102266259726498) (lf 102266259726498)) (node (lf 119310502125705) (lf 1130512367248523272) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856913489) (lf 7453151215494289850380) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422740499) (lf 918836583665713176) (lf 3422740499) (lf 3422740499)) (node (lf 16174686383) (lf 7822338327135587500096) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 1130514567211335702) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 7453376400973216923670) (lf 2056379) (lf 2056379))) (node (node (lf 119859250970770) (lf 7822194192156302082076) (lf 119859250970770) (lf 119859250970770)) (node (lf 12953526453) (lf 1035937872572366920) (lf 12953526453) (lf 12953526453)) (node (lf 6308978770) (lf 1130525563669954602) (lf 6308978770) (lf 6308978770)) (node (lf 3244331) (lf 999917876880851032) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 864785693569187884) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 119853881704534) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 6493884492663606050824) (lf 57731273252903) (lf 57731273252903)) (lf 85770967367708)))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 94565114232876) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758963845) (lf 8855446081551400173658) (lf 13758963845) (lf 13758963845)) (node (lf 57731273498697) (lf 7969714090555602108424) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918820095555379332) (lf 1117015860944044043) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130304007577741) (lf 8486529193584326639668) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633099788) (lf 1103478675124649996) (lf 43985633099788) (lf 43985633099788)) (node (lf 64877763379250) (lf 7453160227091591118868) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 99516339626131) (lf 1035937872303685656) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 9150593972437638709312) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1103500666699710496) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 972878685588357156) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 8412616103305648078876) (lf 6375596055) (lf 6375596055)) (node (lf 12685107357) (lf 981896876067078220) (lf 12685107357) (lf 12685107357)) (node (lf 123160269373646) (lf 16443179088) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178833) (lf 1071975465952673872) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 954873081225707592) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 7822284277342989189172) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 9150621013826612281444) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 972878683709308936) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 1117024657037197323) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 8855337977568157040698) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130496974890811412) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 891813891221798932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 123151745466392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 9150503904843137646664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 134701180911652) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 891803991053746214) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732817) (lf 1116978477548617756) (lf 35736342732817) (lf 35736342732817)) (node (lf 11732417495893935505438) (lf 9150666036628746534988) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958062240) (lf 134703462613062) (lf 123709958062240) (lf 123709958062240)) (lf 3342697))) (node (node (node (lf 188423) (lf 1117004866834595916) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 8043699249423435006004) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874311) (lf 1103472077786349576) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960527) (lf 972852293282758664) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288604689) (lf 1035922479140667416) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 9150611983537613340730) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 1130534358286712852) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528440295513) (lf 720658410730946582) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10671595667) (lf 1035953265466703896) (lf 10671595667) (lf 10671595667)) (node (lf 855785096216887446) (lf 981894677043822664) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930389) (lf 1130525563401519142) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 8191327243009885143088) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453079196) (lf 8264952087519248678956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 9150593983432754987092) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 16442523728) (lf 1876069) (lf 1876069)) (lf 116557292929048))) (node (node (node (lf 106507) (lf 126450683002891) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1008905279020646452) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 137997836746760) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129789796432) (lf 666609717644263436) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14161191059) (lf 1008908577555300376) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 8043735284817523802176) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1130525562327777302) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 7969903249436533407766) (lf 2007229) (lf 2007229))) (node (node (lf 2147721228) (lf 9150359765465805717532) (lf 2147721228) (lf 2147721228)) (node (lf 1531963) (lf 1117002666804592712) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 134702523875376) (lf 14967070931) (lf 14967070931)) (node (lf 3244337) (lf 1071978769453793374) (lf 3244337) (lf 3244337))) (node (node (lf 55528894275619) (lf 8486403088396713525292) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630403) (lf 1035951066443415638) (lf 1630403) (lf 1630403)) (node (lf 4353927054535982596134) (lf 7305577260705321746440) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1116978477548142603)))) (node (node (node (node (lf 1335429) (lf 1035930175722176523) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 9150593961442522431532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369674957) (lf 1080983764853407834) (lf 15369674957) (lf 15369674957)) (node (lf 66528037642341) (lf 6493992579054663139336) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 1080989263955099748) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 1035926877456089140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980237) (lf 134699570298892) (lf 13758980237) (lf 13758980237)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 1008918473160097816) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 1035933474525855808) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907479) (lf 1130534359092019232) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211529) (lf 891802893152731172) (lf 3211529) (lf 3211529))) (node (node (lf 12819112095) (lf 954848888681562140) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 8486511192379956658252) (lf 12685058221) (lf 12685058221)) (node (lf 123160269275294) (lf 138003608961118) (lf 123160269275294) (lf 123160269275294)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 1035937874518523976) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 864790091615698996) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 1080990361923174502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 7305766411889671651336) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 85767678558232) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8265096210403906191418) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 138001058529300) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 999900282278887444) (lf 2007221) (lf 2007221))) (node (node (lf 86871553228934) (lf 131948912230424) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308723) (lf 954873079279550536) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769429) (lf 1130534359360454692) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 972878685991010346) (lf 3178773) (lf 3178773))) (node (node (lf 87046200935750735069642768) (lf 1008892085552283676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575599) (lf 1035944469373567060) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 1130525565549002822) (lf 1859683) (lf 1859683)) (lf 3342703))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 918833287144243252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 5903624713299868942348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715085) (lf 954862082686615576) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 1080966172667363386) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 1130494776001740822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121024600) (lf 7453232285785140805654) (lf 8121024600) (lf 8121024600))) (node (node (lf 14698127507) (lf 1080990361923141656) (lf 14698127507) (lf 14698127507)) (node (lf 1107989974287171734) (lf 8486511190180933402696) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123159866671304) (lf 1130534359494672422) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162407) (lf 972886383511928902) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 7084387488397454164012) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 8855473099850629562452) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778798116) (lf 134704670769240) (lf 6778798116) (lf 6778798116)) (lf 123151744958475))) (node (node (node (lf 42333143932933) (lf 136347495612427) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741830492172) (lf 1080962874132316212) (lf 24741830492172) (lf 24741830492172)) (node (lf 113813212455107) (lf 134699302060040) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192107185) (lf 6493929530858903093260) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1466515) (lf 1116994970222805016) (lf 1466515) (lf 1466515)) (node (lf 16174817457) (lf 9150539929242110165056) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 1103472079396962336) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 8191102054232423186464) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805813389) (lf 810733701947621404) (lf 10805813389) (lf 10805813389)) (node (lf 4161232938) (lf 8412670172889455689804) (lf 4161232938) (lf 4161232938)) (node (lf 1826911) (lf 1130512369932877872) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 8191327250706466537534) (lf 3244351) (lf 3244351))) (node (node (lf 11611185315) (lf 8486421102795223040044) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 1035953265466703958) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 666607518621007880) (lf 135805726941383) (lf 135805726941383)) (lf 1116987273641295879))))))
set_option maxRecDepth 524288 in
private def p36512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a41f8506b830e40e2824c7c30e8d411602b803701a2051c81ec067205702bc6ccd03d0e39357e17186731b3134fe1a18d649a3f19c46b947158dde07b413742f7a056412469f8d5f03be016438a82710de61bc437782f7013e02a40c690451a3e41d46c6829f05920f1c1e49084a0c33fb417042f7a09234fc6af81df00b2418417b87150dde42046c682c3050a35d403c82b3210e422c1e383db043a1d8c3e0906b0e6e031425280aea1171c5483082851aea0acc03c8059035a379481b9089815e1cdc38887632099421e38a90811b1a41d468f80d1190a421c0d486af0d4609141ae508785861bbc17983c6a103412438a86f30de21bbc169829f20770b2481d5063855a416e02c905b015d4126830871505160a4c6ba8d8d00f20aac824818d035a06a40cf8de519fa347c81b805701ae02bc39b87110ec640ac8268d5ea0bb41743af5049a0c21c541498d8d210e321406980552092347c1458d7505560bdc3779063078e074c16681871abe335c82680350ebe1c2c38e80671b4a050c1a28cfca0c74124831506982fe41ba824d049210e3212824d081059a357c8308715052636341458d7503c60aac8349048a10f090c6d2508585c23fb410e50838f861d7a840c1af20c21c5414986f30dde0f1c83fc36907e141860d287151ba20b0c3779061078d40ee137802920d9374637986f10dde0a8c15382c920750bde38a86f30de21bbc05980b5078e0bdc6e882a3054e40ee0f3826e9ba31c5437780b3016a0f1c17b8d8d079202dc13886f30dda023c06f80dd0916377468f83f1190a3744822834300aa01ec6af82ad207541f60cf86ef0dda16842cb80c3039e0f1a83dc4bd0b4141e63e18782a0ef1f1439a5075833e1bbc16183df078d1c5638a8da4a0e71d4c0df505ba0b61cea838c6ef078e03141e484a5037a02bc81e8752a0df1bbc376816aa0d71abc351805f00c20d7238ad0511aea41ac6538d1f0e2a36341a2834319fa357c02b81e3056608fc122821d1a7e32143af803701a2051c814c70b0e3a019a653c6ef033e0f741e34715a0a235d481482731a7e09d4653804920d61bbc3768d1f0486321438a8171012a02cc0b54715834a0aac03c86ef078e0d141a183c919fa357c0a38714a0db0694819471581ae411402c81bd0ea61d5c3ac870b0e221c5439987210ef202bc03682e709963772835c0b520a235d481482c31b1a09cc69f8275194e012404a82cd1abe078c154834519fa090c642906902fe347a834c059043a1d7c385871d01a641148348147000a019a834c059028e04d410e90678e9a1eec3b25065826a019c82fc74720bb1f0c38e50478f8a1d02814d029034a417c82390511aea0e9c67e905d0d961c0a831cd1f07ba3692830c3db1b49417682e80eb2065417e1b48da4a0bb015c37783c705520b3409d8d5f0e9e078c82dc21d20b31c643b350578b8618ba82ac767015e1c6439d50538dde1bb482150518dde413e164826aa08f411468f818d0146027c37786ed02d605f40b8817f19ae329c01c80830e561c3c3ba90451a3e0634054809f0dde411c1e383c907be0b846c65045831a1bbc376818f208941360f1821ca08f063437680c3208e412e2d08de4a09340a467e50478dde1bb40cb904599fa410e07c816ea0830b8481fc0af0ee640f63e18732a0771bb406d82e10ee61c2c39980af094e12a46e35039808e025281bc6ed096a12c46e3cdc71fea374281ac6c90e053fce1088ff2a0671bbc376816ea06313042d0502f8d861b6a816c6c30e0540ae1a18da4a0530d146d250278dde0b44335902581820f1a811c6f120430bfc344501f8c4a1b6280ec4d90b55406e0da85aca0331b1430e86d8a02f1b0c382500f8d7e403a80ac2d30799404e2748506a0231b44372c6b906d61b92807c311066d40360d683c70186167a373c6d10dcd402e35c86e4a01306ec2d6500783d600ba802c1bb079d400e0dc83ce8dcf1ae41ba86e68dc71ae43714303839e16f2178c30305e20312800c029005617527ffc2c904cd3ff616382689ff714ac7fcc4e90a093fde00e802b08510a260f3828904cd166e1ff859a9feb12ec1ff848e9fe71afc1b7839906692eae5d58ff30c26187c5d84ff3976e18545d74bab975a2eac30c8ba69c9f3fcc72784571c893fce7f18e5308b6390a7f8c00700020ab410f8fef85c63fb63af8feb8f861dca7f4c0b3016e16627f3c39b0df53f9605b80c103a93f8e23084551c91112603184489fc3017407180749fbf1e247eec7bb0e993f6e1c9831306693f6605e802e83d707a40f586b69faf018c25d84489fab12f42474fd381c606740e94fd18d021a241628fcf898a0312767c0f70a013b1e7678e9b0a323b1a7e6c1a10b311ba636786e89f97129c2704fc981c606740ea4fc781c60174238807483b703c409341d783b602cc0eb46eb8ab61baa7e2c6b90dd53f0e3e187969f830b14334459b8976121a2cbc59b0182165a7dfc217040e00ba7dec3a30df53eee1ce86fa9f7311dc2b64fb783da099a7dac6410df53ece23b85729f631b1c7d7c53b0db93eb608081689f573eac5ea852d17f53eae299853f17853ea627c84fb005d3e9e36e868f064d3e9616d867c95d31604278856c95cb2b94299853715d12b96572854916053e8e5858b170a622bb27d0c2db04f53e7e26784d91749) (ReplayFast.packedGroup 6 0x1e0e3768ff5218a2c8484282b10f0619c4855825b1ae51e0e02c88a912be42d432b8c5f1ad233846b990d90286117c6828cb70f06067c65383dd192a02d469f470b8e1e0b7464d87b900160bdc37986f10d561a8c34186090e1634d469d8b210ce217b414f8d27216a42c2385c6f104961bcc4b1870b16420a7c59286710c8e35cc13990b0964b357c1398279192a037401f849f01312c8637786ed059209bc016848f01821d861b483c68e17077c02c82b10de61bc48648dcf0ec2087c85886710ebe0a7c38582c90ee6432c17180d71a21258e02e86ed1fea373c3b086711abe374406e803f08da01d23b0c27104e641446b5470f99360bdc3dc800b0e1e435466f470f80161ee416e86a305ee1bb43558d1f1fea184438786f10d06258a387c00b0d461aac37682f70f720b745928c9b194a015c68f8ff50c2201e415881e3209a1d84387876d04c21bc43418b2121a60b6c6e185f3187d347e37886ab0d463544341860921a6373a652c6ef1a3e32946b590c18592418e0d283c6994b0bdc37686ab0d463fd43088ca52077030c247802b20d932963768ff50dde0f1c06081ad091e00b41378ca51a81347e37786ed19de3384164826f078e00b468ec0c1091d2c9664d800b164932966b48d6f0be614746034b2586d2427a4b1c6ed1aa2356c7fa86711a9e17ac61f471181ae034c62a42dd8f72002c17b896321a21c443158ca501ae0b741ee8d1c85bb32944b1871103c60bdc315805900f61ee415886f1209a1d84387876d04c20b6416e86831649329617b87110c5640ec8688963096601ec3dc82b10016347c0c6818f20c609d468e83dd0de21aac35186830c122c8416d8c3f0bda41a46524b21963e1934590506383c60164130876d0e1e1d848264d1d8de21aac35186830c12434c68e4d1f83c6418a388d03b21a2258c02c82f7096601ec3dc82b1219a41448608d1f1a0a063c05787370e221d8c86c8c5f048635cc69385ed03be087a86cc059031e02bc39b87110ec61ccc385871d028e019c0038d730bda087a68fc2f70f7201ec259896321a240ec86690c11a3e414400586f10d561a8c0cf8ca707ba02d40e9906902fa325465b82791a4e090c34186091ae6317c33885ed0286257a860d0512181347e8288d1f031e43646824d1f80b20ac468f903ea1b341440d2903301e632dc837817100b20ac48348c950072020c394872b0e161c3c3af87750446193417150cda07643444b1805905ee12cc03d87b905621bcc37882711ba2433414f82431ae6317c33880d3207e06340c790691a0940ee4b182f719361ee400586ef21b240ec67050d98c56435286bc76d2127424c17150d58de21aac35186830c1233ec869c6710bda30fa868c00b219f326c84f4d2380823f824b1c00b12c6351a62dc03500cd258e17b800b0f720e9c4b18d0307ba1bc435586a30d0618246ad8671079e2c824b1c2f700161ee464d90cd1a8218ac66f8057096601ec15886f101ae063c3418d5b0ce240fc1398d230486316c0a38962a19b1bbc81d50cb8d5e1a8c653835ca19335442f98db4a18f1f14395503fa07e0b8a862c5f30bda370a6aac0db1aa9430e0248094a17f42fc05750c181b635b285fc7370e221d8c11150bd80f201640f18d8104c21d8485dc7c50ed942e60e783f0a16f01646c050b58dde429c61f50b39aa231cc6c080d31fdd42c651386491abd42be39987c30e5142b601f8094a1571bbc3248ad88f0700cc38c806b043e1c7400b870b0f0610fa854c78d0e3702bc38d873c8e331d7c3b3870b0e321c743c59086a14b1cdc05750a3815e1ccc39b870b0e221c743c39087a10e01aa6c5c7c10f0d36060f1821e993706a482947b99b02326c85187b918c6034483e4d3f830e074a3dcc00b05ee326c85190a51af2350c6b181e31a7e0aec02c86f30de21bbc35586a304861a0c3048d8b053e17b410f87630e221ee46c2866f1452196c853c25b15b5428e6c0819f1a1203646c2509f8d5e1a8c1ae4d81834a326c0058d4305ee428c6c0909ea14b1bbc164826b05160f1c1b48248a1471bbc03c8d6320660b24850c02904dd427e69f82bb00b202bc39b87110ec60164377821d209a07746b19081859209ba6c0cd8120fb41a46844d81831e414c6724c9b80160bdc64d8d849a7f1bb425984b71b023fd46bf4c9b9a8637448288d6303c60aec02c821d0ec61c4439b8c9900ee033c25680af031a414c0c68ce5031e065c8378d0920fa361a005c2f70dde0b348408dd11a7e002c0c683c706d208b46bc8c9b04ea1bc43428d5f213b19cc3388dd89abf28a432a8a2c80170bdc69f90811ba2414416680610dde357c0cf8ca7078e0d446bc8c9b07921bb400584a5095a12e406281d10b3a37526afc2cd0de61bbc1a183f1078e0d440d68d79056e01e464d8275019a367c67484b900ae02bc399870b0ee6357a005c07904ea0334005509b9fea36fa69fd0811ba2414469f50998e9604d284bc067000a04d2172c2e5015d36563158d94a12b020c170872b21271f143ba5091a11a02ba845d08b015d423e3e0874a96432c9432a8b20a11b1d2c3e08736a1171ce47ee813485cb1cec172877b8e321dea843c009087d002e15886ed05c241043b9800b00ae016c3858ce119da1dac7fa82610c5633ba842c0db01a631da840c2cd0de61bbc0d283c70686)) (q (ReplayFast.packedGroup 6 0x324601980351922409c65a4adb8dda2b6a675c2bd1ae928ce11c8d088f0f0f2c173421b8ebe069c67b90c9034a33ac10d8cdf1af2338415a819b19b603440c6805500f202bc39b87c10f0e1ccc3e1871d1466030405f80550cd6180c2f48ced19f6117c84350cf8b4e138a832c055212e1ebc3b3821d0026001c832509780aa1c943a79096a19b12e481b421b8ebe069435786a304360d82862c18d00aa1bb43778147026a06f407590c4a05340a439950c98dda12c425a8cef1fea33b2862c17102d941de00c80af20ee1c323b8c7af0ee1430e0d48358a16b03c485850b3858a19aa858c05f035604fa857c1e705451e363c0878ca15b42bc05750ab8e6a02ba7e1c0af09c63f0c399509f858a1a0284ec40b1f7d33a60a18ce8a127316c0de505380aa0324829506b828632fa829c08300d24146390872ca04713c42c0856e9fd71bbc0d28dc385860f1a12fc07904bd36661d683cc9b1f0afc1374d798dde2b62698c05501a2063c0de81351a57423c3ab4cab8de61bb4377816b206603cc0c5807d0ebe370c6558ce9829a336a58fc7a10f021cc2397c7710f5e1cba56fc0e10526430a38dc71b0f412b660f682c704dd2ab65568107021a269a556c92f0222231238bc77100321ebc38b4a338dfe33f23b6c4590ed702bc6cc80688e771cec057474d8ebe33aa3a3c75f19d11c56184832882271bb437781130e9a1d1c3af8a331af633ac02b876b1a1e035c0c7876d017e03040d38daf155a359c1378715005a352c24782ad1b5201ec258903f0cda199c56c4aad81ae01e41558aad1b66199c335866d0bd240fc85e84b51a96180c6d34aad89722ab23b6c75f146633ac3b58d0f031e015c6bd86f30dda1bbc0b7816b005200ac079818b15be359c3b68b1f1b662ab425284b3091e36a2556c2ab00f2035c5564b1f9a1e33ac56a84c5098636b46d785b91b4e169c28e8bf895ab1bc46b9476d9af6359c155807901ae1bb4061848f1b522b541678d4b217a078c2f482610cc21db4336909295ab35ec6b382ab00f2035c56a8db295bf1d7c675818f01ae015c37686ef04aa09bc04980c305520b2c2458db31b5201ec56ac4b3155b2b5481f476b946635ec37686ef033605bc0b59069005203cc0b88c9d198201dc066803901061cac39487c50f861dd43b58aad04de0aa416582e315b336cc56ac6731b592ab664e80771af6359c155826103c607846a58d31046a363a519c75f0de61abc35186f106c20d6c1148715046a0da414f89e0945b1dac7f582e0944f0c241c049e18dde27841d689ee8ec30da41f447478e8e1d3608986af0d461bbc3b28a9f0ebe06943b083c706ba0bcc17f822d145a198c8118a2682271abc35186ef02261d345198a9f0ebe06943b083c706ba0bfc1168adf15b2198c8114a338eca1d323dcc23306b11d9635786a30ebe0d6c3af86af0d4608e41b0474d82261a6c35786ab0d461bc437787470ebe0c3c3a6836106ca08d45198d2b0bce07e456a474d861e1bbc3a6836915591d3637886ef05b61a2456f4747953e069469d87611af11d0636585870e090956377826d04d600a405f90328227044c3af83a70d5e1a8c1d68255061e1cfe11a8360861f1d7c35786a306b509563af86af0d460d6c3af869b0d5e1aac35186f106c20da41b6822d164e179c58f86c31636185436d411386fa0dfc187830904aa1d043dc827118d61d7c6759051193a0374856902702fe330468781410ebe33ac06e90ad02fe343c0c790271982015c09a87470e9a1f0c3dd873f0eca044c826803d1a9608dc698505184ee09d469882411af51d0637686ef0f721d7c67590511a1e066c0b7906901e6327466080c902861d02828c75f19d603440a387408ebf068c8294741a076015413880670e3a1c7c3e187c50ebe1d048268d4b0226327413b82751a6208cc6bd41138dda1bbc8138cc1022605c40b5816d0166007404a50278dda1bbc813503b8dda1bbc0198035193a3304813c0f3030605b23dcca9f0de61bb437781a51a7e05ac69d8761078e1ee403e818b20ea35e254fc2d105860b723dcc1a520a634fc379869b0d5e1a8c3dc82ff05da0f6c19b835d045a2a943318a9f2047193417b47b9834a1bcc3dc8c9905a241a43b083f09b9f037c8354dc3828e050c65790691911355626984771b9134ee69d8d55219d35ce34486669abf1aac351860d0cd5356e15582ad1a81355616982dd05a2355411690230cc53556116902695b712d42588ada9a9f03748564d3f81e641b269dcd3505a206943b0c6ef0ec134d616982dc9a2334440c78cee9a4f0634682818f20a6338268fc7c30ed5340e3768d6b1fea35a2652c7c10ec5326e06980cd1891316e3ab87218f821c8261fc6ed18e63fd46374b2580b2316a590c14703792b6e6a88ff51a9d1e0e02b80af211a04ea385c6ed15b50b7600582f70dda1aac35187b919360b743858d5119be35547fa86111a9e427c5908d410f06340c81d8ca695b714742d08d568f0701e425b805705621bc40c786831ab619c42f590b5207d1c2e64d800b0d5e1a8c385835c8e1f036c057470b80b21c3c16e8c9b05ee1ee4158800b0de21aac351870b04861a0c304878319de31cc6e786710bda257c0a38d11194e0b246b590b521651e0e12181f50dde1bb47fa90c50f0642c4104909d15b62a844b1c309064d) (q (ReplayFast.packedGroup 6 0x1c2e259821b0d5e1a8c37782c3078e0f6c3af835c8967086c02a86ed0dde1d942598d7b0e9a1d7c0b78db5005200ac07580f30e1636a47fa848f091a369c06184a5097e12f424890a104de43446d98daf00f2065c56a80ae8e1712cc3a686ed0dde086c0b780f31982050c3b28db52076044c03d870b1a9635e46b38d6d0c5636cc3b590c5032e36bc26290ea8ed712942578cfb1b4d1c2e03d84b30e9a1bb4377821b02de03cc660814320de05c43b28db520762c9438f87c50e561c2c0c78d0f1b5a41a464e849301091c2e3b284b31af61d3437686ef043605bc0798cc1028636d4592871d0f861ccc156807b00aa02bc25284b121fd12ce3b2821b0dda12cc8838d791ada1d9c38586ed08ea086c377876b1b8e05bc015848f097a1bfc6dc476b8dda086c02a86ef0ebe05bc6da802b01d603cc247848d094a12f42488d8d0ed62b54057807900ee33846b78c9520d221c256ac0550e661cdc3e187c10f2e1d2c56a8cf31996375256ac4590edb19cc26f476b80aa35d467e8cd71bba01e401a81430ed91d9e25f90ea8e1741ec88044b382261c2c8838d790ebe443438591071af21bb4377821b02de03cc3b28db50ebe33ac02a84b319de331c6b58035028601e46f280af094a43342d08dca89671c2c8838d790dda1bbc10d816f01e61d946da875f19d6015403d8767015e129425884b320951d9e0898d790ece015439987c30e3a1dac3159109196d1dae39987c30e3a01548848cd68ecf442c67e470b8eca1dac875876b1b7e1dac10d86ed0b421d943b5875f043636d437686ef02de03cc56a82cb21ce01543858d411922337c65a8d5700f2050c56d903c8e171d943b5870b0ebe086c6da86ed0dde05bc01180f315aa0b2c01590e71aa233142288dd903c601e402a85e921a63604258876719ee333c3d78143212d33166768dc91989354665b8dc919c115ae2b586968e171dac3b290eb0ed61d7c6df87651b6a1bb4377821b02de03cc8738d5f05961c2c6a88dd999de331c6e4c14320c936fe10d86ed0b4244026dac21b01a2034c83e90da8e1712bc03d90e70dda1bbc10d816f01e603ac3af8055015e1ccc39b87c30f821c743a587631b6a438466f8cb50e16428a6dac6ed0dde086c0b780f30ebe32dc67090a91a81357e2198d5e8ed71d9410d80550dda1bbc06184a5098a130c65091010ebe05bc01480f304de35b43b58db519da331403d8035028640f23b5c7650dde030c376821b02de00a41378d6d01e61d7c262910121fa17a43b54d6da10e36fc6b1476b8ed637646b68dc91b0a01e482a50fd8de243f2854c1431649345637986ed0dde3452682cce11a6234123b5c45901aa129406180552152440c6778cc700f200d40a1876aa21b065467e8cef221718ac67051078d5e1a8c3af83609a2b41bc0b7802301e6441c0624ca18436034406480d51a2a41a46504ccb8a3a428c6655109806a050c033510781c2039c0c55105a0f21c72850c21b0dda1bbc8508d66a207086c37686ef1ad64286850816ea20306540cc875f19ed42a602a807b2152437287fc5a11b5d36e63768db89aff35fc2618d729b1b363437f8d86a1d71bc48754d439ab60acc6a150fd8d12198a695cd2b038511f61fa847ca1f70acc82647918f8a1e4287cc2bf018943de2c384e2a1eb015405787330f861c7403580071ad10bee17d80c4a1e7039c0ea50f187ce074a846c0af211a04da6b9c6f105a235ca877c6ed091d43b603082c1018933ee1678cfaa1a7015486950eb859e35ca4c5c3cb131543a607385bca1cf0abc15c8d42a1cb13142d04db385ee36ca871c033010d438602a904ca1bf1c843b7505581a612bc82a50dd894e01541fa8459087d436e06980c9193143663cb84dea1130acc84450d581c21a22869c5e91ad11cf639e80aea1a333ac8684dc78dda371a868cd67056e36ca864c0af0e661f0c38e806aa147050c09b509b80aa051c09b447d8c5611f2675c2b519d542662d38fc2a1231c843cd505588be40de02a90a29a63051c69850298e6602ba6dfd087055e359a6dcd09b1b9535a682a821e9a1b0e9c1b04c8b80aa322a684c2b920c9340e390877699d30344036c05500d9322e01b80669467051c06882ad20c9086e35786a30ebe06941b0821b0336069c06080bf1af234244388a33097212ac25a90370cd6180c6dc487180f201ec6828d030a3a16e46b685a710e128ce6848d790436066c0d381a5031a01545198d671a0a03440a38ce9015e1cdc64587c1000a4262674cd791a0a030405f86ef057a35d433586030b7235b46b485a70a3a0ecc5644c8b8436066c6bc8d05028e03446f24a338436066c0d2875f031a015437686ef1b7e40a467481471a1a343c6458caf056a00cc07980af02da1ccc0b887c30e52020c13a8a32a05336fc10d81a5031a01548148005207604d415a9090a18b015481e5087856a0aac6bd50299a12086c089819b034e06940c680c1017e01543778dbf1bca02bc15a82b704ba343c6d9866b0c0616e46d68da70b4e14745644de580aa40a2645cc8b204e32ba6dfc19b01a2035468a4d099af2086c0cd81a7034a063402a8daf1a3235bc0688079056a342405787330e6e1f0c3e087530e9643141e58d9f0472361a684c1a70dda34246e58ff51b7e12a46ea4d09818202fc25784b31b7e379467dc6030cd5) (ReplayFast.packedGroup 6 0x4362688c0290431343e08b8201005d34160b8812499fb0fdc2284cfb8e5e020a4f0c5e908a10a6e14d89e099ef07ac10c4cf38e4201aa677c4c3089d33b638e9083043933ae16882a18986031214ec2a10df20a72672c2ab21ae098214cc04901be0a640c4809499c300a407d83370431337e847813499b71c840364cd78e42019a667c3f708591dbe1fe83fb0d6d1d76024829b094202620fec1fd0eba1dba665c2ad195f033401d8279195d331e2678494998b03c409f4cc189d6141265dc76f194a30fa65bc4530ac932d61b481d886bf329410e435786ae1aa41af430f80b20c3a516c2ab145932be03b90948e8f01dc3a3456b80ee15aa655c0591ad11c6602d87189943063c8224c9d8956433a3c3c2af0f0d11f603d847c95cb01dc8294adb95ca3e8a519c18f15b5086e061821a8f8b063c84d47c3831e28ca3e0c07721c51efe15990bc8f7b118c7f146eb8d721baa035c05500d5019e02a806680d30154034421d80b20872043c077010d022e03b808a84c301e4130443f80b610fa041c077010511ee03d847a887b016c21e444380b6110a220c05b0881088602c822084470164111413b80ae04ea09bc057026d04e602b8138826b015c09a447980f611e2042c0770109022603b80888f77134c24a47b38f821eca3d2c7c10f491d763e0875c8e871f043a147b78f8640a2384c7c30e111e3e3e1878e8f031e043df47b58f021eda3d8c7810f611ea63c087a88f431e043d047af8f5e1ef23d6c7af0f691e9e3dd87ac8eb31eec3d347138f761d62386c7c50e19006638980188e1b1c3400c47098e120062624c0d100aa312261fc05921f51ba635c86e88bcf1aec2f343398d7e0ce219dc6bf0675144e35e85128afb1bb42be444b80c6112a03ac05d00e904fe02f813e866f1afc19b433d8d7e0cf219ac6bf06690e3e377838e889b018c226444f80c6113a005c00b187d326e36786e299331afc7ed4c9587fe3f5a648c0451f8d32160058c8498fb002c63e4c7b801631ea63bc00b18ed31ce0058c7298df002c6374c638016318a62fc00b18bd31560058c5498a3002c6284c6b801631aa640c00b190128b6516826098cf18f437d4c4d82a606fa624d09300cd2c960698b2493d71bec31e836f0431278614c86fa93bf190414f4795855e035c1e582e08eff17bc7774765834216cc0ea445180c611423b1c1a10b411ce62d987358342167a395cfe50b3d1c3e3b187c10efd18b60ca906486f31e043ca430fa09a096c83040af861e1d94057800b18e608f488340af8ebe1abc35180af047a0d82057c75f00161bcc35786a318d6318c1bc82af07da02bc6bc836086f301ec0cd906f02fa05c4834875f0016318c6288c9b189231341578057032a00e41bc80830e561f1439a870f18ed0de6005827104ea095462f40af80f61d7c0058c630e22314462a8057032a0f2c1bc8c4d01da050405781a718fa12c484540af80161d7c628805700f61bb48378171037a1d643dd8739015e129425885a118f90de60058c5f18c61bcc37686f10dde409c0798c49054640cc13a89e113d6069c4ef862d06f231f256dc0ed028204d256ac02b085d23f63778d8e91eb002c63348ef81e600ba466c05700b2337a438c19d01891dae016842e8ecf0b2c335474d88a6138a3a5c4c10c211d1e13c80cd2081087e02c821e8437130c35586a30de21a2410d47378e7202ba387c4a70e1d1cce02c90be8dfb13c47dc456ba15a021a1bcc6fd06f215aa385c2ed018912ce17780c484371834331400b8dde086c259870b059a0f1c1e4800b0e6641d439b84bd1a291cce005870b0e9612ca005c4b31a761c2c25987470016086c166806120de1bbc1e386f306860fc40e580c5098a0d443998ce5032e361a3a3c4b30e16086c37782cd06a20f1c1e48d7920ea34543a68737098a0bda385c70b09661d1c16e474d8e66044c693862b1a211d1e259821b0ebe1bb437782d1078e432c1e490e50e6f1bb4377821b02de03ac83781710ebe1ccc39b8d31032e346239bccdb032633da399c4b30e6e328439987470e971d9c005474789661cdc650873304361bbc1668351078e0f246bc86ed20ea41bc0b7876b1a2a05c407584bf1a0a0adc17b4737994212cc3a6821b0dde0b341a88343078e35e4379873720de34fc0b8874700160fc4834874b1a76029425981131976358c64c8d7f1b0a00d40a1825708b2414a3a5cce5055633823a3c6ed0dde086c0b780eb20de05c42598d3f078e0f2408986f320ea34546558d0503160adc12e825705ee23d446684c501260be42dc88ef11fa355447b473789661d3410d86ef059a0d0c1e3806100aa1bcc376906f02de34fc075876b07e2072c06284a50e6e02bc03c807b22051cde259834300aa1cdc3e0874b0e8e41ac09a474789660d0c3a3476b8dda1bbc10d816f01d641bc0b884b31a7e0b341a883c7079235e4030805520ea34546558d05016e129403c9071015e32bc01a8de48e9b12cc35786a30e661d7c6da8feb07b60d72399c4b304361bb435786a30dde1ccc15483c707921d7c837816f21960d740b8802901d60f6c1378d431a091cce38584b305ba1ccc25284b30e1635ca399c4b3153e1bb4377821b02de03ac014906f02e21d7c2598055078e432c13783c91956341403c80af0e661cdc3e187c10ea61d2c0de813519b5)))) (q (q (ReplayFast.packedGroup 6 0x478683984a2a3bf0da41f551dd827e0d82452c3911149476e23a862ea3b347648ed88c3021a268a8edc107022224aa8ecc8e512fa042453551d780be03128eac08102f5474e37783910df5474630f902ea39f170c2ed51cd8bba472e34586daa3934704348862ea38f0bdc1688662a38b1b0c36c50e18bce0144870511da23a0ca28e1c64920ad47062c1856ca37f191c8dec5c50c5d46ee1d1864101260a8a8dcc40b083a00ba56ac01d15a946de025809ca36b0b4c33c51b39e423ca43158f32a363082414e4fa39f4601aa8d7c5490db946b67a08e8d04ea3d328d5c109232d3a1e13c8e86a353133c33b51a785661eda8d2c3f520ed468e26985aaa34318dc37d519f83f2258a8cec6450e05466e2e185dca33314fc87d519789d214bc28351958b86096c31ac4770c69464e0868506a32313c47d9518f8afe15ba838c4af20e1439e35f90e6a31b0c241be518b8b0615ba828c03300d241443e04865873621928c4c4eb0a0d461e82f8134a30b012c04c51838caa40d28c0c25b06f507c60f781f10d6d45fe03c82ab0e7545f615c8199214945ee0708285013145e60d2838b02cd45de0739175833e03128b9c49d0df545c6073916f834203128b6c2bf050645ae0f38266a2d30f9c1ee8f50a2cf010c03a51658c2e17828b1c6230c3e2dc25b5c6190c3a18545b551618c9a2de28afc4eb0add45762e185dea2b70b6c1e6505ba0b610f28acce73029639728abc0df1ce141ae254845920d611028aac67319cb18ac67251538066124c042514f84ea453a8a8c04d0255453e041872f04bd453666b872ca29741440415149859203128a3c0d300cd451607f816ea11b015c84650dfa1be097a8a1c27503c6097a8a0c051005d44fe0f0827704bd44f62e8913b8da61ada89cc0b7016a199a89bc2ab03c209cc1305135896e17ac21f51338ce60b9a893c4bb224d44c618883a1066d44be1c58ffea25b020424d512b8c6244a61d390bf84a60e3a456c2971153038404c48a58772226e18c838e911f024c0c5488589d214a428348778b821772432c2f307e1203610483348fe31b44805412f81e6059a094c12f003a04a23f2c6490e050dfe40687f100ee05dc0d7837f110a16f4447437f80ee20343f8817702f20dfc3f2888e86ff20343f8837f115a155c43b8864910b20343f880770fca05da406c37f115a203440fc6d10dc52036406888500f6207c881888e903f0dfc456880d110a01ec2ab90be901b226c03c83a1072e2034513881e91371bb41bf88ad0d722294454889b0df51f960da87e4a24f0ffc225512586e63f12218c6370d11109e21380210861448e35586faa243012c24f90e187f210a243bc1090fc90dfe1bf887710ca43fc29390e10a25447e27b851290ef1b0c43b86dca23b1a4c2ed511b85fe1a0a86bc6c321ad44661cc82110679445e07385b503423f4288ac6b10bce01441fd8428a227080c01748778a5a21da873c3990df5438e188833886ff0dfc442810300f601dc84a857302f2219434a90e70fe10dfe871888f020601dc0bc87f106fe058440f48a580f601e445251118a4e16d2887c61f0db544362968506914b2294416c6490c650dfe03c838106fe0c241d383ad101a20b41b183a12217073c1f550e3a1c643fa884c3070651441e2e7802ea20b1be434051038b0615c2870c07b09ce13dc87050ff8d861b7287ec2ff07e143ee283868d0db943c60dd85b0a1cf0484194880ca1cb173c2e6802ea1c714cc43b42fb89ee15f2175c2eb05f543862b98884a1b71b1c36e50d9839a071c06250d78a4e1b72869c1af0b714346090833aa19f04440bc50cd8a5a1b72865c211066943161d383cea17f425443250bd83ce09a2856c07b00f2426a854c6c10db9428e17983e8a14306e40bb489b80f601e431b889b114a426e2e18634a12b13ac2b9509380b21e2c6c59059214a003c10f508781be031283ec3f708d6112283dc04b012d41ce1fc848e8f0b431c3c2507187ea117c837c43f20d7441403550698982066c7d68577039a1662830c03900ae032c8308a3320921ca2830c1730105416e8828068a0ab00fc04b5053834603e40b34fad8aee3eb2826c66f0bd6196a6c0c0831b0206fa825c0ff0626059a822c195026940ee079819b02fa059a814c16702d604042be4ce584e6078467250278d7a1bea7f7c6990df53f8e0d4813e9fb700dc0354fd78bf217fc35b4ef78ad21682765c67f06093a5e74b814302a23bda74bce9702963b2a7e7c2c30609100e31c83048803100c20086b69f8f0e8419a4fa3a0ba087a777c76f085137961f286fa9bbb062437d4dd99fa216d26dac0e71b69375618883349b971c746e4c4ab0f6d371e02f81a901890f861f086fa9b7f41440424db98e4e1e842714db5833a43c26d9c2b303c601e482d487180be21c26d7c0bf03a536b615b90a49b5318e437d4da7833e074a1dec3bd0189363e0d68d749b1b16a426e4d878bd2112a6c2c1bf010a360686387549aff087c00b843e9af70ab42f686710cb535d61688fce9ae701b484884dc9adf06a46624d6d88c616a40368d6b98b606fa6b4c3f71acf13042244d6386120dea6afc63d0945355e2d481be9aab0fdc2244d5187ee10a26a5c02d0855350e004843c9a831ae437d4d3b855a17b43388fef043d349e28e813a9a331edc8394d158f6e) (ReplayFast.packedGroup 6 0xab415c82b31ea245e479e4879856632823eac18f247d1f260c780d1247d132e66b87568313018c02e860f1c6606242658e13242e390c2d1805d00c6017c702818f01da050409b908f0eae31b463780b1003603640df925102e205cc6f880971f6a025228fc1730a3d1b8603c81e30e19147e06580848997018c02e851f1c8a017c70280ed0dc2390c91b805d00c6017c70283dd1c7e06540308e2507ce38bc15687d501b6132c3c1807702fe37c2265ce1900ba018c6368c6f0992129c2658e41112648a437d46e180ba018c02f8e0501da147c72284530b66390c72381970dc21f2443e8e4b1c5e3924311861d0c4a21cc43a8879047e172c91985e69c970174031805f1c0a065c25580611c4a0ab406d87828fab0184031805d1c4a017c70280b901621d940e98e4707ce065c7178e43055a036c25587c90f05147e02e806300be38140a287d8831301740318e4303121ef4722418980ba018c72192170c1e017c7028e3318da31bc22980270036147c0a081331c2616cc72384ab03121bec3ea8e2b8c8218fc21547d589560184031805d1c4a02ec05887d51c560ab415c82bb1c5e45a47658e4a9c57407c030806300ba389405d8053004a42946528c3f1c55407e05d806300ba009403c8e2b84d238aa3eac0bb0162018c02e801b019e036c6f88e2f013218e41f3830483130184031805d1c4a02ec05c80b100a600941f181d303120e5c1d18df104ce01dc06790891c551b8602e80631c8616cc72384ab00c238946368c6f08a602ec05c80b100a6009c00d80250aae482c21486fb09220f8c0e9817103120e5c1d18df104ce01dc01c80cf010a38ac8d387288a3f149c02e80631c86485c2d180611c4a017c7028e3308a602ec05c80b100a6009c00d80250f8e1f542d98e47032e147c255901f0dc2155c724924924be10b424883e32402074c3f18189072e0e8c30d8df104ce033c71582b30e35407e031805d1c6631b463780b901621fa480f86fb24c70f8c930c18103a5407e229901f24c51f56293805d00c6390c90b85a30c1e384c06c925124be155c307805d00c6485c2d18e131c8603649288c6d18de114c37d92610faa133c931d2330fcd49863f486c70c72407c3f3525f80ba018c6368c6f08a6482c37d525180ba018c02f8e05031e014c92881bf0eae423c519525180c601740b98df1017202c4011801b02e2494404a4d8582e63612924c453246b009c00d8428a42f01740318453242e48d472252458afe16e2819c0b9004640ca91fc1471ad6019a6fcc279010d37de36992008c1f489c7c28453004e008c00d860f0a224924216812b0662179c355923e8c1f49146fb860f00ba37e2922cdf700ba116422b8dfe8e371c6c2704df780c601749228df6a4bb077c10e524580c601746378f8508a648fa913c05d24ba489c9228e34a44f497422c9226a4bb01740318e33247b48f47ae508d81a60ab43db908d0e3a0014033525b80c6017463786fa994f02f405d802721de329c05752558a3a21e4312887c9f0b018c02e8f850f7a49549298e42a4ab116c22e8e529f0b3e1492a92529f0b018c02e8f84a4b3078c655525783f20cb292ac45f08b23e5285bc2b3216d494e0318ec4a4a30e540b3524f84f240fa926c63b0df5492e013801b0d7a1aec216523f8a2248fc924c5112415491e011801b0d7e1af4095524588be3daa91ec4651ec51f3e38a87cea417009c00d842d0c7a10a27c5c45908be48f27c2ce4f1cad3b2634783289d8b3b1423184651f153b167c284671f1137de6fb8ec508ca3b2280cc7e90dba406436f86c10fc6188c905524380ba394a920c5cb0bcd48fe011801b0256049c903c6bf240d48f622e8f949d9b063c832460f88be3b32305c60f0d4a182a91bc0b90162076265bd23708ca118c65b8453241a018c2b28f8aa4771a543478522a4731b0c3805237a41a48dc2a4853110f948de0318cb700ba39142299235a41a159265bd20d196d48ce013801b0c7218dc2154cb780ba115c22c8455196e395a918c3ad202d48a605e8027245148be1fa8478a45b07e42f0522b817202c40ec920ea45318e4244522780c6017471984571c7541be00b800720dd48961b6900aa447018c02f805d1c1e115c702522180c6017470d84571c25487e2e085daa41f017c02e920e8f0b1e140424e5988b2115c72c521d8c7e1bea90dc6d106ce480a90ccd0305c5485e90b921910de152c41c52198a6a14e441e52178fba1f4c29887d89cab018c02f805d1caa383428c8e46a42b1b243268700a42738dc0a48e02a41f3a7c9078df500be0174908c1411c05483e02f8e9f00ba384274fce9f028e053474a4e9f9d3e050c7685067843e419c09d4f05828e3c1270cc0b9016207641ce81d49bfb017c02e8e0d1c3205046fe520d86da1fc2447c3a3111d482e90087e0a4130e4c37d520787421bea780c39107d93b9e031805f00ba3b9c71981471e0148163f187d3086e1f62901c06100be0c441ae520180c601848ffc5cb0c1947f6391878908b210f40048068a3f70ab465547198e32087a8fcc6b10d6a07ca8fbc1a3027d33ce26e8cf30f3547d601f80dd00e947ce06080b703b147c605b80b50cd547be24f91ed87f2121a2bbc57702dd47ae1cb86faa29f0aac8a751e980ae065c39d51e7880e1ada8f2c7810cb5478e25f84070911)) (q (ReplayFast.packedGroup 6 0x3548fe4f39819a453a79bc0db22653c7e02c917c989b03446264f1d81aa41aa786c4b7209937e601d8df89e1319248e44ef98c2a458a77ac2c322ed3bc631c8688993b036464e478781ae1e1a23ec4af08f92b960198ae49d97069c2ce4ec5834e0e0a3e3c0e10f8d147e01c851e9d27067409f4e9181f247da72cc61310ed394e1b791189467015c51947c181921f020b5c6ed0dde05b4015816b0182123c0d280ae9c5b0c4c7164577834e15da144c2c90511218e0d38fac8ff30b1c7db427f90c601dc03c827f0ff1218e3fc81f910c5394602482189c9f079c726c26905960afc3434e4b848a1a1a724c01f004209a406184889c8f17cc38c4e4587f21222721c079144d390602882189143131416580c4913b12f42bc848a9017130483e47fd90161ff403d80770931214e081832c90a315542da484f839e16e23fec07b00f21ff431b863d10a220b442947fd8ffa213c31c88a1113a204e03d807910591ff672087fd0c82204a720c07900ee38fe0fc827e9c630c641ac4e2f821a465a3fed0ad0ff9204e856885090231b2c380480b9c5e204c31b8811215a202a717c07b00f220b440846e58d9e1b92716c393071d38ae83782209c4f1acc3064e25828e3422710c0d30e31386635a835c9c2b417c0344e13897e382616586648e3341bc38c4df78c42186c3128c369be719343248b6e9be3377472747bd9bba394c3de8e569bbb3e2c7624dcb8c26188430f8b7296d72db45b58b668aef04042bb4d7580ba03746ba4d8581ba415266bc04103b532de0d3812e994f1adc3b78ca18ba600ba624c1ed1ff9167625e85790b3927ae1d1924c8cc700d48a346618cc2030c3314893855e036c424c6751f851f1e14286e180960252307c52f0a6a14ec5eb45219fce074a1afc6c50db5062605e80bb0c72199200cc05f00ba00640c492231c1106260c4801900be116422f8ef880a705fc04b401980323e1491381890c1e014c1af814308a64834921805d0a4248cc70a85650b664954728452188a6492c0a185210df6017470a80b90162498a290c05d194e31521afd20d1f0a149c80c40538c1e05040c4845300c601843ec92050a3a148430586450e01006622981890c1e009c00d835f028200642158df724090066229860f06be050465087c701b2063c0c4845708b2492c913806100ba12443708df31c4e127c2508e4d00a638c400c803d047e3882029c141055a312200cc18907ea017422c845700c2389c307814119021f1c076922700a638c41f0823f0fa238840ef80191fba41141e646e1807236121afc18908ae1164229922706be1b84910924b01620174013801b194e3864424842b0df618fc04c8df29093329c925805d0df612846f946e186be062422b845908a6492c913805d1b96329c3708df3112612840e78cb68dc3489c229818908ae1164925805d004e006c2158df3194e02c400d88930132073c31f8cb686bf062422c8f850c1e03b4913803919ae0d7c91085b30dc2115c22c805d1c9a3964249851d10911b862d980cf00fa01dc22b84a908b202ec030805d00a60094251864104d2389c7268e2d1cb20fd415986e1032e42aa1afc4532496009c00d80251b96329c91b8e1907ce1bec6ee842b092219044f580cf08ae1164030805d1c4e38c41af8e209bbb033c22b845900c201742f28e271c9a38c4710849306bd372e22c922099af0624913845908a6492c05e80272442335c244435f83be0ab41af8df899af009c05e90ef017202c49319172989303640c784a901da014c84543838af205a2144c38305111dc612f877122fd2c9690687e88807065c28e813683130624031923d0806494c0c447d5a23e10a2201c60f0312100c3ea487983be0ab443c835f86be1cb2449c0b90162006c0e98095012e12847f3487984f2020a316c1970269100e201806300c221e40a187c70c5a0f7491b85b31126119479b8f531f0e0ab4069819720c9224e0a1806300c2014c79c8f891eaa3e3415680d5164a065c6e5462d90f2018c03088931e723e247aa8f7d055a0354316489380c601842328f371ea63dec15680d30c5921e6031805f10f11f2e16d83d488071f2c62484028f970f9c22980bb0162009c00d92331c560c12201c40307ce018c02e8c6f017602e4058805f004a074c37d83970746099c11f889308ca3bc478e8e910f963d12449c06300be3bd478f8f471d261f2e0a182770f95100e1f3806300ba31bc4498403189232da201c0bb01620a5c2014cb7817202c46ee81d29893114c925489388a602c400d8097115a02641d1924b24b51f560c487d500c63c2403184651e1921e677884651de91f564498ca10312119443c860f01a200d43ea8c489943168c65b4c4980c6017c77a4adf831e3122449c8790312183c02f80631de2063c076814d01a200d42298f8500ce48fc38f85a3208e0454281855e90f30624307814d01a202e4058806300c2017c011801b02e205cc43c8f371de23a440c7809502ce09c41bb889315be0a1478e8f451916077c15990de9127017c0318ef100c2224c79b48798312018c02f84651dea0624232806300c23ce43078171031211940b980631d26062430780b10036025c04a8ca115be0a1423280631be2127c66b8f1f1e8e01ec43c4df1894e127c66bc0631f0532860c7814d01a2224e83280630046) (q (ReplayFast.packedGroup 6 0x9fc84f86c30db60b6490b8bcf0c462cf216cc6c30db64bc4336845325d60f3c1ea83af07620b4c16c86870c8a415c91c8861179e189c2c587b321494bae0d981b91251444e5088a070a66280a7c3cf87216743fc5f24f879f0e43fc84fd30317b93e1e87f8a1085e329bc5358a6914e606e482b82f107a314cc53242f18c8a16b437f83d10d0d07ae17881610d76474c7c381ea8dc7427c34441eba5aa0bc420a86e303d541be64d8fb58d022656859868883d74b541788161082a07ac7da90ff0a8614fc4ca4fb593323fec4db4f879f0e16e20f5c1eb0b720bc435d91d302e23e1e8378b1381ce1a2234ac31906571b4c1ae41eb85e21aec8e98475222607ac0888fb506562c5458b92f116263e1c64d432ba5aa0bc435d91d3082a444c0f581111f6a11d43718b2715da14f428392f10d2a2c8c97b832a9f6b07ac96a911305e210547da86e308ea30c45b292f1185a15749208c9525d51b8e36886e29f6b06e4088817483d71bbc96a911302ca0bc420a86bb090611d47da8a95152220249788a8f2482326c36785270846141401784e703d53ed67da880f08ea1a04322862f0d221412889d11302224b541788415229e43ec988c52d0a862d1a889d2d502ca0bc420a8483258e20245258543238a187454792410426444a975c68904821ef2971c423222549be36992e29393415c322931085e349bc1788f8325d64c740b0897f12ea27340fc89c8a63b1bbc61d89c5072e3502975d26f05e24bac0b09318a6370e9c3825319a41a271a98bc2ff1de149be178926f262b435c2da526f82c243fc296853f135d48961808686a03307e480c42f1a5aa4b8417851118222489488890faa44b04448a7926f21f50bc6240922505e2203e9068aa685e3203c77882d3262a28fc0b182f0a62b4b1c54885b9262706bc1ea531182c60bc434144b3860212ca912c47525d24892987c52d14ed489623a92f1152e1b4c987922515394c3e36a86c325e62a749638a8ca5db4bb482b4b7fa5ca2dfc5c09057261b1914934530ba0ae0a04984c645260f0b4c343523f83f248fc4e689c98bbe1a442e0850513924c162938c9aa47f177c348923f0a094b46982930125a243fa982c99b260707e48ae5301a136126497fc27722b94bf62939012a3cf10148f34a178a1213a450b52fba5e228aa97cd2410c1608cc34352f783ea490297acbad25b22e9a5ced2f30222453c19681f917394bce88886dca5ab0fe496a52f18b8a195431752ef897e44120fec1fd21354bb6322911aa5bb4b7482b86450c0d07f682b82b709324574040807f03c207f489f52eb88ea4ba696f9056a5cf42840bb90d31519297e3698e3093b7276c52f92e581021262966d2cd17814b8e116860ca5c3044496743d185a60f4296fc6450d014b7652d8a5d25b7195482b52d99936149c7be52d7880e175296ac48925a712fc340476187721d82968c52d13614b3e7bd8508a59b149c29985b517a54b2e293881ea593188c8e252c78a7e43fa962c6ef063244f2961c5870b594b061ff84bb09114afe25f866aa57b083414f52bb86324ae61e2838ea56f006441e52b585f21a22959c077219d4ac64b2853916ed45a61cd9168a55f3ea428983f9023200ba956c3f92557057401752a98d7a489a2b6c58f0ad94a9e365858f0e094a962c19016a5470fe401752a18a9e253a94fc5490a9a245294ec623205d4a6e2988c0c91df144c1fc88eea533161c5f55297803a008468ecd1d02d14a561b48356a52703cc092529183a616e2947d03b0b6d4a36311854923894a2e2a492898a6e2fe2943c0191089209e00c8826a50b0064420528382063eda940c16504c61084017527f805200ac13780c3091d49f60818714a4f72a9c84d8a9ca4f3040c28352778d8649d62a386dca4cb009c9325273835e0f3a938c2d307a949be2968bf4a4db1a54193526b85ea0a9a934c22d0c15499e01580210255492e377924aa4cb02f42475263880e123a92fc1110e29496e29f854316c149562968bf896c714fc2a18b62a4a70e9c38152518c9a40b2926c1a301f205a2925c6bb0df549262c085aca48712fc333523f8a5a26ca911c5cb244548f60dc817aa467170430985da9f870bcc7e15227872a1bbc37d4283849e0a0c12652238d9e181a5b8c6490caa2dc2910c6490caa2f7a5dcc5830b0e2ee27c5c5411f15485e29985491671470627591c09be30bd434347bd9be21ef2905c58f17ed48166188583184147f60dc85aca3ef12fc342510d89d244328e4c3ad0e05469e05f81d8a33314cc86d45f5886e17d28bfc3ad159945f63249238a2f30eb456b5177875a1d028b4c2f3054d458e6f98b74a29f04448cc51478a5a436a899ceb51d861bfc75f51198c3e471286fc693065142263269034a0df16e40cd81d2a0d7066c062505583ea0cb2826c1110651407e2948c0ca03304441964ffd8d8a1b727e1c20d054d20de00c88369f6f06e40ba4fb58a7a14a45234fad816a02cc137802902cd04b6079812c9f1b14f429f852916a13e2e29e8529121d1b8e2af86e29f1314cc4924f878a4e142a7c2c46b0c153e0e17a86889efb141c7bdc69506513d5629e853f14a53d4e29f854111d93d460cd81d49e8f06e42d84cf381aa33ca6c0c0cb1b01343e1078d0e9adb03546b64ce181e23382516c07914593d1630a835e9e7b) (ReplayFast.packedGroup 6 0x149c51183a7220a34741c79297063e23ba4f4c07f0e5e27a4510c6390d7a268451049e980fe1b0c20f841314ba4a7c87f49e58d6a27a24e4c5d3100a1a9c1178610900b1bbc014831f155915c639789d102e21cbc510807f13921cbc23a90570c8a37c42e185710826176c4f285de8ae31b0c23a90570c8a20147248a230dfe15c2402c47520ae191431c81b91009347627c84fb1a39392636d862308262d4a4e4c72f13912e9e0dc83d4939327240b8848d091600ac5aec0c102d1272603f8171144211d40f584130d8629744e48b5515d22d2252ecb5d25421b72510d07313870304724472f8e5e01fc35e91d30c7218dc914863b02ca058423a8a21174e1af423a92f114ba270a510c72f00fe1af48e98639245218ec0b2847514ba1af48e992f10c7218dc31d8a21174f426c12988a494432e9c9728a209e8f447c1fc804f085533ee2e782030bcd1cbe397807f083e33ea764cec90db933ee3978ba98c6e4b524cdc5cf040a179a397c07f02c233ec0b1906f220e11d48888ba908261cbc4cc899b20ae185c32289cb045a3254305472f8e5e4c0c4f8472f88ea058427b8163162612441bb872f2606287a397d05721360adc8508fb70206043c28985271e8e457406781f9227e1cbc0434ba9a222058467d816320de441c5d4930312ed2ea667d906f08ea2ea457992e513e12ea603f816102c6405467d906f08ea2ea450f92e517492ea627b8ba8a22301fc0b08cfb02c641bc88389c7222216e40d7895b020e05d2888cb1d02c2271c27b8c2703723edc0818513180a149c961510788ea27748839111162718e458985b8a223260c54e8a41152a49ec0dc92ff02ed441e4c18a41202a298c54a90b381024282113c2270c15427e369822d06c12c4e58981d28fdb188c3f649e58c4607e44f2506f80fe05940b090d7223e40660278124a02b3914724c0b7252133ee31d92a900fd2ea60dc8fb70206144c29385ad0b0e301482b86ff079d2e769788c2c96ff149c941911e955b1b4c6534a8f83f2297e19386930bbd101e31b8680880b1234202840714b71ae437783190da21ada511d307079928365068bd0942f43fc2a68926941b14cc5df4a0985a64c4a4ffc4f11789279e31c868093b313ac16cc4e917e507ae31b81ea80ff01fc16c863913a30fe424649a7a1fe30ea4d2d2df0e01268637791ea933725dc3f689c692f301442164973a5e22a3a4b8c6550d921c024b6c53d198122f62c78bf48ffb08b452f47fb821a43ea3f6c1f923351c5e06f809489df4aec0b444ed8d321a7430344998dc64afa16cc07f03d70fe4969848e80ff01fc0f586390c76058424c82d91706269c5068081155a05e216cc1eb02c201fc16c8637134611d482b84ed0caa2692276c637134611d43f6905685b313b424c81eb00fe18dc23a84ef05b207e438b8639241a2e1a16cc6370c7611d482b82d90fdb19144d044efa41a2f72276c07f03d618e431b863b09da13ba38bc081261513b627692c108ea1b0c36d861516fd13be31d86370c7213b4960847520ae4c3416c44eda58211d450492f116fd12660f5863b0c72058403f89d314aa25e4040863914aa07f623a849880ff07ac31b863b08ea058403f81fd138a25fc91f897483fb18e431b863b03fa276c08892570222285a0fecba91532288c040811102f630040d788850fd901fe23a807f09da4c040f586370c72058427781fd00fe4c6423a92d089db01fc0fe81eb02c213b431b8639133607e4196810d117913b60fe807f03d618e431b9019022211d497892f50d862e7203fc1fd09da01fc277837708ea415c84d865922ba126424a81fb227e033c67d44efa5c207f203fc1eb0c7618e40b081fd00fe48a437a896d022205940ba8a5d13ce06cc46744ed83d618ec0b081fd00fe18dc4b8811122224b64512407f8ffa18ec23a89d113b201fc978897280ff18ec1bb84750222126403f90572136196432a87fb22ba14240fb913f09da13bc38b436b863222941dc86d106d631241ac49d98c7218ec96d89fe93a318dc31d92f1144107f64e881fd03d6058423a89d926021b4c31c92c10c6e11d496e91e31341276637a863b245218e40b28a5d0c6e296c4be808113b1297636986ef114a15ec72481f1258a00ba4ecc63725ce28f24e8ca5d03fb05840f5863b08ea0ddc31b863912d227640fe89d09f0f161c3804a5d83d618e431b847514ba11d40f58f8708ea46f27c3c6390c6e195452eca5d26022a5a4d0c639258249a24c9c5370db91fb62dc8c2484ff0c0434441eba5aa05940f5827f1f0e10540b089930fda26ac4e4931513411fb63f68481090641bc50586810dc619ac2e586cf084600bc0f2907d0c193e1e13f81eb08ea05844d392e913452bee11c900a84ff09fc0f592d502ca1054241883725c6282a178c3d505e20a02505c5e70846441a4f4c38f0d0e0e9c80a49c98d8646ba13fc1eb04fe48342da852708ea42cc87f92e917b92016938868484ff483413f42f182e60cb216cca0925b6282a13fc4751f064b540f5827f05b2120423a82f113d220144e48be4900b201496649e993d24c5c57e49e9890211d487f89c997ba21a44e48afe90c30bfc1f44805a6064c5c57d42f19412283497689e885b311d47c192d503d609fc240880514de29ac4e48a3684ff0bc47c3827f259a2f9213fcf872226))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c57589b28d1b160c8818477165a1a3420c841f166a14c420f8b90965b160c4b88419083e16ac5ba864909b21c043658b2c96eb107c5db8baf17221b2c27887010a4619142199222951b0e5c35d86ef0c6e15b48e98a8d17362d6c58884cd16ae25325aec5310b592d5e2a590f0951b160c881897108ee2ec442b8a8c9667101420c841f03d62d745998c1f172e2d5c2698bef16d3161c29885aa966710641cb858316662da424d85af00fa06bc0c581031ef615ba5b4c4d3099a2dd2599c419083e2ecc59984d90b5614c45c74b5d872e1aec37786370ada474c5da8c21164e2ddc2c184cd0b5e06ec4b244058832107c0f5840516ba466487f854916892d7e2e28655225640d25aed10308ee43fc29985491659101636184049023161c4084a5b8b8a19548c183a714b51a3632487010d1a15ba5a6c3970d761bbc8d04b138a9a24d251fc54d21fd288e369822d0b9618224fbc47725e1264e36389928adb18dc6a041eb83d6288c2b68c170c9210645a98a3f18322fa4365925313ed2c1e1dc831923b915b620f8a2303d62c1c20f856c960f19245788b8b15f7163c4084af18c9211dc31786911f65288623b882d04a628841c7456d974611dc2b64aad8b1e48e2511c1eb182a2ab45118c3095d70c8435b4a2397f21b2c2c78a230e092ab6617841916c2189494591c49533040c82a41eb872e1bbc31b8d4103d630644418411083210945a98a99151a304a52dc631063242fa0f5c41f072e07ac37786371a82296c23b8ba5109a104420c842516622a645468b9e953318748174a5b8dde18dc6a08a5b112a2e742088419084a2a3252dc4110832109495b8a8d25e2296a546c3190d761bbc2e586d30d6e3ea41178a858c1a182452ec4c30891296e5cf8b5f21fe40bc527c461092907ae37783970c6e350461890ff083207aa51fc625205d288e1d389f694430e9c4f6456d8d76305c9788c2b0b961bbc18c86d30d6e2fec273856c93ef1b4418c89ef872e0e3c624815902ba47724f6c6490c5e1a2c38142f185b60bc24f4c3a70e81279635d863d1341276e16d8ba6939314a44e2c5870b5526ce377802f063e329a4cac587203525fe13c832c92eb1b243268f8692d713c42b64385870a187c3128b68870b30e43118b7485d71b1c36d42278b061c1203fc22700fe2742113c07f070907ae9448b6080ff01fc175822700fe1af417589bf02c207ac4b5857123a618dc4288f470a4e25d45538a99259229424bac975118b27344d98fb1118925d635e91d30c6e15c47a3852712ea43fc51749758ae21af48e986371e8e149c2b88975010243fc4e4817892eb43fc5da496b85d6058c0b08b132029214e0da817485d7483403f816103d61af423a82eb132a474c31d885313b625fa429c6bd23a618ec0b0847512d6214c5da89cd25ca28ba429c6bd23a618dc31d816113ca27144ba86c303f21b742938853223d279623a90ff0a4e14cc88f8103171e05d42d48494932b01fc0b081eb132a2a9c51f897f15222dfc87f49bf8c76489a4cac1eb00fe05841758ba9132a18ec4df89cd164e30c47db89c9820e25924dfc39502ca05844df90ff0a4e14cc88f804f07f2122405b8fd920f6098c15182d313662e9c58349bf89ee1af43778c2511221b0c36e85271e8a0c6488f8c29009e2ab24cac1eb02c20bac23a896b132a2ed44e68b27216628ba4cac47500fe07ac0b082eb12d643fc2938533223e040c4d98fb702f22bc404089ee92d72e844df92e5143923be266912c880b25ac36e42eb83d601fc20992850902120c0b286ef083e1014210849f005e0c7c17588ef15322a9c9468a5091df13dc35e88ef12d64a6c5bb496b8a6615245a648ef900a43fc61d8a2f16ee31040fc916485d718e40b1839505d64a041514405882630c4612929d16c1089e2ab85b483d7089c0f5838508091cbe2c19298870b499431c92d3091e00b401580212545089e0f583f9044e4b0424484bf070a1b3c3058afb0d0d0e1603f81eb044e4b041fc8489097e0e142ac8fc51c9611ca1c2c07f03d613dc11383f9091212fc203842b003e4b5c52d422780fe13dc35e81eb0dde18e437d838508ea089c36786b70b7e18bc3229104844f01fc24086bd0dde18e437d8995220907ae03f872f03d627442b88a2083d71cbc4e8822703d62a543978a8b08ea2ba454048058da6174c35b41eb80fe18e4113872f03d64aa423a90570c8a3fd48ae81f924d24bea3f6c04701c20252277c58f0b062ff20f5c2270e5e11d40f58c1b184e2ba460242278e5e089c2468021005600b4245926500fe2d7486b92ae844f1cbc277802d091e12fc00f807f0ae2089c51092651fea1af423a87ed08264bc44e48973251a293a3f6c475083e1fb2277c07f0e5e13bc932815d08424a8a277c47500fe15c4113872f144207ac3f6909b04a6415c3229265100a13ec88284ee900b43fc293842111dd1fb65428a8d15d229e2113c72f00fe089c4e885718d7a18e48e942278e5e27444f4807f0e5e18e42b8896b255220149328ff508420fe420992ad091e12fc7a2822713da1fb45754805872e170c31c92650d7a11d482b909b0c8a094c7a289e50842127c20992ad0bb6457431181f503f2201415289f693cb0e5c4f2496b80fe18e495485c3144625ac0fc85de944711d484d825320ae191403f926521fe) (ReplayFast.packedGroup 6 0x142c4b6841d1736286c44489730ada308a4b9c3130c92134c48e8ff3162125b65e8896d14ae25cc5448637134a29d24b9c64909a60dac4ea891d147114f64f2853d0a1625cc20e8ba5112a15b41cb8313144230ca4b9c1eb17a225b453484eb1721215e62486d106ce38c229ec53d10ae10741898ff290af0dac29ec9e50a1607ac4b9841d0a7a2e1c43484771e1215b45f3453d92e610742c1850b09d614f44eb856d1f72215a29ec9730b063c2423b8c250a79275e2758fb9176d25ce5e881eb17d225b61cb8809862620222b6c397062629445ce86370ada179a446c4bd091520261b990ca8adb057484e450b8a16293a29ecaf30b5a06ec491450b97a207ac1cb86ef2022142c211856d081e14f44b68a91147629a44eb880915062a4c18f909508ea22324b6d0110a161bbc1cb856d081e14f45e881eb12e6274c5378a4514e225b451b4973a022142c37783970ada103c29e8bd117662a1c4ea8a89149228e44b6c4d90c92247616d867a8a7b057429e8367193114f690d8fbe8a17142c0f5853d16fa2e542758b8b0d9f163c2b7453d83d6142c808853d16f62cac577858314aa402448e453d8a162ecc597853d1ff22e22285cbd103d625b4367850b17762f4c8c88bc68a1725cc5a98c1514ce142a4b9c4eb12e61414533c52b0a8a24da4b9cb61168e249e2c78fb88d9f0e5c0f586ef0d9e249c4b984cd14aa2ee42d54a558a62152c4924973967e11dc784856d1681249e5d986cf83d64044367892715ed1b3e80886cf12e5294608e8217067525ce4888ae70a8206ec2d6858716891b3e0f58bd1202225b4266853d0a1625245ab8b0c8a170e5c18986bb0dde141427384e90a16040c19d821700322e7435b86cf16be2fb24b6c96d152229a4541847719824c144b9496d94ce12444b68a5514dd25b64b6868d14a1299e5338a490a7a3fe453a49a58d96161c4d24bd186462f4259dc68d1795249e59d8927099a2d5a5e8d20d17a1331e200860c994f11dc8df4c3985b619e2617c64d0cf130ae0868328911b0e5c5af82db1856172c4468b9c985718f425185e700fa07d41404c29816e167a5e8c1610839125e23a84969753495436e4847897a122220ec41d108e2a2c0f58a67228e29d2423c1eb083a211c53989e514c62a542758aa717523ee2423c41d03d6211c5e881eb13ca10745f4cbb314ab1a3452a4bd1a58e29ba423c1eb14d2451c53b441d93ca10744238c1903d62f345e8852917e52f4661083970dde0c645af8c1d17de285e2738504908f211c50b8bd109d62fa4612c529172611dc8e04be9974a13bc7dc4bd1a03e30c250bccc1108f07ac612441d883a211c96381eb142e211a578c5470ff5211e0f58bc7228e2fa220ec9e5149e10745d9884709d63ecc5784b818c6e4902578d0ff0a5a2e2a423d25521fd107620e8af103d61a348118bc0883b2bc40f5841c906b06ec1ea441d908e2e0c36185830e0225c43248b81170a18dc20e840b106a4902578c1eb16fa07ac5e9847715e24bc45ea8bd10c6e49040fa8a61a4da3eca527c9e5149e07ac6148a6117662d6c7fd8bf294c307ac5d28a6118323ecc6184c29979a30965eb8be50d1a2e1a5d0c4eb1f652d8e00f802d08512cc6022824a949f0c644f281eb072e2e8431b8a4f21fe14fc2a1925b16c62cc45108b52949f293c8174bef8d762fba527ca4f21fe15245958b3b0d1a2cfa527cb7d167a2f1c5e990ff08ee293a5f7c5cb22752ece275918a97430e5c9254b9d8b9e17349554aeb95d629625bfc53f26212bae2a0854516c92a965f2918317c1298660c84eb17ad292e5258a53152a14f45394a4b94963d542a48a449497292c2a18a6894b3255448d853d126521061a18840948700643e9484180c2312441dc31f071d12362468f8d166624cc3078bc4891b20ec988848c907b2e74955483b97762f5c29b8b3c906b080c955448d96ca14ac5fe440587720564103c13f06ad07ae9068161084a1064208841f072e07ac18981210676081c9558019106a210441e883b08ee2ba441c41eb883e1064377839702c226cc208848d03d610142b28aa514c2290c7c88f9514b22a9c5318477151529665758a60880b2a0c52c8a91152610145254aeb96fe18945d04a4389a613645214aa5954a15242988a80954b294c2998a4694c329fc5308a8915d62a925d7c5c50c8e18c25d4c58115012e8e2c3858314e92e865218a4715d629225cfc8e321fd2e7605d826891c72e64471853b14ed0fb61f5823f07d92e662a6853311c12e465418a591f662a425c7ca7f1f6223aa5bfcaa50c4a29425bac09903152d6646d853514312cd64a6853517e52cce2a685330a92243a596cb2d0a76153c5a34b2d922614dc49b4b15816e4612190ca1b2046286218fc31f064200ba575c47715d12a3615f8268943b30bc50e915b162926ce35d91a083d705840f5484b883e39120f5c59703d51a3623b9102880b11dc66341eb884a1064208841f03d610145998a8d0d1a106442589b30b0e1b2c29887010c922d624d9c419168a152c49a484b9096106457585ab0b0e26ca575c4d3099a2d624d9c84b084a10441cb86bb093616c403e81af03160574287851117e219247cb866117e61b3c90089b29097109420c8411083e1aec3778b9b1732212c597864909b22e242c385311f323e4c330850d0b96)) (q (ReplayFast.packedGroup 6 0x24bc296854712792e665cc852d0a8e293c49f4b99949e2f0c5cbc53b1261240657a853b120128860b08b3b063205845978a21134e149c0ac8b8515ce0b6c1ea81af231e16ea510cbe7160e2f124ffd2cb1001151651089ff0a8a14bc5a84b8597ce259c2978c0e95cf2c2c297890a88ff128c839847f1fa92a862a18aa091a7153c4694a03940614b42a388d29407280c29d88d0925f2f0429d892e9543153c4924a21978a24cc29c8b4293ff246c295894093df284450c852f11b520065c190ff100122be30a861f154121060d785bc900327fc35e8801143a0584573920d173120065d0816116760c64400816117422b9c1cb8a21172e4572400c80102b222bc2de480193fe2e844578841063205640e6817106ee05f40bf85131d7a3a2c35384f90842104c01c89ef10020f0c1c592ab060a3cfc0ee8f391e9521060ac81c7039a0c640b0839702fa144c35386b109f2108420989ef108201d41e183050b6a40c43068b8494432aa45458a2114c52ece339871a9743207c457c9ff0d7a05644578a1d0aae2b9c0b08b9996762e645d04ba98d92302a5d0ca811516163c5408a8b0dfa298a5cec64510bd22be4ff81590aae2b9c2aa8161167622bc5ccca5f172f07e45caca190d9e286a457caa913ba2d045294801916a22bc4008b4110892e46112835c970b2e441a1824b03ea2e125c8cc21140a30325c6c3f708992e2e127916704912e165c2919b16f22e2630b8c4295231b2c5484ae795ce27fa5c2cdcb23352b9e1898ae6970705645bec1cf072e0ee48ef4b7b86de43f24ffd0ff13fd2d8654383348beb191c2fa4b57946207e45544b418c42192433c4b3f8afe16d24ffd20d167e058466089fe967f2f140b086cf17992cee60686cf18412cbe1cb8bf318461b2c3248703074e0e3c129885e960f192457d4a57816e16824ffcff917e5269e27589fe883b184c323867883d714ec5fa415982b210740f589a7241a309c5fa853b129d269e0ac841d03d6483487f8c26883b056490681eb083a30ec4d385331801269e0f5920d02b210744d348578b8a18c2346c53310ad107652b8161083a05640f5919917d61a3487f8b8d0a92104c5a448578a9a24e220ec159241a07ac0b0841d1835101689483cc82b30c640ac840502c230543678bf8880b215c0ac840514263ec446a4405a606101257bc6b109f22a12471c5d11941215e202920d02b22a3c50f46918d964c6a202c857080a238c3484aef900a00ba548c4f10b1e149438281311a19215e1cb8857080a05643488a3b177614ec4944691a1fe10160ac920d152a05649068397080a048419d889502ba2a420acc159160e2bbc57b85830d222cae2a6853311a52c4e3d0875a949f19245274aef82b22c1c5778b98960f43fc0ac4afd86d2218257bc16102b22a4c87f43218afe16b20acc1590ad248345778af70b060c84348c56f03f21a442ef4af7a0462a020accaf7241a05740b08c2117e6161c0ac88a518922c1c369897118392bde0b0920d17e6161c588894d166a4022577cae714af10149638a5695cf0e5c42bc12110ad2a4e2998b129523083c1008a871f52144c2048564950f0804107802e94eb1b4c11685d1088a1832537c17d066d295e2028a3721fd2026223860c880b101490681eb184e2f740b08bb3183510768118c04880b483420e8a1f080a2a540fc915d1861107690681610642483452b81611012483452b840502c22ecc8ae81f915151016906840518621074533c1f522b910162028a5702c248345378bb3129a15040dd8a670b5929be9068bb31621299e2c38bf2880b057445283631892101252bd20d17ae05845e69023178929567dc8bac94a32c7c26e4a4f8c3e19e68cd867904e6217a3b8c2ab0ee1292606d8673056240fa2c0c58122bd28ee2a3852d126d28de2a68f88943b18e44d04a05874e4a9a367c4f10d9d1e9e39b87a70b25275e31091ce93ab15fc3824973809a34424b6c5291ff1247e2c0891e86cf1b441b3900a9293134c2d849358a8204347be483585b620d248fc5350b5922462c1858717e1220e324885e90cf160c2c3893490bf170c31842a180c60a8242ec1f9064d21362008450907b011c095456d94aa2ce429a890c8a7b299c5a3852f122507ae0b081ea8a17152c5a1441d86ca32621b5c4c50b3107ae4f2853d06d61b5420e850b03d620f42b6885f109a220c5d08890907b14f41b586d5083a0e5c41e8c15182e192436183130e062d7c1d38c130da608b41b28e30907b14f40f5836b0d8620f45d48bd2907b14f41b586d5083a0c4c0f58397107a2df45108bd4907b14f40f5836b0daa10741cb883d0d860c4c36e85471442247a41ec6c31f561b7229ec9e506d61b5420e850b03d614f441e856d258e219a41ec313107a2f245cb8c1f0a7e134c42e8ff3161921768788948907b0c4c2c192c717062f8c2698ff315fa16bc0dd892e8a7b07ac1cb836b0daa10741898a510a1614f42b68025004e20f471683a7254a4b1c42e453d83d60dac36a841d0a7a25b41898649258e28145bd84d3123a3fcc57b496da58e2f2a29ec1eb0a7a0daa42bc365066d14f6963858322fa2cec5c2436b8a162f4429e896d152230c4448856d06d628741d388571c5925b629e920d03d62f94404cc21203e330229ecbd1072e14f44b68a83101230624b6c9e50a7a) (q (ReplayFast.packedGroup 6 0x1b4c90091b88a873af471b81431dd1123605f80c10ccd06167a58f171d16332c79641578d7618dc0ab83a104222ea20abc637030a055c1d18093041a49aa0abc1850c6e1aec4d08bc90d021914246841f02ad123641392870032206c36191c882af18dc0ab86890602158c6504157830a107c0c28bc90846159c0ab802300ba017c05880b90256076441b928700322dfc3e94157830a28745e484230c6e33ec207802f02ae172c2f1815f005e159c246844d0d4a1acc07c80f30a861cfc114858120c60d6a39fc3611796418c03a82ef0495160611e84a30f7a05fc6fd890f122224342c089128a8744849318f6723e6062a0abc157030a18dc67d8423081e057c017450b8e7e0d6a0abc6370bce07d450e81571496142c4b1854282af287431b8cfb030a108c5e4840f005e03cc08080ff01f2055c2b38b2f0c6e179c35d8dc71f0e2f2c83182cd05de2a7c5c583470d6d3e1e31b8f870d0d371e32291f122ce07646fd88672472371a7c3c23f1f2d197e177865f0d0d3d9e977848e979318dc8104a1d830a1aec50e41858c6e1aec0c283a3041a2ea689185e6969b172c597c6d3045a2a122e7c0dd013117361ce81cf21f90b662f385cd0851061631b86890c6e0614920823305b210442e586d3150906165a68ed3030a16fe2e78203044a0c6c0f94185860218dc5a6918505b2109420886bb0b7e04647ec8e45030a2cba5a0c1f512c52cbe37d854920ea02ba2dfc637169a0bfc1778bc906020b64212841116823d9c2938f8700460c740af8b2f060218dc17f82ef05a603041e38fd10b7206bc2df8233047e0d6436090ff07aa2c9c59185c51f3116fe16985e70b7e43fc5d483d51f332c445858a41155e13c418486969f0f3f647cc4f678a261a9c35886b50b7a179c0e38233047e0f1c1ac4b418c6e1aec37d86ed13a22d025e4cb4d1da60bbc18082ff05b210442128fb308963e647b381190a2201d43de8bc917423e1c0174bc9904e4a1440d8bc9107d3ece2128411017a2e847c380bd082210942b28ae69f3319ac8824f9786ae08cc2f386b30d4a0d6a7b3c42506020bfc7b34f878b9e080c11281f29ecf02640c5819b03b13bbe492854f16710b6631b82d90d1137663618ba88c03180435b4d51873a073c0c542d9a46a354416c8527060218dc650c5bd038e376216ccb4d1aa20bfc1808f8705de3bbc1de8ca105fe2d3416c4eef969a354417f83011f0e1bcc17786370d7608fc2f386b30d4a3bbc00d82d9194306047b342d985a643fc16c8d9919413e362b185bc9f0f18dc35d86fb0d5643845a04f6782b603142ca85b89aa318dc3448d51169a0c048c28ed31ecd354631b92410b9608b47ca82131aa13d9e31b8f870426178c1208233047e10a487083f70aba12347b88f5f1e7e3a2c71b8f671e5a12bc22f85ef01920acc38c4f8785de3fdc31b91150bce1a0433591e31f0e15f47c64f958da618327c9c0b5234d3e460cd816e9f1b03040b74f8b809e04aa7c3c681098a19aa599c4cd1389085e10b8b329eff0c4489e4f7b9e323a3413b8f409eaf2d6450f4e9f9d3e38449088df49e7709cc6b14f158c6e179a743cf3b1d0e3c527aacf3f1e9609d47454f39a3e21a1a784c6a715093b4e15f826a9d430afc1334e99a3e21a0a16cc2d91589392618983369c2f06940b74dc791fe259447688db1567096c51347d39bf61f4a2a4d0330316371c0798d3f009e4a8c05745438a922acc2a18abe8a9314fc2a44dfb9c2e3a846fd81471d3138ce07681369c630be41534e179c2e382c0a68ed29c2f05040a18e169be32a9c4ee42618c5609826e3c02d00521bb40b7906d018235b687780ae9a3b0d747f183589a1b13bc5f985871831295e0598a5699432c446608afe97531b2c5d442d985b21412599c3a116653096168866a983f0eb41e749a79e223dfc1e58f5685b3269c16c4c01a3ee122a5fcc3ad15752cce7df831516652fae6e3835c97d31b4c5d086b69667045c19b4b2d95a6161c5674ab196662cb22a4c54915612f5657f83ad15892f4e1ae8bd181fa1ada5e5c0b501660f1a5e4c3ad23052f1e7a58f1704e63cfa553ca3504b62a9a5dcc45708ca38ca18bc117005d0c5618a8317005d2e8618d8ba0877b018405d83bc97430c740174aeb80b2423252cc1531ad9293e5dc8a4e8a172bac52c850b17ad2d067f580ae92032b8432a8adc91a7234c4804b2f82ae0312573cfa9005e04642894a6f8126128a1bdc3ad06f5293e5dd858f178d219e43389430b1e24da2b6cf8b0ad928860d5835681ef03d407b86b693ff0c741ac49f9833e0f1a4fac3ad21110ef602f80b9078e0d5a1ddc3bb077927ce1cb8a6e92032b9c57f48d3920214b4480854712050e164008527070a0c0c0ac43859002149c0ac8161070a18e42de85b502fe11fa1c2ca210826234c4f98385205d27ce400852711a62884209881f25623032469c8011442104c0b089ff149e234c4f989f891a714dc46949f393e627d42c7917c93ff20042938161063227fc40f8ba0949f293c8178623169e14ec48c49ff900228842098b2f13fe2de4607853912cd2cbe510841302c20c644ff8b2f1682192457d8b5097330e9c3f24a219002058451089ff125e2cea510c80114422e645014bc1898211ca510c80102c20c6451092cb17432cbc3678a18944320044ff8a20925f) (ReplayFast.packedGroup 6 0x2f1451b835ea42f1af435f921724c6151c4cf810714c94a060289254a4f7077c156821ea4e3127c2174785819e22242498784a4db065471952638d721afc931526b83ce3882932c49319e5498e54086b90d7a2f1408889b6a4b7011466752558d761af4667524b8d761ae435e8bdea47f18644ac523791da07e44ad52358a7e151c4a85223935604344c14bdf97ba2f9c3098be097b31aec35e8bdf0c32187c5ec4bdf8d761af45ed861517bd445e4e58613139d28de35c86bd0d7e28dc540922317890bbe1778229049d28de51b85470d76445c49c861f127d445e51b85470a7e149c49b87d9222d28de29386bb0d7a2ef442d861f1786445c51b8bbaa22f1bd488b52298b021a0288bc689222e16f2911c10d1281486e2a38938a43304344b352178d7a1afc47088bf02222492909c6d306c148460cd90f2a4030dbc43051f79d220d828f5c6bd1f79478e35e91df86b20d740d48bd3027d477665b857ca38307e48e64d4b803e352a04ec047013946f62e5840f082a2cba8d7c20d0c7e179a2c0c4c50b0117d630d85f4a34f10bc2aa842a86170c2c19441c18b4e07028d0c6bd231f1bb437d45cf807e173a8c5c6490c61287631f8a1ca30713148904dd586ca37528bfcc0b12c214bc5f0517d8572088a80dc5ef2035391e25b8e46a2cb0324035515f8322036439e513f859609ba89dc369225708b41245123a2fe2c22890c2d10ccd1de63898778a22b484c0a981471dd1444e0198082a22307c41334e9d828e3a72883c27505560b82681cd0305c1132e26581c2a1e310ac015812486e30dc47e250ef87ea12bc21f50e1806601a2865c5570dcd432623a857ca17f020446d509d82ce422e00e908aa12b069c0b3508d8ef61e1a845c02b085534ae0c78d2b026941d603c82ab04e64102837c2ab05cd416e022807508e216f282ac0e3033a07626abc0d91aad40d6020812aa03f12ec1ff8450a037424c21f900b8022005c6554d8d88aa36327fdd1f5048d194637c86888b1719442c587009fef16542da4ff387220eec71690f907d127f6069921900d5233e50088cf21fd1dae028876b0431233e4fe920d119e280219dc3930675233e29d88ce9fd708442e58f7f866a3d8637c85e69e1704848984a07940e235429f88d09dff284450f854111b5281e2a68547140d27be50189ee9df71afc7bf4eeb8c3240ba76ac0e303a93b1e1e083ee9c730e6471c4e9b8732084471c4e5586c6403a71cc3631ba9388602892a29bfb17cc2f68f629bcb0ab47104d279bca074a682c19b02cd32d60bf819b02ce008c843476d81b61db2592c05521912a4606d82e309be1e843be49e9832e145c7194889895e0fd421e486f81f23b12436c3d90df5208e0cb8d26903b104c8c247f580c2017412647ef81a601aa192c3250d2d1f363e690d7203e3fdc3fa8b25017a02e42cf881d0fba017c906886f10da1fbc41183691dd5208e02e814306d238e23f7c88900c2017c3f783dd10460d82444c05f1bfa222475181471d3522260a1814d1da921b63ee80b90162017c0ec88311bfa06ec75181431da91fd63e68023003604940818527103a483440b87f500c2058418c8a911111208e18c87f58e2a208a3f7c06100be27a41ab47cd8f9a43fc80587cd8fba1f3480f853516491f363e680bd0172167c80f87dd00c6017c2c3920d1caa3bec76381430fd11f363ee920d0f9a21f47fd90fe8f9b1f3443687cf017a02e42cf8e55241a1f74058805f0fde1fa429a8efb028e32d478847ef80c6017c7758f6f0a323d823e7d1990fb91f363ee80bd0172167c011801b1e1648343f78e550f9e205c299812500be3bec0be8feb0f991f3e72a920d0fba017c3e78d050fea3bfc0be8efb0fd23fae0a38f108f9f3954299805f1df6040c011801b024a05840be8f11028e1f3a3f7c103100e1fbc682c02300363412785c7dd0206008c00d8587100e34142c387ef8e2a1fba40ed20d103a402c40e887d1dff1f7429a87e8903b3bfc7f590a9203602f405c859f241a20743ee80631fe63c2c0dd87e89fe73fac91b4eff9fd642a480d80bd0172167c906881d0fba02c40308ff30fd207640dd8efe9fe742a480d920d1fe5407e906887ca03742a43ee86d110dd207690688308fdf1fbc0b0881ca02b03b427a85249e0b3bac7828e38a017402c3ee4feb8fba40547f548739e8a21ca80ad0a9201714cc7fdc54d0fb13fde9068816837b03440de8c5b00d13fce36087010be61b4c455486d8fba161c2c1886c9fd748341b487dd017a02ec05c8feb116a167c43786d3115619a43268f769fd7018402e82ff049d21be2c3887c8fbb1f744374fe38da60d949014e1b8286050470d4fc380c2017c44ac6b30d4a0d723eed20d112a1f7429d86c7241a1b7444a4fb3812e0a9a7ccc6d324053e5e03180610c153e1e1cd8fc29e7b12a479e4f3785623cda6e3c1411b8d2dee1cc8b7a9aeb06b46ba4df9819a37e24cdc63f133539261c98e489ecf03c47494879819221e2187c0572115097612e830e9b8f063c71947c5828e3cf422c8fdd0f8a0054002905a9997010c803497f92fe0f52650c04f1fee049a5bfc60b0c12292e2e88448943b08349204911808201d2406c39f101920de67d91b890370e7c37d47d3809e10a23dec3090e7f041c19444eb89d604242834581858a45c22b3c31d0636)))) (q (q (ReplayFast.packedGroup 6 0x322c73052f5847239a2675d07d1ce517e603180c522920b341618e651cc6399c03c81e319d6034c2fc91fa8b1b0aec25284c1097639d47388e6f08ca0354222858d09c54bbe06a8b24a5db180c975c4c308a138ae22f85ef1c554ba61cf900ea5cf039c43852e384763e8c73352df847a39a2008cc911ce6011473b80e300ea11b473880111cd9419e229844e99d717bc2f68e6d19d639e2009c19500ae419c8528783194a004c10f5067801a003c83352dda5ba39725e8c0fb17a14b761a88e6aa0bb417403550998956426296dc05d01ca031296cc191055e1eda96bc079056a429220bc0a1015612a425384ab095a39b47378e751cf2407c2c084171ccd4b5682e8222a2831dbc8a052d39cd20d2472e51d78bde39da8bcc0371fdb0354035401181c63c7402e84a900b645e400883f51cde475c7f684bf25a617bc73182cf018a06340d0819f1cea39ac2d2889322f94b4e78e84a90882146492cce911cb945e68bc91d79cf2005c8be517981c63c742548fed087e10f42f785190a2a398c72e8e75059e067426291d69fdb038c78e805d09521e2c6c590590f3649648bc8e671fda40c292ccd8b0f363c7425484c51cea1694818917d9cce45e61228e68a063036c33a84e29fdb169473a81a1018a0aa416582cf1cca398c0f185ef043d3e8e00b8e769e3b116422a8de9192239ca786c27305c521364268e6c9dff066c72f4edb868639a273fc07924b135ee7f682229a77036c15d84591c8d1e062bc8ff48bf317b485b87690f0234ec31585f91cdd34ee6bd8cab895a39c2436c6710bda21b403c800f1cca34ec1c582c904e209aa436c2ad00b232ac81f81dd03c609c48978e648bff090c73445f99ce2005c7368ff50bfe17e473545ff833215e473a45f98af239d40cb8e5d068a39a22bac003001e3e8a20bc5e90342130403186031cc639dc15685ff018a39c40718de908ca111473784171929111603d84a721e9105e73b8e7101c637a423286031cc606846448c870aea39ac20b84450bf217a4031917d21061c740358031027e03f45f445759912321c52b8575082e0d3c7eb45ff9cee180c73182ad0bd20b2c732807903c642dc65587690f4217fc73887ad894e189e64a8e6e8bff068426084530b3e168c7388675094e1394737858989224b0220bc3f71cba211c3018e6300c6160473382ad0bf217fc6448c87093a39c406d85891cd6065420b458983420b4443683c706321adc2ba90308a0315e424744178c06398c40583f9097a32246438501082e211a280c3f31bd211b422444179ad217e403183f9082e104c5f480fd0aea14021f9ce5d22b2419200bc3f31e6e17ac22b82b10ce6036c254805b002e10fc3c58d8b0f5a1ebc3cd86270c523c3427190ad0b12429200bc6730562036c2f584570952016c008801708821e2c6c587ad0f36429431484e30b130ec42c69016802f004433982b101b6115c254805b002e1e6c85284e30b121b2c1d88704802f005c00486730562036c1f982e304e217ac22b8721194a01ac10f8de91cc608dc7308273189239921f9c5eb08ae19cc06d84a90eee1df46c587a1226a11043b684e307e60fd42c384911cde211c73a4e119cce0ac406d84591c8e398c7088e7b846a39a2708ce671cee17ac22c86730952036c730803700d63c7439287270f5a1e84314919909c52f3e2548e709643363c2da4335866a403c0268126940f151c2a68bce93a745e458e496f9e0638440a58ed092d3034459048d191a209dc1398e7e91a339ec13a8eda9197281c77f48b99172232c4b7810d12d1232e083810913a522e646888b90222232a968c4a90b52115427152cd81da0c3a965cde71b8217cc6ac52c980a210ba828c0c920a149c602586bb0d7a0fe4938455d8b4615726e2c0d508c6138c84880689a9b35342f685ef1b8935366ae85eb1a994b1e58f84dea4ab012c92a4015802a10f2962c0ff02cd4afe873839d02514aee07292b7808a01d2958c2ff04a14abe116824ea55b08446ea52a9836605d2952c5550b793b260838ec89f0f18fc7c352a18aaa144a94fc3991ca93aa613b82751d513ef63208fbca34b124c48e50a38b8a387a714c5c50c8e387e12d86309bdf07d414e4ded895e46926f5cded1c3e37ac1398dee9c3f09d413b8e1e9c4f1aa471347b58f6a1da25cec639173a1a0270ec39b214537b66f68e1d04f238a294ec6390945282e31e8a0a9eff1a943548f7ea5370bd431d8688a53300ac27e9095a12a15f294bc4a308ea470a946c395251a098c41d528d82ca00ba945c2a501c2025a944c62123510c36186810506512a5e63f8a971bad486635c86bd0d7e2aa490c8be6a50b038c8b34a9b88b22a6a941c6b90d7a158a940c6f50d112a6e9408dc0952f11646e048af915e2a5c30c8a9aa4c715e47e651cb81aa034c6c14a37a1da182209cc0ed027108860ef82208bb71a4c193435f86be28dc931810d25061aec49c91cb0bb54a0e35c8940a4c71ae435f8a810d7e485e2a388e086bf1af435f8a6506be1ae435e92170a9a2f1290bc6bd12490d7e35e835f17753bbe17a8ef086bf0d7c35c86bd1dde2f121afc6bd124a485c51b86bb0d3a1a6437b86b90d7a1bd40a2814f02a22f145de91c114060d7c5df8da119f2346c63f81cd033a091411e8243053e3e5430484470596475a1afc6bd0d72) (q (ReplayFast.packedGroup 6 0x9be92c80a11cda03e472e85191ce604ec7318fdf1cea008c137818f032a397c73580110b66402c6f48e79058239c469d8e6722e20f7c8f942c181861ce2137c0a11cda04ec73182c1061e39e413791d721ea04ec3998e62861f04ec73180a11cda43d42f987331fbe39d4015807b1cde12f428042c19fbe39d401580c3058201ec2808e6e858304ec73180f91cba015c87a90a5194a0b0473c82cb25ed0b060508e6d21ea17cc111413b9fbe39d409d82c71cca0b3c73c807921ea0b04733930701f2397402b82cd1cd6065439e8379061e030c00985a0861f028473685690af211f4737413b9fbe39d407c8e5d21ea03ac011801324b204ec1878e7904de13140628783031e065472f8e6b14ae167c0b281d1078d0c3e73890931bd2028473692f51c2104ee7388fdf1cea49640508e6d01f2397487a85191ce60c3c099813b1cf2424c6f481471cbe16cc2cc8e6f00f6181209dc0f91cba0c3c0998fdf1cea49640508e6d00ae43d4075826f098a1cdc7ee813a861f39c492c80f91cba43d407584871bd2004472f818f212639e4137830ea12702849718e6c890f03e472e8e7124b243d40758487061e065497f500b898a1ce22ccc4bd24c5121e0508e6d08b23f7c73a802b002601ec0018e6f00d212f42bc84870e4e166424887a10b4613727efcfdf1cc6402c07c8e5d032e0284736851d21ea03ac92c878300f239941c58ad8a017496473580a11cda03ac07c8e5d1046423c7ef8e63032e147402b90f50f064b5c73282c704de1bfc73c4fdfa4b23f7a137c02b005201e403d8e6504de39ba7efc0f91cba065c0508e6d0a3a43d4247d1d70e9d09be25f826f02ca123a3a7d0932016110a2fed2df1cc50afe391806c814b0e2c73240a181f2397487a80eb0056028425284c1097639d47378e71032e01ec98287830a2e39cc052846b0899029605084c11cea03e472e84a5032e39c498280eb21ea12ec737807b0f06015c39e87a1098639e405b801d088e01d46f48e7708ca19bc87b40a18056112407c8453014a3f74391846d1bd2028473182bf1cce17f423591588bfb4c1c03642bf857e32ac7ef40a188da37a40528fdd0e461d3c82c845321ea11442fe8e6701420afa2fec45321ea040403544518fde0406003821c814b114c07c8e5d0056004c6448c87263a39ac052809f0156065c0c78e751cbe004407f81011bd217f47318451263e3f5c8ab85f98bf239e298fc2bf1cce43d401580131912321c22885e91fae088c73c87690ce61e8427185a30b3d17f616685fc814b4c74735845301f2397487a80eb0056008c09a80a508a237a42f481471cbe39a47389305082e4c441a18e62a63b114c07c8e5d21ea03ac0158023032a04d422885e9014a37a40a38e5f1ce2105c9829311045a398a988c5750e650296008846f014a397a15fc0f91cba015c87a802b263a0b0416182bf1cc639ac732819500f24c4492c90a4a63b03e472e90f501d6008c00980c525b6031c0738e711bd2397c0a3818f026a0c3c7ee80030e4601a4834c4651ced17f60118013018a03e472e802b1912321c0cb818f1cea397c83480ff0bf94c6697a8e629fbf3f7c73c531581ce397c0a390648bfb17f42285311994a278485b45f98bf239da985cf1d1c8e37a297bcc3f1cc94bb62558e70a4b34c1473850378bda39da302c4b725c637a422c90370bd639da2fec5fd0c0a1ada09dc013104604d409d8e750a32167c73985b325ee397a87ad0f525ea399c15792fe9fbf00ac976460182763f7c44445fb8bf6180287ace6305663994154802904de0acc73282b9071639aa822c19724b13bfe07c8013027d39ee0c990988b1b17b415d821f0ed21e842c64e2588a616a49828e770cea162427246278022397c261846f0c4e17a42274627855a035c0ef821f20b2202c73a84ab23d201ec3134ceb81a209860a98068831b0adc130401399d637a40098453262a06347364ceb802639c498a8e6d0182118c6754e1588de3252009ce71002612ac98c401380264c2a0c6c0c101660632009ce71260a3bfc70a80131bd10636224802100e9004e73d8e631ce24c14009818d05721cca052c1491ce5004e7389305262a39b473d8e63018201ec0528e6f07fe068c0d281a71cba39ac73a80130a2e11242378e729c2b066c72f8e71260a3894001800d0346069472e8e6b028e38548224e258336397c73893051dfe39ec731818d1c4a43d473a82b9055a169c735931100da1c8c38983cd03854c6e3d084dca60b035406c93049dff17a498a8e6d1dfe37a423693151cda03042274eff8bd24c5473680c126363bfc227531b9cf6398c15c930a9dff3bfc98a846b1cd94c5698a81a31cb94c5698a851d2633069c73a5315a61639c40cd8e5f0952036473d8e630572475c0095313889e39b2988c19f0352397c0a38e5ca61706947354eff9cf6398c0c681a307e507c60f8826e9c4b39ec731818d035606b40d08e5d1cd6389472f4e7b9cf63bfa97dc46525f539ee84b8e7b028e4b4a983c0d701a64c1672f80111bd14c0683e8e6c9cf74b7c0d28e69069239dc72e8e7b1dfd4bfe76d8e6aa5f712ac59247518ea21e3422052f7828e425e96f8de89cf74bd473d8e791bd20344735818d018202fc73382af0796425c3bd82e70cda199a73dcde901a239ac97a8e670ce21e1c3bb8e7b0e42) (ReplayFast.packedGroup 6 0x5c06380b700ce45640a38e5f22ae123c980400f802e02c4050800f00261c740188769194a41643c680a300f201ec732926b1cdd028e0088de9002e3bfc72e81471cbe455c8ac80c700aa42948f481331cea202c73684591a86123a018c0171dfe39740088de9001e051c72f915700261c74028821d002237a400b80b101420774003802f091e0fdc7364013801a32246439083043a30fc0ee8e65225e0a2414686fa801f003477f8e5d002237a400983c9001e1c8c01887131cbe063c0bc8968801f005c06380111bd2019c0518003001d00c61ee8e688027003400b80b5002600c400780a30e3a420c1e38c3f0149028e00b8eff1cba063c72f9157032e39d406380111bd201b478e84631cda202c739400f801e399c77f8e5d002e031c05b80111bd201543db90a5207a2bac38e8ca5000e01b410f8453086e17a498940319dfe397400b80c7002237a40519064801f3bfc72e8017018e00446f480e71d9a397a006ceff1cba39ac0ca8017018e02c40088de90142003c731803100f201ec0068e651cde07b47108e6103c6455c72f81470275078e05080791cca07b403d8e6f002e02c47108e61001a000c77f8e5d032a031c05b80111bd24bd4074813b22b2078c38e904920fa39b44118e7503cb16cc2cc41e3802237a400b80c720d201aa09dc13520be322a018ce711dfe39740ca80111bd2005c06380b1014232246438e6906820d2c0188e61006e41a4592403183ca4502007ceff1cba39ac0ca8017018e00446f48d091dfe39747358195002e031c05b80111bd245640a38e5f22ae039c733907d1cda11640188003001e33b43f741018a6614fc57a4017820239b400b813b0982411473a413b820239b40088de9002e3bfc72e81951cd604ec0098063032e39d46c785f8802f09bc732813b020239b403181e3002e398c15680111bd24c1c02a801307ee08ac852807b1cde12ec06282cb1cf208c42f48575058f114c64a4231802e398c81b837e845704047368231089208c40808e6d097639bc03d844d0bd208aa137c13b03c6005c73193071b6508c60088de903c6005c7318453058108ae09d81e3002e398c15693070e6504ee73892ed1cea078c00b8e63055a4c1c0088de91dfe04ec1378e6b020239b403184ad1b1e39e209dc13b25da39d209dc10108f904ce0508013026604ea080ce7103c6005c73182ad002237a498384590952475c38c403180aa42945928ca50201005e0f182d3002237a400b82cf1cf239c40188e111cd900c60188017059e39e40f18e71059a39ac1638e6505524c1c0088de91cee11941f9822b1cc2449c1bc4031802e0b3c73c81e31ce20b1c7328079059a39ac1548061260e00446f4845307e639840f28fa31cda39dc0188e7504620c3a018c0111bd202840cc92fb0062121a1f9c07900aa00dc13981e100d61c743928d1f0ef644dc12f850105c20eac32587b686f307940088de9002e0b1c73282cf1cf201840508e6f0c56014401783f71cda117c2f5822b16dd005e738806103c60b4c0088de9002639dc23280c506f239b400b8e79098a12fc73a8e6f07e64b4c28e8601111200143c68727091d14061558f0c83c7078c733448f88b23fb20f1c1e31ced112e6dc8fec83c74c640f180130bda17bc73c8e6d05430b1415041e383c600446f480631cda117c0308e6324b2112c730823f1cd1112e1108445806e41720f1c48f1cf200446f48013088a112c731860b0576078c87c80c51cca49641618079216e39ac65285011dfe39740ca8cab262114060088de908ce39cc4058cab1e3e39d2225c22d088b4c642478e79002237a400982bb03c643e47329259216e420c38e84451cda12dc2804445a0ce00446f4806d1dfe45641fb846b0895078e15d80111bd2129492c85011cda130425d8e711cea39bc3378465088a16340cc81e31cd639941c5916d03be3982280c45f0e31123e0088de900260b1473880c5260a129426184bf1cda39bc86e878b20b241c401b8e610466398c0088e2b1bd1121e1fb802e88a30ac48524011a2fa39c42fe80a10026004409d40a7855a12a422b85ef20621e6c6c58ca51afd004615693071cee004472f818f014e39b425484572035029e22880111cbe063c15680591cee19d498380a7090e39cc23787ad0e761dec3c38e6b1cd221b41218e790c4e3982243c0a70022397c0c782ad00b239dc33a930700ba118484c8e751ad201cc24384ad094e39e47378d8f1c4a39ac846879e890f0ab402c8848814f0ab473b807b014e003c73783ff0976121c739846120621e6c65289e1043d121e03d8e151cdd11460088e5f0026168c2d38e7508a201ec2ce8e6e88a3004472f818f0bfe004472f85a91ce6169c73a93071cee39840ef845108fb202c7364451895217bc8fd43799cce19d498384c3097639e4737837903ca07b47308ce51cc90de625d8e6f098239d42618e79260e02841f9909708ca0de21f9c19703324b721bcc07b05621294592803107ee3f62187c4c119f90b061568721194a1142137ce5d032a0fca09dc13f1cb902860508e6d179e39c492c826f0276398c0508e6d01f2397487a82c11cbe063c24742c1814239b409d8e631e3a008c1608e791fbe39d42c08e67002237a48eb8de4858339c40508e6d0276398c2f9925904de03e472e90f50e9e063c72f80112615))) (q (ReplayFast.packedGroup 6 0x483441887cf1055209e413805d0ab637b277fc6b7071a444273ac9a91f010b2616481f09a1f00ac0118e611a1e37523e0c4930f812e8e571862115712a0e5d18e7515053be6040800c8ea30fdc23680b7089104de3a881369dcb12dc2204edb872a0e3a58fc4a70926137458f8086859b0d1c1664ed98dda1adc27fc4ff09fa00ba76bcf730ce63d2a766c4ad0ce6138a754c5bd034216d2137c26f015d36e64b38ae31b722ca2752cfab1d0f30cc607852917cd39fe2b28f469cfb01ac6728035001939e63fc904f06b12e5e2968b969cef06941c492c49c8f03247234e758b1e29da739c07f05f539c65189089145528b613a8a2c9cdf1144463811111d539b6754800c9cd728ac5188613144939a601a80d1029a019a733c07905564292732cab116ca14d448d4e638d12128c07086e09cc30d948984e5f86de173210ec6b509f213ec543821c996f2ac44a08b510a962ff22bbc577196e144a72ec6a90d661822370c6e10945395605b80c103a538c625f84889c571be47c183a3072a26241cd8991136e273c1d686cb0fca2732308c4010c213896112824c89d715042754e198df247826f7c07d1bdd15ae067856a9c2b0bd42184e1185a20f1a6fbc99b237137b60318473104d37a60088f709bcb07fc105802e8ef3035c1708779038515ae24984a70ad504266f292230212041c5394de59266232408888ec86f30de44b34c2b861230aa6e4cea51c363b5a6dcc1b3183d0ae615c82b51e4136ce32a9238853b3eb414e4daf8372307a364c3ad231907c635486a10d5e1ad40f8452389e2163c29145f78d9217da6bfc1bb183d350e15691429a7f0364968448389064a6269dc0cd220d25a60c789689a4f034c036476d895a1db259ac6b1166915263778548870b175c1c24d09895e48ba67ec46522f12f665ec924a99db03248704ce5806645924f4c14513d1234631d88d08bfb061c2fe45ff82fa17fa670c1a32085332e35186ab0cc2183426186ed1fea44840574cab80ba332a5e9c31d17a529262568a48966b13f478445498de615224f9c31313e52a4e5498b3496a7007467048d1873638c22a2c8d10a89201618d8804968b2d142c38b5299173254251405381be014a644c04d200d321e13a9112986b012c1fc849f08553096066924e98270f5c37d4bed8d4e38625e7c6370cba111c97c4119823e04644714b898c7647aa5b5c1590c8226825b1c64d0ced072e1ce82fd03960fc253eccfd08e51cae0d0872a91d3172c8ff8607059e2d8a407c80f11d229f25b1c4c50ccd2cf61b4828c967308b494a4af5875a4a9a577c641244d2bae35d921c95bf18ec7f34aa18c2e487a54fc109221929be08491d491d33ec44744a3b8c7e0e6c17992bc941b07e443b49e19e863a3c13a8f4e93532604621865518892606324864d188117de2e286550bed24a6040828091a3234429b8aa091a3234429d854716712346486852d121d15b691486888a7b15b429e8b3d125214e45dd47378e6e234473e496f86ca04a2436c0e703b1213677e8edd028e388a2edc5db0bb9206e23a82fa86c70d8c6c7881b073a0da433fc2fd07e10d8e40d839d031640440d684c50b3e34fc1ce82d1098a491c1b183f10cfe199a1b1c01b01e621241b192a50255212600c8823a50e290c87f853b1071206e16881ad098a0f1c0b085a08f8b131461247b989521f123d6c18f037d1e2e0a38ade8cff19fc37d4783863a0c6c8dc476988fa1754800801f02491d9e0738d268e9f059c0b681a70af91cde03e88d11db209e4772471980fa09d4743440188021122352c0b51b5d192e014802d16c6282c216462b86624542313c07b1bd9183e3b38c25071d18161888efb15dd180e1cd863b2341180607981688bff03cc0cd81688bfb037c2fcc047012d17ce200844c802300446fb85f30c46187461a45f39bee30f42eb8df71711167627c8b2e8b1b18ec95a4581873238e40268e548aeb06cc1e7454381c2093a1cfc39f04123752280c399062238e41b187b907d1121e35b921301fa04fa23ec02b00420492228c451021204344c044519352041c53844179462287c2698a00868f183c1a385470a9a2eea1f9d23514190dfe25e916e86f3273c0838aa886971be41f443478c1e2ff4307854117890d065f6858718250cfe4488c1686770e441f5430f83363b52166c2cd12aa24cc294894085ef150c17b8e9502a2380a17bc14b028a37d2166c2cd147624a2166c53f1f110b2e35386b506b50a361ce910a84df460c17b4231856639fa115d11512dd088635f881a843f1bbc54f83c6843b0e8486841e3835a167a009c12300a2004a0efc64114dd04ce35986a506b103a625581990f6d02ae1689174814b04a474f40a380ba11c457340a1893e2742018c0d708a1005e06c8dc880232dac77c8dcb16f1003e02592a2801b003c98c8e69001a39dc77f8e5d002237a40188e5f028e005c06380a11cc2322c38e9083057239ac05680b71912321c1a3833f044238ac2f4884c81430034156823f1ccd00c600b80e7001f399c00682af1cd60ab476d8e62801b00340558eff1cba005c06380111bd2003c7319315001a39c400b80b10022105c074400f9ce22f3c73684ab095a39d473c8603061d00360078e631db60032009c3130675003e0078e6103be33b40078e61002237a401b8eff1cba) (q (ReplayFast.packedGroup 6 0x87610e85129c430bcc7fd91689c0319c438147c9806e1f226fbc1b923a937b635e8fba9bcb0e6c8134d8f92fe05ea6a1c1f9020e0cb265dcb79123232de7d88b4e8adf2cfc2b74c9b81e64062644c0d520e1237652988dd0a76291a5b6cb6d122a14ec5a44be9824239225e8ce91213d2e8638a8a529413223c50487d883130e8c0c44b61849a2d841244b75849a4aec1244b6181ca01d215dc2bb15711676358859c8c231ac435a8610964332448fa818a95cf2db455bc9151f622d2255ac1211cc11c2e17e870a950f07442de48a181c2026a00cc0191141290e00c906a9417006476c44ff803213fa487c0191911087600c821c91c700646f248b5803237da08cc019023115b600c856c89670064259478380321e0a1bfc01906fd192e00c864a91570064471460580321812007c019001d229e00c8e2081570064055489f80322c8244cc019251921f600c8be890eb0064872470b80321c2a41dc019107521ce00c8ff2906f006441b486980324aaa42dc0192545085e00c8216877700641dd484980322b9a18ac0190629211600c8ba0907f0064543431f80320c7a418c0191415200600c91708feb00648a447f180323bd23f4c019210d1f8e00c90d88fc300646c747d180323f423e7c0191f7d031600c80c4805f0064017475d80323ea234ac9eb100117d68a3890e893b06cc1ea44018c8208821f6caef07090f8635f831108010dce1298a26862f0bcc3ec42bb956a187c55b41898c82024c152413b80322d8205dce65196d02e637c92be81633e440c54063833605f40e940618bfa061c209812880bf034c09d405d9976350a013c019023a0c5a012c02904c63e42011cbd1027d00669068018803717142fa401980c6017442487d10f9e0f841b98019073a0fb400d80bb106200941d380271f2e0f84011812b05761b0c3f886d8804f006400d80bb004e01842178025248e20c41b990330172008c34a80b100be304c5b5849d031205bc3f0857c81631f3c1f0837300320e741f687cf07c20064012924710620dcc81980b118261d741b14695803602ec1b98023004a04ac1b7801910620bfc1469183109d0f8600d80bb06e6008c012812b06de1fd2030c373003602ec011802502560dbc030805d0d2900961b98019073a20c417980b100361f3c5ba87e30f9e00941b98019073a20c4819818b09420f823f1c7cf241e1f8a3e7c0bb10920dcc00c81cf0ac21f3a012c01b0d7e20c41b982f3004a1aec10c806100ba017c1ed824c80bf0dcc030805f252902ee1b9836910921064418837305e6018402e801b004a20fc1b9801902424a7a00cc83106e6018402f80230036006409287e901761fa43f1cfc306e6018402f9295074e20c417f80631f2a1f8a05ec53b1d9102ee90783df06ad00661b9836f10620bfc05e80bb00c2017c94a8e391f320e9c33482bb0fe200647bc42bb90620dcc17f88b5211222aa00cc37300c2017c94a836f106238e41ef83a71f321fc400d80b110620dcc179809505fe1f8c02e884500323b9c74682bb1c752116030805f00ba213215dc2bb1c8d20fe10c824c8fe308441b982ff108a20fc3f888458c2a187c453483f86e60bfc108889e9063018402e87e9049d20ae1b4824e8fd30da41b947e7873a42e23f1c7e90fce49443f148279fba3cf2411c1470282312a40bc52f1ff11f36841871d0fdd0ef6254843c86e70ef41b987cd1046149c41543bd9046209c1b9c83110460ef441f83bd10b61fa41b98869021a0d9440b43739062208c1de837310d2208c97e887c907f0d9476848318f9a006441f8823241a006442288278a4e3ff23eec63f23d51f3643987cd10610dce1b988268f9b0ef443a87cd06e61f74030806310e6182c322881110f921d643988230a4e156c2aa887d10d213a47f188690fd2464c40b4873a1ae208a415d0db10e9208e415887300321f3c41148738032326c3e7883e905720ac42dc36d077920e62f78e00905720ac02e8063003211cc4224831a41a4a1a415c82b0f9e290a415c7cf0d8a00647d78838900f0e8c14f47f18c3222623f0c6b10d4e018c030860c8fb30e8c0498641054d1f5e04f80688f9f018c02e84728d2b084412643bd8fe21f3c3f4882b0fb21f5c20c87e11e8a1f8c030805f0d2a0ef23ecc7cf0fe21f623fdc193037d1f663f491470fb11f3e3f8806300be0174011801b10b61f3c281812b05ee3a7c91585b30ff6205c43e810d1d2a3adc28e8ebe8ff7017c02e801b0046140c09582f70a4e1fec7d888068f9f216c41587f10f9e017c02e887310d23b4488a883090e7216c4398dec9da315543e6487380be20ac03083bd0d2a106436186dd0a7621cc43a4ded80be0174011801b0256435c17b485b90b6017402f8ded0fe23b44434885b241e040c8cb887c90b71fc442d887d0fe23b4442d88691e0a040c8cb485b9da2480c36086dd0a8e14ec42d4f05817202c489881d29da320ac05c80b100be017476881d903a6155409082f69da320ac3f887cf017a02e402f805d04563b9c2aa87dd03763b44784887d0a3a167c7824f0980be017411585272152480a415c82b0fe24a1c521805f00ba37b686b822a9063018402f90c506ad20ae02f806106ae0e9c0d783cf0f9d209e2ad87cc8fa3149c23947cf8f9e209c41886c3105637b429d87d09bdb209c36e88308f9f) (ReplayFast.packedGroup 6 0x29922ddc52d242d0f1605e822d0cba010c07e865f0fb61b541e290ff0a4e234c41f87f0878b02f402180fd253608b432e865f0fb643fc293883f0fe2280c2dd8733078a24945de8d43133d0f161d380bd0dae14ec4be81f912c623c41e280c5233a4892399c52d117d16ee05e804301fa4a6c87f87db045a197432f8527107e1fc450185bb0e6622fc492899f1183041c0d98d8e917f151c49e930312711cce293852d0a761cca3b3cef10b7a3aa43b34733817a010c07e87db045a197432f883f0fe21b0c39992130b7a3aa46da813f1de22b52399c3191cba1ccc478483f8fc616f23f8c851254a3e0c3b145bb817a08b432e804301fa197c53a86d30b7620fc95787f1096606b42dc483f80e201cc4228bea8cbb1974223860a8b7702f402180fd14ea1b4c116835913fe0d5c422813f00e206740d5824d0b7607d42938fa6808708b4369836905fe163489d92af008620fc4cb928516f6086241fc04306d208b43698a75107e265c10c48ab86220d944c747df948e188c53c40fd81fa02f45cf87db845a1b4c188836511560d744a9835881fb03f43ed8903147e2c0a3edc0fd23323ec448240fd81fa089e55890fe81fb1b5411690ff0dae0b3407e8227126e1f6c1d387df0aea26ba3efd19d120d1f6e49b822d0da61f6c4d781b3183e3e2456447db845a1b4c7c4890715921cce32291c8844f1b54166854d0e660e9c8018227117e3c3454947338a9a1b5416686d30e6622fc80183ad1f1223ca399c54d0da61b547c48f0d11e62a4c1d6822681fb43fc36a82cd0dae149c07e8323017a19b4299853b13460e9c1a28a0511821ccc4d8911f02ca4062399c3a70a7614cc47b83cf0a6614ec3ef87db08a608b42f481b1036e366491887030562145c25c90990e663b82502cf0d1363219c80b49a3845a114c2f4866d134623044d888f7136b0c64748921293630eb41e783ad0fbe1f6c0d881b71b3248c438182b1097242643998f34934708b43698f891e1a23dc433923081fb1b5411686d321fe149c16689a306b20d740d4813f01e203f428949a394ea106c422499780520c6c1ac8f0906b9263e455835906ba2f2c0d48dc31715254e0d4865f078d15be204802e817b02f430a861f0ade30247d8895e91cb2a1c06248c78b2a03122b7c6d3017a187c47286c30c4608b42b788c7169e29fc49f898f24ea2f0a463c0bd0c3e188c4a98fb1118d263e188836506b20d740d4813f01e203f495048c78ade08b436988e5017a187c475831106ca0d641ae81a9027e03c407e92a1172e3fe4498456f918e02f430f898f0ffa15bc56683090e7e24fa0b6c0f302d9263e46380bd0c3e15bc584893f130f041c954456f817a187c3118953017a187c47288c7064605c487f8527172e14ec7c1894b09e215bc4724945965e0fdc7ca48c791ca02f430f8623128a231c4da8d0f169d251611686d3017a187c31188c7136a2d3c49f90ff0a8e2f0c48386450d8625149298f88928b187c8918702918f02f430f89451f62231a4a2c0bd0c3e188c4a289539f6224624a2c61f21b62e5c29d8f0d120e252c3228aac922b131416280c491cb02f430f88e521fd241e11686d324d21824358811908d6144a472c8e517f614ec4a948e58a9a14cc49f48c39f622f0a05ec0bd18051a4608d802e817b186405e8e00857707441b482fd07dd02f6369862515ea02f415d89b1169208b41b487fd14ea2b2c41f8ed886770ee419d42bb817a1b4c3128af51e3e1b5411683690ffa230c4cb82bb122a1ef45268311107e23943488b5491cb1bb459a8efa9187230c87f853b0d9e2512461c3690da608b453a883f0ffa3e0c8ec88c3120e239454f8a6a920f241c4bec53b0a5a24aa483c7fd21f61c5456048c3934625f44618c2b130d02f63698af5017a26c4582822d127206cc60f8acb218a3e2205ec0bd0c4a2ada348c58f0d220d6205ecaf51e3e3c1479e8a05131e28f405e8906940b3c1411686d321b614ec5024f3d845a1b4c188836511560d641ae8bcb0352074c1e380c30b4216e2782caf51e3e3c148a38f3d1f07155464dcc9b223d3cf67d8892a9e0b08b4369831106ca22ac1ae8f05179606a40e98dc3078e4abc168926908de16f257acaf518061864700cbff0c323ec44ab4af598063c7c57a90d70605343e1ce81cf06d20fac1e083bf1f060fc257acf3d15ea343c7d88b049a1f3cf457a822d0da61b0c6878f89074e38041e64d0f9a1e43fc29d8a7915960eb418483cf029e0ca257ac22d0c4a1b4c49589151272241c7868a05928a2bd447c8a051f113cf693b8f3c9f070bf47c180c49f130c648fb4f83888e213c3f092689f0316544274f3da28e24e278fc68d17e93c761178f949a1f1b4c1d083111a1e0d941168d1c9e1b1af437684f7100a106c204815f005d300e4ac8fb118053c261e0813e8d1b1a3487f4f05845a0d5c369835913fe29d4422813f00e202fc05992af049a238c18247fd87720da43fe4ef5855e03a2663c3a704a63b6a455cc99041e0e7c1c986bf06321bbc369822d06ba2d4c09d88ab198d38462468e10907f0c4494f883f1dcf03c41ae4ed994f20c2439f8938907f20fc71c4bf597ea3ec44a74ed785b63662768c1d10cfd3b261078e491d2b03cc0934e659dae3da21ddc3bb1075391e189836f10192d1e1cc9200968b2d142c1858f168d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c2a249a386ca438c4888246862b108418a45d180861b542e883110da60d94116835906ba06a43ed839907260e845e583c71b86074c16892af24d211bc7b8899f8a4e16f41664993859a15847b8494f9d9232622e8c5d106de1b4c188822d253e0d641ae811b1e11251e1b783990d6a13ec27c813a927f106c20486910eba4a822e8c0430dbe149c3698311045a0d941ac835d0352087c8f185d30ba124b602186da925708341798250923303cc6a849178c922042486c36f0fce0a3401382f30056190c83690e691530a4c45446198aaa104c7fb861908121222299cb971786151c49f43d187a214cc53443d18a7e0f422a6c475105914ce29f930e83d714cc2a681ea8a6724e4299894e91e3007c0ff8fb28b07185449c43418682160c90548eba3e248921f9c3f30c2a239e503892a834b39dc0d2812f066d0876090821c804f230c1078201004d230e1d08fc7067a047418a40278742009c18a83368f070c4c1c98c99217a0e3a30ec04d005d0eee1c883ba8c3322fc88f45f58c82409a2f1ca570b7114b65dc8e3508be3d72286d1f504a108be094800c827b172c2088a85045e04f2282c6bb0bc61432246c133004503de07b812687c3172c296434384a20d0c1254301860210c209ec4110f05010e1f080430832123409e86250c320f840218411169a23c2246c3e10086106409e86250c320f840218411169a245a09ec13d008610641f0413d8a0a04f4246861d196d123609e8505091a3ec4604450587c2010c20c848d027a257c30e8918891b0f8409e80430b96121c2088b2e87c30f84246813d0086141430c86250bea230c1b283111fd63ec45df48c394da121c52245f5a4ee0f82282c48d027a010c2828a7106ca0c441088feb1efe251a282c0430a0a0d94188821121c63f1c2cec04f1d29141609e848d07c229fc27485470a0914b68ff83f7165d0f8609e83e10a5a24c430c892c8a5b0f84021848d0a5a1864473899712760d9410890e309d249e21f0c48d027a010c369822d1446121c8ff8ccb09860f842ce8a710c4a29122cec043027a121c2fa813d0086288c369822d23fe130c66583e111d612364618619091a265c87f448d921a0c8c09e80430d761b5436985cb045a288c24391ff199644e42468b2f0ac6151426180230042499c8908075252a37ec0ec859d0b6924364c988c30c3224b4312813d0086121c4864993918617d436190cd0c3224ea2fac13d008617d4243ca23045a332c2b384868beb18942fa48c3932604f4461852c93272bc4296c13d126204f487f852d127d263e27f857c928f19845388be324420d941888211073e32645078e791586096c7a1492186d2241617987e6920718fc7f342038426080c01748fba5e215fc86444878b961b4c35d91ff0c12111c24347f18b7a1fc42dc48e99d220d5a243c6d3091a448424347f1901623a23c1c5cb084a1fc2113cfb5098a270a09ec0430c6e089c47d86890d021e0c371813d0d863ed426292f2827b0c0431b88370da62e045e7822d047e04f406248fb91f61b540218157044e18dc344868117920c0448180c1098a4a42481c6371f6a10445a6413d827a0d7247dc6d50d86151436e42278086089c20c890491f32af42998abe91a711b411b91fe82030404581852d15f1143628686b68d1b109443a45a19c6e3af40a68f0287a7400407b40bd93ce18e44c78e628087010c46988fb133e248434680bd120621442bf92a5128e155420d81af1d521b0c36e88f902c2168426084c508e61a1c20480a31c9608ec1698029040e0e9c1e948f9983e2b2c29d88f8928f2c646d98b1a9207010c47d8902924323ec346899f017a234c02189a312071b54481861d15cd240e5b3899317fd23ee346899f017a010c30a89af156a1b0c481929b10a215542bf83c511f61b7429d8a7b142a4c0c60348fb9242239c46b893b12ba07e44b188fb02c21bf44a349af8c4618544cf868d11a6010c05e86c313462d2c7d7891693474a942aa8ea91caa12cc95286870d4a19aa4cfc99f0d861b744bec97d24362ef24cbc997177e14ec496499f8c2a010c361899f177e3ebc496499f8d86185436e89978a8e14b449d449993ce18e424c8e62931f19148ed468d931e2fd44c7868c9257253c29f892a931f185402189450c2a010c87f89538a9a14cc49d4951881221224a2c95121fe14ec5fb492587220ee457e48d3817a234c17f86870c8a0e9c8164907803a0262482c6d5059a43fa469c0bd06d20bfc46949038c2a188c48b88f19f622d2a45ec8bd1821237e7b3835691bb07141f548d38ca20fa245fc4f723b922ae3ed835c907f02cc61447f18d7a1d7443e45fb8bf61a1a131c263053d1f7e37c86828bf743ac94085fa8fb70c441a2813f01e20cda2e8c6b10ba21a4428947678c72398a399c0c521d21a1a348c1230d211b5e1fb8a5c82331ac408c85128cbb182c30484c1149515b60278512878b18e42da856d0b7903f60288b30808702f436a8043078a03f432e87df21fe14dc46e465d845a1b4c455459d845a15fc91c86450c16130432e40fd86460f1405e804301fa1b5487f85270dae151435e859d0a2611f40278b2f08561aac31c87668daf149c11685450b3a144c08c89448cbb08b43698b7e878b02f402180fd045a1f6c32f865d078a43fc293883f0fe216ee2dd88df0a76) (ReplayFast.packedGroup 6 0x43fc36a897d0a66230c362910e8f070d7466b824684d30c441c98c99040209a445e878291f3295c55e45478c9a30e229fc8f90a8e14fa58cc1bb03662702534ca6915fa06ec4e04b0998762eb461b89f718352c1626285b4960709a43004afd921629a44c84269817e09a495c4af9975e2f9257bcb77166e11dc5ad441d964e10744f84af597ba30148d589c695e3020413e4ad982b60312566c4090d212b2e2998b848e6f1cdc0a18dea9587259432489668c47188c464421d8a261a9c57b41f1843a07c46ff4ac1808a09fc03a4abf80e611c455ecea903a616f255bc5111a4616f2556cad704b62892308c6111c8928f65f28a3d15892a7e01b8c88953702d405b8668952719245f34a87a5160a7a542c0111ce929fe56b8c3d163a27d461b4a6f97ca3fe460647639f3e1d8a242c40d212a121472248d992ce42244b048d791ae422446c4a69836a06cc58b46258c26259a311c9550372242a2e8c5d10c4a188c4ac4315881a0c52526cf47117d276605f80b30609251e4b2894d11fe256c491919511b5141e4ec85068f9f184c515475f94621d7c4b346059862161c606458193523dda1ccc605067d0dbe4b281a5a2ba256a090d29f07320dbc0908ed1034a045c14681cf07720f041df80c50b72165470b41a59c72048410081a50b011d7e5db8be714de273a397c8c30e5d14063af8e70834b24fc0134121a53e0e641b7812121fa21841dc903a8243069409090110ac20b343e780430a0121ce2cb88728a030dbc28088dfa022153a45ec229040d1f3e0d2836f202204844c9420991be0fba0d2c1a5077238e4104820106de0cbc11987ce834b0dbc71c8399034a22ac1ab823320760fba455cf6707d521ce6868f6e8f9f0fbc7168a6d04d11d7e4d489e08e5f30748c48be08cff38ec78381471dd9181630283410c261cba302c3410c2622f2275c9cf17ce308c4b384eb1865143e512862114610dc67c78a691cb50cf65428f78866f063c3af8c50843b37240a68e9c842f1f8434240f7805610b2013c0f706de009c1cc8a7f067903de1b7802701ee0e6408e8d230cfe01d2013d011004e0dc407b821d06de0cdc2078216866f0e6407b821d06de0cdc18180bb18f638e4028850f085a00ac1fd86051bd10cde0908336843b03dc74d821d084d1d8e5bc8b3709a62d92013c0f70ac6009c2b2450f81ee4a7c0be8b7a81ef0dbc07b41f19c36383a07bc0f7073207c444882fd01c60fc2197c3b911d107c60f88e3884db293471141f183e20e645a383b9034907c607b929f023607c420887ce83e303dc94f850f023607c4197805110e64494100826d114e229484a8501002232048738643081a16f42da8fd90ec521ce288929e84db09a413680b5017e030c43945d192ce18844ad454b9282163c4a6432f9c7203dc2a590110aca2dec5a382ff14da3f940cf89470d0e144c335832f0ba1152e2a58a93202202ec10880111cae2a1c5c68ddc8a974abc11988aa8177152c05d41f183e203da549d0110ac92a1e05d86611f3a2a165b891628a972ac42a54a7f84824a141f84a7b9e5a052c76e4a7994f217b42f78f6494f33c9c2f58f32949b3c9c19ac4591e5503de1cc8a4d01ee0cd45bd836f1a460cf219ac0f7149a0dbc95840f7949a0e6407b8243250a43f207bc36f14f20dc42a28c7b149a0e6435f8b4705fe0844107824f253e0cd49578353200203da53cd0110ac5293652686d50a8a158c021836f1ee1160694f85811d2929c60158021024d29b605a80bf03a922ae1cc83110da60d641e083110da622aa535c03500660032534c4591f352996602858f183522468b3807502460cf2296c52d11210cde20683368a9729942a58531128129964aa853917f90c5618a813a94bb18f481348919c763dac22c8f62867f224419f4a29a14e28a2526ca4d0a4e0dc42a24a4d86de40442b1854f0a030e6418886d30a020f0411688aa949719042904a4780223de251ec25b142124e62668bb6867f2fec2c7833e8a9f26a451e45378a9e14dc49c421f843e447a522c043205d22d645a81568a0b14142894a3f90ea3c52131c02d05ea238c31d839504c50cde18a833691ef1b1c496453f8a7e23da498c85b03bd0f4e1e9812688a339bc2288930947b19847b94a158d4a1fa2486c0db1d99148e365852291fb0324643483188a6243205cc6f30171143606c850c838303640e047b981a21ee21c3c40f10610b261c382c8854b1bcc37882a711fa0a9243cc03310f1189e02d86268c0b1afc302433586220cd2051c04501451c6616987188c97007c325499781ae4b6200bc193002d24362328a9a9187265c8bf450d895236320e0c1930381006e366801a842f085c46140278242394c1b780271cbe24320f8c36f25d2048c72382f303e22b64286493d8a9e14dc49e4a058c76409a0f8c80d0412091c8fa8075236202d40f849b1917e26be24480c1025d268e3b787db809e10ba308c0c121391436104850d236117ee2a285631ee1009e20680268ba33f940ea80e30bf6093a199c555254a18642da8e550ec50b4603b8c24843f104c2b241a98ba20c443698365045a0d641ae81a90086087c1cc87da843f0c443698365045a0d641ae81a9043e0e4c3ed421f86221b4c1b2822d06b20d740d4821f0d7e370c5e583c701860b444d187db0c220ccc36f86d50a4e)) (q (ReplayFast.packedGroup 6 0x4a4a1b2ce17068f241c18943418772229462488e8867306741ab43338d762ea218ac3b921010c4e48c816e85df165c7b78f5f1ed238dc22c8b4485bb0bcc16e42d988fa26c213dc2af07961de2132c265077509a629a8994822f045c7ab4227929a11dc4914211975a306c23b8c3a84030124454416d8456214209dca1901022e4a08bcb2b11aa14ec509410181e2347204ec09d06220d941168e91065502761b3811707260d948078103255a0e7c04e810102762ad41c288e68277027408b839306ca403c18980f302760c5453841218c2630e208bc09d02da0e840808121073e4ab46ea81f5040218e47308117074237541888365240e08443518d1c82db05b404e839f093108461198ef082db05b42ce894e82db05b40fa809d083e24f20b6c09d129e0c441b2839f024205b424186c50d2105b60b6894e841f37643804201935210741008dd92391080656e8ad71cb22b8a0f5cc0b159e38a4606411d9582092a04ed20d06ca040408e8313101a3264108809d1c92040c0fa8be90dde0e8409086bf13e6058447381eb133e1a520f5c5e103d627bc5c288c305b609ec129838f1cb20e9c60d92a7180907ae2838be117ba39645f3411da41a027455a83a1255a04840808dd503ea0dbc1008e61023a040c0f58347044e13fc4978a6f11f625c20f5c12102020d9404e83a1255a2ad47308dd5084e07ac10788eb0b7a16d47b3822b046e09041ab889f0d0d08ae5e08a7c841f07d439741eb813a04041b283a1255a2ad47308dd50402109c08b820f03d5089e2838bd51549083e47581f50fb60fec45384710ebe056c2be82ef118d07ae04e8101074237540fa92ad02421cba091c5eb1021046e13a89fa813b02741b28c99041e392474a8365013a326408d83930626203410881631c92040c0808121198a048c0eb920d06661b0c73f856504560bec41f889082470d9404e8c990626203408d839302ca09a41e181631c92084410086ef020224fc09185111fee183c39941238cc2190c6a089a9148d046e04e836519320804189880d1c920e4c581409da41a07ac04e86ed06221afc11388bd02360844091411b8d7e0274376831103d6089c45e811b1baa1be44d185e708161ac40f9422783d6027435391dd07f207ce4d791dc83d704841b283110202403c87181f504221cbc1a081eb20a60d720f5c365201e438c090810103ea08443978341128a1b04353809d02420e9c83180bf0186059c015848913aa15f2099cdd90e09048e10783d28237046c213811b06ca0c441088ca10671046e04e811b024614445264123813a10444d8411b813a13dc1b290e3042218448459094813b483453f8101013a04846ea811b044e34344978dd912e207ac382411b824204041cf8aad0206027436a83651baa1be404e8101073e2ab408181210622046c41b80f11efe0d6c3c18bcb04520f1c060866b220a13ac7e78abf04a1046e6ea86f9013a0b64556409d820227645568123023604041cf809d020604846ea8133147e251c1138d0d0b2e075c29f8b190dba3a0c36c80811bb21c145fc8af283d72c9c1d68ae082670d945568101073e04840998103123e144429b41338242375437c8123023604041cf8103062220dc43a851103d614dc11281f31a1a165c0eb80bb0a7e04cc82789a6955b48341b290e314ff04044ecc21103ea1d7e3af8b08929f0d94871821103ea24f609081010e5f1d7c53f46d594fe178436a872f13ea19343098c3913c524be6058be112da30b2442cc0517ba221461348bf955a30ea45ec9b123ce22fa275c2cd117a13aa48fc947083a2c6436e86d902f602045db8bb1157638a45da48f98a5e2f7236ac6d512cd239e5ee8c05232e256a45ec507179a2f945c38ca717c11d7e2ef915d0b82310236ecb19136e270448f89bc8db3286450d8a1f16b24922361c6c3121517862f08b288dab273c0d9875e8d87236c49188c91bee25522a0cbdd0a82309a20ecb29163a107459145fb945e473c512453f8a7e27c22f0cb1d24662c8a29fc99115e62bf48ea4101873e040429f80430daa0d9420f84150bf50b6602782d88a7f0404108836521c6013c1888fc71d2a0404108836521c632641888fc70242104428884191362010c4ec853791f216d2299c037091d07ae2088690835339b4753410183520d9408086c3193239240fa804303d60ccc2f086d88667080456641eb82020d9402186d503d627cc4cf91c483d70d944a78101a1fe0d9408081211e1607ac19985370086487c8e7893d16dd07ae87f88bd1e8a07aa080c043020207d436186d9125e466c4be42278df2089a1a0c2330ca104066ea86f906220d947e380430a66048436e82270d861b6447381010a7e48c490f8340844f089c34046dd8d860d941888fc71baa1be429986d5156e0b3436e4ab78d023ed40608595097e40a2558c0431325276655891c492a711c4289478386223f1c1ae90c30f05251682983568a672514107820103ea43fc299852700861d742898acd0bc3178429bc6d50a6e2db24a2c12106ca0c4464c86c506ca43fc29385331e16438c64c8123023625140908acd15622d8455b822904a20c1452b85b4928b13dc84a83f910b626c4112841316c122f64a989448a6706a4299478386220d6409090e31932370c3c146c5844a0924099c9d91da6370c09981f28a67) (q (ReplayFast.packedGroup 6 0x2ce44ff813e848f032c0e48185057640441b482471a4601d400e813f06ae0b2c114823b0a2603141a58545160a446c6f44247819607240c283691c3a0a34808824705fe37a42a283410aee16d2123c3691c3a0bb41ab8247027e0f96014801d04310bb61b48225043b39041284185819640440c2821d0da616dc2dc421d86d20fbc17682ff0676387415d80111e0e0a0c10e916704762dd210ec3691eb608744744283894a113c3348f63096e3de210ec1910439061680885630d7a032c1b481c90b6632440c286d3045a123459c4185819607241b48e1d2022061417f870b07ca00442528f5b1eea066411887f1043908c61ab824d16a604fa10ece3b00aa3dac06a87f904663d0478c92d7006e1c842478b8d1ec5061606583691c3a0a3415d901107920fa41c8865100223d6c7a68b8b04a23dd47b58e3b055e034c3fc8049033212ac02a8f41235a01e482040cba0220da42b280bb019605c41ce828307820ee43628de90bd21b4c1168695030a08c48fa88c706560c740c5821d206908c61b48f0310c23cb471b872b01a20bcc750870b1e7e12941184861831e3a44774472b873a0fc20c2c3691e5a0ee41df83c907be3d2c1568223194a1ddc39591f5250a0612395cf2d1e960ab471b824701a60b84138916b1ca23d52362c39d02e20da41e482ff21fa3d2c3628e3723ea4a147458f1711a232bc39582ab1e7d1b167a5866d1b360f243628f3f0e562e247de84268e570ee482746c581a605c48378775218e23f4177c17f1d150a0e1b4893910c237a2065d011017615941b483c9050647d474582ef077e0f041dc8ed51e06032c39585e90da608b434a8f2d127a09c41798f4b055a1b1249ec3690792099c79f90b7194a1ddc69d8f4b04823c5c7b882770086227a395c56501763b546f482ff12790bbe1b480bb0aca24e46f482ff0e550a0e80880bb0aca0da41e482831bd20bfc7a5872b074e0efc1e082ef127b224481042ef8aca02ec71b8fe5089e1fa47af8e8b1ed20bbc0198c9b091e04a43928ebd0ef6042479b902c8e573d641f78a6d1fca1cac7b786ff0cd63dca141c3690da608b43fe8695127224f479f82831ffd24f649c83c106d208b479687fd1c6e0f2461f8ca521061ddc38e893d1e0639a40978ebc927b43cc0ea80df1e9634ec74549399d222ce2497c52706060b3248fc9d3254d1e2e6138c37180a25d461e40059a6200143c5491984a62eba108cc3b042246fa18ac63f07360bcc18a8a3a920f18fc10686bb147638846bc8fe691f7309c60289c704d2256a454c33b02dd1f463f08a210fa117de10b85b88acf407c17d43fb839e0cec1ce828d241a0fea1b2c419090e0edc3f3828d039610543bc834105da0d92243c6bb090d0ede20a9011068226a41db8c0f12ce2aa420ece2f17cd0ede6ec810902520edc38183a70576026c006841d1152159c7178a19010226da2b3c5f711b510762b38be087f710744d491c714b9095e9068dd9079223ec4d487010e06066412b83fb15ba2acc62043fb8c362ae47148b7684af095c5b991a91761095e12b8b7707f62ed247dc9fb140228ac387c61b07f517de49181290212026c77c88c8876f298c5c389231c5e2e4a12bc5f7175e095c3878c3e84af38a45d78257076d171654a8a1f12aa30c41a08ad304b630cc3248bfd0d961c0471786330afe343440d8bd68acf28f457c44878da6159c11685cb1446332c8ef41eb890e0d044d485c5102207ac50c43e18da60f82024c0490e2d23c62988b3287c308b41f045c5988628c462283411352171470f8ae28ccf172c511822d1f2a130c47882ed0ccd23c611685cb0da61aec5118ccb17a63e5489583f70405216e42d84a282031b4c08048ab91560d5a475c9cd02222f92473cbe10222272a46eca11022225da18dc6b506360c742b6851312a2049246ac00d1cda09e475748c7998a062a45ec977020e236a454c8ed130646ac54047cf8f9e28c2450c023200204fa44fca1f11b606d44bb48918df20fc23c1c3a7013a175c720825107be3a7c3c144ff88361af427f824890eb3a4444a480da242131425f857d02be04fc5f645e383a2178a3f8c3b91c3a0d023e2c7e70ef23e043854779873a0f0446e441d8fce0a340e582ed078210740b7472f8d621ad48ef421d8da61a54116821d0ef21cbc68e802f07ee389a3c1c9550e822502397c31d01e21cba3bcc01d0ada1ad468e47639552184c551475f952a3d4c53947338ec630cc49c8b7884c7098c017472f845a0caa36fd11f0aca106c20484711c4a00ba36ec04d04310406080832a8db308940ff82488dab072476345378eba14da362cd7b05c102fe05f80c10cd51b0e8cd880e8d2b00a418d82251a391a46848806c8a7714ec7b843478d463fba0b7c34702dd18461698ef08c1f013468881248bc3352c72045bb85fe1a1c42886890f8a0d2a2dbc369045a2ce44ff90b08b2b14ec36f43159c3a3b4447883148a7f476488c84508a77280c4be91c10b7514de289856d21e104f620c813c8a0f2e043f844ff813a33da275c4711641095612a8efe8933036473d40a38812028a241c18b01e6385a20ecf8115b10fee32691a887a70ac45d943c791423ce404d43c390b6263a1ddd0b10b6d0e860678b1e873f030c8124365818a213c2ca836487271954851436f803a2a1a1b3c5130ada) (ReplayFast.packedGroup 6 0x1b417f82331d823aac0ae806f018207247e080a5035644ca037c0370b46114c3858ebb094a035467e8cf30e4e12443d0809b09c6003433784931d8612fc75c406d80aa0da475a8cbd1c3a0aec11485a308a61b541a583ef1d6603148e985b31d7612943fc8ebf1d62066403c88931d8101661b480050b46007c80886bd0aaa0c0c18d805900da01bc080856d0b7604940788357077e0f0495288e507be214458284c1037a01c67a78f331ef23d940538f6c80db0da400f80050aaa0c0c02c806d00e24a4a0b6c9a913c22e52036c005003e08b42aa816c80b34a8435384fb08361a542b74005800a01b402c80d381e640d2065c12f10e501661b4801f202201b42b082cd1d7a0014038805901960bcc17f82411e2e3dc402181850f1501661b49011059a158402c8d9b0da629d41168695108a21d450540cb86d201b406580d3262e16343b5824881a7404416683690ac2034c097c0431ee1034e1b482cd0ac2153a02cc59700b23dba065c369003e40440368561059a3af46cd800500e2089411b8f7100860424065834d06a621cc0af8a0b07fa00ba065c171059a0da42b08f171e960f247ac83ef055e32bc177406d803e00140388369019629d41168845020201b2065c6bd003e00141b480cb05e60bfc11d8e9106ae0a2460940cb86d2007c002806d01960cbc097839d01a640ec87e40d386d2007c002806d025e01c406986d904fd034e09780cb06d2007c00290110d7a01bc124806d04120f041df83a7065e13fc8b586c101a620340c18a450a01034e49680d2825f032c1b4801f000a01b410483c1065e04ba065c369003e001403686bd00e208943ae80cb069a0d4c35b80a30ed106f652289a881970da41f7817d06d20c3c1f7406d8d7a01c4036822500de254a036c75d12a5001600f901108a60da400286d3045a4abc34a82f305fe093436e8219083606f2002c01f2022114c1b483c900da0bfc06581c5059a158471b81bd025205c411883c107be331478180051dd108c605c88aa837b0b342b08e3707923af401a88e907be3c0c2d08861037a05c429f8108838b0da4065832f00da0bfc179801f038a08c46f682898826190a118c60f0499071617e82f306d20a241ce82b307be0714118428985e60da408f83c1049a0f940b3411f86d223a2065c06d05fe0bcc80883690466032c081811f059a15847b88f17008622140c2c7cf03f21d8a08fc0cb00da089400f8289023e0da40c24289819601b4119822505e6007c3fc811f05fa0bcc81c901105fe40ec5228369051223ec3e78a8f0ec50a267838f7b113d032e036823305e640441b480cb059a15847b88f170086057474882f682bb48dc46d40cb80da089400f8369019606140ae841b0add0616908833a819701b411282f320220da406583df06a23a7c522878312b5032e03682f30ff208cc17e82ff003e4044229836901960e7415981c50e160a242528184856720740c5418585a60612144c15f0dbd06162cb824700863d6c71d8f751e823c647608199067e01e415a803d25de19f2069c369048d032e03682f3242240441b48e911d3e291446d895b151e23b2036c36900da093a037c6a70e5d01b603783b9003e4044229836907920d440c282cd0ac238dc774806d025205c481d80051e0501b671b8f4b01a63ba406582f70152065c0368f6f0e4a078c262877b1cca0b9a08fc11f04ff14444a842478cc2165c6868580830b01bc35e8353069a089400f841b0eba1adc20485d480df0da4127836907de4044748806f059a15847ac8f4b1dd20654065817d0251032e7748e3705ee3af433180ed230d01be176839b06d20d2c813405990ce2a0c0868a4e803f0da40c283c1003e08b4123805905fa01d400e8021027e22545974059848e06141b4801f0772032c02c822d0782404413f832b17da3e341b487e717160c7403785e3090a211213fc36910ca1b4c34a813f003a086489d4247830a0da400f86d30196016411683c1048e1c2c13f88950b720a0e262874a84ff0da400f805910ca08b40c283c1048e0f5c09f801d16a62d82123c369255d016600f822d030a032c1b481d107be2e2a00fc18507720f04065901106d2091c432805923ea09fc17f82fd0482004403a8f071d1a007c00e80411ffe04fc7608f7b20c23bb213fc05904fe0da443283b907e219448fa801117163cc41248f4d016e2a6c144844f1ef23dac7a091ad1bfa19cc51487be80b309fc1dc83c106d2093c17f870b00221294798824d1c763c1c02c916d01a23d0403c8c3f05663294852818f1d223bb213fc36910ca0ee41df83c906a21fe416591f5047608dc448828304fe17da141c0111d1a3c1c7a082831e9a3bb478c82ab00ae063c3a342cb86d20d442d182cb07920bfc11980111e0e38ec776867f1e32034401b818f09950b2e1dc836910ca1fe41a88225074e22441658e990bed0b2e00882510cfe39448d688d6848f0614065836903a20f7c5c58185019607440e783b9048e01d400e8d04848f032c0c283c1077e074406283692022073c1ef83d9044a091c1658b050d0d0b2e6f4854504a2087410585f50a6d091e0c2835106a60d341ec83df019640441b485b3250617cc1238da915be17841284247802209447ba852d1dda3d8c0fa851d169247345a84185819606142de80cb06d2072412386d3045a)))) (q (q (ReplayFast.packedGroup 6 0x834012802901261aec1d182a518cd0096049863f0946108c13f848102363f64012818884ff0e8c31f86bb231e41ca12ec25d04fe4a6c15982bb11ce272c5f0827f05962b748268c4113520c1c3478289198e1c0a159c2cb15ba1bbc13f83950bea31045d8827f2536310c1658add0632192413f8c0b1bb246443f28701183a0e9c2bf8edb05f6094c2a6427f84fe2c8c515831505b6310c1698ef114560274551827f16460acc15d89cb17620204189817a85670aec159431584fe2c8c15d89cb07aa0c4e0d98960861f0e9c41d42bb861e0aec60e430f8596058456e42ef88ee27b2176c3cf079a06bc169888f15321f62114c96303ea0f346b182d304a608a2173d27d24e6223a165c2cb04b90b866cc82d316821f62165c27f0d922c8a0dac107036a05ea159c2b3139509fe12e82cb04fe1c5456e42d986d22192165c103253e0aec60e86ed00910aee3678c0a8567041c4b0428d9bb21c0a144d0df0c6109fe04e86ef0091097604e8aa284af027440742318a223e2a114c63b100d08763b18a9c83531cdc46a81a8842b01e46d64213805e21145c84209813a0122102ce4f1e29017e076805e83e7094c44141eb8db61b1c0b741c5a41a32ea0c2d16116e505be9068a4516a105b622c80f6825f2bb41d68ab8823f02ec20c82cc82370854102802e820303b431640f794d601a2065c2ad24b902e6069818a814b079c04e8218813710540ab40718d5646ba037c6bb18cd01b61c49144802b412483c851d096a0054201405d803a03da02cc47d024a21147734049803e012402c806d148a0172036c369120a105418a405d86d201b202cc41917920da480889930086158416684870a9d0126522801f17920da400f804900ba404402c85a30cce2dd48b38241016e2a6c22789a900e10176808856501762f2480883690cce153a02cc369003e0124127824d0d76179460988e88093007c1b4822d009208ec02c8415148a106402e8bc90fce0c541db405d845a40441b482cd0ac201742c6854e80bb2f240374059846e08ec116901106d247d47c38c4900b2158c2a28f71178e010c4ee8a1911b638bc508405986d23e1c1a09011148a2f2433089a913c2107c4ee82571461012600f90110d760da402480591256106409480b900ba010c4c981cf0f8a3b446338779115101761b4806d202224bc2b08bc900b901be808836903d6171202cc049003e40441b480590ac61514094830302ae2ac402ec369045a237a02cca45045a007c808836900b2241c02e815707f501761b4801f120e0d043fc9011009208b402e82ff04661fb420f82d90cc226a47a18f1b1d1e09dc5ca405d803e0124112836904a2084c3ae805d0c6e1944813405d86d2241c1a0847d0ff24044116841f236e07cc330816c80b340441b485650176107c5e487331ed10126116801f06d201244958059148a0da402e806d97920d9202ed01106d20b342b08bc90a9d016600f84190093007c80883690092158c2a28ebd00b20da40974059a02215142b1822d06d204240ab854e809329141b4801f00b2241c11680490b9a0fea024c369003e241c1a087f9045a1044226822520220174024834d06a60944109875d0a09017617f8233083e46dc33089a91c7a3de478d8f651d1e3d0c22f827713f501261b4801f120e0d043fc822d0822113480883ef00ba094402484310a5a0de433089fb1be6278202ec369120e0d043fc822d082211348088df51d6e3ac475982511d82012422f811b0019016680883690aca02ec88f80ca803f0da4002805900da0cbc00f8129017224143e28779039605bc6708313107a0c741ae84a1068d007e0368059000a007c037807301360efc1e080c500ba0f7c82d405d894a0da419785a32022114c3f38a4506d20f240848ead1d663aec15680db00ba09c4170877d0f4240c4760405d86d23acc75d80db1d5a0efc1e48d4f001a0924080916b03ba3ac402e825d1459026e1b4806d11d101be1b4806d065e01640029011023e0e9c1e0809b05fe0f7c385806f0f8a24bc4278ce1098a130474f926921fe2362037c05900da047c04d83df05fe0da4197901100de010c0c2406f9d220294037409b905601b602c80050b46007c1b48225045a01b4094926702e224143e287e7039e0a343bc86dd1d9e08ec19d8ce1069a0d4c189883d20021adc6968c651a161f24673406d845208941b485a32022114c1e4806d00e608ec36a87e7018a129404d83b902020666522810882033acc75d8ec101b619d4818879f0ef60ba483782711ffe3ac204dc36900da08ec3f38237202238741a583e90202353c3448391021200343fc8eb31d763b0438c8675146101be08488ff0e2a23b2036c06d06d20d4411682250b4640441e4809b008601bc1ef8ec11c763bb47b58e9f1e0e03b406a8d2a80df1f9c0c293172536393476083c700dd061676091d923a2114204dc351074e026c17f83df1d3e236204dc7e702123aec04d929b0439026e0848eb3074e3b0433a88d915521074607406d86d23874036809b008614ea080c04306d238742ca409b86d23874146822d045240440848ebd1186026c17f8233170a3b04755861302ba23e4602409b86d23af480886d506963acc47286891d762c145c286731d8501b629390ff00d901be8d688b880db0da470e828d057608b480881091bea) (q (ReplayFast.packedGroup 6 0x374742800304ce3bf41308f2b1aae1d6c3d081e901ea0fdc1fc8f271e52124c28641e99e5607bc1338efd000609846ab8755218e16a40f18e2301ba3a140728f23018e360404281e909260fe479442618322063c792834f1db903d606e8e8500061aa435a8d451a8e00ec01c8f131d5a03d465541ef84ce3bf400186b30d5202cc6a28d470292008c76e41e384ce3bf479580b300ca0c7c1a58edd031e078c79685a906561c8c39387130f4231340f78f2903ce150c74241e782e6079a0f7cf2b094e09820f1c2671dfa0d2c76e818f00ca0c7c02a80031e56031c4058f2709520c540708f2303c61c847338f2103de0b2403d8f2901fe003a164c00300ca099c77e880b1e4e0c540708f2300aa0d2c76e818f1e5612a4063831f03c61c847338f21069a0b24792434d80ca099c77e880b1e4e0c540708f231e5612a418f8055132e1c74195434b800603ec858431f84ce000c35986a9016635146a380231099099e00186b30d5202dc0598d451a8e038c711826700461ce453d4267816e02d44008f2301661fa474280e31c463cac1db834a83d3000c05a827104f209d47898f2103d2014418f826686970d1c828832f80061acc35486b5016a3514138827504aa3c82195ce2303c70d1c67441518006054407181e31df905460018e23028605420f1c14102a33ab4004c09d01ea08c2001c32b03c602dc00180b5065e3bf44008f230012388c1a3815106a6414219bc4a71e51078e00183b71e5505460048e2303c63cb453d81511d5a02cc662432f8012388c01981e31e5a000c1a38f2b0b5233ac38f8727218e1e841db83471e56031c059851f010a137475684a70695079e19b8eac801300243a88f268013037474280031e560edc79584a901c63bf406e8e8503c63cb40018347016614343cd87991b161e44863851f1d5a079c004843d0a32331476e41e781ba3a140718efd065e15a452b41e383c63a147958003076e079c79380031e5612a41a380c7107e295c2d1856909ba1e643c88d0906990c567428e2300663cac2548347018e0c5439687930f360e0c26e83b78922124c1c4c89d1e510e0e79585a31fd215a41978493069b15e4794432f818e02cc28f80851a120d320f1c003068e037406f8e231dfa0cbc6748f2b0006079c79380df1dfa038479184a9068e031c05b87250e4e1dec3d0838309c6168c3c381e31e490e0e0708f2306bb0e247954351874e0f2c4cb83ef10510cbe77e832f1c450cae1ae8e8483cf202c001c0031e563cbc2d38efd01c6039c12740039e5e000c793835d1d0a079c77e80e306560d44794432b81c6388c0198f2b09560d1c67980b7092239120f3c07700b63cac2558347018e064c0f38499214a0c5471180e507123c8a0f3c32b1e5612ac1a383bf1c46039479182af05563c9479083830f361e646c58791218e079c79483f50926222423c851d0ad23b741c58ce083cf0edc6fc8f1303ce0e2c89f43b789220eda1dfc32b1e5612ac1a380c7062a1e6c26e849109263ca41dbc3f91c610c5603281af068e02cc18a432b9e660edc79180e51c46039c77e805b068e3cac059832b0ca632743cd83158e420c52195cefd00ee3cac1a380b3002e1c7419543b780ee016c79584ab068e031c158890d0f2e1edc0cb833a871319d4798435d81c20374127431b9c4614cc78940039e5e000c18d8f2907fe0d7474280e11e460ac4799849f1c610d767978f2b09560d1c1c4872d0e621c843d083831e46039c0728efd1c4633b41ae814d1d590e26797800306363ca41ff83891c4603940718f231dfa0ac41558f331e4238c42488df90a3e3c4c75680f303ce18721c4c0a91e5612ac1a380c7076e3c8c0738efd07123ab40a681731ad633b21dbc34707061e6c3908ce487130c6c7948f2b09560d1c0638d451a8e0d7439387a109ba138c248859b0ca6407c799857b1fad0d76032834701660e24676431b9e5612ac1a380b304c21e6c3cc8721218e0d7479180e101ce03947428efd1c46124c28f831b19d90e26662884c86bb0d1c1578f2506ba3a1467287511c450d761a380dd01be388c77e8d271cd221346b78eac84c30d1c79580c709ba124c74280e106ba3c8a001cf2b1e5e12ac1a382611d0a037407080df1e460d747118efd1e560d1c0638003070f3a44426400380aa1e6c3cb8721002e000c0344383868e0d7479542619e563cbc2558347018e02dc03b82611dba015c0cb87b70e7a1e5c3d884dd0922124c794859b0ad2164c28b8365a0fa3cb2130cf2b1e5e12ac1a380c7016e02d41308efd01c64b9c7118f23006601ac39387a106bb40c479843519c4600cc79584ab068e4992130c0771e563cbc2558347016a098400b80550002388c0728f2306a23ca41d0835384e209e413a8f13217a3c821a8c0551c4601cc64a4261868e3cac06380b70e3a1e5c26e84931e5241f464a8f2d08da388c0198260868f3cac05b8453068e3cb422a8d551e4d0d36756834b866e3ca21a3c0b720fa3cac79384571e610cee7488edc866f05c40798382865f21340a690b51d590cae7118efd062b33b4426814d06290c6e4268315998a3ab2189ccd319a21bea165c093252d0aee1b486668567103c1018386854b11fc4e18e1884ff2b3c5e2925f1501046e19b8c54804b009444780f3041a0e1a012c025005a00ac0108930804b) (ReplayFast.packedGroup 6 0x3bf407a8f2f0342018c000804108e503ee26280c481d73cac070806d1e5a16a477e80f501f63cba070c0e11ece3b7407a8f2f01c201b479680eb0a323c9c07dc4c10e690386070804f025603ea096c491093e3ca42538d728257388c7958efd01ea3cbc051845302e2037c07fc0d9000e00cc676871f218e02148a98491071103d60368f2d1e56018c07f817101ea3b740018e23025a04ac77e412d81ea3d9c76e412b8326296207ac06d1e5a145c07a8f2a81ff3cac0368f2d0b4a013c031800703b63b7428b893681f7018c74a40f58b4a03ae003893680833b540ec86e7125d000e078804100050386031809d01a500c60008031055e3ccc3f08f2481bb388c0038cda80db3cac06e806c81bf060c742406d9dfa037c0708edd013a01b2070c0a308d63c9c2388e2301b2114c00387b90a3a3cbc15f859702e21c4c4b483c901e6069c0b0900d040d037e031859c81bb3cac0518063000e0004027847108d6388c793817d0eca049c0ed8f2f01d63b7428e88270805028e05180630a7a3cb2051c55f00c7001c79585111e5a018c063891301463c9c1fb8f2b0a223cb403185a51ace3cba063c4611e61028e2888f2d1e56115403180b702dd018e79885111e5a3cac0038419018e11b40518063088e03742d485a51dfa1cd479740dd80862552031cf311e5a001c53e822b00c603047978cc50a2e3b72051c6e9014608ac2b340c79e62144479680071e4e02dc7e28043128102de28a85191e5e42d476e40b3816648fc4ad40b38c2a1892054d2c11e51028e003859710ce3cba04fc45b1e61018e49d80298b062502003cf2b016600a40038efd000235146a380b7018e388c06e80010166001c77e80b703a6028c04f80a90792351c6a28029018e018c79382710a420a6c14b8f231a060c6a05bc0071dfa067c19c40a3816e02cc01480071dfa00046a28d470392031c71180a301bb373c38b8ead003a050c09f8edc8147351c6a28001000e3bf401480b3016e07240638e2301aa0f240318f270952016c14d85211e260a3c14b80a2818f36145258d4e816f02cc0038efd00023d42059c029000e05fc77e40a39e4641d47904083808618a2031c029000e3bf46a3806323ea11bc04e8f2d00c23ab40a28edd02fe02740248fd280c700a40038efd00c63ab42fe8dcf0c82061c0008d451a8e066c29040639c46050c19d40299d2200a400080071dfa0d5c1ef8edd01063cb40a28062810700040038efd07be0024711814300c7018c756406d81e208c2014c0071dfa02741278c91008a3cb40148edd028a3ab494980071dfa3244796814502fa3ab202ccfab1f8a3a1a014c24f00022e2c7918f310cea001c77e8c911e5a00a420c80591f8a10c4752405988321bac2188aca8053001c77e819d049e00045c5846d1e4e12a47918f310cea092402280591d0a033c01481d503a6168c1e490310f3e1dec83782e91e4209c405240299d0a001c77e824f00022e2c7988f671d5a00e40ce846d1e4e12a4791867500b205c40328491027e00a40518ad480cb033c963808480b300042298b8a80771e0479740078002001c7118e911dba0524796800988e201145b082411715001e03281af070d000e04e812a8003000c35480831dfa000474280dd1c4600ec0b88007029a3ab4188804700b1001e0008e8501ba388c0708f23000e3cbc0418efd03263cac2d3800900060d1c06380b301be3c8405b827104f601b479240df80aa064c2558e670e4233a205bc0030d661aa435a80b51a8a095201dc00101be3a12000c0071e5e020c77e8f2b0b4e12ac1a380c700ee02dc26e87990f2e1e74863871301ea07040428001007600cc00b8f131c46090479182d5011103d607a8ead001202cc0b8860081eb3cac0038f2f01063bf42d384ab068e031c01c8173016e294404240b780123cac05b8491092647b47944083816e02cc05a87e901ce3a14791832f01061cb405980b5016e1fa474280e31c4600cc0048f2b018e1f040438f29092247b2041c0831d5a02cc05a80b70fd23a140718e2300060d1c3908ced028603d476e40838bfe00262b4800902e2000c05980ff0632059a004cf2b000e3cbc00180c701be3a1403b80091dfa038c0738e231e46015401980f51dba0cbc07d80831e4a3bd439440fb81ce3c8c0718e2300060d1c73b832f02fa2b940a18eac81eb03ec74940099e56001c79784ab0006031c2d3819301ea3c941a78edd025a164c3d587b1211e1d6c6e381bf1d5a05240048f2c825b001c79780b70a3a145c1b28f2681eb001c79781931e56169c0d78003018e02cc07a81bf03820f2c79180e5109a03ec09f40f5800e3cbc79583470eb61e8464e86ff0cda44e479940df9d223cac0038f2f01be3bf42d380dd018e3b7442687ad0eae1c8419540078006099c77e8261068e3cac06381e31c46039406e80451e463a1403b80071e5a202c2388f2700b612a407a812d00123ab401c832f01061ca41a887b71e4a0ac41b18f32825b099c77e81e31c46011406e8e85000e3cb407a847101ca000c1a3812d069e3b740a888ba825b3c8c77e8f2507de262a07ac003016605c40b98ead20961444096400783c6388c06e8e8501ca3c8c00182671dfa09841a38f2b018e02cc2d480f502e2079c794832f258a129c1d08377071a000400387711e4103d60f781e31c46))) (q (ReplayFast.packedGroup 6 0x351c0d5801504c2064479280f906aa1dbc01781dd202a1c2200ac00f1e5212bc1fa9079087e016c03d80010f6e0aa401880c51e46131479982150c9e3c8400a84de80b3114c0078f2910163c9c1fa84af00b600a47568007000211c47958e231e62036401a806901ba1c7483c843f14f21f84792819125ae3c84027c1a7003100ee00086750cde3c8c48a8f32802b12448bd400f807600a47568007001e3a140758f271e56016406781731dfa3244711826d01ee1c740938edd002a0794797400f87f200a475680070002127c025809702e2013c711803500ca114c79580d500d21c7c823800f085e140c06f8114801f000424f91851336003c0258001093e025c0af89d080cb012c000849f012e46141fc8d4708521f7461a404f8002002401dc03b1d0a013c79784bd0af247ba027cf2b00763a147968475000e1694054804f02fe3bf40c983f901b206fc3ab87530eb61e943d0849f01ea32740328488809f00ec74284751e5601b402740a980763a1423a8f2b009e05c4036c49f1b09013e71180d5009d00ee0148ead007602a477e403b88ea031c0368f2f0af2388c796803b1e4e117425e80c91e5601640b8886f1f9a04fc76e403b88ea031c036803a818f059c7968f271e5611547938f2d00523ab40038f2b00b2033c0b880c71dba04fc2cc8f2f0b4a04da09fc0291d5a001c2d181371e5e15e4762802b1fa904de28c80ed0952065c00a81370f2e1e8c2718eeb0aa5031e43785b51f9102de0148ead015305cc02c406d9c460324027c04f1e51019683c85a51e52001c25d84bf1e4e3ccc28a866f1dca17c436d8552809f3cb479585a51c46118c00380291d5a00d403487230eb2013c64a8f27148a14542a9404f9c463cb4795846300523ab4003803500d21c7482489e91dba068c39387a10b4a12ac239804f1e6101660148ead01be3cac0148ead0072001c05b8f2d018e0fe407a80591c4601b467684910e3e411c08a850300ca09340288473085101960148ead0072001c79580b71e5a031c07a80591c4616240364059818e059c79580b71e5a031c07a80291d5a00e40038f2700ca124402c81150e8a1ea444e8f2f0a2a16942a8405980ca124479380b71e5a031c1fc80590a2a04fa02ccf2b015202dc06383f900ca124402c8f3102a219bc7188f3282a33cac79384a9016e3cb406380f5019e001c271879b0f4a010c2a940598a063cb42d184d300b101967958f27095202dc79680c701ea033c0148ead0072001c000808500ca1cb43988d8b0e861e8408a84dd0a1a16942948efd1e5e11041bf8f310cea29e41628f2281eb11541638f26818f02dc7968f2b019e00a47568039000e3ca424980850e5a1d0c08a80c7000e00a475680391e563cb4794849301ea388c0228503019e021439887a1094e01f426e85290f0a3c9c1fb846d085a357c21440f588c601b205bcf2b019e00a47568039000e04ac71180b71e5245348a940b78256388c79580cf005201f400380eb1e4e09b40b6871d209202dc77e81e51e5e100c19d40b79e5602dc07a8f2f0b463b2a06fc0ed067502a606f8f2d0cda3cac0148ead007202a47948493094e031c03240a981520fdc06f8f2d0cda3cac0148ead0072001c16381511e5e169425580651b8a1244711859b008a11b43ea415181520b1c06f8f2d1e56054477e85a901ea388c0b3c46d1929054605482c707ee00041bf81511c4611b432f912682a300a47568039000e01b424888468153037c796866d1e56033c0148ead00723c9c22a84a900ca12442498f2907f2054477e88471e563c9c2548f2d08aa19b40038d471e5e16946e284e31c461e5c00a8edd0b6a02a20a8c4a900523ab401c845500ca124c7948491019e001c2d48d3f0f3a1c4c0df8193027f211c79740df81be04ae000800881bf19b479580cf00523ab401c80071c46037c676806d0e3a1c9c24987a11e5203ac79384a909c6168c0958ecb1e5d04ae0038c9d002a3bf476e812781f23a4a075c46b1929037e79580eb1c4502de0148ead02e6169c07a40a984124152051c51d067501d60228074809f000427190310cde3c8c1508f32809b3d9c2de40418252049c0268c9880533cac027813f0a063c9c06f8f2d08aa12a402085a3000e02dc0b785510dd610643d18f3120f200a4220404f809e00040958f2b02a23a1407980a30922124c05440a3800e037c796846319da1c9c3d080c9014601042d184dd0956129c7978ec51e51054606f8f2d000e3cac0b38e2301aa118c348815082cf013c000807482a3028c79580010bf2037c79680410b46035423180fe825b001c229846d1c46035409640df81be059c0a8804f0a220fdc66787d30c7a322a0b3c5110002028c2fc90391a8e100409440df8002010405180df1c46168c79381511e5609b425480d50a22059c24884dd01ba1e6a0b3c0d5014601042d18007000241ec3e98e8507f233b4794872709264c6a0a8c0410aaa04fe051859c81bf24442aa859c8147028c06f412b80ea388a07fc491093e0cdc26e40eb88ca3cc2051c04102e2168c0518e2302fa3bf479580eb01eb03240038ced01fe1c8c79787130ff503ae2de85b9101609b2051c0a300820004004884080eb11b403a40e19222155400140a382fa3bf2036cced019236fa031c3d10ebd01060368f2d01d6028c79580e10b52) (q (ReplayFast.packedGroup 6 0x1a635f920880cf18e4251816100ce18e486a86e080cf18e41ca806702c60bd403482a7053e023c00c868480d301a431c83950dda1bec033806d0516128a036c2f50d420e5431c82a31db6023c10b40698af2019e03381650afa13f494e809104c5019e04e807e80cb1904165405989d21422027c6cb0b0e13a429492c32026271438087050322036425682bd259a1492025c109045d011e8fa80b8807f1aec481403b874e2cf201cc04701e6060c0924031a41a23b2014c37303110086016802104310076457821c802f48345eb80430db61b1c5dd400f8bb61b0a004c561059a377a003c0b5058a28da000c0091dfa00042488f2b001e005c7944001800e0004711803108a600a475680351e56035403487270f42003c79484a71e62007479680091dfa137426f85a51e5e068401d401d806211ac00e4031803a0fdc2248e911e5600742608f2f1dba00a4756800700621c7482481008063000471180d500523ab401a800700cd000600e800100e900767488f2700123bf40008d471dba007428e85191e5e3cb40d085b30412076200ec04b006200a47568edd01da003c7948f2707ea12bc02d80091dfa01ec0278889007e1d243c890c71a1211ec2b4801d02e205fc7428039010a0334045870d1e4609c40ee8259151a3c8200ec0091dfa066c2298169003a3f8201fc00f1e523c9c76e804f07ea12bc22180291d5a03b40038001080649b47978f250fc200fa027c0291d5a001c3c48fdd0271012e76e8f27001e3ca40148ead000e388c01a804f04da012c444404f9c4600c476e8f270a3a14647978f2d066a002477e85b3034200a47568035001e3ca479383f5095e001c79580d500d21c7439390790f1e1e848778d0908f6137c323856906d63cca018c0311e55012e3c4878d1fba1c9c3eb8e32806312440078f2900123bf400bc4931d0a012c0294009800e000400481931e5602dc06c85a71d0a005c248907b02e206fc3ab804f016e3a1400080170922012c04c803107ee10ac50e8b8c802f02dc7428031002e015402c401780123cac2d380d9001e3ca4258819300f6001c0368017214a42ac68c871b0ea6423c85d81710386013c05b8e850002012c04a8f2b001e00242bf80291d5a0fdc04b8edd13d201947968f3320fa19cc0608f23079a40a43e38295061d025e00080b71d0a012c04a827101f24934829802f11320ddc1c581dd04be3c82036c0b71d0a00c40048f2b0b4e03640078f290962064c003806d1dba025c02786d71e660ac415b8f231e42027c3e3866d02e2138458981be809f00c405b8e851e4e013c8fa826c809f003c79483f51b163cac02783bc812f02dc742804b00123cac2d380d9032615fc0078f29000e00043ab879b037e070c7e5817105ae02547918285052603e492683c323f215f2036c0b71d0a002479585a701b2064c003806d1e46025c336809f1e6601948478757037e070c0b887c705720f32032c0291d5a03b40188009000e019204fc2a9016e3a1402580011a8a351c15e82b71e4a3c848bd82850942304c182409780523ab407680091e56169c06c800f1e5212c40c9800709c2337c3cd406d80523ab4076803100123cac2d380d9001e3ca4258819300f6001c1e98f3306ba13843cd908f00cb100c36b8f26806301b47938453016e3a140048f2b0b4e064c0148ead000211ac2368f2d1c4600c4096806480db114c05b8e8500123cac2d380d90326003c794800700020fd40368f2d0a2a0ef43c48d8b0e261e6c04b8d5680db114c05b8e8500123cac2d380d90326001c000847101ba1d5c3cd8097037d01960b8907a80b347d4711404f8146002201fca791e6100c601a8ceb18b63132004c00f1e5200242538f2a80130024796803108a63cbc6b4809e8063016479980311e4a06440048f2d1e5e003c794807b00523ab4000803f1c4600d4068804f015100fe79780591e6600040188f2500ca01b401f804f809e0ae2036cf2f00b601b4793403f9e5e016479984c500623c940c880091e5a003c794807b00021cec3bd80b71d0a00fc0638171012a09c40d380c5058a1e5479140c78322003c794807b0f6e1d4c0038d571e55016602c80b71d0902a602a80c6813f027c793405980123cbc05480591e5502a60188f25057a06440048f2d001e3ca403d80291d5a02a47118055006a0344063d02b19d502a60188f25057a00247968f2f00da3c9c02d8f2b0322003c794807b000e000406c85a922be34643d0809782e203fc83d406d88da35a2032c0d91e5500c60048f2d1e5e003c79480291d5a001c0008f2b016e03642d48e850fc23ccc0188e23006a118c6758dc50e3a1c9c339804b1a3e1e8479180ff013245ec10082711e423c4c0f0818c806300247968f2b00023cbc05b8e850fc23ccc02c85a900623c9c0078f2907ea3cc433791351b161e6c69f403180021f8479981ad098200c406282a905863c8c48686730f3e1ebc32d83f708da361a02ccf2d08a611546b48f268063003c0008d75035a1fd48d940158f0e265c3b940099e5e000400a880b1e4e002419a8e22802b001c0148ead0256388c01a80d100d21c7482480151dba03b40c78134802b3cbc05b8e8500963cac02c816f10163c9c0078f29095e0fd400380291d5a04ac711803501a201a438e9079087e1b3439387a10e42016c293807b1a8a) (ReplayFast.packedGroup 6 0x1e430188b7105a22c20eace431049074e03d807700f238fc45192e5083e21620e1c3690681070617f86890de20122085c10b01f104ae0958a52837f267457981b9174906ae85782a6817f02fc4a641a5948a29a431141a18ba204da0cdccbd197e1bea0c6c8bd13b903ee0d080fa82e7218c1b3415192c605ba0a2c25307010506018871502dd00ae602891f1835003e0a283950df21bcc8f5839b03ae003c68281410b66395417d884b0056122483e819b0aae155494282910d4a140c344924302e608d4522860b02a226a40c68371025d05ce95781a4801f1be437991eb028a0504007839b03ae1be414c82a502e5069637c86890a5a1994008833c82e7083410591a6801f1bcc35e84f907ee003c89e822d1c4d003e1cd86f90de647ac0eb814502820a642aa85571caa088420882a5052207d4352866b0d0a0044522825d001e05ca0cdc39b0df21bcc8f586a5072a27e20a2c141028a144c27c84fb11c5051608181af148a207c0ba8e2a82831be437991eb07361a9472a8395148632d4073829c824f02740b1410b8e2a03aa067c09d01f103262d781af031601f424d40c192b6041c4e34053802202cc04e801d021a033c02992a50022040c059809d003a04340678107008606ac08581410182303c619853504ba1b340648b29187a170445b84531d22408c611911f02c22b8c1e790090b6207041d583a90b0a4bbc0df40c9981e02740648c332046308c376801e8193155418140c1819e09743098c050166032461385350181032612e8613019e00440c692a109ee0842029c011020602cc04e801d021a033c0838043035609740a0810b00a604c40a280c90c26066c58e81272542155435386b509f2106c0d28848824f09743098c05184e0306093821f0181049e0938c26819302cc081809d003a041c086810b0282010c0298145026206ac0648c3304ba303c3668c3d0b8202740e0801c83370da40cd41c18b5a177c28d83248193033c00892a10aaa073c35386b509f2106c42481a51651014e00880cf03562f6402980c9184e4a842aa81c7039e1a9c35686b10d6a13e420d884900462c740d2c225218a0d82093d249183503260088c05016614d461e8413018325245d540538022033c0d5825d17b202cc3098c0f00a60da40608c3323e614d48118c230826391419082fa8183311400880cf04ba2f64059818d254215540e38bab0d4e1ab435884f909ee106c4e888490046308c11284771d2e381c76f846d0efd014e00881ab013a007402992a1038e1a9c35684f909f6106c450821280a7303c2298c332046308c88f841b043e03042388271024e014c70180c91d01066e04e81cf000a1bb412341418166027400e810d019e041c081814f0282053402181ab04ba00440d781a51d2206fc7058ee9047a066a0dfc01108e2004412e841b037e057c2358409005e38141128838837f165c1cc8e0c8357445c4e341a5a542106c2aa84fb0eba010c112825d0776066e7058ee308da17bc779418d8022104c06740b38166257c4ab81858c3e0972020c0f3207605f40204183821a4b3a0c0c181233219b42c386cb0e0a1c041d6864904d22b0c3728908830325d42c386cb0e021924134895c82e72eb460d89f718750336066817f1ca905be906816d91fe23dc47941698146159209bd20d026e246a066c19b0199059e2e98f1c82c72e3c55441518cc22a1209fcdb9139d04f6369813c8277281c2a0412d84f248f2095c11502564834096813b083e29144cc92e1168504b6095920d02c204dc0ab812d16b62bec0b7413b8276291459b8b7702c22d6c8c8816e8277291409d83190dde27ec4cc8b3716ee4b9423a8af725c22d0c17d84f70afe2fbc4b8825c82770c6450e8395148a2ddc5af825c819700dc3e680ca82732bb416d89fa825b1914511818482574834096812b026f010c0f5412b82562ae409b8999038a258c0fa8139248209744fa908900762bb209ccab906120c8c378863f13f62ddc024812f230104de38a8107123504b609581c5148a2ddc092c649024a2d92095d20d025607d44b18a45157104ae31b920d02ae38541918bc9074a0cca092c81102dd04569068ae682030da470e40ff8832055a07cca7711ee483454a40f78e0215fc40d862e81eb07e417840ed85e60e6c3b040eb81d6010c1758ac881d7483456940df827626da068c043003a033c068825c819303248a58e7c81bb236c4ee810d1421034608680b2819f010c5ef40cd82fe2852063c04304b9030606085590aaa056419189e306120df4376855502b215640248068818315642aa8159018207e40638559083222fc51340c788322b5a060c5590832258c5478ad6817f1cfc4de40b792fe48f2051c0a32536435c2ac89650ab2435c04e841902ba0692047c94d011e2ba2054c09d0062057419640a3a1ae15642aa895512ce250448b89648133156c3734031813200c204fcdef2141026602182eb11c1025e1ca8a5a811f089c4b24075811e01d42dc4095813a294a048c0510bcd023e31b868108620c0426282c50cd62e04119823f0fa1022e32a880e80eb18dc34480e70dc601d452186370d120bfc72a407580ea18dc344823f048223d40c089b280eb101c31b843106662f240738b81017e4982036c923217e2322034c9e3075a27c2033c0670dda18e4034857900fd))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0184007800e1a7434c823b10124b6a06acd0b0dee1bd4632812f029a33140cd40418d3a1a6407381251b4204ac06280410bd2111c6c8860d09da08cc11d84bf1a5a31946cb8a9f1b25010607381250d7204ac6d08043018a1294018845304ba04e40008233047634b4632804105fe07646cb85a319fa0354848813680831aec37b86b90d7a1bd40298041033504e62f785ed1b22130c6d140c5818a43b409c412b8d321a840cf819d06b5049611c83e7024a039c34c86a110da3e4c10b819f06c1049611c81dd0d3a1a640e38125000e183422387e2824b1ae4522825d047207740e385a30062091411f8453024a089c11281f318b217bc2f6812b190612cc7e042259a4217bc2f68d33044a34f20f9c0d519fa1c7439390830f4207ca113cd530bde17b46db8ddb044b0b14261866a83e704dc25280ad095a12cc7e0925d1ab904de35c825d0d761afc271866d0c2600745ec8e2f18090496229812518fe04dc01b866d096612946eb80d5089507761f380e70d321a846da8da706c1002635c86bd00110716571864915c104be0978ce6800f1a7434c80c3000d05a633089a91b4504e634c86a105860d6209bc6b90cc226a46f3412f98ca051c685412b98da130c64141259a7208fc6d0411580ee33bc54b4077a41a01da04ac2af01b6077203bca45012a08940e28077024a08ac08a8b7715ee470a092c137133205840928ab9025e463203bc32300ee08940928aed038a04dc4cc812b15720e5c08a816913f604e40fc87cb065a0a040d7810300fa062a0b4c115044a071409b8999024a2bb40958ab905da0e9c18c8b7703e63b6a095c13713320c8c0928aed075a0b9c4fd896303f204aa09bc15d044a071409b864916ed04de5bb8225024a2bb455c822b022a04dc4fd839506320714421885f20ae094c1c783a702d21c1c38183cf05be12c434781b10ee207dc1934137824a2bb411281c501ea089a092cb77004e294c09b8ab9024a2acc4fd4137826e009c0954137804e294c11281c5024a27ec117922c824b04940768ab8824b009c5298125133204dc0838ba0845f1ff46e5412596ee08940e2822f0249091e50e8a3b12320972117c02714a62df455c81cf16ee00ec16c89fa80770c2401d9180844b0254112822b8bae089e191812a844b4a6c4fd8a8f0229088606d81a0843f258c570421d95ae07e451a4219873a120a096c12d0659085e8f98870842b057c45a4213948a0972108ca45241a2bfa038c071007d082e06c820680ef175c095401580ee0052027c077009d081e03b8d1881d301dc074420180ee1e9a0f7c07722bd07ae03b907683d301dc59241e780ee29220f1c0770e35077603b8d1483b701dc39e41d380ee1eda0d0c077207d05ce03b82e482df01dc820416d9d3e00c20b4c3cd15d9057638a81070061054660c8ba7162105160a2827704f235820a2cd2504ea34a20a0c62b0d7a243a09dc62b066225ca07bc0b31d4a0fcc09d861304b902a60548f4f0cea3db2054c66f0ce23d22047c9cf0c922732018c06f013a03dc0ee803108ea0bec0b4911f02e6040c0a0403180de2554018892300da1eec4b3406d80da256c4b2809d015205748ae406d80de255401880f700da242c07f81450c06023c4a041459192236c018892301ee01bc4aa841911de04da018c965013a00c407b806d121605442b8816f06122acc46d839b12c60be40fa814513bd05464b2815112b6473c0a880f7082606820a8c41f01ef01bc49981d312a902a6036858d121501be03781db0dda078a037c15100da242c04e803100de0c5c46d80a912b60e1407b40a980da242c037839d0d7618f48c7894d083e24cc0f38cc080df01b448581eb02da03b40f5816d0dde01b4485839100de07a405441eb83d2027438a803083d301b4485809d0062042420f895b03d205bc8cf88db073605ac2fa41e992ca0274084841f12b6170c20986bd00da242c577857102ba06842ee415182a2256c533896483cf149c181415183ea0274018815103ce01b40e1890a83cf079c35d81f500da242c04e80310c7e258c0b686ef1f76379408441e783ea0274196803083c701b4104890a80db01b40eec94d0d9e250207bd19f02dd01b6036895b12ca170c0f18ac303ba232404e803125c224cc4a086cb01ed07760ee816102d901b60ee816d02c207740b6806d072a259418c8b5f03cb287412e406d919207740b681e312ce236c16d83cd074e0c640f2892300da24a413e81f504a60e3c37c8165248220dc12e870f026d079604e80311192107c970893283c707740b680671246078c03a895503ca236c0f390b31191079e03a815883cb38540f1c1dd02da1bb404e803103c6236c1ca816111924b84502893283c7256c04e8a8f006107761d6809d231a00c20edc94112ca248c4a6854b0df905060b0814083a725b44a0407b94c6260c04089dc80ef291403b4079836600c203bd20d00f220cc03d87f700ee05dc0d987ea80f7074c0b0920d00f507562aa895080f701ec44541d3a41a074a03dd20d00f6075203cd01100f107560ea857280f322c403c90ad114601d440988b683ab13c443f407980f20754808888b00f62ba443f41d5a022225a03cd011013a20640ea807902c21fda0e9c09d03aa206203cc079013a206203cc07700f2200c86781d310d501e6959886b00f6) (ReplayFast.packedGroup 6 0x5c40c382710112327a004c02100a2033403b8085006e000434e86990dee1af437a86bf0cea00e42f486090c1a111c004824b1ab200d41898129039a02ac0194035806a010201cc085004219cc33a8087000201448e580cd006e1bdc35e86f50d7e35646f380390e3a33940358ca3006a03441894039855a015401c8de3095603a40e98db1032e0d1467c4039a106131461f8e091ae100ce34c86a10d7a1afc8a880f10a1500860008037049e021401b80cd00a2008401c8032814b291459440398196291435c86bf02c6486419640338002472c680803300d61c7439290490ef61e1c6a486b90d7e058c1a28cdd031e051c519813501de0ca2019c6bf006a00cc6598039191d008600080370496021c01b86bb0d7a00846ac80a504e204ec02192191965029601b80211ab2000402891cb019a1af435f8043243232cc0948171030e323c044c03322963392010c00100a2472c0668085055a008417182c10eed008604282ad010e1ae435f816300a2033435d86990d361af434f827100420f94044804317ce05040189219199224d40538cc3014a18a43da8222814b17a42f692eb19a9022635d86bf04e20f9401086b902c607d434c86f70d361af437a869f011247045ed814112b2043418940898d721afc0b186bb187a0224020803524ad022635d86b910ee30f2043c001006e093a028cc75010a014433a8c7e80a30214062805101ca311c052803718b20ab463a80db019a1aec35e82e30eea1df486387a1011207fc043849109262b544538c70810f1bdc00086f501ca033463a808501b603146238051014a00dc62c82ad05c61dd4863877d0f4202241518a91010e1db42538ff1190631c42f48e1281131ae435f81630d761af43b58a0f14621244044914f09c9029635d827104ea029462e40e598fe039463a927118e2129c0628085006e316415680db019a1aec35e867515220b8c24887772592362c1fb8c6d0bde43ba072c0c50d761afc13883e518ea021435e86bf22a2312c63f86750086486206ac019053d033601b80010496114c35d86bd019a31d44bc83f718da115c63f40d1830e04a2066c0cd08a6035435d86bd006e000407e8cce819b20c4062c03701c902ce35e86bb084e1bd409540ad8d7a1afc09440858002360c63091cb018a02b438f90c70002021465c81431d22338a042c0010d761af435f9267025205c40598c970066021424887da81671af435f8129000220f40c380f11a0e051c67140ad80021aec35e86bf015a3f6c672806b1a52325c01a8cb91aee04ec933812901261f6a056c0010d761af437a845308b2109c0958d7c80bf00dc0008c751aa6360c69b91cb088a49ea01bc22d00021aec35c86bf006e360c6eb801d0086052409b805f03f230f416d83691639017e0008139239608b435d86b9006e375c0088453029204dc7ed87250ef608d46c186f70d7a1bd435f8153054e0d0c0688dab19921e5409481871a2500de0008139045a1bdc37a86bf028a052401b827106d20d0c1a480ad1b1234e46d88cf904f206546518039019a0c4c0f8805e815b000435d86b90d7a1afc02180d1016602b46718cb9028e04a40be8d06815b1aec35c86bd0d7e19d461e8b2916ae34bc65883cb025205f467f403782920da40a48145000204e411686bb0dee1ae435e86f50d7e05a41a18349022a00745ec804302a6034405982a7015a19d401b8b29196234bc1e5896f030e33fa056c0010d7a32e4671896f030e051c683403799fa1c9c3d0803708ca19d44fe80ad126a40c208ac001239601546c48d391b6233e401b82af032a079c6f38e13022a373422984a703d105a60a280010272472c11686f70dea0a7c0a98d891a7235c40b48453152e04548938de722aa37320b4c001045a1bdc37a8145053e054c6c48d71055604e469c803713fa19cc3308de682a71aec35c814b808639aa0a4c145000209420a2c22d046a368435c804302d104e609c823518c904e61168c7f00861ae435d800118c231d433a8c3d11661afc00e80db0dee1bd41288c5716ae07e4153927118e20d0c1a484a718d2313c1578195034104de69b82351b2d04be3098184824b00040a28c97191a09cc64940e58002092a063cd4d2595017666185ef196501165228d1b029a00c2020c2ad25aa1fba000c001024a011402e800101ca31b46db8241018e0102072c001008a017403b845701ca31d2022c04500bb017400081258dea0494095d2551915049635d86bd0002109a02ec00100ee1ae435e81251b82117402e41258d7a000403b86b908ce117c2b18dba81cb09146cb40d59b6e117c6eb40c7800249541228d91048a000403b84571b41010603b86bb0d7a1bd46db8465008231b202ec5631bbd011663f82451b410106213805d0c96011442d40018082000412280c50d7e03546298e91189e052441180c718f1035602080c501aa03947488cd90296345c35f80c681cb32b40a18e9119b103560628147029a03547488ca881ab03140a981470d7e3a4467a80c781e608c2062c6b9000f2914018400180821ae46d080070002039c0d1812e80031ae46d0869d0d3208ec00080c51b2217bc30680c6818b1ae435e846f133e366a003c6b91b420104003812501aa039411d80010256097409c80c48257010c6d041258d72039a003c0410d72368400380d501cf)) (q (ReplayFast.packedGroup 6 0x64010809d0006306c5458077025e00c40c18bcd17e61b2c11685d906521a5c021810309ce19147c285128087008403b809d15160ca40c186970e02040c5e684e725423432010c0210006306c61186210081008694d800880333084001915d1835002604e8a8b0006306c5478a1a8007000c0048c21012e0792004cc210006002470a8c228013000c50e825d15a2091c4fa8b108007286c0018ad1184202745598a8a800700646118a1b000600245c1915b162100260018b83074e00646118c210c92000c1cb8a1b00122e6c58882db06320e3c1298633234a09f200cc001000618dc4d0800100ea18dc50d800315a2006412e85cb17020814048815701fe102c5e68c2104b61b4c4698c5f10fa047c50b40199436008456840098006006461180090136306a004c0010032308c31c800300860e7437d80091436024c17c8dd10201010e0218ad116220eb4001800914360b9c02540098086002456840198006006460d80250c7a108c207804519f621a2022cc2114362b44022924103ea014200cc04315a2006400180651841014604e89631515012e04e8a8a808b38a412e40438002000c1f689e5183500de26780768007000c01b8a45241a01ba001ca45241a027454580031622261c4de4041a39e308201bd20d000600dc5228b10806f00dc5228c18806f00dc0208a45137a027454580031c2a286c02281508083027452289bd0006306c610900302a20abc169804315a22a2c01b804114360116096810700d9010604e89bd20060e9c54585c30372221c138804104a618c484d83b10dfe16bc7db90a1021e15aa021c09d0d9236bc4bd4037806e48345228c22806f000c01b804500862aac4c681811601011601b8043008a26148bb89ac808b06e49068c1f15a246645634043806e250c04e80f91372041c08540419db60c1c04f8326806f291401b920d137900de01b8003148a01045888043074e2c3400186490e061b2c5804041948a0c640208c190da2011401b8041074e30544408649079e27b41e68703036e06c416b86cb0e0e12c410040418096291401b804100060c640dc805120060e9c1d883af1db6094c021888718421924318817502a21a2c2e385c9021e041416f858b03d5010e18c924d0da2010a028d20d1435012e001809d147203e45228a8b0da20c6480183a7008b4934021c36d06b50106001920d1622276c60c403780062c3c60b89bb03722914611833f17e200dc01ccb5d00ed00de04e8a891376252c083800303ae2c3c60b81b9067e165c5f88ea30a6a04a42ac8f10806b00045774003a022291404e8a8b00062b4418480be8007000c1dc8c21013a2a2c4de892518460c6476d82530dde192442f82891836044431f8de51799000e0018c23124a000c6118ad100322f2460d40218726308200cca1b001302748cf8a8a8007286c336809d1516000c60d8c21057609747148ad106320e445af400383f239644b1825d0ffa2b42000c0090042006423684ed00021bd434180030d721af456588c3018e08f40548da0804302cc00c80010dea1a1403b80030d761ae427680111b8211546eb40038032000437a86830042006400486bb0d3a1a6435c86bd006e00d46ef80031b36333411e860900a500de35c86bd0ac6006400486bb0d3a1a6435c80408043006400486bb0d3a1a6435c803700720084020cddf0022182411e8d9a807300dc004846d1bbe00646f086b91b7613b40204037801200dc23880388083010c2f5825c8073006427680010dea1a0c00486bb0d721af40088de719f236246eb82b1095a015c33980db084e32442488d1b031e15740f1403780121ae435e846f0ac500d623880088033002401a8243007200242388039001211b400c804506be010401c8a450012000435d86f70d721af437a86bf00620424166814f0a5e29cc5ee80731a7200dc68d81f9038e035406e40459bbe010600c8041006a000435d869d0d321ae437a8689008a18340294045847a0022020c03908da002200cc01900821afc00486bd01a50106004803908e2333200cc5270072002400086f70d721af437a86bf008a0a9c0208129017201cc16689ef038e049400c85b480831bd400086f7008a0a9c35c86bd008227ba022c0390dee1ae435e86f50d7e01141898061133d01160048035047a149c01c8a4500021aec34e86990d721af437a86bf08da1a2430680f704ba16f4030805c808300046588cb904f2003201cc03900ee291401a800900021aec37b86b90d7a1bd435f824323ea011c1538109015a012c6588cb904f208f4189811d0a1d00e600480e3256d00de6f18ddf1b8214541af40358d721af401a85611b361ae435e82cc806b002435d86bd1b2e00d403b8da108ae496c6c84035801211c400486990d4216f42da80e30fc203ec1678358806729145e24009801200860009280801300840288085001200cc35c80350cea011201ac6b91a26375c0a680e6806700240108051010a00dc35e86bf018a00cc6a98d131992454407887c319e100ce37b86bd0dea1afc33a8d1b062635648a880f10f8633e2004c08700a2033404280370d7a1afc0048d53006a3324094803302e2061c69b8879193d00d601a80090d761ae40298dd6806b00dc0048d53010e014406680850bd2017c0198035199100ce00091cb0d761af435f81290276) (q (ReplayFast.packedGroup 6 0x2dc2d68103223e05ba0ffc075001a2a3c12b40cb83d2231401380fb019603dc0dc92c301e1032e0f488c5004e03ec07181ab00ea1554006800700ee15d455080cb074e084c00c80da8357027401381ff01f6231440781ab2552001a0f4c0e303d2000c065816101b5032e01380fb075a0f3404e80cb101d08168de800c83ff07fc100c257004e03ec046c0db075a02320ffc1e901af058400140458d960f341e787051c5e1c0c06b82d7032601120f9c1b9016d07c650e821283d31b3c078400d948a0032028ca4500a1071652281c480a7291402941e5948a08720f1ca45048d01ee522807a83bb2914596418d948a06320b6ca4502d9023e522808e837f29140df40df948a037a034ca4500d10766522827e83ab29146f841cb948a2d5a0e3ca45117906c652288dc8357291447541a3948a17ea0d0ca450e65067e5228d0c833b2914549413f948a04fa0cdca451745065e5228e2a832b29141bc418f948a26020c3ca45082d06165228bd482e72914553416f948a48120b4ca451201057e52284ee82bb291440a4157948a1fca0a9ca450ffd0546522887a829f2914417414d948a303a0a4ca45159d051e5228bfc828b29145404143948a2aba0a0ca45162d04ee5228b86827329145314137948a2e4a09aca45176904b65228af2825729145db4125948a2e9208fca4510a90476522899c823729144e04115948a273a087ca4512ed042e5228a408213291451a40fd948a29ca07dca45164d03de5228c3081e3291460640ef948a2842076ca451461039e5228a1e81cb29144f840e3948a28ba06eca451865036e5228ae081ab291455d40d3948a278a068ca4515c5031e5228ac4818b291441040c1948a264205fca45131102d65228a18816329144ee40ab948a260a054ca45136d00c652289aa804f291459d80ab01da29140138be515c200c46158256804f29140558603188a009c4908c31181a18140548bb5234614d401840a9948a02ac49086051862180c62284130176407403b4027948a02ac3018c4515c227340588a45139a2b8430c8027015102ae522809d101e28bc055800d03f2070c10f40ab948a02d403a8c4501560e9c84480be815702d459e80aa816b29146068c31016a31144ba80bf8576097205aca45181a30c431b89a4816330c40c08c0c815729144e681c315c20274054c15d101d0286522838513ca003204dc61700ed0236522918d15c101be5228a310c9228ba021c04302c5019e0af800280bf13dc00140578dde0c6402b403b8b22082a015c02b079d00b62be800280570e9c00c400b80161bc41ce82f3053e35e415382d904921bb41ee80a1015d002e1ce800b048208dc12183f107d2072c16e821b0155002e47a839d079208340158c6b015e0bcc0058c3505e60e7405786ed0de21bbc0d582a324fe229a005c4750016016c376827118c60abc842802d0916223463b84a5097e44040b98673190900b637686ef0826024c8dd927f0c5602c2015c6ed0de21bbc13883c907ba08641ed8235068a046c04680930516318c4668d5b1a6a1c443f08c7d005619b46008173096231ca015c8cd07924484252816e803f14ac03b400d803e0034015803a801b003405f401f8056014458e400d806200b40068c0500562c7461d801f00062994018805f138e03440ac405f89e23ee45d686cb00562c748d5870117ba1924062400d813a003461d8c050dde000c53284f100562c740548a54805702fc02f89c700562894460895a8057301406a8003187629942788fb900562eb202fc0d5000630142788a6500be0e5c3778c3b1f722eb404d8b071879017e06a80030792034a016c9c7020e031a00fc09d001b01bc0068c27138e2a74018810710a5004e4788076801b035458e80dd00262a740608391000201bc4e386ed001a0bec00f805f1759007e0bc8175010206bc1dc88a501b62892006cc050d96003461e857f0e02192461d4013804e24fc00985551fee007c2de81c911c9007e01680b504c90036043806f00ce46dc51289c7175a0204037809d003e2a74060800c81bb00c40378af481b70a1c78040d580de271c06a81b312b5035605f806f138e05d4060c0c100df01bc0b08ad680df01bc58e83ad013a463454e406f81a202743768004803f28944e386ed00de040c00f8b1d036603548ea8bac81ab307c56b80670f9630f2069c91f180903461e4803b963a248401d40cd8d5e39e46b2403b963a02745128a9d18762e0c01d8ad681973cec4b140c78e2a2b5a062c571187900ae1e4856900562b5c1ca86ef013630f461d8b07180900ae1bb802a817f027454e40b9948a2f9a059c6ef15d501b631f806c815b291462240a98c8201aa044c0030dda0222053d20d148a2c2a014c96303ea00a2000c001231d008e0008022813f00044f5409b800236a2048c00110f902260008fbc810f00044df408580022012039c001134101b6000922680d700047f340618002474a02fc00122e5017600086fa80af000435b405580022daa029ca81020e26da028c09d06d2012437685971a1a367a025cd9904e60dea022c4b9040d010e324880e8083186c03b4021875a08a2001d20d0005006611689b48013106c0ea4003948a0024001929b1845000e0018c1b0082000c60d809d151604bc11686d317e61b2c00c830915a23e245cc8c208033) (ReplayFast.packedGroup 6 0x82437983ea80370074369822d00360f7c38585b904121aac141401b803a0bf4011801b0b7216d41f38209167223d40708cbe8037006c00e409980fa02c202ec41500810076023809d000e0074066805d05e60bfc011809901f601f438a81138306031a07dc0ef016230ac069405d84260bcc17f809d0046106402081630e2a0172066c04705fe19840de83691ef1026617981c280bb070c068401d808e0bcc17f82d3013a0034109802300ba052c92b801c80bb01740068a0d185e03b202ecc2f02c5011e04c90cb06ea027402e81cf073a011c11a405d8132432c3728375013a008c0948ec1171a3adc10a8eba8047008c01f809d241a066201fc1cf0b7200fc0d3892106d21f9c38584bd04121a8c089826f1b2a0332029c163006e04e201fc39d039e0bfc83f402380e2008c2dc81d100ba4adc1b482348047040c02e836902da0274865800700a6070401f81d103921d942898d9d256e1a9c358802305ed00fe081805d2196001c1b4816d013a014c3658195046e15fc07d8239000200fc083811c847306540038239020e023c3804239827201ec01b8e8881f7040c865836900ba05b404e8195083e03ec006815b245a21940c6423786d201748fa823591ea08220b6d0cb1aa2073c8fa8e9102d908ce324812a80bb432c081823300ba009c2aa8303013a0004950805f0826001c0298107023a2cfc37e423382064a8402f86b10d5a1a9c86585550606027495281c90046001c0ca82f708da16d42bf8ef7242a1314303821280bb15542de841302064a84356841907c6190c02e42318d96163c380822f8c92009a01fd0cb004e46440b0803f001a056c8e74227844e1254071422b801a170c2ef918103c9089e52f8139044b02c489680aa8447040c10fc05f0a25026e109809b0019087636985068417161c0b591fc81f70004058807d00c3104c03085710c7a058c006880f0086056c33c407f841603f203ec04301f500b602f802c80f3000403e807b015605dc03c80aa80fb01f403f81630b7206bc30883d480ff0004058807d21a61f2a03ec0ab01f20874084821f214201f411181270c7201fc251422381f202ac00089db0161087e05580f9000202c48598138843b02ac6d780f88437114c26e421988a610f2041c453010501de2348076842f10d403b421588ae01da107c4d100ed080626d807683c7132403b41df89b201da0e0c53900ed060621b807682d714c403b415b8c4201da001c15b000505960b2800282c31bb400140ffa022078a066c6ef019901c604e81c080d7483407f401b8da616da000c01b02c6021c00d81630b1a042c08483ad00d6191431d8071000600041e682d30fbd01c600d81630b1a0804085406b8036058c2c6810b010e05ac084401b804e01c400d806b021206040b087e483030e9c1d681010215006e00d866d001a009c021818100ee104c07e905708ea077c106c0ab000e082e8d581448303006c00689d7004d05ae1d6870302c31b2c0a24071804e000c583814480d704e4336801b001a010c944807700d613dc0a286cb102203e42aa856d0812494c44c406b804e006c00683950b8603f40a284e90d961a5c18381e8803701ac0b18a1d003501ae043806a803701ac0388213004e04e40a29191000608341ca863f00362ebc03b8253106e05841b7406b80d61bb4084816b00ea00fc105816282d7042407c816b015606042c68daf021505ae0b5806b00e204e4107821502c5083e07e80f909a627240a2416b80e204e40b580f903fe16340b184d3028a001c29a89c483ff03e4084806d021506060c0816282d701ac37681090c7e01d46f2816302160eb4844813d827a084a035c109000638540b181ff01f2083c31f892102d601aa107c0710272042c1d682ef004d082e08589f503e1015e2e586d300ad01c6038810b004a02ac00381b3183e00d40844201875a4a9c0a240fb83aa009c1008109004e082c08581d5057603ea105d1c9075a1a3c8c042018086215c109416983ba05a41074181830205120ffc027122e05120f4d18b22521f920dac12b0357245c013419f813a02aa0c7c09d027100460de866100223e3a0b7c0e7023f043c0dc80e481f7217c00640f1832e2812071c13903f2233a06dc4cd00ed032e00b8211200600c2064d1cf004d02de5b48076815b15fc739819e812b047c0df8125025a04dc40887412586161c1ea8657076214c404a85ae80db45dc0a2403d8b86053c096810b0282050c365858710221c5418489630e0a196432b8103007a1a5c0fb83b5019213d427984d503d5009e100802700da02da046c7bd000d009e00680b7004e03ec04e880f0196231404680ad01c6008406d40e3810e02da046c00d013a203c06588c5004e03ec04680f101c6163c06b40cb804e03ec05b86c901b6021c05680cb026b06cc00340e381e21b2c3828701074e00640c740cb879e0e9c00c9233042502de01380fb01c602dc05681e9118a032c00680f504ad032e0d5841903d22314065813501c602dc05680f780ee133c89640cb81c6009c07d80b7015a0b6c0658d9901b5032e06580a11189032e071802701f602dc056800703661f2a05bc1ab016e149c065841300ee0f1407b853101e1032e12b81e9118a038c09a81ff01ee02040da8006816f07a4462802701f6038c0d580cb03fe03dc0dc809d101e)))) (q (q (ReplayFast.packedGroup 6 0x19b407c85870199001601880050042009c00b800b122e046a005c01700b2002a00bc005001600c405481110385002e0188021002e06ac019400580860074490804b00160c8c002404b803a008407f8026808f1f940134043803a006c0214045842601045b14043808e0c8c013800701f62acc089403180360072010c01d00e20082012c1630047072c4b14021813a02e40ac8162803b0084027803100a200840128031003a008c022809d0085011601a8025075a1c1c2bf809d00f1008e970802280770b7c0db83d480471b2405f401d806200840128023013a00740ab810f011e02a405581c9123a011471786cb0f960ec41d7803b0e01007604e80250062009c01080230096007411988cf027204440bc401d813a0094010802300620074006806300b203d405a401d813a00c4013822f082a0094010801d00c701e40a2857f0d96033200ec0250042008c088801d02f202d2018c04b004e04ec010819d00c6008c01986cb042203bc0128031013a03f438080f50b1e00340b282b280970084013802500960674031802301de027407e819902f1018e063809d04221b2407e404b804a012c03180bf013a4b84084406380a20084013802300c61f94365814a80c70144013864907620ebc04e816d0042008c248802500c613a406f90cf0151018e01280630392247426b84c70f961424088810d02ae081a031c02503621422028c025018207c4053404b804a012c060925f00fd012e012802706ee0eb43f286cb015202740ec4025813a012c0128051000e060c00080fa8097009402880fd018e06148c64025804a012c01280630286009c324825b0c621a4c1c0402580c600940308047072e01b4013402580c6009416d83cd02b2061202ec0410a8d01260f28a5e804b00841388049004a190c01386f900c60174023806d863204043e581f516be06bc10e821280bb0084138809d00f9012603980631dae00d2012c09d004a012401480008093009c01280630092017403685c3040901b601280630c92387a02ec193004d01260138049004201a4037828d004a03bc04e80b1061246f405a800d09d21b2c2e18696804b027402480c7018a050c010849100c6042401280d305b6071402e91bd001a079461c81d103361f2c1e6867b075e03640a486cb0e02164407487970435017602481c50286084c090800d18720174109402580c60094006806d042604bc3268e5903ea46d43ec406d804a003405980490212050c0fa818921822824081910917a1018e010804f824e00840ac80b88097009c024812d014e464406b4035813a0422010c09d03d207cc01080f9006a073c0368108806b03e405581b900c500860f481f3006a00841848963009e012c077404f92c60c240278ff90096232a027c04b016900d60f98035039e031c0758183009d00d60f481f3006a005c018803303721b2c2c380a10e0100d60c192e1006a046a010c159005607cc0f480c7030a008406541f383d202740f980fd041203bc01586c9018d08260f9809d01fa01d407041f383d202740ac81f3031f04241d68075031e078400341f380ea018410641f1a356001a0f4c09d0216056410841e1875a307c6bf8705035e491407c41cf872e073a0e8c93512c6013e0278148839324d40e48034812f025c07541cf8dde26cc0304059822201620e4c11103e505ce023817283870b347be41b58dfa009a0a8cfb9004d025e0dc80be810f046c40880a8806b013c054402b810e008e01181b5001a009c18c809d0c92170c1ca827106ee000482b885f04a607a476d868f0d960e9c19380a702a21c1c1e683cf03c212c416f80348047009c04b8213014a008c08a8007036600aa0dec09d000106d6013809703e104d609a83ce834f07e40734179865a0a2413b8179259e00c2079c0f3135e1d3a0b9c71501a603ac0a1883501a1022e01380b102e6022c42f4129813a04a20cad19f0019064e7148212831f0004058868f0456009a0b6c0fd028a205c00341598306001a0a5d15b0169040616d810080c703e40a28063258504a6547816280c301240304101880a3e82030c0d700c2063c02880e1951e0032059d15d004d028698483d480c30034013805100c207e4530406180aa018203fc09d0215018604e814480ab464401340518046035c01380b509e201440068385124e233a028c0d7004602d4013804700ea2c1c076404980460282023c02302b100fe04e80b0806b064c3b84023804e0274000803500460e9c95380d6806b008c1d380d70dde00fc04f8921014e053417782ed026d008e1cb889b01ae1bbc04f8023001a094c01385c3006a18c431a8232807f035c0238055007e0492023c047007f00fc0134047810e01540da8136807f11dc881896b028d008e1cb80b2803f006c028401d803e404a00dc0470036040401f804900c201fc1d3802306d2070c1f781af003901fe08081c300c2011c03880e080c3011c04e8101016201c40e1807c8093011c01f81290202001c04e804900e202c403e806100fd0126023809d02020da4038814b037a19846d280488297070c04e8023065a1c5406982bb03c904a6023809d0156040409481c3017d04a601187148203011c08083b9074e0274000858d01c3008c38a8329038a1a3c38140cd80861c0200ec71501a603548ea80be8037006c0e483690782) (q (ReplayFast.packedGroup 6 0x540068021015605140ae8139016201e436582250afe4b94253820f01721c041d383b1075e00640ed91cf243e4792010c00d151e007c015806100fe0e9c0d180198032026a004c01f001200ac030809d004602c40e3802080470054006806300f9008600680ed02b64472004c09d0042002400a800f001a02c4029816302b63e92004c021002a003c0238009119e3b5c0954009801a008c0068015000e00240ad80371f4a02d40e08076808f0034069819b24590086010800080771b2400a4021802a0034364819b0191005600f80150056050c04e810b00a2007c00a802b02860014010800f0076027408583090aaa04b405380272322088c194403b803e0054003800f025a029c00481c1007600f4052803700ed00f604f805502c100ee006801f002a056c94d80a48043007c053800f002a0e8c015800d013a00f40134015813a007c07280e1021500461d68148801f027400f8005002200ac010800f08260034014801500722a3c05a403982d64b0a00ac00d002a003c00f8011005600840148a8f023d00a654780e68043003c00a80050826007c07c80ab0216082c0a24011801e008400f8015001e0014209801101d607740a18149012e00e2008c01f002a00140078413001a46341d683b50766053c05380c10282009c36583090b8602dc4b187150d2e08040f181f703f6041427981ea801f00a4008800e805306f40144011803e00ec00a80290056004400f802b008e08c436481488093007c015918d254e0522007c029000a0274000800f003e00ec00a802b001a00b4013847520ae0714046808e808f007c36780a68023007c09f400f801e16f4008857f003e00a40158009000a149c003809d0bea00040cb81070e2a0ca491d81488023007c014802b000a0584008840d008d004600f839f035a3bda007c03b003e00a40158005082600242068d67001e1a8c35580471c22181c008400f8052001400785f4808f02bc25e8d6c80773bbc014c09d002a007c0038029021e03940c692a88053007c0038015001a00a40608d43021500a600680270b86001c00a8087017a00ea00ac029002a06f2014c02700c20054006809d03aa2e7404c4021813a007c0ff40158052008400a83ad032a02d43658d9905a6009c77887e501d900a6030800d00420c8c02480d28043018400284130012003432080931916001c01481490382019404f8c6f1b7a32442a44015800a104c004801f014e008400381c100290086030801f02860c24006885d01c9005629180888013003400f800500b601b400480150826020c053814115b6085c0c085870e8220442d585ad076608540ef81ef239e479200ac01f001201b400a8047074601840108323001a009c02586c90079012e00f806d00960082004c04f00da008400f8005010200241098133075a029c037818080130204039804f008e007c00a800d0106029c0968009036a0582004c01f000a05c40788085014a00240ad80c8810701b43648020810301cc027806d002a011c00f800502e210cc27386ad0d62017c0788151025604b44fa926f042501ce027806d002a011c010801f000a104c17080a70d9606043828213074e001400a8433008e059c2108931063a2f42027c047002a00142bf806d003e00840b8800d009e163c0b0802d01e211d436480a52386009a037d27d254101b600a8061000a05240368213030205a42aa806f0afe163c947821e80df0054030804700da084c90a929b01a101b600a80610292011c219800d00da03ac986881080db0014013806d24de155408c406da536066c8e7406581a201940134047801a0084547801f002a01840108069231a034a010c09d002a001c0a286cb00c2042400f81e10215005600a929b002a008404e8001008e261c0034047803e00ac0548115017e1b2c1d680468043007c01580c1028602340de4015801a007c0638015004201cc031c09d074e0034026811501560eb491680bf003204ba026c007007706cc3e588c102c5008600f8015018e0e9c006800501ca01a405a80ed021e0ebc1d8831900760274058830d004208b49098007031a04c40d98269065a0c2c0aa80e703f6189c293804d12d6087a010c05b042604bc21d843900c50056063806d003e003400a80e5075e0ec404e801f021e039433680b114be01bc467805b0042126c11384af05a1008602d84a90441005600680a100da003400a809d0041005633680c700b600340408191225a4b9425480d907ea005457882b525ae074c6c587b30f2e032425482150432020c091874c810302040bb40c780da031603f801f000a02e405380c1025a1b2c95380810e0a15fc0fe802c8173003409a80a1813a021e54780aa80ff007c0728135021d01f6094801f22b601ce547807e80db01b402c4071803e027408583ad021101be24e800680db01b40028413001a056c037809d024e072c52f406f801a279c3b3864508ea415c013406d800a104c006801f005601640ad929b027d018e2ed81f703f600ec18681ea80b303240064051811a0302027c01f00971b2405340438aca087a00ec005003a00c432480870e0215fc0af800b005a020424b4033816e037c24d4031829a02dc06e40218272038c52f401d826e02dc092401b82ca00ba00bc05f01e5002e07385870169001600e809d003600140a286cb0042) (ReplayFast.packedGroup 5 0x34008806b001201d400f866d002a02540134015802a0062008c00d0022008c1178009000a247457d8137083200da011c14d00aa04aa00dc1470152276c0a64019842627dc01340158012001420c83e0802302d402a88ce801f013408a400d8012002e20f800480130024367800b001a02d404e8a8f0289002e0de80090092007c01580150012004402a80328013006494d80050012005400780070046006c08b80e700164022011c05f254205f4952401b800a0024007800700c200540068a8f003606bc0dd92a5013a00a200dc015183e00d2007c00500be0024007800d00364a849528103035e008c547802502f6067a012c09d00f5008e0048005254a06bc0ba810e8037007c00a800f018a0ec400d80e702a602d4005811f102216bc0f383d480370034547809d000a002400a800f001a02ac014814500f609a491e80a30445006600c80250036008c007801f01ce061c005811f0b5d006e0188019004a0034002805f02c200242aa856d0812008c07680d32466084c042801a80630064012800500be002401892a10206008c38a803e806300640128015003e008c0b78c1e804b006400a8031004a00e40739177016900e600c80070062009401c8ed7002900e600a8d7f01b9009600c8005001200c420d800d0aaa02742048849004a001402f8015075a05848448085042500c6030800d01a6027454781088033006400a809d00431b2400040198032003400f802b000a017c004800f01d6034495084092466084c00b80050012017c20485550ada058408c80908033007c0158019029207144084019802a0eb40039005002900260238059001a056c00780090256027494d80e28013003402c803902b600240108031028e0374953809d0032069c07c40318042018401c80db00620274009849b029202d40a282771ac500c604e80db00c200e4006805902b6002400a8001002600c411481488043003402c815b001200ec06d8021253600c201dc039001a007c0048015028e1b2c04e870501f21b240ee802b005100e60068009007a00ec03080390042011c07381f9019d00e600f803b00c200240078137024a06fc01c40478166003201ec01f005600ee0198015002200241d6801301d500ce00a800f075a0352014c02901f1008600780db006500660b0809e8013002494d8019004201c4006801f151e01a2010c019013a00340028021028a0004953802703aa022c42f82130c8a1b4c116860b0cba32540164021807600240108019013a003c006814901aa042401e8a8f01a5008600c809d00120054010803b026a02fa010c18f0029006604e801f0056018400780090cda))) (q (ReplayFast.packedGroup 4 0x540094007804e000c00f80e5000e0304053810b2322035c5598142800f007c0528009000a106407b400380120014001800700ea106400b8011006e003c076401180060034004800700ea0014008805f0832005c02988cf0256047404680d500ae01741094017802e002400380750006043c08a822f1239005e004800700ea0014008805f0832005c05880ed011a034c02b8044802f002400380750099001e0068015000e051409c801301f1001e0088015000a010c00680030022001c004800502060cb40fa8b810822084c0028027002e02b44b84015800a10640044007801a0014004800708320682003c00d000e009c001800500121b2c20c801c800f000c00d80b48007004400a80050012019c3468f610022000c00680d7000a00240358099003e00640128023020605cc003402383162c54011402580220014004801902fa087c20c856480470024002884b0b3e00b200cc00500220024033868d003200542f34019800a004406b8019043e40ec2de4019800a00447488007001a007c06b800900d6005400c81af039a16cc0be817f005a104424484eb018609ac18281a9183e034a00cc019031614440024019800a00440338015001200342e78411084a00bc456824b03da16fa00ac00500121044008806704060022008c009000a) (q (ReplayFast.packedGroup 2 0x240018419003e00ac03a800d01a2052406a81c5046200dc0b08677008204f2006c0210005002e0048005083200340018009003e00142b280bb001606846e987dd034a075c787400b800638540044007800a002400181610fb9000e04e8009003e000c003800b0259001e00f8003014e002400380750282) (ReplayFast.packedGroup 1 0x120d013a0024002841f0006000400f802b0016050c028801f0016029c013812d2322001a005c00b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36512 : (runProg 6 (evenMask 217) (s36512,get4 s36512 0) p36512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h98 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4246,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z892 84),Z5266,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6751,Z2657,Z2657⟩⟩,⟨⟨Z267,Z4621,Z267,Z267⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5388 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1899,(R Z6024 u116 116),Z1899,Z1899⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6907 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4828 u76 76),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u84 Z1227 84),(R Z5617 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2131 u107 107),Z6298,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7446 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u77 Z681 77),Z4949,(R u77 Z681 77),(R u77 Z681 77)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5712,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2402,Z6512,Z2402,Z2402⟩,⟨Z3613,(R Z7796 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5298,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u98 Z1756 98),(R Z5833 u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2678,(R Z6804 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z306 7),Z4683,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,Z5409,Z1125,Z1125⟩,⟨(R u98 Z1969 98),(R Z6084 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2953 121),Z7078,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,(R Z4854 u76 76),Z485,Z485⟩,⟨(R u121 Z1280 121),Z5644,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨Z3353,(R Z7568 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z740 71),Z5014,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1545 126),(R Z5734 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6562 u28 28) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4498 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z5350,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1790,(R Z5864 u117 117),Z1790,Z1790⟩,⟨(R u126 Z2818 126),Z6863,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4744 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),Z5545,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6136,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z7135 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z547,(R (R Z4874 u76 76) u107 107),Z547,Z547⟩,⟨(R u91 Z1369 91),Z5669,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2255,Z6404,Z2255,Z2255⟩,⟨Z3413,(R (R Z7650 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z782,Z5040,Z782,Z782⟩,⟨(R u91 Z1585 91),(R (R Z5757 u107 107) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2509 57),(R Z6646 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4565,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5370,Z1046,Z1046⟩,⟨Z1835,Z5986,Z1835,Z1835⟩,⟨(R (R Z2872 u117 117) u127 127),Z6887,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4790 u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5582 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2054,Z6188,Z2054,Z2054⟩,⟨Z3107,(R Z7222 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u77 Z635 77),(R Z4896 u76 76),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u91 Z1393 91),(R Z5689 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6450,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3500,(R Z7751 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R Z5231 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1643,Z5781,Z1643,Z1643⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z6698,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4286,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z5271,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1740 98),(R Z5808 u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2661 u116 116),(R Z6759 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z271,Z4642,Z271,Z271⟩,⟨Z1107,Z5394,Z1107,Z1107⟩,⟨(R (R Z1920 u69 69) u117 117),Z6032,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6996 u28 28) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z453,(R (R Z4834 u76 76) u117 117),Z453,Z453⟩,⟨(R u57 Z1242 57),(R Z5622 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6308,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3317,(R Z7469 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z692,Z4977,Z692,Z692⟩,⟨(R u77 Z1485 77),(R Z5717 u107 107),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2408,(R Z6526 u116 116),Z2408,Z2408⟩,⟨Z3647,(R (R Z7825 u104 104) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4423,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5304,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u98 Z1760 98),(R Z5843 u117 117),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2691 u20 20),Z6818,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z314 7),Z4699,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,Z5415,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6102,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7084,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4861 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5650,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z5018,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,(R Z5739 u117 117),Z1555,Z1555⟩,⟨Z2472,Z6580,Z2472,Z2472⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4518 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5355,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1813 u107 107),Z5956,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u63 Z2827 63),(R Z6867 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4749 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5552 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,(R Z6150 u104 104),Z2035,Z2035⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7156 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z553,(R (R Z4879 u76 76) u117 117),Z553,Z553⟩,⟨(R u91 Z1375 91),(R Z5674 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2259,Z6414,Z2259,Z2259⟩,⟨Z3424,(R (R Z7692 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z794,(R Z5047 u117 117),Z794,Z794⟩,⟨Z1606,(R Z5764 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R Z6656 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z163,Z4582,Z163,Z163⟩,⟨(R (R Z1072 u69 69) u117 117),Z5375,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1839 u34 34) u164 164),Z5994,(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨(R Z2876 u127 127),(R Z6891 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4795 u76 76) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1208 u20 20),Z5591,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2086 57),(R Z6196 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3121 u116 116),(R Z7253 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z4921,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5694 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2295,Z6468,Z2295,Z2295⟩,⟨Z3506,(R (R Z7759 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1654 u128 128),(R Z5789 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4299 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z5275,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u98 Z1746 98),Z5817,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2665,(R Z6783 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z292,(R Z4658 u117 117),Z292,Z292⟩,⟨Z1113,(R Z5399 u117 117),Z1113,Z1113⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7017 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,(R Z4841 u76 76),Z459,Z459⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5630,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u98 Z2177 98),Z6328,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3322,Z7483,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),Z4989,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1530 126),(R Z5722 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2418 63),(R Z6542 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3663,(R Z7833 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨(R u91 Z961 91),Z5310,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u98 Z1764 98),(R Z5848 u117 117),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6837 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4715 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5522,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6114,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7108 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4865 u76 76),Z493,Z493⟩,⟨Z1328,Z5656,Z1328,Z1328⟩,⟨Z2247,Z6368,Z2247,Z2247⟩,⟨Z3380,(R (R Z7595 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z761,(R Z5023 u107 107),Z761,Z761⟩,⟨(R u63 Z1563 63),Z5745,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6594 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3757⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4539 u117 117),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5359 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1817 u107 107),Z5964,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2833 63),(R Z6875 u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4774 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5564,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2043,(R Z6162 u116 116),Z2043,Z2043⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7192 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z561,(R Z4884 u76 76),Z561,Z561⟩,⟨(R u91 Z1384 91),(R Z5678 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2264,Z6428,Z2264,Z2264⟩,⟨Z3430,Z7698,Z3430,Z3430⟩⟩,⟨⟨Z804,Z5197,Z804,Z804⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5769,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4595 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,Z5379,Z1076,Z1076⟩,⟨(R u98 Z1859 98),Z6006,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2885,(R Z6896 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),(R Z4816 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,(R Z5604 u117 117),Z1217,Z1217⟩,⟨(R u57 Z2095 57),(R Z6214 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R Z7273 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1433,Z5699,Z1433,Z1433⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6486 u116 116),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3524,(R (R Z7764 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z856 65),Z5245,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1658 u128 128),(R Z5793 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2630,Z6724,Z2630,Z2630⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R Z5283 u107 107),Z915,Z915⟩,⟨(R u98 Z1752 98),Z5821,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2671,Z6790,Z2671,Z2671⟩⟩,⟨⟨(R Z296 u69 69),Z4674,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1119,(R Z5404 u117 117),Z1119,Z1119⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6060,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),Z7049,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R Z4846 u76 76),Z473,Z473⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5638,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,⟨Z3326,(R (R Z7529 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),Z5729,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2449 u107 107),(R (R Z6552 u28 28) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3690,(R Z7847 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4478 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z5344,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,(R Z5857 u117 117),Z1779,Z1779⟩,⟨(R u126 Z2812 126),(R Z6845 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4734 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),Z5530,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6126,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7131 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4870 u76 76) u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1338,(R Z5663 u107 107),Z1338,Z1338⟩,⟨Z2251,(R Z6394 u116 116),Z2251,Z2251⟩,⟨Z3386,(R Z7616 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z774,Z5029,Z774,Z774⟩,⟨(R u91 Z1580 91),(R Z5753 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6636 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4547,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,Z5366,Z1030,Z1030⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u63 Z2840 63),(R Z6881 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4781 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z5577 u117 117),Z1196,Z1196⟩,⟨Z2047,Z6174,Z2047,Z2047⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7203,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z628 77),(R Z4891 u76 76),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u91 Z1389 91),Z5684,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2282,(R Z6442 u116 116),Z2282,Z2282⟩,⟨Z3472,(R Z7737 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z809 u76 76),Z5202,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1635,Z5774,Z1635,Z1635⟩,⟨Z2564,(R (R Z6684 u104 104) u116 116),Z2564,Z2564⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5384 u107 107),Z1088,Z1088⟩,⟨Z1893,Z6014,Z1893,Z1893⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6900,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4820 u76 76),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1223,Z5610,Z1223,Z1223⟩,⟨(R u121 Z2117 121),(R Z6226 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),(R (R Z7285 u104 104) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z4942,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1458,Z5705,Z1458,Z1458⟩,⟨(R u77 Z2336 77),(R Z6496 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3548,(R (R Z7768 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z882,Z5255,Z882,Z882⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5798 u107 107) u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2651,(R Z6743 u104 104),Z2651,Z2651⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4247,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z5268 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R Z5804 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6754 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z268,Z4622,Z268,Z268⟩,⟨Z1103,Z5390,Z1103,Z1103⟩,⟨Z1902,Z6026,Z1902,Z1902⟩,⟨(R (R Z2926 u116 116) u128 128),Z6943,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4829 u76 76) u107 107),Z440,Z440⟩,⟨Z1228,(R Z5618 u107 107),Z1228,Z1228⟩,⟨Z2136,Z6300,Z2136,Z2136⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7449 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u77 Z683 77),Z4950,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1475,(R Z5713 u117 117),Z1475,Z1475⟩,⟨(R u63 Z2404 63),(R Z6514 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3642,(R Z7821 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5299 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u98 Z1757 98),Z5835,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2680,(R Z6808 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),Z4687,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1126,Z5410,Z1126,Z1126⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6094 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2954 121),Z7079,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z486,(R Z4857 u76 76),Z486,Z486⟩,⟨Z1288,Z5645,Z1288,Z1288⟩,⟨(R Z2210 u171 171),Z6352,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5015,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u126 Z1546 126),Z5735,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),Z5352,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,Z5866,Z1791,Z1791⟩,⟨(R Z2821 u117 117),(R Z6864 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4745 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5548,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6142,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7136 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z548,(R Z4876 u76 76),Z548,Z548⟩,⟨(R u91 Z1372 91),Z5670,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2256,Z6408,Z2256,Z2256⟩,⟨Z3415,(R Z7651 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z783,Z5042,Z783,Z783⟩,⟨(R u91 Z1590 91),(R Z5758 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2512 57),(R Z6648 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4567,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z5371,Z1054,Z1054⟩,⟨Z1836,Z5988,Z1836,Z1836⟩,⟨(R (R Z2873 u117 117) u127 127),Z6888,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4792 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z5584,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2055,Z6190,Z2055,Z2055⟩,⟨(R (R Z3118 u116 116) u128 128),Z7223,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4898 u76 76) u117 117),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u91 Z1421 91),Z5690,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6452,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3501,(R (R Z7752 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),Z5233,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1644,(R Z5783 u117 117),Z1644,Z1644⟩,⟨(R u98 Z2596 98),(R Z6702 u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4291,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),Z5272,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u98 Z1741 98),(R Z5809 u107 107),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2662 u116 116),Z6760,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z272,Z4643,Z272,Z272⟩,⟨Z1108,Z5395,Z1108,Z1108⟩,⟨(R (R Z1921 u69 69) u117 117),Z6044,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6997 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z454,(R Z4836 u76 76),Z454,Z454⟩,⟨(R u57 Z1244 57),(R Z5623 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z6310 u28 28),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3318,Z7471,Z3318,Z3318⟩⟩,⟨⟨(R Z704 u110 110),Z4979,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u77 Z1487 77),(R Z5718 u107 107),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u63 Z2409 63),(R Z6528 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3649,(R Z7828 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4434 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5305,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u98 Z1761 98),Z5844,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2735,Z6822,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),Z4702,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5513,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6104,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z7085 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4862 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5653,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2244,Z6360,Z2244,Z2244⟩,⟨Z3373,(R (R Z7592 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z5019,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,Z5740,Z1556,Z1556⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6582 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3753⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4522,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5356,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1814,Z5958,Z1814,Z1814⟩,⟨Z2828,Z6868,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R Z4768 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5553 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,(R Z6152 u104 104),Z2036,Z2036⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7159,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z555,(R Z4880 u76 76),Z555,Z555⟩,⟨(R u91 Z1376 91),(R Z5675 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2260,Z6416,Z2260,Z2260⟩,⟨Z3425,(R Z7693 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z798,Z5049,Z798,Z798⟩,⟨Z1614,Z5765,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4583,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5376,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u98 Z1846 98),Z5996,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6892,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R Z4796 u76 76),Z387,Z387⟩,⟨Z1212,Z5593,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z6200,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7254 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z4924,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u91 Z1427 91),Z5695,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2306,Z6472,Z2306,Z2306⟩,⟨Z3517,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1655 u128 128),(R Z5790 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z6717,Z2619,Z2619⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5278 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u98 Z1749 98),Z5818,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2667,Z6786,Z2667,Z2667⟩⟩,⟨⟨Z293,Z4662,Z293,Z293⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z7020 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,(R Z4842 u76 76),Z461,Z461⟩,⟨(R u121 Z1268 121),Z5633,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u110 110),(R Z6330 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4992,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1533 126),(R Z5723 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,(R Z6546 u28 28),Z2423,Z2423⟩,⟨Z3665,(R Z7843 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5336 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z5850,Z1765,Z1765⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6841 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),Z4721,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5525,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6118,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7118 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,(R Z4866 u76 76),Z500,Z500⟩,⟨Z1331,(R Z5659 u117 117),Z1331,Z1331⟩,⟨Z2248,Z6374,Z2248,Z2248⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z770,(R (R Z5025 u107 107) u117 117),Z770,Z770⟩,⟨(R u63 Z1568 63),(R Z5747 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2487,Z6600,Z2487,Z2487⟩,Z3795⟩⟩,⟨⟨⟨Z88,Z4543,Z88,Z88⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,⟨(R u63 Z2834 63),(R (R Z6876 u104 104) u116 116),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4775 u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z5570,Z1182,Z1182⟩,⟨Z2044,(R Z6164 u116 116),Z2044,Z2044⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7198,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z564,(R Z4886 u76 76),Z564,Z564⟩,⟨(R u91 Z1385 91),Z5680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2267,(R Z6430 u104 104),Z2267,Z2267⟩,⟨Z3469,(R Z7713 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z805 u76 76),Z5198,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z5770 u117 117),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),(R Z6676 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4598 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨(R (R Z1869 u104 104) u116 116),Z6008,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2888,Z6897,Z2888,Z2888⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4817 u76 76) u107 107),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u84 Z1219 84),Z5606,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R Z6216 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3199 126),Z7274,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z663,Z4932,Z663,Z663⟩,⟨(R u84 Z1435 84),Z5700,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6488 u116 116),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7765 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z859,(R Z5249 u107 107),Z859,Z859⟩,⟨Z1659,(R Z5794 u107 107),Z1659,Z1659⟩,⟨Z2632,(R Z6729 u116 116),Z2632,Z2632⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4374,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5290,Z917,Z917⟩,⟨(R u98 Z1753 98),Z5826,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2672,(R Z6791 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R Z297 u69 69),Z4675,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1121,Z5405,Z1121,Z1121⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z6064 u28 28),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2950 121),Z7050,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z476,(R Z4847 u76 76),Z476,Z476⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5639 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2202,(R Z6342 u116 116),Z2202,Z2202⟩,⟨Z3328,(R Z7530 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5006,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u126 Z1541 126),Z5730,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6554 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3691,(R (R Z7848 u104 104) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4482,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5345,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,(R Z5858 u117 117),Z1782,Z1782⟩,⟨(R u126 Z2813 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4739 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5540,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6128,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7132 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4871 u76 76) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1339,Z5664,Z1339,Z1339⟩,⟨Z2252,(R Z6396 u116 116),Z2252,Z2252⟩,⟨Z3388,(R Z7633 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z777,Z5033,Z777,Z777⟩,⟨Z1581,(R Z5754 u107 107),Z1581,Z1581⟩,⟨(R (R Z2505 u104 104) u128 128),Z6638,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5367,Z1032,Z1032⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨Z2848,(R Z6883 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),(R Z4782 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5578,Z1197,Z1197⟩,⟨Z2048,Z6176,Z2048,Z2048⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7204,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z629 77),(R Z4892 u76 76),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u91 Z1390 91),Z5685,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2285,(R Z6444 u116 116),Z2285,Z2285⟩,⟨Z3475,(R (R Z7739 u28 28) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R Z810 u76 76),(R Z5204 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1637,Z5776,Z1637,Z1637⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z6686 u104 104),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4613 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5385 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1894,Z6016,Z1894,Z1894⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6903,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5611,Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z6228 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7287,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4944,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5709,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u77 Z2339 77),Z6500,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3550,(R Z7777 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z884,Z5256,Z884,Z884⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5799 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2652,Z6744,Z2652,Z2652⟩,Z4233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4274,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z5269,Z897,Z897⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩⟩,⟨⟨Z269,Z4631,Z269,Z269⟩,⟨Z1105,Z5391,Z1105,Z1105⟩,⟨Z1908,Z6028,Z1908,Z1908⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6961 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z446,(R Z4831 u76 76),Z446,Z446⟩,⟨Z1232,(R Z5619 u107 107),Z1232,Z1232⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6304,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7450 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u77 Z684 77),Z4971,(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R u77 Z1479 77),Z5714,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2406,(R Z6516 u104 104),Z2406,Z2406⟩,⟨Z3644,(R Z7823 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5301,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u98 Z1758 98),(R Z5839 u117 117),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2683,Z6811,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z309 7),(R Z4695 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,(R Z5412 u117 117),Z1127,Z1127⟩,⟨Z1977,(R Z6096 u116 116),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7080 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4859 u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1296,(R Z5647 u117 117),Z1296,Z1296⟩,⟨(R Z2212 u171 171),Z6354,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5016,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,⟨Z2459,(R Z6568 u28 28),Z2459,Z2459⟩,Z3727⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4506,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1013 84),Z5353,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1794,(R Z5869 u117 117),Z1794,Z1794⟩,⟨Z2825,Z6865,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1165 71),Z5549,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6144,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7153 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,(R Z4877 u76 76),Z550,Z550⟩,⟨(R u91 Z1373 91),(R Z5672 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2257,(R Z6410 u28 28),Z2257,Z2257⟩,⟨Z3420,(R Z7668 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z787,(R Z5043 u117 117),Z787,Z787⟩,⟨(R u91 Z1591 91),(R Z5759 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2518 57),Z6650,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4571,Z141,Z141⟩,⟨Z1060,(R Z5373 u107 107),Z1060,Z1060⟩,⟨Z1837,(R Z5990 u28 28),Z1837,Z1837⟩,⟨(R Z2874 u117 117),Z6889,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4793 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,(R Z5589 u107 107),Z1206,Z1206⟩,⟨Z2056,Z6192,Z2056,Z2056⟩,⟨(R (R Z3119 u116 116) u128 128),Z7227,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4899 u76 76) u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5691,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6456 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3503,(R Z7753 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),Z5235,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,(R Z5784 u117 117),Z1646,Z1646⟩,⟨(R u98 Z2605 98),Z6708,(R u98 Z2605 98),(R u98 Z2605 98)⟩,(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4295,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5273 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u98 Z1743 98),(R (R Z5812 u107 107) u117 117),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2663 u116 116),Z6761,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z287,Z4654,Z287,Z287⟩,⟨Z1109,Z5397,Z1109,Z1109⟩,⟨(R (R Z1922 u69 69) u117 117),Z6046,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R Z4839 u76 76),Z456,Z456⟩,⟨(R u57 Z1245 57),(R Z5628 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u98 Z2164 98),(R Z6312 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3319,(R Z7472 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4983,Z705,Z705⟩,⟨(R u77 Z1490 77),(R Z5719 u107 107),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u63 Z2411 63),Z6532,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3651,(R Z7830 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4451,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5307 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u98 Z1762 98),Z5845,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2738,(R Z6827 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z316 7),Z4703,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5517 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6110,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z7097 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z491,(R Z4863 u76 76),Z491,Z491⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5654 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,(R Z6362 u28 28),Z2245,Z2245⟩,⟨Z3375,(R Z7593 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z5021 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1557 63),Z5741,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6584 u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4526,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5357,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1815 u107 107),Z5960,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2830 63),(R Z6872 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4770 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5556 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z6154,Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R (R Z7165 u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,(R Z4881 u76 76),Z557,Z557⟩,⟨(R u91 Z1378 91),(R (R Z5676 u107 107) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2261,Z6422,Z2261,Z2261⟩,⟨Z3427,(R (R Z7695 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z799,(R Z5052 u117 117),Z799,Z799⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5766,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6666 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4590 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5377,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u98 Z1848 98),Z6002,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4797 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5596,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),Z6208,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z4926,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5696,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6476 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3519,(R (R Z7762 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z5242,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),(R Z5791 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,Z6719,Z2620,Z2620⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4305,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5280 u107 107),Z909,Z909⟩,⟨(R u98 Z1750 98),(R Z5819 u117 117),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2668,(R Z6788 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z294 u69 69),Z4666,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1116,Z5401,Z1116,Z1116⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z6056,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7043 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R Z4843 u76 76),Z462,Z462⟩,⟨(R u121 Z1270 121),(R Z5634 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6332 u104 104),Z2194,Z2194⟩,⟨Z3324,(R Z7502 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),Z4995,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),Z5725,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,(R Z6548 u28 28),Z2429,Z2429⟩,⟨Z3670,(R (R Z7844 u104 104) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),Z5338,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1770,Z5854,Z1770,Z1770⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6843 u28 28) u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z5526,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4868 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1336,Z5660,Z1336,Z1336⟩,⟨Z2249,Z6380,Z2249,Z2249⟩,⟨Z3384,(R Z7600 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z771,(R Z5026 u107 107),Z771,Z771⟩,⟨(R u63 Z1569 63),(R Z5748 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6632,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4545,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨Z1823,Z5972,Z1823,Z1823⟩,⟨(R u63 Z2836 63),Z6878,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4777 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1184,(R Z5573 u117 117),Z1184,Z1184⟩,⟨Z2045,Z6166,Z2045,Z2045⟩,⟨Z3071,Z7199,Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4887 u76 76),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u91 Z1386 91),Z5681,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2279,(R Z6432 u104 104),Z2279,Z2279⟩,⟨Z3470,(R Z7716 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z806 u76 76),Z5200,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5771,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2556 u117 117),(R Z6680 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4602 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,(R Z5382 u107 107),Z1079,Z1079⟩,⟨Z1871,(R Z6010 u104 104),Z1871,Z1871⟩,⟨Z2897,Z6898,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),(R Z4818 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z5608 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2099 57),Z6218,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3204 126),(R Z7276 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R Z4933 u117 117),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5702 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z6492,Z2332,Z2332⟩,⟨Z3546,(R (R Z7766 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z864,Z5250,Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z5796 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u179 179),(R Z6738 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4386 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5294 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u98 Z1754 98),Z5830,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2674,Z6794,Z2674,Z2674⟩⟩,⟨⟨(R Z298 u69 69),(R Z4679 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1123,Z5406,Z1123,Z1123⟩,⟨(R u98 Z1956 98),Z6068,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u121 Z2951 121),(R Z7051 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,(R Z4849 u76 76),Z483,Z483⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5641,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z6344 u116 116),Z2207,Z2207⟩,⟨Z3351,(R Z7547 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z736 71),Z5010,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1542 126),Z5732,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2451 u127 127),(R Z6556 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3692,(R Z7851 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4486,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),Z5346,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,Z5860,Z1787,Z1787⟩,⟨(R u126 Z2815 126),(R Z6847 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4740 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5542 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z6130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1340,Z5665,Z1340,Z1340⟩,⟨Z2253,Z6398,Z2253,Z2253⟩,⟨Z3390,Z7636,Z3390,Z3390⟩⟩,⟨⟨Z779,Z5034,Z779,Z779⟩,⟨Z1582,(R Z5755 u107 107),Z1582,Z1582⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6640,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4558,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,Z5368,Z1038,Z1038⟩,⟨Z1827,Z5982,Z1827,Z1827⟩,⟨Z2857,Z6884,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),(R Z4787 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,Z5579,Z1198,Z1198⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7217 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z4894 u76 76) u117 117),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u91 Z1391 91),Z5687,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2289 u107 107),Z6446,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3491,(R (R Z7749 u28 28) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨Z1638,Z5777,Z1638,Z1638⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6688 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4614 u107 107),Z247,Z247⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5386 u107 107) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6905,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4823 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R Z5613 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2126 121),Z6232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3230 63),(R Z7413 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u77 Z679 77),Z4946,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5710,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u110 110),Z6506,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3551,(R Z7780 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R Z885 u20 20),(R Z5259 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5800 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2655,Z6745,Z2655,Z2655⟩,(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4278 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,Z5270,Z899,Z899⟩,⟨(R u65 Z1704 65),(R (R Z5807 u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),Z6758,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z270,Z4641,Z270,Z270⟩,⟨Z1106,(R Z5393 u117 117),Z1106,Z1106⟩,⟨(R Z1919 u69 69),Z6030,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6972 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z452,(R Z4832 u76 76),Z452,Z452⟩,⟨Z1235,(R (R Z5621 u107 107) u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6306,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7451 u28 28) u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z689,Z4973,Z689,Z689⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨(R u63 Z2407 63),Z6524,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3645,(R Z7824 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),(R Z5303 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z1759 98),Z5841,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R Z2689 u20 20),(R Z6816 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z310 7),Z4698,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1128,(R Z5413 u117 117),Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z6100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7083,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4860 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5648 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,⟨Z3359,(R Z7590 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5017 u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨Z2463,Z6576,Z2463,Z2463⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R Z5354 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1797,Z5954,Z1797,Z1797⟩,⟨Z2826,Z6866,Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4748 u76 76),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5551 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2033,Z6148,Z2033,Z2033⟩,⟨(R u57 Z3021 57),Z7155,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,(R Z4878 u76 76),Z551,Z551⟩,⟨(R u91 Z1374 91),(R Z5673 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2258,(R Z6412 u28 28),Z2258,Z2258⟩,⟨Z3422,(R Z7671 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z788,Z5045,Z788,Z788⟩,⟨(R Z1603 u127 127),Z5761,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2524 57),Z6652,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4574 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u69 69),Z5374,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1838,(R Z5992 u28 28),Z1838,Z1838⟩,⟨(R (R Z2875 u117 117) u127 127),Z6890,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4794 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5590,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,(R Z6194 u28 28),Z2083,Z2083⟩,⟨(R Z3120 u128 128),(R Z7250 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4901 u76 76),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u91 Z1424 91),Z5693,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2294 u76 76),Z6460,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3505,(R Z7755 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),Z5236,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z5786,Z1649,Z1649⟩,⟨(R Z2608 u116 116),(R Z6710 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4298 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5274,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u98 Z1744 98),(R Z5814 u107 107),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2664 u116 116),(R Z6762 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z289,Z4655,Z289,Z289⟩,⟨Z1112,Z5398,Z1112,Z1112⟩,⟨(R (R Z1923 u69 69) u117 117),Z6050,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2941 57),(R Z7000 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z457,(R (R Z4840 u76 76) u107 107),Z457,Z457⟩,⟨(R u57 Z1254 57),Z5629,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u98 Z2171 98),Z6316,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3320,(R Z7479 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z710 7),Z4985,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1495,(R (R Z5721 u107 107) u117 117),Z1495,Z1495⟩,⟨(R u63 Z2413 63),(R Z6536 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3661,(R Z7832 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4461,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z958 91),(R Z5308 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u98 Z1763 98),(R Z5847 u117 117),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6832,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4714 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5519,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6112,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z7107,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4864 u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1322,Z5655,Z1322,Z1322⟩,⟨Z2246,Z6366,Z2246,Z2246⟩,⟨Z3378,(R Z7594 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z5022 u107 107),Z758,Z758⟩,⟨(R u63 Z1562 63),Z5744,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6592,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3756⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4531,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5358,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1816 u107 107),Z5962,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2832,(R Z6874 u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z338 7),(R Z4773 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5557 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z6160,Z2042,Z2042⟩,⟨(R u121 Z3046 121),Z7167,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z559,(R Z4883 u76 76),Z559,Z559⟩,⟨(R u91 Z1379 91),(R Z5677 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2262,Z6424,Z2262,Z2262⟩,⟨Z3428,(R Z7696 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z800,Z5054,Z800,Z800⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5768,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z6668 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4594 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5378 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1853,Z6004,Z1853,Z1853⟩,⟨Z2884,Z6895,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z401 1),(R Z4815 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1215 84),Z5598,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2093 57),Z6212,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7272,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z4927,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u84 Z1431 84),(R Z5698 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6484,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3521,(R Z7763 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R Z5243 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1657 u128 128),(R (R Z5792 u107 107) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,Z6720,Z2623,Z2623⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R (R Z5281 u107 107) u117 117),Z910,Z910⟩,⟨(R u98 Z1751 98),Z5820,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2669,Z6789,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u69 69),Z4667,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1118,Z5403,Z1118,Z1118⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6058,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7047,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z472,(R Z4844 u76 76),Z472,Z472⟩,⟨(R u121 Z1271 121),Z5636,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6334,Z2196,Z2196⟩,⟨Z3325,(R Z7527 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4996,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1536 126),(R Z5728 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6550 u28 28) u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3689,(R Z7845 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4474,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),Z5342,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨(R u126 Z2809 126),(R Z6844 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4723,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5529,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6124,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z7130 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z515,(R (R Z4869 u76 76) u107 107),Z515,Z515⟩,⟨Z1337,Z5661,Z1337,Z1337⟩,⟨Z2250,(R Z6382 u104 104),Z2250,Z2250⟩,⟨Z3385,(R Z7613 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z772,(R Z5027 u107 107),Z772,Z772⟩,⟨(R Z1574 u27 27),Z5750,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6634 u104 104),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z5365,Z1027,Z1027⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨(R u63 Z2839 63),(R Z6879 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4779 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5575,Z1191,Z1191⟩,⟨Z2046,Z6168,Z2046,Z2046⟩,⟨Z3079,(R Z7200 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u77 Z626 77),(R Z4889 u76 76),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u91 Z1388 91),(R Z5683 u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2280,Z6440,Z2280,Z2280⟩,⟨Z3471,Z7727,Z3471,Z3471⟩⟩,⟨⟨(R Z807 u76 76),Z5201,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1634,Z5772,Z1634,Z1634⟩,⟨Z2560,(R (R Z6682 u104 104) u116 116),Z2560,Z2560⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5383 u107 107),Z1082,Z1082⟩,⟨Z1879,(R Z6012 u104 104),Z1879,Z1879⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6899 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4819 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5609,Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z6224,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7279,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z4935,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1447,(R Z5703 u117 117),Z1447,Z1447⟩,⟨(R u77 Z2334 77),(R Z6494 u28 28),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3547,(R Z7767 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z873,Z5253,Z873,Z873⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5797 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2635 u179 179),Z6741,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5296,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1755 98),(R Z5832 u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2677,Z6795,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z4682,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R Z5408 u117 117),Z1124,Z1124⟩,⟨(R u98 Z1957 98),(R Z6082 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,(R Z4852 u76 76),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5643 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2208,Z6348,Z2208,Z2208⟩,⟨Z3352,(R Z7550 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z739 71),(R Z5012 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),Z5733,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6560 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4494,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R Z5348 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R Z5863 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2816 126),Z6849,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4742 u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5544,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z6132 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4873 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1368 91),(R Z5668 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2254,Z6400,Z2254,Z2254⟩,⟨Z3412,(R Z7648 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z780,(R Z5038 u117 117),Z780,Z780⟩,⟨(R u91 Z1584 91),(R Z5756 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2507,Z6644,Z2507,Z2507⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5369 u117 117),Z1044,Z1044⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨Z2858,Z6886,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z362 71),(R Z4789 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R Z5581 u117 117),Z1202,Z1202⟩,⟨Z2053,Z6184,Z2053,Z2053⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7221,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 Z632 77),(R Z4895 u76 76),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u91 Z1392 91),Z5688,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6448,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3498,(R Z7750 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z5222,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z5780,Z1640,Z1640⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z6694 u116 116),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨Z265,(R Z4615 u107 107),Z265,Z265⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5387 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1898,(R Z6022 u116 116),Z1898,Z1898⟩,⟨Z2908,Z6906,Z2908,Z2908⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4824 u76 76),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u84 Z1226 84),Z5615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),Z7420,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u77 Z680 77),(R Z4948 u117 117),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5711,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6508,Z2401,Z2401⟩,⟨Z3609,Z7791,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z891 84),Z5263,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z5802 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z6746 u116 116),Z2656,Z2656⟩,Z4245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36512 ok36512)
