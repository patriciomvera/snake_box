import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s25571 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412553052910864777244) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1080980466318360660) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 6051252713483388846100) (lf 1613893) (lf 1613893)) (lf 131957436235950)) (node (node (lf 95118293082253) (lf 8486457131592242069548) (lf 95118293082253) (lf 95118293082253)) (node (lf 95669055742114) (lf 1080990361923174502) (lf 95669055742114) (lf 95669055742114)) (node (lf 44535388872717) (lf 972862187813601306) (lf 44535388872717) (lf 44535388872717)) (lf 2105589)) (node (node (lf 12147925139) (lf 8855464075059188760628) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607889) (lf 1103500667370799146) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 972878685991010346) (lf 65426780905495) (lf 65426780905495)) (lf 3244331)) (node (node (lf 18143888236557) (lf 8855473085556978401338) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 7231979435594699227144) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 882809987549134910) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 954863185621057590))) (node (node (node (lf 1335443) (lf 9150539909450900865052) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 9150621005030519259220) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878448541828) (lf 882786897804951572) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140753663541424)) (node (node (lf 1187975) (lf 1026915280154820652) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1103486371437723656) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 891800692518862880) (lf 5302214727) (lf 5302214727)) (lf 3285391)) (node (node (lf 1237015) (lf 7822338321638029361206) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 134703328591940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967087259) (lf 101166881570864) (lf 14967087259) (lf 14967087259)) (lf 3342667)) (node (node (lf 1302559) (lf 12885606464) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 74773770665992) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383442468) (lf 7969885260326791331908) (lf 57181383442468) (lf 57181383442468)) (lf 1035944471588290644))) (node (node (node (lf 11074084997) (lf 9150611967044938924060) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 15301640278) (lf 15503515811) (lf 15503515811)) (node (lf 5973270597) (lf 909828289865531414) (lf 5973270597) (lf 5973270597)) (lf 1859795)) (node (node (lf 3288473609) (lf 8855256909476329340980) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1103500665357533196) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 891802893152731172) (lf 62128917192781) (lf 62128917192781)) (lf 3244303)) (node (node (lf 12416458901) (lf 8412724203990356328502) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 630578719991365640) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 104465953325118) (lf 15101305045) (lf 15101305045)) (lf 125353386082315)) (node (node (lf 12819095707) (lf 8486457149184428113996) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 8191020978444014092300) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143297191) (lf 8781650087062056714310) (lf 131407143297191) (lf 131407143297191)) (lf 1080989262411497483))) (node (node (node (lf 1368199) (lf 819749695953223724) (lf 1368199) (lf 1368199)) (node (lf 12416589961) (lf 1080987063388291168) (lf 12416589961) (lf 12416589961)) (node (lf 5973352457) (lf 8781623039076013375510) (lf 5973352457) (lf 5973352457)) (lf 16712130743)) (node (node (lf 10403094675) (lf 8265096207105371308084) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 134700912672800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734747664404) (lf 855775195645329446) (lf 46734747664404) (lf 46734747664404)) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 9150449853951027707962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 828752500516749320) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332689952801) (lf 111063023091786) (lf 53332689952801) (lf 53332689952801)) (lf 11543085067)) (node (node (lf 12953329823) (lf 8486529206778466173004) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231119008) (lf 972878683977744396) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8121032805) (lf 774704904928591900)))) (node (node (node (node (lf 286731) (lf 9150449837458353291292) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 8486511196778003169364) (lf 11476983971) (lf 11476983971)) (node (lf 6778691653) (lf 7010483405318030360596) (lf 6778691653) (lf 6778691653)) (lf 1974385)) (node (node (lf 112710479093893) (lf 1008900880974135340) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 43985633050636) (lf 7305703374689027883040) (lf 43985633050636) (lf 43985633050636)) (lf 17249018097)) (node (node (lf 117110136283283) (lf 9150620987438333214772) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 134701986414640) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 855777393057972266) (lf 66526426882133) (lf 66526426882133)) (lf 3211569)) (node (node (lf 17594132414476) (lf 136351925076026) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 882780299124572168) (lf 34088820228122) (lf 34088820228122)) (node (lf 7181475939) (lf 8191246185913173721150) (lf 7181475939) (lf 7181475939)) (lf 864793387331960843))) (node (node (node (lf 872488965) (lf 85769021210652) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 9150666041026793046100) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 972858890352525332) (lf 1630279) (lf 1630279)) (lf 974899)) (node (node (lf 1302663) (lf 8855473077860397006892) (lf 1302663) (lf 1302663)) (node (lf 95119165653132) (lf 134699301863432) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 87967910199328) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 10671546515) (lf 918834386655871030) (lf 10671546515) (lf 10671546515)) (node (lf 3557179412) (lf 1103512763877933126) (lf 3557179412) (lf 3557179412)) (node (lf 14967005339) (lf 1071957878195994672) (lf 14967005339) (lf 14967005339)) (lf 3318163)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 5682263784414951669772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 134155788370116) (lf 999906875724660804) (lf 134155788370116) (lf 134155788370116)) (lf 14227767303))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 868438) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094343) (lf 101165136936982) (lf 7047094343) (lf 7047094343)) (lf 2040053)) (node (node (lf 5436219409) (lf 7527136372163099492404) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 1103473178103300116) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 828755801064947750) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 14564139157) (lf 123157516910646) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 666607517010395144) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 891820490707484740) (lf 14832803997) (lf 14832803997)) (lf 918820090991050763)) (node (node (lf 14966841503) (lf 116561923440716) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 8781325796003048243212) (lf 4362584112) (lf 4362584112)) (node (lf 1071983720075411622) (lf 118754235842640) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15436144742))) (node (node (node (lf 1122437) (lf 819749697295401004) (lf 1122437) (lf 1122437)) (node (lf 101166211170440) (lf 131956428636256) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 8191075029336124031002) (lf 1663051) (lf 1663051)) (lf 66528373178456)) (node (node (lf 12013723795) (lf 8855392017465150701620) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1103490771363348516) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 7969885243834116915238) (lf 119311307415701) (lf 119311307415701)) (lf 3178785)) (node (node (lf 102815008792731) (lf 8412670162993851039802) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515703) (lf 747672310303211528) (lf 1515703) (lf 1515703)) (node (lf 53332622835744) (lf 122058139484240) (lf 53332622835744) (lf 53332622835744)) (lf 954862086109429812)) (node (node (lf 15100813469) (lf 125358016593996) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 7305766414088694906892) (lf 5033730115) (lf 5033730115)) (lf 60480320978986) (lf 7527082315773431414812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634117704157593628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 855785094202769428) (lf 125907840311491) (lf 125907840311491)) (lf 62129454063665)) (node (node (lf 918820095555379332) (lf 1116987273641639980) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055082509) (lf 136355548954736) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 101165807829024) (lf 112713499443340) (lf 112713499443340)) (lf 17248952513)) (node (node (lf 12147925125) (lf 12080463924) (lf 12147925125) (lf 12147925125)) (node (lf 12550840499) (lf 16443179088) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 7453376411968333201450) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 86322065875085) (lf 112163071557696) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 7969885227341442498568) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 909831585313407038) (lf 15369789603) (lf 15369789603)) (lf 1008911878707740736))) (node (node (node (lf 1409392645) (lf 8412724189696705167388) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 123152416637014) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 828750302432985110) (lf 6912925767) (lf 6912925767)) (lf 64877763379250)) (node (node (lf 1695903) (lf 1116987273641803820) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1103466580496564236) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7010528450110397169700) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 10805764245) (lf 8486457137089800208438) (lf 10805764245) (lf 10805764245)) (node (lf 1098979476296319140) (lf 134706147213392) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122060556353690) (lf 891809488611885104) (lf 122060556353690) (lf 122060556353690)) (lf 3342703)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 6272559594774731063308) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 972885278631592004) (lf 1892455) (lf 1892455)) (lf 126452897726550))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 8486529217773582450784) (lf 12416508069) (lf 12416508069)) (node (lf 7047012361) (lf 8191210135125922136086) (lf 7047012361) (lf 7047012361)) (lf 2023543)) (node (node (lf 10805715081) (lf 105565196386356) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1103500665894404116) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 891813892429758502) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 14564139145) (lf 9150611981338590085174) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651925158) (lf 675614716265152520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 999906881764573252) (lf 53332690001951) (lf 53332690001951)) (lf 1026906486007955484)) (node (node (lf 53330676293661) (lf 1080976068271849548) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 738667310071709708) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454243941) (lf 1071975465952804952) (lf 62129454243941) (lf 62129454243941)) (lf 1117024657037197319))) (node (node (node (lf 352267) (lf 8412580083304722071596) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 9150621013826612281444) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893214411) (lf 7969759136447480545306) (lf 13893214411) (lf 13893214411)) (lf 141303956299993)) (node (node (lf 7748434236364146507923) (lf 12080300084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 134702523793446) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 972868784883367974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326241)) (node (node (lf 12550643867) (lf 1008908577555529786) (lf 12550643867) (lf 12550643867)) (node (lf 12953526453) (lf 855785093397463048) (lf 12953526453) (lf 12953526453)) (node (lf 123710025179297) (lf 118759604682840) (lf 123710025179297) (lf 123710025179297)) (lf 1008905281637974068)) (node (node (lf 15100813457) (lf 1117004865827848268) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 891789699013197836) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 810733701947621404)))) (node (node (node (node (lf 1597573) (lf 954848888681562140) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 9150611997831264501844) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 999900282278887444) (lf 125907840311429) (lf 125907840311429)) (lf 141303419363505)) (node (node (lf 385035) (lf 1008900881645305900) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 1103473177297993736) (lf 26391299260428) (lf 26391299260428)) (node (lf 5436465227) (lf 1071957877122252832) (lf 5436465227) (lf 5436465227)) (lf 3195139)) (node (node (lf 117108525670533) (lf 837769593363054646) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1103500668712976446) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 972870984980430890) (lf 15101272277) (lf 15101272277)) (lf 3162443)) (node (node (lf 990879889489084564) (lf 8486457142587358347328) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104466155389082) (lf 8191264170624869285896) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 972881980096708670) (lf 1876069) (lf 1876069)) (lf 12885426187))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 1035953265466703958) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 828753600967917590) (lf 126457193447558) (lf 126457193447558)) (lf 2007219)) (node (node (lf 2214731789) (lf 136350985551916) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1103478675124649996) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 101166076461092) (lf 6510223439) (lf 6510223439)) (lf 3260685)) (node (node (lf 14563942551) (lf 1026920777310191670) (lf 14563942551) (lf 14563942551)) (node (lf 1098979476296204436) (lf 134706147213416) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843421) (lf 8781623053369664536624) (lf 1843421) (lf 1843421)) (lf 85770966892555)) (node (node (lf 10805829783) (lf 12885770304) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 7231790286609372577804) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 108858631127110) (lf 61029808136231) (lf 61029808136231)) (lf 1117015861950873696))) (node (node (node (lf 319495) (lf 8412526040109193527340) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 125359358771296) (lf 12416508041) (lf 12416508041)) (node (lf 7047159877) (lf 8781541974282720559126) (lf 7047159877) (lf 7047159877)) (lf 7986798679)) (node (node (lf 1543675923) (lf 8412634130898297126964) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 1103469879971020826) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 999900283486847014) (lf 46734814781461) (lf 46734814781461)) (lf 3293463)) (node (node (lf 972878684649324680) (lf 12214681654) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653868811560468630) (lf 828750301493461000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 972886383511928902) (lf 123160269275294) (lf 123160269275294)) (lf 1116978477548142603)) (node (node (lf 10625756967207516225552) (lf 8486511192379956658252) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744801) (lf 828755799320117260) (lf 141300197744801) (lf 141300197744801)) (lf 7584161895) (lf 16643981323))) (node (node (node (lf 80999653353768227677749252) (lf 918828889097732140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 15301689444) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 909828290133966874) (lf 1679437) (lf 1679437)) (lf 1153058410315284664)) (node (node (lf 46732801187861) (lf 9150593965840568942644) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 1103478677137915946) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 7305703380186586021930) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 12550627475) (lf 8412724206189379584058) (lf 12550627475) (lf 12550627475)) (node (lf 1581241) (lf 972878683709308936) (lf 1581241) (lf 1581241)) (node (lf 1153045214564942040) (lf 130854232637544) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1116991671687872523)) (node (node (lf 2617548835) (lf 136353133035596) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 76972793921548) (lf 15235342531) (lf 15235342531)) (lf 13503516619794991923246) (lf 8486322014807327686684))))) (node (node (node (node (node (lf 286725) (lf 837755299711893532) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1117009263874195540) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 6272613642368306118676) (lf 55531042021443) (lf 55531042021443)) (lf 131957436039342)) (node (node (lf 112710479126669) (lf 954857686116761644) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266259734699) (lf 15435907174) (lf 102266259734699) (lf 102266259734699)) (node (lf 43985633099844) (lf 972862188887408666) (lf 43985633099844) (lf 43985633099844)) (lf 2105565)) (node (node (lf 14295408787) (lf 9150611980239078457396) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 134701583761450) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 999900283755282474) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 7305766411889671651336) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214430691488) (lf 7453376422963449479230) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 100064618528822))) (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 126458065109076) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276495052932) (lf 891794095449096212) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17181843632)) (node (node (lf 1302673) (lf 9150611975841031946284) (lf 1302673) (lf 1302673)) (node (lf 96768634470564) (lf 1103489669972656136) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 7969885240535582031904) (lf 6375989323) (lf 6375989323)) (lf 3293443)) (node (node (lf 10256632915856606773254) (lf 918834385313693750) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 134703462613062) (lf 1482805) (lf 1482805)) (node (lf 14832787659) (lf 972878686393663536) (lf 14832787659) (lf 14832787659)) (lf 3244369)) (node (node (lf 2214846491) (lf 8486511185782886891584) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 972852293282758664) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531914428452) (lf 8191246189211708604484) (lf 55531914428452) (lf 55531914428452)) (lf 116557293109332))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 1080990361923141718) (lf 12282355879) (lf 12282355879)) (node (lf 7047012421) (lf 101165136740374) (lf 7047012421) (lf 7047012421)) (lf 1859763)) (node (node (lf 5435957257) (lf 100067638165556) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1103503963892465676) (lf 11879702699) (lf 11879702699)) (node (lf 7584096337) (lf 972867685371740196) (lf 7584096337) (lf 7584096337)) (lf 3260687)) (node (node (lf 14563942549) (lf 8486511180285328752694) (lf 14563942549) (lf 14563942549)) (node (lf 105015777091751) (lf 630578721601978376) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 972881985465417790) (lf 15101305037) (lf 15101305037)) (lf 9060565003)) (node (node (lf 14966579355) (lf 954875278302806092) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 666609717644263436) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805189808295) (lf 1071965570348154950) (lf 135805189808295) (lf 135805189808295)) (lf 1117018060974129252))) (node (node (node (lf 1630343) (lf 8264961094718503436332) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 1117015860944126048) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7047094281) (lf 6272613645666841002010) (lf 7047094281) (lf 7047094281)) (lf 16577781943)) (node (node (lf 12013707411) (lf 8412670159695316156468) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 1103475378200330276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216432660) (lf 8781505954281794551846) (lf 48384216432660) (lf 48384216432660)) (lf 3277083)) (node (node (lf 10404098780955983101962) (lf 7822338323837052616762) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 7231862342004387381256) (lf 12953526455) (lf 12953526455)) (node (lf 53332287299617) (lf 999910180299456586) (lf 53332287299617) (lf 53332287299617)) (lf 864790093561856052)) (node (node (lf 15100813471) (lf 1026932872340865100) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231053472) (lf 101164465848332) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8121098345) (lf 9150359765465805717532)))) (node (node (node (node (lf 548875) (lf 105563585773596) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1008922871877861460) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 828753600833699860) (lf 55531042086981) (lf 55531042086981)) (lf 62129856913489)) (node (node (lf 112711552835717) (lf 1026915279752052780) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 1117024657037197418) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 882806692772347936) (lf 112713566560397) (lf 112713566560397)) (lf 17249018081)) (node (node (lf 10537312389) (lf 126455917625396) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 1103512762401538096) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 7969849217236121141290) (lf 6510288983) (lf 6510288983)) (lf 3244337)) (node (node (lf 15944663597068) (lf 7822338327135587500096) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 7969876220142187741192) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181492323) (lf 891817186803892286) (lf 7181492323) (lf 7181492323)) (lf 102261695397899))) (node (node (node (lf 1409359877) (lf 1080949679992782876) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 131955623329876) (lf 15369281669) (lf 15369281669)) (node (lf 5839052867) (lf 5903651740395191353366) (lf 5839052867) (lf 5839052867)) (lf 811091)) (node (node (lf 1433735) (lf 9150620983040286703660) (lf 1433735) (lf 1433735)) (node (lf 96768634421388) (lf 134699302060040) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 972865487422292000) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 12282159251) (lf 112162400469046) (lf 12282159251) (lf 12282159251)) (node (lf 29140413874196) (lf 134703731245130) (lf 29140413874196) (lf 29140413874196)) (node (lf 14966939803) (lf 7305766433879904206896) (lf 14966939803) (lf 14966939803)) (lf 3342687)) (node (node (lf 2080595991) (lf 1026926275271098432) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405495) (lf 5903624713299868942348) (lf 106115691405495) (lf 106115691405495)) (node (lf 134155788370084) (lf 107759119499332) (lf 134155788370084) (lf 134155788370084)) (lf 14228185172))) (node (node (node (lf 11074183301) (lf 1080949679992946716) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 1117024657037197398) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436399625) (lf 1071957876451164182) (lf 5436399625) (lf 5436399625)) (lf 2007269)) (node (node (lf 9731940489) (lf 8265006135112823734324) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1103478675661520916) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 828759099599880230) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 12416458889) (lf 8486529194683838267446) (lf 12416458889) (lf 12416458889)) (node (lf 105015642742935) (lf 666607518621007880) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 909834889216999492) (lf 14832738461) (lf 14832738461)) (lf 954848888546885643)) (node (node (lf 1318945) (lf 1008918473160179788) (lf 1318945) (lf 1318945)) (node (lf 4362584096) (lf 6272586616372495335436) (lf 4362584096) (lf 4362584096)) (node (lf 1108012517094375590) (lf 1071975465952673872) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 15435874315))) (node (node (node (lf 1187977) (lf 8855256905078282829868) (lf 1187977) (lf 1187977)) (node (lf 101166882275464) (lf 136354475212896) (lf 101166882275464) (lf 101166882275464)) (node (lf 12175202411205714526218) (lf 828753601236353050) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121139304)) (node (node (lf 14161207443) (lf 9150539922645040398388) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 134701180911652) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 8191246172719034187814) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211553)) (node (node (lf 10671595675) (lf 8486457139288823463994) (lf 10671595675) (lf 10671595675)) (node (lf 16711622839) (lf 747672311913824264) (lf 16711622839) (lf 16711622839)) (node (lf 53332220182560) (lf 12348883024) (lf 53332220182560) (lf 53332220182560)) (lf 954862082686615563)) (node (node (lf 123705863938193) (lf 1035940071595622476) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 8781505939988143390732) (lf 5033746499) (lf 5033746499)) (lf 60480320782378) (lf 8264952078723155656732)))) (node (node (node (node (lf 1106053) (lf 918820093004709916) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8486529211176512684116) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 891813891221798932) (lf 125908377182403) (lf 125908377182403)) (lf 62129789796432)) (node (node (lf 918828891648401540) (lf 11543429164) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26391299309604) (lf 1103458883646619656) (lf 26391299309604) (lf 26391299309604)) (node (lf 120960038027404) (lf 972878685319921696) (lf 120960038027404) (lf 120960038027404)) (lf 17248821441)) (node (node (lf 14295408773) (lf 9150666023434607001652) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 134704671424600) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 891806190077001770) (lf 66526963769429) (lf 66526963769429)) (lf 3227975)) (node (node (lf 88521223348365) (lf 954868679890862144) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 8191246156226359771144) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 972881979022901310) (lf 15504007363) (lf 15504007363)) (lf 1026926274868150283))) (node (node (node (lf 2483134469) (lf 8486511165991677591580) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1080987063388209238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 7010483406417541988374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023669)) (node (node (lf 1695919) (lf 11543593004) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1103469879031496716) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 855785095276511268) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 10134659209) (lf 9150539923744552026166) (lf 10134659209) (lf 10134659209)) (node (lf 1098979476296319124) (lf 1103503968992739416) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122060556288154) (lf 972874282441506864) (lf 122060556288154) (lf 122060556288154)) (lf 3252619)) (node (node (lf 6375596055) (lf 8855473088855513284672) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 6493920523659648335884) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616135) (lf 1071964470836527172) (lf 61029942616135) (lf 61029942616135)) (lf 136348502523990))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 1026943867457142880) (lf 11208532105) (lf 11208532105)) (node (lf 5973352517) (lf 882787995705966614) (lf 5973352517) (lf 5973352517)) (lf 8121147495)) (node (node (lf 11879456905) (lf 7822338320538517733428) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1103503964429336596) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 909828290939273254) (lf 1728707) (lf 1728707)) (lf 3211543)) (node (node (lf 828750302433935496) (lf 125356540198966) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 675614717875765256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393488019486) (lf 107764488405060) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 85770967531548)) (node (node (lf 53330676293649) (lf 1117004865827684428) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744825) (lf 828753600296828940) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500755045) (lf 1071978764487688286) (lf 66527500755045) (lf 66527500755045)) (lf 16107044875))) (node (node (node (lf 614411) (lf 864785693569187884) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 126459138850916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 8191120065332397817882) (lf 13758980291) (lf 13758980291)) (lf 136905775325369)) (node (node (lf 1220629) (lf 8412724202890844700724) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1103490771497566246) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834291348) (lf 91266445082662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309861)) (node (node (lf 102815008776339) (lf 1026922976333447226) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515701) (lf 882806691161735176) (lf 1515701) (lf 1515701)) (node (lf 141302345490593) (lf 1071975470918910040) (lf 141302345490593) (lf 141302345490593)) (lf 1026919680147488820)) (node (node (lf 15101075617) (lf 13691076684) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 8781541968785162420236) (lf 15235326147) (lf 15235326147)) (lf 62129856929871) (lf 9150395794262824747036)))) (node (node (node (node (lf 1204359) (lf 8412670146501176623132) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 125358553464916) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 101165002719252) (lf 125908377182341) (lf 125908377182341)) (lf 17181843694)) (node (node (lf 385055) (lf 9150593961442522431532) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 1103475376321282056) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 882793493264105504) (lf 5436465223) (lf 5436465223)) (lf 3219847)) (node (node (lf 117110136348821) (lf 9150422830154240180278) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 1103490773510832196) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 882806693846089776) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 990879889489084556) (lf 9150539929242110165056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102816283967642) (lf 909801898499457032) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731139264581) (lf 8781623061066245931070) (lf 57731139264581) (lf 57731139264581)) (lf 13690830859))) (node (node (node (lf 4630814725) (lf 8486529180390187106332) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 125351439925334) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663250566) (lf 7305658333195195957270) (lf 126457663250566) (lf 126457663250566)) (lf 2023651)) (node (node (lf 3288473613) (lf 8264961099116549947444) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1103489670241091596) (lf 7449468971) (lf 7449468971)) (node (lf 7583965263) (lf 1071957877390688292) (lf 7583965263) (lf 7583965263)) (lf 3293453)) (node (node (lf 12416376969) (lf 100062672371766) (lf 12416376969) (lf 12416376969)) (node (lf 1499191) (lf 5460866824533992112136) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 882809992917844030) (lf 1810645) (lf 1810645)) (lf 98965106622475)) (node (node (lf 12819112095) (lf 9150666030031676768320) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327662) (lf 7305577262904345001996) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143526599) (lf 972886378143219782) (lf 131407143526599) (lf 131407143526599)) (lf 1117015860944044043))) (node (node (node (lf 581639) (lf 810742498040643628) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 1035951066711900256) (lf 12416589989) (lf 12416589989)) (node (lf 5973254153) (lf 972859988790345750) (lf 5973254153) (lf 5973254153)) (lf 7986798647)) (node (node (lf 1812111379) (lf 918833287144243252) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 1103500666297057306) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 101166210678822) (lf 48933972254741) (lf 48933972254741)) (lf 3326231)) (node (node (lf 972878685320429704) (lf 9150666024534118629430) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115288719541) (lf 7305631303900850290696) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 999907981276201030) (lf 1843297) (lf 1843297)) (lf 10470088732)) (node (node (lf 10625756967207516209168) (lf 1008918473831350348) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197630113) (lf 882806691430170636) (lf 141300197630113) (lf 141300197630113)) (lf 8121032807) (lf 8264916049926136627228))) (node (node (node (lf 81000833945388945089052676) (lf 112161729380396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 9150666049822886068324) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 972878684917268506) (lf 44535388921925) (lf 44535388921925)) (lf 9445854497302812229816)) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 1103489672254357546) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 855785095679164458) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 837756402579759250) (lf 123157785346106) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 999900281473581064) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764448) (lf 7305793463174249873470) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 12080021511)) (node (node (lf 2885984291) (lf 1008922871206690900) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 972854492306014220) (lf 14161633475) (lf 14161633475)) (lf 132507192058063) (lf 9150404801462079504412))))) (node (node (node (node (node (lf 548869) (lf 9150422815860589019164) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 14227783764) (lf 12013838499) (lf 12013838499)) (node (lf 5704884293) (lf 6493974571253223391252) (lf 5704884293) (lf 5704884293)) (lf 1080995317645164718)) (node (node (lf 112711552868493) (lf 9150539918246993887276) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266125508770) (lf 9150666050922397696102) (lf 102266125508770) (lf 102266125508770)) (node (lf 43985633099788) (lf 828753601639006240) (lf 43985633099788) (lf 43985633099788)) (lf 2007261)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 134701986218032) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 101166479114282) (lf 53332287348821) (lf 53332287348821)) (lf 3326251)) (node (node (lf 18143888187405) (lf 12483117114) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293674) (lf 855758701360300040) (lf 34088820293674) (lf 34088820293674)) (node (lf 1859683) (lf 891817185193279550) (lf 1859683) (lf 1859683)) (lf 1008906381149601846))) (node (node (node (lf 1597603) (lf 1008892084881113116) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 1117009263874359380) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 891794097059708948) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974947)) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1103490769484300296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 891800694129475616) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 8412634131997808754742) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140413874196) (lf 1103500669249847366) (lf 29140413874196) (lf 29140413874196)) (node (lf 14832722075) (lf 999900284157935664) (lf 14832722075) (lf 14832722075)) (lf 3260753)) (node (node (lf 2214846487) (lf 1008911876761583680) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244511) (lf 999873891047030792) (lf 35738356244511) (lf 35738356244511)) (node (lf 57181383196708) (lf 891820485338775620) (lf 57181383196708) (lf 57181383196708)) (lf 116555346771979))) (node (node (node (lf 10000375941) (lf 1035913683316555804) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 15435874390) (lf 15503581351) (lf 15503581351)) (node (lf 4765294601) (lf 972878684648833046) (lf 4765294601) (lf 4765294601)) (lf 1728691)) (node (node (lf 3288604689) (lf 8412553066105004310580) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 134699570495500) (lf 11879702695) (lf 11879702695)) (node (lf 6510223377) (lf 90166933454884) (lf 6510223377) (lf 6510223377)) (lf 3293455)) (node (node (lf 12416360585) (lf 1008906379203444790) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 828743704423596040) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 104465953521726) (lf 15101304989) (lf 15101304989)) (lf 810733703893778460)) (node (node (lf 12819095703) (lf 8855392030659290234956) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 8781316788803793485836) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 111057654382666) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15301927012))) (node (node (node (lf 1122313) (lf 8412535047308448284716) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 15033253984) (lf 101166882275492) (lf 101166882275492)) (node (lf 7047159817) (lf 828750302701420570) (lf 7047159817) (lf 7047159817)) (lf 136356019617974)) (node (node (lf 14161191059) (lf 8486457135990288580660) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 1103478676735262756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 882796791798988838) (lf 119311307530437) (lf 119311307530437)) (lf 3293467)) (node (node (lf 10404224882845061103626) (lf 112162668904506) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526455) (lf 828753600028393480) (lf 12953526455) (lf 12953526455)) (node (lf 53332622901328) (lf 111063023288394) (lf 53332622901328) (lf 53332622901328)) (lf 864790088797028363)) (node (node (lf 10805813393) (lf 8855464088253328293964) (lf 10805813393) (lf 10805813393)) (node (lf 1153027619828400288) (lf 1071957875780075532) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 61030076604459) (lf 94568469331996)))) (node (node (node (node (lf 286739) (lf 7822338307344378200092) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8855446078252865290324) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021381) (lf 828755799856988180) (lf 55531042021381) (lf 55531042021381)) (lf 62129856913457)) (node (node (lf 112711552966797) (lf 94565114232876) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 16107044970) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 891813892027105312) (lf 121509793800333) (lf 121509793800333)) (lf 17249018049)) (node (node (lf 12147990677) (lf 1080962874132480052) (lf 12147990677) (lf 12147990677)) (node (lf 3691405331) (lf 134703329247300) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 855777394668585002) (lf 66526963769431) (lf 66526963769431)) (lf 3309873)) (node (node (lf 17594132365324) (lf 8412634137495366893632) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 882780300735184904) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 8781541996272953114686) (lf 15504023779) (lf 15504023779)) (lf 12482723851))) (node (node (node (lf 2483101701) (lf 1116978477548617756) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 136353669906516) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912794691) (lf 828747003898052630) (lf 6912794691) (lf 6912794691)) (lf 811059)) (node (node (lf 1695879) (lf 126455380754476) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1103512759717183496) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 999887085186564128) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 12282224791) (lf 8265096208204882935862) (lf 12282224791) (lf 12282224791)) (node (lf 3557064724) (lf 134704670638160) (lf 3557064724) (lf 3557064724)) (node (lf 14161633435) (lf 7305793455477668479024) (lf 14161633435) (lf 14161633435)) (lf 3285391)) (node (node (lf 4228112411) (lf 8855464081656258527296) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 6051198665889813790732) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099004218327990436) (lf 1071964470836330564) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 14227767307))) (node (node (node (lf 13221666949) (lf 1116978477548781596) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 16107044950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159879) (lf 7305766419586253045782) (lf 7047159879) (lf 7047159879)) (lf 2007253)) (node (node (lf 10805715085) (lf 8486367063997741006900) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1103486372243030036) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 855785095410728998) (lf 1745107) (lf 1745107)) (lf 3227925)) (node (node (lf 14563942537) (lf 1026920777712959542) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322663) (lf 828744803935240200) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 107764488208452) (lf 1826911) (lf 1826911)) (lf 85767678558219)) (node (node (lf 35736342749213) (lf 1026932871938097228) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738289045536) (lf 828747003226963980) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720617126) (lf 122052770775120) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1106026))) (node (node (node (lf 106507) (lf 100067101294636) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 1035953265735155812) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291179273090748661770) (lf 828755800259641370) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121139288)) (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 1103500666968145956) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 891803992664358950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244321)) (node (node (lf 102814874558611) (lf 9150539925943575281722) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 7305676339897124077576) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212065) (lf 130854232637520) (lf 123710025212065) (lf 123710025212065)) (lf 98965106901044)) (node (node (lf 123708011454621) (lf 8855473095452583051340) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 891789697402585100) (lf 13356277955) (lf 13356277955)) (lf 58830449360938) (lf 8412526031313100505116)))) (node (node (node (node (lf 1204357) (lf 9150503880653881835548) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1026937270387376212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 909828289731313684) (lf 125908377247941) (lf 125908377247941)) (lf 62129789796400)) (node (node (lf 918828892453732493) (lf 8412724198492798189612) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26391299309580) (lf 1103464381204840456) (lf 26391299309580) (lf 26391299309580)) (node (lf 120960037978252) (lf 999900283084193824) (lf 120960037978252) (lf 120960037978252)) (lf 1157561459784024256)) (node (node (lf 14295670933) (lf 131953475846196) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 16443179112) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 891806191687614506) (lf 8120901717) (lf 8120901717)) (lf 3293511)) (node (node (lf 121506840682637) (lf 8265096213702441074752) (lf 121506840682637) (lf 121506840682637)) (node (lf 104466155454634) (lf 891787499989942280) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 104460584615998) (lf 15504007331) (lf 15504007331)) (lf 1116998268757737483))) (node (node (node (lf 4630618117) (lf 1008892085552283676) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1117015860944044118) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 8191075027137100775446) (lf 127007486173379) (lf 127007486173379)) (lf 2007267)) (node (node (lf 927837191354318982) (lf 9150666019036560490540) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 1103472078054785036) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 101166076264484) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 14563860629) (lf 116560447045686) (lf 14563860629) (lf 14563860629)) (node (lf 9002839869819446395028) (lf 134704670769240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120960373571738) (lf 96764003221552) (lf 120960373571738) (lf 120960373571738)) (lf 3187075)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 828743704692031500) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616103) (lf 909835983359918150) (lf 61029942616103) (lf 61029942616103)) (lf 704523))) (node (node (node (lf 73735) (lf 7084360466799689891884) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 8855464099248444571744) (lf 12416589991) (lf 12416589991)) (node (lf 7047094341) (lf 891795194960723990) (lf 7047094341) (lf 7047094341)) (lf 8121147479)) (node (node (lf 11879587985) (lf 918833285802065972) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1103500666028621846) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 101166210482214) (lf 1728659) (lf 1728659)) (lf 3227927)) (node (node (lf 972865490509791368) (lf 8855473083357955145782) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076626847213796245654) (lf 828747002958528520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 1071964475802632260) (lf 15101321423) (lf 15101321423)) (lf 85769020735499)) (node (node (lf 10625612834976808796176) (lf 13690912844) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 7010510422517748121612) (lf 106115691323553) (lf 106115691323553)) (lf 7047274597) (lf 16643981319))) (node (node (node (lf 1155085) (lf 9150449846254446313516) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1080989262411546724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 855785094605422618) (lf 13893198019) (lf 13893198019)) (lf 141303956054201)) (node (node (lf 29139004465157) (lf 8486511179185817124916) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 1103500667102363686) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 999890383721447462) (lf 52232775721031) (lf 52232775721031)) (lf 3162407)) (node (node (lf 10671579283) (lf 1116994970223034426) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 891813890416492552) (lf 16711622837) (lf 16711622837)) (node (lf 123709890961569) (lf 122058139566174) (lf 123709890961569) (lf 123709890961569)) (lf 98965107064884)) (node (node (lf 8265006124671624773776) (lf 9150666036628746534988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 972854491232206860) (lf 13624729795) (lf 13624729795)) (lf 62129856929839) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 8486457122796149047324) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1035944469642133588) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 1071957876316946452) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140753663541424)) (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 1103478674856214536) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 7969876233336327274528) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 117110136283269) (lf 8265006136212335362102) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 134703328395332) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 891813893100847152) (lf 16711950553) (lf 16711950553)) (lf 3244363)) (node (node (lf 990878240020267148) (lf 116561118134336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 855786745484361882) (lf 972852292208951304) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 1071961172301643838) (lf 57731139018789) (lf 57731139018789)) (lf 1008922873824018516))) (node (node (node (lf 9463472261) (lf 1026906484061798428) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1080989262411497558) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 882806692101259286) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023635)) (node (node (lf 5435957261) (lf 8412535051706494795828) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1103490769752735756) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 7231979450987862016036) (lf 6510223437) (lf 6510223437)) (lf 3162383)) (node (node (lf 14563860617) (lf 1080963973643943990) (lf 14563860617) (lf 14563860617)) (node (lf 30239992635415) (lf 828739306377019400) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810637) (lf 891817192172601406) (lf 1810637) (lf 1810637)) (lf 116557292929035)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327646) (lf 7453151215494289850380) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 127008828350631) (lf 8781623065464292442182) (lf 127008828350631) (lf 127008828350631)) (lf 15033491552))) (node (node (node (lf 1122439) (lf 9150395803058917769260) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 8855473106447699329120) (lf 11879620745) (lf 11879620745)) (node (lf 7046995977) (lf 82470352060438) (lf 7046995977) (lf 7046995977)) (lf 7986667575)) (node (node (lf 1812127763) (lf 9150503893848021368884) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 1103472079396962336) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 1071957877524906022) (lf 48384216547396) (lf 48384216547396)) (lf 3162395)) (node (node (lf 972878685320413320) (lf 131953610063926) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12416639157) (lf 720650712538939400) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018385) (lf 108864000032838) (lf 53332690018385) (lf 53332690018385)) (lf 10469212171)) (node (node (lf 10805829789) (lf 9150593979034708475980) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 909828289194442764) (lf 869299194036617376) (lf 869299194036617376)) (lf 66528037642341) (lf 8412490002516081475612))) (node (node (node (lf 81000834017446539126980612) (lf 8265096202707324796972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 131956697071716) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 891797393983979546) (lf 44535388921869) (lf 44535388921869)) (lf 1121531563521802424)) (node (node (lf 10182981046450943836164) (lf 8486529193584326639668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174817457) (lf 1103490771766001706) (lf 16174817457) (lf 16174817457)) (node (lf 52232641372183) (lf 909828291207708714) (lf 52232641372183) (lf 52232641372183)) (lf 3162411)) (node (node (lf 1286173) (lf 9150611983537613340730) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 101164197412872) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191840) (lf 882809985938522174) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 12080701492)) (node (node (lf 2886000675) (lf 1026937269984608340) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 8781650055176219508748) (lf 15235375299) (lf 15235375299)) (lf 132507192058031) (lf 100066027552796))))) (node (node (node (node (node (lf 548871) (lf 102265050841116) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 8412724220483030745172) (lf 15235063971) (lf 15235063971)) (node (lf 6778626117) (lf 828750302298767380) (lf 6778626117) (lf 6778626117)) (lf 131407076245678)) (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259726498) (lf 131956831289446) (lf 102266259726498) (lf 102266259726498)) (node (lf 42336164282380) (lf 828759099197227040) (lf 42336164282380) (lf 42336164282380)) (lf 17181868252)) (node (node (lf 117108525670547) (lf 8855473082258443518004) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1103500667773452336) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 7231979454286396899370) (lf 5973401685) (lf 5973401685)) (lf 3178801)) (node (node (lf 17594132414484) (lf 9150666026733141884986) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 7305793433487435923464) (lf 34088820293658) (lf 34088820293658)) (node (lf 6913040483) (lf 7969885257028256448574) (lf 6913040483) (lf 6913040483)) (lf 12214255627))) (node (node (node (lf 873787397950718084) (lf 1026906483659030556) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056197) (lf 14227947604) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 81370840432660) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974931)) (node (node (lf 1695889) (lf 1035922479409578028) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 1103492968507588616) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 972865486348484640) (lf 6375989319) (lf 6375989319)) (lf 3326211)) (node (node (lf 84023517546408279781031942) (lf 8486421108292781178934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557179428) (lf 134703462809670) (lf 3557179428) (lf 3557179428)) (node (lf 14967005387) (lf 101166881767472) (lf 14967005387) (lf 14967005387)) (lf 3342673)) (node (node (lf 4228128799) (lf 9150593972437638709312) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 5534689831825006821388) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909316706469) (lf 972885277557784644) (lf 125909316706469) (lf 125909316706469)) (lf 1117009263874179083))) (node (node (node (lf 11074117765) (lf 9150620974244193681436) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 136347495776342) (lf 15503646887) (lf 15503646887)) (node (lf 5973352519) (lf 999900282413105174) (lf 5973352519) (lf 5973352519)) (lf 1108019663920054450)) (node (node (lf 5436088337) (lf 102266661453876) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1103472078591655956) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 972867686445547556) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326223)) (node (node (lf 14563844233) (lf 9150593966940080570422) (lf 14563844233) (lf 14563844233)) (node (lf 105015642841239) (lf 7305577260705321746440) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 1071961177267748926) (lf 14832804045) (lf 14832804045)) (lf 837755296490422283)) (node (node (lf 14966579351) (lf 9150539935839179931724) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 828744804203675660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 972888577166475338) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301640203))) (node (node (node (lf 1188959098322862084) (lf 8486322023603420708908) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 9150666047623862812768) (lf 96768164659336) (lf 96768164659336)) (node (lf 468422745127436356) (lf 7010483408616565243930) (lf 468422745127436356) (lf 468422745127436356)) (lf 2039929)) (node (node (lf 10403111059) (lf 954862084163272756) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 1103489671851704356) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 891803991053746214) (lf 121510599237829) (lf 121510599237829)) (lf 3326235)) (node (node (lf 87421711769747) (lf 8265096210403906191418) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184567) (lf 7305658325498614562824) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332622901280) (lf 118759604551760) (lf 53332622901280) (lf 53332622901280)) (lf 918833285130780683)) (node (node (lf 12953329821) (lf 9150611993433217990732) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 7231979437793722482700) (lf 1597507) (lf 1597507)) (lf 60480320979018) (lf 6715425576528734748700)))) (node (node (node (node (lf 548899) (lf 918820091662532636) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 9150593983432754987092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 828759098391920660) (lf 117111747289283) (lf 117111747289283)) (lf 62129856716849)) (node (node (lf 774704907479523460) (lf 1080958476085805100) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 16643981418) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960038027460) (lf 909828290536620064) (lf 120960038027460) (lf 120960038027460)) (lf 17248952545)) (node (node (lf 14295474325) (lf 1116991671688314932) (lf 14295474325) (lf 14295474325)) (node (lf 12282405043) (lf 134703463465030) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 8781505956480817807402) (lf 8120901719) (lf 8120901719)) (lf 3309887)) (node (node (lf 88521223397517) (lf 9150503900445091135552) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 891787498379329544) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 909831583702794302) (lf 15369789635) (lf 15369789635)) (lf 105562176667712))) (node (node (node (lf 4630585349) (lf 10469687324) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1026943867054456918) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839118407) (lf 7010456384819777716246) (lf 5839118407) (lf 5839118407)) (lf 679987)) (node (node (lf 1433759) (lf 1080958476085968940) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1103463281961631756) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 828753601907441700) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 8412670160794827784246) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 16442523728) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060556353738) (lf 882802289357127728) (lf 122060556353738) (lf 122060556353738)) (lf 3309935)) (node (node (lf 6375596059) (lf 9150611986836148224064) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405471) (lf 6124985642184786214924) (lf 106115691405471) (lf 106115691405471)) (node (lf 134155788124324) (lf 8191327254005001420868) (lf 134155788124324) (lf 134155788124324)) (lf 123154362794070))) (node (node (node (lf 13221798021) (lf 10469851164) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 16643981398) (lf 11879637157) (lf 11879637157)) (node (lf 5973270537) (lf 7969849206241004863510) (lf 5973270537) (lf 5973270537)) (lf 2007221)) (node (node (lf 11879456909) (lf 9150449850652492824628) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1103490770289606676) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 882806693175001126) (lf 14295916739) (lf 14295916739)) (lf 3293461)) (node (node (lf 14564139169) (lf 8855464076158700388406) (lf 14564139169) (lf 14564139169)) (node (lf 7010591510958326464662) (lf 7305586267904576503816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001999) (lf 972885284000301124) (lf 53332690001999) (lf 53332690001999)) (lf 1008892087498440732)) (node (node (lf 53330676293663) (lf 112157300277324) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362469408) (lf 828750301761896460) (lf 4362469408) (lf 4362469408)) (node (lf 9076870067985174806694) (lf 999917871512141912) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 868363))) (node (node (node (lf 221195) (lf 102266124582956) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 8855473108646722584676) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 765696604417376282) (lf 113813212455107) (lf 113813212455107)) (lf 8121024600)) (node (node (lf 14161240211) (lf 1080962874132316212) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 134701181108260) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 909818389563260966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277089)) (node (node (lf 10537361555) (lf 116560715481146) (lf 10537361555) (lf 10537361555)) (node (lf 12953526453) (lf 7305703361494888349704) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490649) (lf 999917876880851032) (lf 141302345490649) (lf 141302345490649)) (lf 98961818288139)) (node (node (lf 12953329809) (lf 1080976068272013388) (lf 12953329809) (lf 12953329809)) (node (lf 13624713411) (lf 8191246158425383026700) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 8486313007608072929308)))) (node (node (node (node (lf 1335429) (lf 112160655638556) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 8855464092651374805076) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 101165002522644) (lf 117111747289221) (lf 117111747289221)) (lf 62129386946608)) (node (node (lf 918828892453707908) (lf 8486511174787770613804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741830492172) (lf 1103472077786349576) (lf 24741830492172) (lf 24741830492172)) (node (lf 1695823) (lf 101165808025632) (lf 1695823) (lf 1695823)) (lf 3162371)) (node (node (lf 99516339626117) (lf 136351522422836) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 134706147819630) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 93465468338218) (lf 8120967257) (lf 8120967257)) (lf 3342663)) (node (node (lf 720662262378037388) (lf 8412670166292385923136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454618) (lf 909801896888844296) (lf 104466155454618) (lf 104466155454618)) (node (lf 1035953273856082082) (lf 8191327250706466537534) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 12886007872))) (node (node (node (lf 2483200005) (lf 9150593952646429409308) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 15033172054) (lf 30239724199971) (lf 30239724199971)) (node (lf 113263053914246) (lf 828752501456273430) (lf 113263053914246) (lf 113263053914246)) (lf 2007251)) (node (node (lf 1140957193) (lf 131952938975276) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1103475376589717516) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 972878685588357156) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 10805764233) (lf 1008906378532274230) (lf 10805764233) (lf 10805764233)) (node (lf 1098977826827436180) (lf 1103512765085892696) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122059885199514) (lf 972874283515314224) (lf 122059885199514) (lf 122059885199514)) (lf 3219847)) (node (node (lf 10805829787) (lf 1116998268758081600) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 7010429357724455305228) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 972886377069412422) (lf 57731273252903) (lf 57731273252903)) (lf 123152416636939))) (node (node (node (lf 188423) (lf 8264952087519248678956) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 9150612004428334268512) (lf 11879637129) (lf 11879637129)) (node (lf 5436383241) (lf 891795196571336726) (lf 5436383241) (lf 5436383241)) (lf 8121147447)) (node (node (lf 1204243) (lf 8265060178308352278580) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 134700241584150) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 972878685722574886) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 972878685320429716) (lf 126456051843126) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651826838) (lf 7305604282303086018568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321375) (lf 108863999836230) (lf 15101321375) (lf 15101321375)) (lf 1116978478555529244)) (node (node (lf 10625756950164884652048) (lf 8412724216084984234060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744817) (lf 8191102043237306908684) (lf 141300197744817) (lf 141300197744817)) (lf 66528037642343) (lf 16644104312))) (node (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218878664867) (lf 1117018059967381604) (lf 96218878664867) (lf 96218878664867)) (node (lf 113263389532354) (lf 882806692369694746) (lf 113263389532354) (lf 113263389532354)) (lf 1153058410315284696)) (node (node (lf 46731190509573) (lf 1008905279691817012) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607917) (lf 1103512761730449446) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 8781650069469870669862) (lf 52232775720983) (lf 52232775720983)) (lf 3227943)) (node (node (lf 12550660251) (lf 12482953274) (lf 12550660251) (lf 12550660251)) (node (lf 16711622837) (lf 101164197216264) (lf 16711622837) (lf 16711622837)) (node (lf 141302345441441) (lf 1071978769453793374) (lf 141302345441441) (lf 141302345441441)) (lf 98963160465419)) (node (node (lf 1335331) (lf 131955086458956) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 999876089399083020) (lf 14161600707) (lf 14161600707)) (lf 13503521126143398363182) (lf 819740899860201500)))) (node (node (node (node (lf 1597575) (lf 8855392004271011168284) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 8855473099850629562452) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 882786896194338836) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175186096)) (node (node (lf 81605370723245044590002182) (lf 8486529189186280128556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 134702523547656) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8191237162221244547104) (lf 7449747535) (lf 7449747535)) (lf 3260675)) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 1103500669115629636) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007636) (lf 909828291610361904) (lf 136354476007636) (lf 136354476007636)) (lf 3260747)) (node (node (lf 990879889489035404) (lf 1008911876090413120) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 999873890375827464) (lf 1564735) (lf 1564735)) (node (lf 57181383442500) (lf 891820483728162884) (lf 57181383442500) (lf 57181383442500)) (lf 1026937272333533268))) (node (node (node (lf 10000343173) (lf 8855464061865049227292) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 1117018059967332438) (lf 12282290339) (lf 12282290339)) (node (lf 5436399685) (lf 891813891356016662) (lf 5436399685) (lf 5436399685)) (lf 2023603)) (node (node (lf 2214731785) (lf 8486322028001467220020) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 134699570298892) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 891802891542118436) (lf 7583965261) (lf 7583965261)) (lf 3211535)) (node (node (lf 10805747849) (lf 12214517814) (lf 10805747849) (lf 10805747849)) (node (lf 34638307581975) (lf 7305541231908302716936) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810589) (lf 909831590682116158) (lf 1810589) (lf 1810589)) (lf 123154362793995)) (node (node (lf 10671579287) (lf 954875276960628812) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 666609716033650700) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 999907975907491910) (lf 135805726941383) (lf 135805726941383)) (lf 15033171979))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 126458870415456) (lf 12416491657) (lf 12416491657)) (node (lf 7047159889) (lf 972859989864153110) (lf 7047159889) (lf 7047159889)) (lf 16712130791)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 1103500666699710496) (lf 62126769446929) (lf 62126769446929)) (node (lf 48384216547348) (lf 7305766428382346068006) (lf 48384216547348) (lf 48384216547348)) (lf 3195163)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 720650714149552136) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 1071965575314260038) (lf 53332690018337) (lf 53332690018337)) (lf 1026915279751708683)) (node (node (lf 123705863954589) (lf 123158993305676) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119024) (lf 101164465651724) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7584161893) (lf 8486276978811053899804))) (node (node (node (lf 112709673787525) (lf 8412670155297269645356) (lf 112709673787525) (lf 112709673787525)) (node (lf 837765199746654370) (lf 136354743648356) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 42336231399437) (lf 891797395594592282) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410180837560)) (node (node (lf 10537312403) (lf 1026919678201331764) (lf 10537312403) (lf 10537312403)) (node (lf 16174686353) (lf 134701583564842) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907479) (lf 101166478917674) (lf 65427317907479) (lf 65427317907479)) (lf 3195179)) (node (node (lf 18143888236565) (lf 125356808634426) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 1071957875511640072) (lf 2039993) (lf 2039993)) (node (lf 1153045214564941984) (lf 7969876249829001691198) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 12080021515)) (node (node (lf 6644097059) (lf 116555346788436) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 828747003763834900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131957436235982) (lf 8264979100320919928860))))))
set_option maxRecDepth 524288 in
private def p25571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39f26ffc04d1bfd1cde0d28e5a84e701c41394735856639ca399c1a51db11cc60d28eb88e5f0694758472d88c2383a0b0c06f02c108e602c823880fb01b403e427580e209d20b1c06f02c50596037816480f301b403c446d80e611b2219c05b086508f602c823c824b015c092412380ae048a235c07308d501ee036807a8e571304241469d8e661a72366c7330d991af639a86bc8d2f1cd434b47198e6a1c62388c7110e611ca6388872a8e4f1c4439346f38e521cba377c7290de51a9e39686ee8d331cdc34c40118d4e0042351c6a300211a7e34f80108d3b1a7400846998d32004234bc6970021019e05f805500cd398602c8e608deb037402b86f49c6b152471a467f8c9219fa700c6491c01380e3248e028b57192c2d543358c9e0cd219bc64f066d0936030824c89db1934276412f80be04ba2d7c64b0b5d16b632585ac89e7193427944ef8c9a13ba275c64d09d513c632684f08667193c19943398c9e0ce2198c64f066119e632486788cfb192433e467b8c9219ea21cc063087110ee031843a9d4f197c33b4e0b8c9e382a704c3f51c1137760308ddc80cf3a9c0334e8781823a1a76fc68f0c453b7615980c5078e0b82752c1ad00b20cfc752443d80c610f22b8c5711db706f42ac470f8e521c3a390c7110e413a7635986dd8e6a1b7237dc0111d3a1bea76cc0d902453b5e07080269d5b12d475642e5859e181a04fc09f0c1e0b9276ac0591cbd08ee02c823a8d871b0c04f4ed385d602d2768c2ed01693b3e1e381d49d9b01540334e599cb2027a730c2b71cc11c6e39b871a9d970b0c05a4ec9819e02d2763c2f901693b1602480909cdb027c73681249d87033c760c061058a02d2756c2d31d591ac619f86b08e031abc3804ebf819e188a75ec2cf050d3aee024808e9d73015409247078742075235ec6bd013d0b9638382e49cc7398c11d4e6b867e39aa75bc28905053ace02a8eb29d6b1abc3854eb3805a019a758c0bf05621ac2757c0550e3d3ab62e086069ce70f1c1724e6b857a1ac602a86b10e521bec11c800d000639aa358c0550d621b647394e599cb208f234dc011013e1a6c34c47038e521c0a755c2c90c0d1c5e38887168d7f1afc04f4ea98592186a753ce8903a93a9606e812284e70e0c1394ea3858e0efa750c07104e53a16281857c8d771c0c39486ba8543033c1508e848d531aa43934e9f84120b2c1434e9d8e521a8a74dc5ef0b9d1b16362809e9d330c241944e9786d20d4274ac1c107853a4e1bc83de9d23174c3354193819a064a747c309070d3a3631186029cef032c73b4e8b86120c9a37ec7350df91bde39986f69d131bb4357c7330d5d3a1e02c8e86824f015c04f8e6d024d1c2605883c28dff1bfc38482e29d0f00ac03346b58e6e1ad272ece5d05c53a16023808e9d071cdc37f4e599cb21bda740c1ed07c939fe20385a49cfb068c0c0809f00f61af439a86b29cf701240494e7981760a441714e77807a023a3efc7df0fde084c41d46c7807a00fc0ce46a9813e1aa436346c18d82027a389c7330e25260613889809ceb03743864e7380ce00040914e7180f20b84737c6b50e131cdc384470d8e1a027a36ac7330da939b636a8e598e661b02386c6c31c1a048a352c6a50e19064e0c98e588da31cd43684e5b80ae00b405f871f80ce027c72d86aa8dc71cb437146f58356048a36fc7350de91a861558203050d1a6e39b86be800f058c36f86e30d361a8435f871f013e001c23546f98dd2075a36bc6d70e5a1be2735c12300ce1b4439a86aa9cd31bac365c7370d95399e35286fa9ccb16242f34e638df6027c35286c49cc307f411c4e5f85c2397604f87078e0e396e39a86bc9cb3011404743bd8452329a1ddc3bd015e0eea72bc0b1077d395617e86229ca7145c2f1866898b3316461d85b518ad0c9607982110649394604184949c9f100424a4e4d8ca6176c3344e458c9e3912725c2d707913926286866c9c8f132c26f4e45861e0cca721c1c91c720efa720c6490d1219e233bc6490d1219da71fc64906da19f271ec205004d38ee0868e369c7302cc2ac4e378c920c441bb83329c6b079408781989c6707441e54e3186e638be3268311022a0cca716c0ed0c8d38ae32486769c5307b42c14597872e0e6418e82808603165c32342ef86020bbc05a45978042008c2cb4e278a96020c0f5819a9c4b0b3413f4e2385960a02710c547082a123a2d4c64b0b51387e2838e1d8996137270dc0150046107a70cc3970736385e1018e15859a0a02653c64f06de0cc2651ce15194611246534e1588be11346504e139c262e742248b908cff1a2c33f4e139c1e2e842268b8e9c230b8c37a87350e0d383e22f8447172910de03184369c1b1cb436b4e0b86220cc2103c0ad004d081610282070c8d382603184ad086d381e30d86230592381625b80b49c071a3433f4e018cbe19f26ffc02307e20fcc08f832f0c8d37f62a184949bf7028405481f49bf3192433f4df7815e07d26fac0d5060537ce32782290b5d37c631b8def8a961a1a6f6c2cf050537ae104827e9bd3150c3434a0d8c8a18f41b4824706a928065008a0d0a1228ca500c50d0a2628026f3c6570cd9379626784d1004d378e3368de18c520c9a6efc30b07420e126eec209059609326edc50f0a2e267a6ecc50f0a2e24da6ebc2dd0525375625f84c313b9) (q (ReplayFast.packedGroup 6 0x308c2318c2496932d242258451184d2d2602e8b4b1691413e2218b88a09b16342d5504b8c9e37ba824c14916ed383e0378e0e8b9b1a4434345c98b9a18ec2e4504781fa135c28f504580563b326e0c1851b813ff602e806319ea2e4a77ac08d0929374e10985a49b8301ec77a80fc9b7f018c02e8b7508922df25a5c06300ba2d2c2248b4696a7018c02f805d16a611245a74b5f80c601745af844916b533de1838ffc8f631ec45d2ccf517490d9e33083671fe92e96031805d174a36fc2318b92974b112c2248ba48f630dfc8228cf500be018c0308d6f1ab6311c66c84f90cfa197c3d885b71ae933d605680a90ab133ae6e08cf519d616cc67b4dc19ba636fc2da8dc09ba716dc2dc8dd2a08b0dfc82480a9015a156428190450f9210c48235049815a02ac03180610cbe19e42e686890c05411e2b287aea08b018c6ad50438a7e05c40cc504181b239b281fc53f0d0d3dce7b98330a07b16342e5503b8562396a776c317072d3a7605e81af03063bb474e82728e23209c28688308e0712d421e46e5814e0294303427381b6060c0b1400187060a3413981610002003438842738dca1b8c38186b904e6000c03c4711855e1c4281cc05703661b1281bc3fd0c8d40d6162829d04120a02819c0eb025d40c625883fd08ed40be0f5901ea05b0d941f0502b80ee0632814c6530cd1409e3498686a04b1024811c5890b3d408631384dea03f15142bf501d86be391280dc4070bc2167a80cc5a10c4a19aa80bc1bb1f75136631584d90b4540562c685a8a0271754808c5870b3d403e2d585a9009e3dd2806c5f10b16179a805c5191ee140266648cd30bca3372803c65f1fe940161108338a007145c33650018a9a15a27ffc51d1f213ff632d858b0c613fee32f86788d370fac34d4ff986f23fd27fbc4c10ac93fd634686789fe7147433d4ff183e60f927f7c1f307c13fb620584dc9fd7152c2494fe9845216aa7f3cc0717fe06045da4fe5860e0ca27f1c4a51fc317dc37986c49fbf16242d04fdd8a263d2a7edc25d07c93f660f4819a9faf144c6f3438584e20e127eac6811fa7082c10686469fa3191c106839a9f9f01640fc86969b5f0af40da86c0993f044419c4c9d993a15742b18c9e993b36bc2b08c9c9f9b033c14e80929f9707041c8817a9f9303540dd80b49f8f03540de80b49f8b12d421d4fc385860a6c101827e9f8316242d14fbf85ba0f2213ac60f0bca09d27dec02908fa01ea388c28d1f791c1638887049f7b01e435d8ea09f5302f430780331f513eee16680b49f731a643564e6d80ae39b2380c7011d413ede0fe8ea09f6b013c0134fb383f60a3c7504fb18b263ebe33186469f5b029c05286029f5702141534fa988fa0a4403e8e6f05c53e9e0df80e7025d3dee2568f7a9f4b07041c882cd077138961c88e249f4701dc2444f03877e0e3c7814fa187560c5c1ca4f9f8a9602340cf4f9d8a3a19fa7cdc1f30a82160a7ccc4cb0a0a137a7cbc5870b413e5617883e49f270dd41994f9186f6380a7c7c3771f1b04341994f8b84420cc27c4c11506e20cca7c3c68d0d0d3e162a084ea9f0703840bd4f818c8216a27bfc2cd07813df626684ea8c0b12dc3024f7b87ea10f27bcc6890d0d109e31685a2883b107400c84269eef01242458f7587de107a715ce2b0c7616aa7b9c6430b593dc629d84cd09d93dbe26684f09edb01b403882949ed714f4046817103393da634882fd0c393d9e289866c9ecb1a3c3434f638c8216ac2d4804f07e2107a7b0c30f06693d7e20a85ac9ebb140c2bc4f5b8a12137a7acc1ed07c13d5e29f8f529eab10042754f5382e214c27a8c30506513d3e2c880269e9b1a4417e83e49e97137c313866c9e9318942cf4f47823213c27a2c5910b1e009a7a1c4cd0a5d3b1e1748ec69d0b072c7424f418caa19b20f5c1eb03be02d279fc5190af13cf6281866c9e77046c19b4f39821e13b214ac2dd05293cde07c818a9e6b0c241c54f3384060a02798c36f06713cbe26084849e5b072c1f14f2b80de01b4794c1d103113a562c485ec8e2b0b341c88e948e27016438a87131cce3c9e360800904753c9606680b48e1f14f429a43a98d8a1c3c1d44f238a8a067a790c03d012116060df80e702f515ee2c086830af53c7e076831102f53c76701867f03e908163238205004e163c1194f1b86d204ba78cc1b1067e048a2dfc17b01de14ba13ac28b03f609d22ddc5bb0b7e191a78bc5490d0d3c560cc854b01253c4e16383029e230fe41fb86469e1f150c2474ea5867e3a9436b82389e1b39f420f4f0b8a960662784c30f06613c1e24e86bc9e0b017c0e280b49e070efc1e0831707353c061d780b49c0b07247024eff81be04ba77ec04f083d3bee0eb807b0d6a1baa77cce7d0845381616a8e049def12cc21d4ef58d9a1ada744ce8903ad3bce1f68ef1896610da777c5a70c8d3bb6240807a8d3f0494706869e9dd70c241c24ee987da10da773c3ed083d0e1e18583869c230ac42da860d1c2208ea37cc6bd0df13b9616a86048dff12d41f6843c84eb0abc37f82749dc70b541df4e619cc21b5c37a4ee180f23b6635b8eb98d5e3b32758c3ed084539f61f983f10c8d39ce16a83c09ce30c1c1934e638d1237e21abc0bb00660a44731434f869e18fc1ab400780e6001a731c06d1ce1396e02c8e629cb3016472c4e0f8172) (ReplayFast.packedGroup 6 0x1b2e02e806d0d5b2d042248b42885b1b4c21686be8aa7036435e86c9208d12ee37686e90daa1af4216c42f024903ee839809b801e2d2401590591b7e053c2a9842d017e026c07d8ecd089611140308ce50056036435586ad0da21c643658731097610ac2178479091611ac67740fb81f602fc228844b088a00ac06c80531b56331476681f90d561ab436786d109161cc46e2842b00e61a6207dc05301f6112c228825b1a6903ee0d280bf01b23a1c15886ab0d5e1b4436f8731086210bc793409b8896114404d8bf908a2112c0308cf3042202fc01580fa813702fc228844b0056036403080530e6e33cc04d8cc48e6f02fc22580ad01522f4475986ab0da20adc2ac8bf681f73b340c2802b01b2014c35586ad0da21b2c39980fb067a0c9a04dc06d013510b622584511951026e0fc809b1d6610ac7dc409b83f201b405b8eb30d561b4436f8fcf024a10b404d823a8aa714e428c855b088a112c228814f0e6e34d46d5844b08a20284030801319e632a439f817d030a2fe47bb808f04b6371414e8cc500e612842a98d168e7f069405f802b1d111cde0608451089600ac06c8ecd0d561b4415b8b2f1b9a15be2b786868ddf00c403680d9034a415405c86b70d661b5434e86bd046e048a367c0a1003e004c21080930976166414486cf042b1bbc10a44e7803e004c24684e68e5335dc6b185e51a050ade0d984fd0249003e007806320a60adc82e800e8977028400f80130122107c0be84ba856f053c15b4079852201e238fc1b302451c06828845708ba36e237ec45d16351ac626b841e856f003c15b80631942018c2318ca48977135c07e42b78d6212e40078463056e2d2405f802b09761bf225cc55b09711bf6031805f18ad1b660d280668d630adc0078b4900c6355c02f806318aa069406c80bf005641647668e890d5a156c36580fd09ae41a215bc00f169202fc05480a100c6018402f801b002605f40c2817f0db2339c62a8bed18fa0694047817b05120e0435882a1053a32fc6898eb303f20adc38046b1803602a40bd838100be018c62a806119ce34c43948e870d621aac6c286fd1f963edc68946d9801e018c02f846318ae003c231806300c233b45a4817d001e118c36c818500c61c7c5f844e789ce107a397c53d09251c7e0078b490142004c048808f0e3e0a8414e846308ae018c39b873f09161cbc6608d1500e6154a39fc46308ae41ba39bc063093a1264397848b0a56368a397c0631b691c7e0d2801b015205ec23180bf00c61ca439787370e3e12646da472f8e52028400980910a7a069422b80bf00c6122c295905f1a5a368c343872f0ac21274358833b0e3e35ec830873e8e6f01c40398d1107221ac46c1472980c6006c15882bd056e34ac7e58cf88e3f069405f802b00a61c7a36cc17f00c631fa2a9c2b70e6d12ee0d28e8885c73ae4376400f80c601745a48b75001e1f5c5c88e9d16b60b8c5c7855b00ba018c02f8b4f034a036409286db0e522a9429c86870ade2e4c24e855285c70174031805f169e2d245ba800f1d3a2d6c0d280d9024a1b543768b8f018e12e40eb817d030a0b8c59f44b98ac22e92171c0c700ba018c02f8b4f034a036409286d90d4a38340308b670142014c009808f051212e45b682e3053a130c25d8b6f0e7e0ac436144b9818e0174031805f169e069406c81250daa1bb43698e8300c22d9c054801b00e20adc0fe8e6d1d4212e41c081d702f605fc5ab42e38142004c047828900c2018c02e8b67053a2dbc15880c505c541560c29054a0eb00c482ac0b900f53a76031805d0fae053c5c847d780c601743968b8e801f01740318b8f001e1cb45c846e18062060c07e46cd8d9a1b8227fc01f0026150482a400f801e13fc29c9074807300e474e44ff80ba018c007805f169e1474281856f172613fc33687d6a0ef061477d507580c6017455286869ffb017402f81549b8300c405c8dc09f03190427847858a8e1054389cf8109e1003e02e8063171e2dd402f8b4f001e2e440a78b5b1ffa1584030806300ba2d9c02f8b4f16ea02ac054836906f20f043c2833f1705003e27b850b0a1e1ec43dc400b8b6e0ac406287130866002c007903aa0e7018c02e907520e62e1a83ad04f171a10fc5d05073971e11545ca504f8892413a744ce891d9941c6148807ca0a341446cf506f80c63692836c14f033d1aa635484c69bbf09c46ef506b8bc219ba834c37f0a3d415e33787b29b7f01748348dbf20ae2dda6dfd069089636fa834c05d00c6419e5ba9053a0a6355a832c1d10ad5418605580a90d260f02612cc251b4211946d24c2588b63092227c44508a2113c6d8505f9646115c58d505980c6017482c872d20be41745c7505f889a113c5d05059a0b2418482e505980c601747098ba2969341645a4905ea0c7084c196506188a2112c6e4505fa0b641760318b4aa0b7112c228844f1b9141665a4806300ba384c5ca806300ba384c5d1806300ba384c2238ba0a0ab150c20f504997222e2c2218ba2984f007c009864d0c96108a5a4cb4920aa309c824805d02922df2824c05d08924122613d055184e2d2282acb4900c6052482a8d5720af11446b5505580c6112c829c4631ab941462318da4984f018c02e814916e9309622b8db6984718a41944b4b969611842318dba969736dc2328db89693018c02e8b49168e))) (q (q (ReplayFast.packedGroup 6 0xb3c3504d2b8c76345e11285aa9a2b18ac2f6490d8ca22434729890e9a271a047ea828701560b0c01382ab01da3bba688c2871a0b0b3c30f4d039942108a67ac27b02f214f424a84731a0614f424a847108e633d2681c41919f3003c0134cf58846004c02789670ea133ce2ef902499df0744676c4c30ad5339e0e8818699cb130c30b4cc58bda23fc48685df0b3d33065138cbf9d2a286a62bc50b13fd1dd63ba8ca118ad3296167861c9943005c00a8287015e05ea64ec0a501460a1c010817a98af14f462b8c9b8c961a1a63fc0e1023d317607c84e298af06fc29e849508e6108a62ac4690ce1314e0db81f4984f0bd43114775837e14f4238847302f209ec34387750ea2009c561c495009e259e17982aa8fff2afc561856115651dd661384948e9f192c3ba41bf82be14f4238847304de01d4245808b010a06fc3a7875111f6259c79b87fe92cf3cd44b347ff9e6a1ffa3cec8f31d2a23da3a8c27902ee02d23a7c7710e9e3cdc3ce41bf853e06fc3a885af02be09bc234879f11cf3cd44b748e3859a3f2c0e0801b01691e7e4718e9511cd1d46137846902f209ec01387a31d2a16bc3cf41bf853e16bc03a8751037d200e26f88018c5e0ca23a9cf35100d1d460af826f08d21d4479b8f3510063a54400475182be09bc234827902ee02d43a98f371d2a1d423a9cf370ea508261678602837f01d4296815f037e008400d817901ce05d40768fbb050e0b2c1048c5311a23ca43fa4c538d1a245c1ac8c54918b195c4614671922217b43168589071623121acc6570ca20d6446142098d0e19243198c7e837f0a740df8c5704121a0430f877d004e3f4c13b8651016a06dc62a86950ce2314c64e4c558d1a317462a42098d0e18cc31c86491f961df4013820904f6160463fc35918ba245c63ecde711853176289891698af0a741678c57036e003c7924c57859e3a34301868918a6147c64e47758ee63a543ba4c558cda245a0dfc1bf18a7102448241bf853a0a246d48d2f037e06dc0bd82790efa3c920dfcfcb1afa0acc0da811f19360f1c2af80c51b4e314c01381bf041236b467284ab1da9314e02e805f00c2054c6298c5519c906fe16780c5004e02d410481bf19ca314c6a68c559cd605445c4400185660002612c1c7025d03de2e980f68023031400840538172014a5fcc40720252fde02c8dae8dc30af475240db81b61b825f8c03320e12fb6228904e889f113c6124165835e05925e8c2c71f911cd6062873496cf14fc5b347d78a761f5a07dc0cf01f52e962a58ef4973f0724739473380ae1cca5cdc31107292e66086901c972f0b2c6f54b53812201245a94b9396a22dac0494b91808e08ca5b7c477099a0fbc2784b6d88ee00941fd8f5305092dae00b801916d30a04059847696cf05c42994b5f82e22d76298864507352d6e03780711e692d4e0228f6e96a302940538281004a11da5a7c4b7059e02d25a5c2810586099a5a4c58b0bd92d0e08784f08afb07cc2be4b4181e60cb24cac1ed203d1f5e0b884fe8f730c5c1a847b186fe37e23d7c37f0cf11cfe32f8ff88e6f190c2e547318c8a0d52396c311072d1c5e77f815c8dbf35946bc85e51a091b6e2058fc08d9f378c3fa46cb8a8213b2364c0d50af51ab62ef85d90bc629c234bc44b0e0115be2b78e128c030e6c14d8e188bff15bc5d0872d174515be82d8b4a816f00a405b455383f20af411c450181963c8227fc4cd0a61139e3238e7d0977165401344b98412388a05bc0b71dc110ce344837786ee19e2216c5451ec90cf619e89950a12269a19ec5050a1a266a11bc1c5078107fe2ff80b30c0103ee14e8eba81ef194c335409d860e18c203cc54b033d00460c28078801f017c02e8011001e2d4c5a8400f801e004402f844b08a2317204dc54709e1026626484dc80a700c483b4011801e2d246df9059013603ec216809d0892018402e8b6b1692003c6df9059013603ec216809d029e2d7c07d905908662d240078dbf013610b404e84ff0a3a156c2248c270a06017482b843109fa140427d80110132014c039856f1731014e06381a509360364029870d067a40ec0ff863081332d240078dbf20b2026c07d842d013a031c0d2844909360364029809900e612ec38681d9067e0f2204cc05d173500460078b4901b241642818dbf013603ec216809d089210cc28e801f0026146420f90570856031c0d2855b00a6026415882bf09721b6c378873303ae08dc00880f701ea0dcc3b444b9801e031c23c855b0892126c3938615098d10ce0078b491b7e416404d80fb085a02740a78b5f1692003c6df9059013603ec216809d09721ebc27e8501001e2d246df9059013603ec216809d0892140c25c87b10cd21ee204ec14f01b2018402e8053003e004c219806d00622e5c5b48b5d09420fac0d281850172027423c841f09ae146428d80fd0aa61b243688697046e1cca04ec03100da03640d280b9013a4152219c14f01b2018402e8b9716d22d745a084a107d6069427381250db61c5c21985b71741139e02e84fd173e33d42738c270add10b6056801f08ee416407d809b1b7e053c5a480d9001e018402e805308f2122c36586ad0d9e2da45ae81a5030a02e483a809d8d6e1ad436a842d024a027421586ee8d9f2d24018809b20b236fc0a780bd16be069425c90768d5b026c007805d0d59) (ReplayFast.packedGroup 6 0x2340b7816b0ce236bc1018277055602d421b80d501a63e7c5d284e90add19c62a384171e8d0d6626685470a62416c2398ca106b2105427880e11b5e1e0410685ac86b30d6426685470a62416c33847758a3613b2338c15f04de11a46e2435982ea11c426685470a62416c64e88e302be11cc13784690eea0d6433884150a3213aa1accca10b023a7c2a38469121a36bc07680e109da140c48b83590cd92436326826f041a080c7e98f5f0f3a2b0c4864775899a151c82b848b0a8e09bc2348495082a36fa0bac4cd0a8e14c482d8471193a1db43ba802102ea0a1c7658d048eeb151c32684cd0a62416c650815f08e609bc2348daf041a080c7e98f5f0ca2261434786890eea31524c2c5470c9a1a1a3bac9851d2a36a48018774a0bf145c2878a30a0bb145c6f3505b88e211cc0079054a0b3105482bc51b09d541560bc827b0a8e1d440138085082e1252828c1e71f3d413e166904783820efa812c0f31d313ede7db890ea01b14242898a2e9fbb0c1c1954fd78c921a2c3434fd584de3a527e7c68f0af13f2e2848a2e9f93141451f4fb98f222a3a7dbce9512053dae0ee80b49ecf091c2e44f5b83ca066a7a9c16d01fe0672793c26f08d236fa792c68f0c353c862008ba49deb0ff477a4ca5858632923d5c20d0f553bfe289850914613bd61f785a89dc312c43014ed58a1220a2752ce951085394e74a85ed108218947b34e498bba19ba6f8cc230cd536b60af8ce69a4b3f5c3f34cf783a20632643c26b053609a25e8c65f0b891f366908c870ac234921bec1e106fa0f822ffc2f50c4115be2b785fe8f9307442b347a389961f323d0c6890c451e463248f788f1f1a3c2bf42f78d220bdc31141bf87b206fa3c0c203045e36ba3b4c51309c50f6623984710a7a02341ec8769033a066c29884d50f020aac101804b1b5d1e063b680d503ba3b2a3b4c3d908e211cc0b7816b0ed11c5e38b815a8ed302343b482ab0eda0bcc765476d803a02ac14347698406088c6d746a18c923e1a1ecc08d0a7a11c4239817104f63dac0cd853101e603940e58131099218f432086451be20e5c1cf81bb07b21a84030806303d205041aa8e730b9e1db43b487a30f0233dc3d0476d8eda36b415582d7079a1e447cc878e8edb1dc47cc876c8d43009c5e8804b055506fe29e81bf0a6218dc31e864109aa0be435087c9144e11c41048e9f08e609bc23484370b9e28ac2f58d318be2288a3e4c47304de11a45138e130d1e1a247528e950f92286450388c78caa39223e4ce9513f91a860df82f91d3e14f429884d50c8218f431b84c908e211cc23487c91a621a841048ed504de171c74a8a7d14e617c42f546a18a7a11cc72988c71b5e080c2d6848b0d421a1a729c26f08d2384c74a86890d1e394c53f87cd1085394e4138a3f1ca628ba698ce9f08e211cc13784691dc2082456188c71b5e34c410185ac9a63100421b85cf1a62387c4774eef8caa23c2770c4731c2609bc2348ac31d4b231c67c82030b5a122c3504e898812387a3e4c1bf0a7a14c426489111d4a3a2434587c89d133a244884ed5918e1eac6d74eb985e20aaa752c53d1d3b18dc3434e8d89862a32744ca4914ca213c706c0f91f3136be14380ab004d331607c8fdc8f57080c2d542f98a7a14c426a86450c8218f431b84c908e609bc234827b072e1a1c70682f90d161eac23984690f92331401388c71b5e36a4743c5091e8136a674a8a7e8f9b03e47ad47c98f9203e442747c994923d6c54742f984f609e4238826f05f2082423984690f921eae5138cbf118e1eac01347c988e211cc23487cd1b52231c013806100c6173c2f6858b0f9136a674a8da91b5e3e6407c88429b5f3a5452047cd8f9a009c0458e87106a36bc07c80b5076e3f944a24e87909e03e428884de9cdb013c24a4e6b9f3224ee7f2893a9c4703e47f242f98d1211c4239853d05f211a40078027016a231c1db8e231d2a286c53f8a591fae254a711ce23144d394e28980f909bd388e5478a651fae2562706c53d0a6209ec26a864104de11cc234877d004e231c6dfc91115873a5448248c788321d4e11785ac837f09bc234815f037e1b244638ac311ce1d3c3a94ac384de2612463c46904de231a364c6c904f605e4238853d08e611a4561826f198b1f343ad87ab0e9f03e42f6862d06511b263a7868f0d912b0e3a88027010a2b0a364c27b02f214f4238847304de11a43be8751004e021424a8dbf0802013c3cf82ab0d9233142818d138c5613723a7c74f1a2611a4137815f1c1a384e29e86869c1b192c6e2c9851d2a3cd44bf4d138a7a11c4239826f08d21a1c689827b02f214f46e242f98142021417c80269a27192c68987cc8e9f057c13784690e9e231e488838b8bda18b41c588c69bd706dc05a474f8a7a11c4239826f08d205e413d86870e9e37163a88027010a15fc24a80d51b6936fe13d81790a7a009c20c84949b5f282c41a80f91b5d0be617c84951b6b013c1554daf92ce36b6108832c9b533a5452c4da39d2a17b450388310c5a360e07c832892f3176c52847759e6a25e20dfc1bf19ea1dd26b1c505148d34d607c832c9a6340344854d2f86ca0d3a68acd1509bd261679a89849a5b08942d74d2b9d2a26c2689ce950f89340e2048fc099eb33d4650853d092a14b42398d031a56344a350c6a10c3e3f0c2d546a18c32)) (q (ReplayFast.packedGroup 6 0x674205853101e6132427047519d2a17b42f588410b0a162c2f7853f02e2236c538473d8a46004c19e81bf172612e413788ff0e7a1d42652c0f31e951d463a88fec91ff1d5423488ff0fe21cf629f8171033a14c439e89b781e6132426f48ff8bd617b474a85ef0b0a1fb44e7853f02e2236e2e7863d0a61148e0098b69067a06fc137846911b6148c4db8e95135d148e00988db16d20cf45b5817d023e06fc137875508d223fc2918a5096d31a244928477004a2d46652828094a322c44f8829714ed249634487b68a4705f413784690a46249429c8da2924b03e413784690f223a5452b8b510d1e3a1468a452388d209bc74a80f903a22944342852316a224945a48d150a063a9c0c68077113d249674a8fe5124a17b418b86610b0a191a5a8c8a32056279a528c1d10ab611a41378e9501f205f45c98b510972294462987911756228c03b89e694a311a474a87550a6218f432083fb1b52294423b84b10b9d23fe7db829b1d2a17ac2f689cf0bde16145e84297842601dc14b48db80260cf40df8f2701f23d2c3a8c26f08d236fa39ec50308d23f3c3a8433d8042008c5b4429b90b623fc46d840b00ee121a0dfcb6b1dea11dc3d582068027004c0df829b067a1e44292839907360c5c39e82e985d20bdc1e0473d814602c423b801901221cf219ec013037e0cf4411833d05360bdc476899d1ac63eaa706c1d111ba0f3c18282d71c1a0c9a7d5cfab060a0c9c10882a305ae0f3c0e88a109f5723745084eff85ea0a8a510ceff1e95267e2898e4c9197174c814433d9442004c0df833d0e8220e219ec33d0e831a3c613433d8e82288417b88cb134e03e47a5833d133d1d0614d87411ac714e47298639072a0e7c6b14f5d9eba3d2a6b1c68f20b6072c2bf474185360bdc3a04a2185360bdc2ad87418e861d02174c0a501660ba423b82a70032024247bc2110b5d1d0e17a874291bb07441cd839502be0e7c79483cd00ea0b5c15347418536004c0df846911ba1d04529883513b623dc205890f81f220023a0c74114ae3eac4ee4741921e1fac3a08fec921f243c07c832d0652084418282a9073601d40af8f36921f23cc7d588d691bb004c0df88dd144229dc48789f1109a03e42058d6309c528862898a211fda1fc2510ccc51221237614d8013037e11a451088dd10823eac40a48dd91ba26bc7d5898e91bb074446e80f919ce06340af807507320a9c1cf8ffc91bb240c46e8fab8816121c7d58fc0a0b7188c7fec2d7079928862898013037e28846628fed8cda189c3378de309ba16744214fc98caa26827d5c21100ea0aa27a3c2f51c1b08441514a218a26237c482877711e10a6e14d8c268f6f12c430d429b802609ec3db89b90536192c729826f0d0637ec76b8a21144a282c50e85171c9928862348e0d16922882706c469169217b45048625200526e63448c268537309c00987b71c1a24440df884f0d061a443258e531e8e0a6c2d58641137214c27a3c64b1ca63d1c4dcc15f137203e46738a649e8f14c41fd88e308ed3b5e2c685ab0b5208bc1f7820708ed394e3478e3f8a721a1a706c7b704de11a42f685851a2d37ee26a81790a6137162348e94929b3f944a64cc18a12209a4e7c8ff169223f249dc5131069200640084e0905327c428989da8f6f09bc2348cc11e4e09bc00981bf08d21edc3c885391bf6140c7538a511d2a273c2058677106a141441446778a0603e46e286770cc224ea4e7c9cf0a0a276a528ca51169228ec2828a5294a329442828a389bf709bc6fd8e951c1a20a43bb88129c1b3a5407c88e713e537ee53c826f108636a607c8d148f6f3c9c1378013037e11a43db8e951b5236fc42689f1148e03e42058dc5899613826dfc5030ea236be34785390af136a674a884f01f23d2c4f888e78816138a3dbcf27002606fc23487b70d1e14e47ae88e701f2210467acf41104d239e7a58e47147d1ede3d1826f0f6e1d443ffcfc914ad1e8e53b8a3b0f4620f23dbc26f0f6e1e9452b8e0d147d1ede72988308f4b03e47a5479d83a212f42b5477789963fb23aac3f5095a11da3a8c5130a1228c474a8a2e837f14fc0b8853116ba13541fd827b08ee081c043810b0339004e29e81bf16be004a3a3c4b10c0d1d0e11282a28e831424412473b862e0edc1ca46c99d8e0f6410e82a2802706fc238853d16ba05dc17b86c900261cea39ec2f5054d004e29e8b5d002631fc3c88dfb0a3e3ff239dc1bf08e214f45ae817702f211cc1c546c98d1e1e3c2bc86870c7218cc1ca86c900be018405583c1029e0d52364cec705f20b5431043d99d8e009c04582a687173b1c15182a70116085c01342f99d8e3eac05a41bf87b206fc17c84690d9201bc137838b0e761ce4473438b80de0e2a39dc06f1e6a1d1a39cc06f00da3cda364c06f00da1ddc3aa8f370f490be639c86c905f11ce613d81bf00de01b4239853d05f205e43a0864b0d0e1d0c04580270e761cf479b87388e8733d417c474185f205e429e847108e609ec0df826f08d21d0401387510116125402782ab01aa1d0c67a86868e8701b43ff87b71b461e723a0c7411d2a1d0a682c36904c932860838026993b19a462ac6550cae24fa561c6611c7d26162a3841701161252486c0b10781238e258861e8f0313ac27683ef1dad0d662ef85a484ef151c266847308e214c482d876d06b2) (ReplayFast.packedGroup 6 0x11c4234862f0e761d467ea85228e773fb42848513104918be29e884302e2148c2988645201a0e5c1668281003a020c80b8ca503310ea648882ef031a14f4238846907522414317868f0af2140c2c28de70fcd18be2c485ed04de148c69287ea87530ea42c483170bda399413785ef0a461cec1ca8745076a02d417f861e87530c5c29e87ed0ee605c42918397059a0edc05a808381063d6a177c18d00260ea4177862f0ea203e44a6885b1fca21a23a8c7510d1e1f7440d885b842634d240dc7a311611f7634787a314ed1d4607c874f14c63e64523474f8d121e8a317c0f90a7a33147a585030a123f3c51842ef802606341d480f90c5e0bbc3a7906301f23f94436474f85de03e47f2895285df11a41778e9504de0cf407c853d10ca1d440af82131e6e3f0403a8e4e85df03e429e84710e9e1f7440d88ff07561e440af81770f86061c1778f2c90371e8c4d747dd81f21d3c18b84690fba0e7607c832d065218b42f6826f051e0a2c79b83c902be0e7c1ce47dd8f46228a3a7c68f0d12295c7cc8a3e8c5f004c1d480f90e9e0cb4194862f0c5213842ce866a8e9f004c0c683a90e9e03e429e8f5d10351d3e347881b01f2418c3a743a9875224421e6c1cb079d0ea61e687dd0751205e6f388be8fbb1a3c34487dc90230bfc76847dd922e1f6e47d851318f90f361e683a988d20ea23d1c66106d619e232dc2471d2d0f3634888d108d2241474a826f10ca057c18b826f072a0e7c347885f079a23ea2f3c5e120450f360e88f29051a0f322bec213064d0a5e32d8e90837f17bc2f3418d837e148c0c68823031a289c0c681bf002615f477a84771392221c03b84b11ed21edc4ce868f10ca0a5c508457d831a004c2be4677808e025a2bec46911da27244438a1b00ee084c73282990bde0a6e16b861e831b06fc2918755002606343fa857d10261f8433b883d1dea11dc258882905362114426865309620a6c42687b70d1e24ec33646778426102c33b884d0b4618ac2c384dd108a140c75346778b4618ac76a84dc8afb06fc291818d0eaa15f477a8477096220a414d88530f6e1a3c2f5c849133e20e22bec013037e148c0c687f508d217ac33b8469102e15f4421467788d21f743f18689067917ae29186770bd51da61098e708cef19dc2be8cc11fd919de408821320c63fb426d8fc08bd7148c3ee8fed0a260cf434787da8afb102c74a8487051e1b6a291c53f16bd06360df8013031a17ac2918ef508ee12c414d857d13e222c403b8f3702be219430d457d8afa1edc43289f302be01dc79b457d8f6e331434788988a47004c0c685eb08d219dc07c84690ed2148c4f189f10afa192418b8661124a11dc3cfc3fb206d1da643c88a108161384265888c8cef199c07c817d0cee1da403b848708161e8a3b4d06313c519de07c88791142102c2718509111917ae2f5885a831b06fc0098677031a3bd423b84b105361da44fc888311711da63cf8769110701dc79b815f0f6e21963418b5c905341343f8c5c9049e187a3b4c7b70d1e1da23cfc7b70d1e1d3e662889c831b19dc0df801303191496264815f0a61063607c874f031a14947a8839a831b1e7c07c846910521fc403b833d1e6e12140c6815f039614c42bf84c907f6137c23b8563124a295a414c0f90d1e1a443448b5d02be3cdc03b898f19ce27723cfc0f90f3e1a0c3a8479f88d20cf445247518d1e1a443448b5d113636b443a474f81f211a47f2874f0d0614941cd83170ea2418c4a9474f88d21d3c234879f01f21fc403b8487031a102c0e5857f1037331452c47f1a0c627a23cfc68f16ba057c79b807701f23314196821313ad1da666289de8e9f03e43a74751867a21923a7c8a510f6102c19e868f0ed2227233bc01310be17ae23488df0a4701dc20284868753241419ece650bde186a14dc6890c350a5e0af8f2882830cf45b58b9309722db40b8819b016602c423a82070a6206742cb820b0c7a04c40a081e706aa0f020dfc013067a06fc14d8297144e09bc23483a90d2219dc74a881a875309bc2348e951726206c4cb853f16da05c40cd80b303960f2c1cf8596852f0a6c009833d037e09bc2918297097209bc3aa84690751148e234801304de0cf40df829b0f3d0a5e44189c3052e28521d4ce95169217ac50985ef0b910a6e29186910cee0a6c009833d037e12e4137875507521fc43f0883d04260a4c39ec2d70c4519de29f858582e21a1c31b8530875309bc23483a90a7e3a921d4c6870c6e18cc31a853102e23a545a485eb1d3620ea14dc52300260cf40df8b6b172609bc0be811f07520a6c2c280f90d2211a452887510d42149447f857d081619dc271457d90f215f4494458584de11a43a7457d84263f7214dc46905361d5423485eb0bda3a542f78585139e2f4448143a98d2212e4137875508d21cf42be80f9172612e43aa84690ea20ea429c85251052102c7f288ff0ed2251247fc31707560e5a414c66710523d2a46dc6630f710ea61e283810d0e18dc5678ac915a62abc298805b094e01b40af8391030e2b347f281a901720af41d447519142278c03b8bc1155e1a1c0c684850a721584529457d81f209bc3488e950bda18ac26f85030a263f2c29c857c8e7b0a6c2f58e950bde17244e7452380260cf40df8b93097209bc3aa846916d2148c39e8751109a27c453b853f02e2)))) (q (q (ReplayFast.packedGroup 6 0x121e03b8407090d0ba6266853b0a62057c174418981ee29fa0c3c15f08d2217439e87f31206233c47c8fb703a2061c0c480f3051e13c42fbc4011f81179e03b8f2889cf0da443242979f820be419640f784ee004c14b84e70bce004c3eb84cd0a7614c4234800f0bee1c4474a80f70a0609bc2758401082e3f043c082110fbe0c741208595041d17de67a85030a2e3f3c41845e78bce26c443b85e10fcd179e266853b08d217dc835850309d610042f345f78a761cf4266853b0a62057c38280f309da140c2fb47058316339c1968329112a18b414785ec8bef19b44528a590c4a074479485ed051a0f3a273c0130fae09dc14b853b0e7a139c2fb87110a061c12388cde304261f922fbc71119e9139e13b829708d2004c266853b0a62057c39e84e70bee162480d89908bef26341c5887089cf004c23484e71cca17bc14d87050a0617da382c53b099a13ac7b883ef009a10822fbcde30426227214dc1d105360f3a273c4cd0a7614c40af846909ce275c1c5889489cf133429d853102be07447948ce7079e03cc27685031bc60a44452429780261f5c3fa82770026133429d853107020a5c468853b09ce1cf447d44e7899a14ec298815f1bf6193467380f309da13c42818401082e379c2f38773117a393418b84e711f90a5e0af860908d21cf41ec87451e52339c14b80f31cca3a5427684f116de0aec2818401092e232c7e085f70e0a3eca3a2c8c90716215239ec68f1e7d0f6642b88d7071701dc243818b05f3100407984f0852f236403b885884ef0a5c23880130a76133429881771bf61f5c13b83d9071611a43cb891f05f20c5c1da8394871714ec326847108e6394c266853102ee37ec3eb873d1c1a1d6c1c5473d88d21ef439e8a5887b311c423983d90ec60e2a1ecc47108e60f643a2838a87b319342388e5308d20f643b888f30e7b3b1c19e8e6487b311c4239877d07b20c7446e4297802614ec3268e53099a14c40af87d7052e26f429d84cd14d6214c174cce701e613b42819065097a27e214bc29700261cf41748469123f247c695830704de3d1c19342e98eaa004c29d864d1ca6133429881770fae11a449d8e651d2a03dc2f7826f05d20e5431f8643128a171452f49459c1a1ff46f3850d105d24ee4a98fe51276379a39ec4690eaa1cf44d88e651d2a17bc1378f471fbe174c7b389b48e7b14ec3268e53099a14c40af8dfb0fae1cf2273c66309cd24ee07987c58a0613b239ec31708d21cf474a826f072a0e7c1e482d705460a9c1088b53065a029c0798b6e8e7b193418b84690f8a29644218e0d19ce3ca40e8826f01e601d41e7873d09e20b5c3318db509cd0a5e00987d70c9a394c14b49298a761334027804b09e10a5e3aa8469122e23443fa890511f6399474a85ef04de237431f8643062e171446182971215249650d87e7110d236e203859e917f152c72846ef80b21bba450c1e7033d22360f4901e884f109c19348838812137243cc7e30fce2102434c04f0845219612388da9037084c6f147ed8a1228da3f3c2131fbd1cf674a8b4914e51cee31986350b890ea62f58746837f150c2bc418d8c7e190c2e240998a1e19b2009c18d002602640df83a90496208a1d4c099144e11a404c81bf1046148c1378cbe867b17bc30f41bf831a14f423883a90132063429e833d0c9617340098dfb0e7a26740df873b141506fe23487e70fda11cc00787eb04221a243ee832705ae18b40df861c8fdb1cec43e47e791c21cee0e886890e751cf60c6853d067a192c2e68099133a026400984690fce1cf23eec3cf0fba0a623f5c5af0b5610647a747e7944e221c5088a2d03a2145c8018625079e17b41458de28e7b0264476433d81321cf43478469144e0cf450d473d813211a439e47dd830a0cb23edc2fd07bd1d5e3488e548e7b289c50d8a111cca17bc7b4861f133a0b5c367c1d1079d02660c6853d08e202641d4c68f0f1e1cf40f183a88bd73aa431143a98c46186c16482ef801e02d204cc3a900260634177824b01321b3c2f547519d56188a367c82f0e9e387c3fe840111ee39c22f5c013031a0bbc12580991072214c28885eb209a084436743a980260634177824b01321fd2125c53d08e205c429185310c82191470c83970b5a0b3424582810336020c00e90168133063429e80990f1e1a3c2bc81cb0a060ea40c6853d013211c4347878f049615e239ec0d50c4518be18b85258cc60d52125c5030efa14740a781f10272078c48b80b51bce3934461890b062e198c1258354873b08442d54099831a14f4177864b0b9a026407c839d13523e644d0439d8132004c0c6853d08d203e42928a65113a3f944a483170739149628881d1075303e40c3852509bd02660c6853d01321e4448b4099813203e428a8f4a81330bbc32588fb0a261f6c18b8e4d1216163433185a90c8e100404c42ef8752063429e8fb907520bbc0c6853d002611a4317875108d21fd43f28213067a14f423884690d121d5c74a8e6504de17bc4328e711f8205dc3fd8401062e0e541da861f1d921252317c79114fd0ea6177818d0a7a11c400983a90c5e1cf434785790b0a140c7f6473d8a7a1cf40b885230a6219141cb82cd050200740419017033203cc510473d906a144c7f6462f87520bbc0c6853d002611a4317868f0af2140c2c2833d19e91cee39e83ce8c5f) (q (ReplayFast.packedGroup 6 0x10f24e7c40b2045272642f853487a714fc1e98686935708a41b98e0a934b0c444cfc3731f1926361b88f8c929b08a42d64855804e215405583c11735251e024819c890b137c2428566928b0e6c7bf83968c2b0b7430a493b8be2297a496c3c10b2d24a62578476917b101470f40ad815a05c445e853f0fae403c7b185349183379c460491f8482172a47cc37902b923ce0cc819d019a024a456c5db1159238600b8025083d237e021826691bb178c51546278cda189c26e48d98c9616347d748d7845616ba468c40513bd232e28b8a08919314444a348bd8c861644382487390e623e428888ea90e7145c28a88e08497145449640ad8a96092c0b8872b0ab2225420c84710e1e13540568411004e1914439489588e2123a125c24b16cd216642c85110a2e2252458cdc9195615846e748af90960e5244cc01d041e09f405a4859915e145444c485590b22152457c9fb0a1e283a450c4370b9122662838a34912b142c50146538cae194c4ab48798a92043c71a8e7b033921ce3d5839a90e3162c2f885e890bf12bc2ac45c58b961714122860290b302ac140485790960e5a42ac84b004e213e0b6870490970c7418f8026908f195432b893681fb03f473481d68faf152426687d702e220f629a84af106b1cac2ac483180ae39d23f0c10f11411f7e33182470b1a171a3eec50309e51e065358a370133195404c465b8cc6196a3bec5cb0b8e1cf625a84368e5702bc0e485968a47105480a44db85ba1f72242c0f3039606621c5c4db0cdd05d61c5854b14ca05d451381710a4611c42988645072e1c14166801d0106405c05a8199076e03cc735438b8a7e05042914359898201dc24242778b1a16b20bac7d70a761334298815f002609dc1c5873d0e56100429d864d0efa0d647c3817486b32a2c458835914ed1df63f0884b06b220f239ec38b04ee004c530889914c6294c2ef877d0802374a1c5c27700261f5c29d84cd0a620e2c3958401082a27cc459884f1d1a3e8a395c53b099a09dc275851b151d0f66148832c8717057c29d84cd08d2298c82c838a84ef004c29d84cd07b209dc200839d14f2374c45943d980261f5c29d84cd0a62057c23483d907161cf420087810e5627ca3c0c9ef115e1fec425473d8a76133413b43d98a76133420a827686b3084c1ac439d8bc6178453a40f58caa19aa009c0130a761cf407a429b8a363e4207ac0f5002614ec3c84175853614ec26689ab02ea21cc109832b0c5a168c28d8f548537339c0bac0f30a363dc207ac01302ea03d448880f500261f5c1ce853b1bf60a6c3ef438b93b620d41c58898853714ec3c083ef083611dc0078027014e2d4c1ec8781001e0fbc20d80270b221334326831d0c8e1944200829b13e2213453187fb11610a6e801829a8ff712f47d1429b934a0a6c41a47819dea11dc0568781125216ba3fac4150b510e7607a8013099a14ec3eb853108e211cc6fd839d0fbf29945478a790bc2145c337439d899a14ec0078415073a40542788495008a023c05280cf0f2f181c30f47818e22009a07ac0130a7619347bc80f48efb133429d90568ee7095c2e447718cc616543234763842622e23adc045019e023a3a2c54916851c4e25c83948b9b190431e85cc8e2316442d44705873638541cb46c99bce254a2b2c4bd0ac91aee08787128bcf194c32a8a448b9b09242e742f98a0619a213bc4eb09e2140c079827685d3117c22c844d1b3d064e2878a2e830f0cac17c85a281eb03d400981758a7619342e640f58026133429d853102be37ec3eb80f502ea064c39e82e910a629ac0c389bc85d327e453588b9137a179c42941938026133429d853108e211cc0ba80f51bf6064c007839c83271f5c4de88530a76105426684f1032603cc298815f19ce29aa0c4c591043616aa0bac0f5002606240ba8415202a133429d82e909d50e760bb90550d9105d600984cd0a76105427880f309d6140c0ba8277984619b20bac013082a4054266853b09e203cc27585030fae14c40af8175032609dc6738e4d0fdd09de72688f483271e3c0c98dfc82eb004c266853b0fae14c4238847302ee37ec0ba800f0d91062607a81890026133429d87d71bf61d5413b8ef508ee12c4414839d0cda194c424427780261f5c3fa41898026133429d8dfb0a621cf43aa80f502be09dc14d81891dea11dc258882905d23dc4079818b132201dc43b41898a7613340c482e909d63dc420d83ef01e611dc0c5820700ea0f6610e83d885d326d43298f3c85371d5429d84cd1dea11dc258882905360ba41cec50309d63dc420d80f3040e0cb42c8839c87b309ec15442e98cda194c52f42778026133429d8dfb0a621cf407a815f11a211a413b83d91e52237c03b885e84ef061c47d4189a09a087476b418799ce03cc2788b6f08360fbc10380f78b2208742d540f580261f5c13b84cd0a7614c407b818708d2062417480f50fc6084c43c8e650baa17bc4238e710ff6091c14bce090b9103d64de84690a761334298873d08f2057c1c080f51136084c29d84cd052d03d67328e9505763ca467380f301ea13b42788503080241947e080bd04263ecc35d807c85d3062400987d704ee133429d853101ee061c17488150fc6121e10984071f810ba60c4827701ee11a4174898f090e21d2174c0130a761cf40c4827701ee11a4174889b13ba) (ReplayFast.packedGroup 6 0xfb45664b49899a25625a1c35501d6191a5a0ca8f04e22622569c44908c62dd2567c5ab0c860cc2456c8ad117104160828026959b0c4c18a80268ca7194c3364a8586322a1249ec061015624f2564c89b0a222212557c4cd14e92a1618d8026870734646cc8383190529d629f853502d61564538c4b70c3d27fe1a88355038a0efa3d5c55902d607740cc42cf859e1eac14349f78a923794013810709d926de4c48f35122d264e0468fea816f2de405b8be09267043419c48c9919224ca072c4bd13ed038e07180e50c8d26362a4906d09d925760f28f6a92b314fc29747b9897a1ee249ec05f01520efc1a7492d89aa14c2492c5e70cd51ee620285111b4d05d61d68f00815b011c049401d803a140c3dc801d0a0602b40ba48c1916e2a3a449c8870a12224a0efc0f5140902b618b817107361c140ef827d015905d600e850302e922de28a850f13fd1cae287899282eb020c2a2817103be251449680ab02e9077e041872b03be15ea3dcc083003f15143498e28803b1ee4041801f003a19bc00e85dd136e19b23b1c66d0cae25722e9c5d30bba241a2fbc1710a69007e0f480830d1e15142c1401d890a2a3c00e8485003e1ee40418545122e1d8c2fb801f090a245c3b18b409167183c354428185020b3c161861e9133029405183c090d7123c049481b847e0d523dcc0830a32007238ec3ed0871007e00e831102360ccc1b7801e8aef1754542401f8622007408d833306ba1ee438e80830622046c19b8e1902d215142bb801f033e011c10c8093014a0f041408b9a8e3b0c4408d83371c32020c0b483330e3a22cc36547b981060f4e32685450d0d007e188811b066e38640b483330e3a020c2a287b91036007c1e9481b84322264186401d803a206c04181ed1275206e00e881b127a249240dc0830d2607b44c6414186de3d3200ec01d0282020c2a286391ec9050600e8317062224940a0881b1bce392443541419c92230200ec8b701061a3c0b8801d02820e6c4ac894494431a3c2a28a0f8c9e1a1a4cfc2c7078122de492899f116e392449246258c4a19a245bc915103622da4fdc30d066126de32a8a4c927b19b433786550cae177449e41758c8a05c40ba49a5916a084c4894777948e1ddc4f8498d875640b20a0c0830a8a05c4382801711e60e6c25c8025028207a42aa858308ee04d40a485350c7a0d524acc0830a8a02c42ab8b6d16cd249624289248b0b05a4395401d81061a3c0b88585003a1c12492ca4f145a220e26588828b0b15140b88585072e0e6c71385550aae3eea242c0830a8a3f5a056c08302e21c14713801d016a11c42aa8b66813b162404e4083810602b42428a589187162c2f44485890a020c05681cf918e2902041c8c30106073c51b86550bc219aa25dc593097517de2fb84f28107020c0e78a6a923f165448f48b3899e0f4a44ccde5112b103c27848558e4e1bc2389c36307561c4a41ec3630fb71a443ed47d7873e196a0e7c7d7039d1ea6109850d865a0c9c079862d144213c2242c7d711290f4e10c822706ba2152186c219044e009a0e7c50d090a073c0b888ff072e0e6c70c830d116625643b48910861b20f431b817111fe225428983d30f521f9c18647a99bce21b21e9c17111fe22542ee83d3122a25743b488b687a712e417e83d304c914364c681ce890b073c44a80ad110e289c4c688ed124a1da42e98935134a288a206c3c105b30b5416885c883a7143450241cf912a05c470c81cf0a26074c16c88b31132206c48842d9912a073c2898171073609bc29f8e9508d214d45b384c90a9a12120e9c171072e14fc4a2872b03763d5c4db8198839f05c41cd826f072e0e7c70c899d0f5a221c3d48a27081a24d444c88ed0426375c3f38e9507960f242e981d3039e0b647f189f2881b289c0b8839b04de14fc19d840d1289225604180ad112a29fa4d2c3ab06ca198c389493b86f23d3244ac0831172020c5478083112a269448b82131a05230e322883c91330d747054895810628b2427cf4112711c6638c86b28c4b18942d047b9822e1dee1138336894b0ad472e4175894a14d2041c08302ea02b452c408382ea020c5324713862e1c4c3dc471d8042213a03cc08900f1129629f817108e627ec42540838a7e19247c3853f02e205d441e88950c8219143c8839707361c1470c826f09720b3404184a5125a22642388b67096e12cc2e689f30d3b24ec53444a582e220f4322839b04de14fc206c72b141d0c3618688c28807057c0cc430d91e2197448885890efe1dec0b8883d09921914266839b0e0a23b413781f70a0a137474a86310816100c206830d13e61a74252871d08d505d60ba883d0c7a3fe2531c31f0e092986282877694a313042b54a218802168a3bac10f0ee9280e2b08d4082eb05d444ac53f02e220f431e86450e0a0e6c00b84b911e605043958559128a029c1b6809306aa04c40cd48359fa21c120bac53f02e202b441a8645099a134c3828017084605d439588950ab105d60b888350c8a1c14266853f1c76020c1cb839b04de007426480ad0a6611c480b819901e605d45108a030a22286a510c53f02e2283e6e285329407137c50d417582ea24420a0c53f02e20504299483d8a7e05c441e8f5693f7042c044819c906b05c43878f5708e220d24f9c5890bd127be2828e1c93b717547cb49d79e22))) (q (q (ReplayFast.packedGroup 6 0x192c3268eb09e4f192c324864d1432177c51448f983ce23e278bc2111d153c367868649149d3c3628a864d140917ae2f5861a9e03033c0cf409f8192027a77accdb18920cfc6a24ed78c9a3c5a071c0e3004d3b5610990189da309ec1cd4eb38a8e105427545eb896e17aa692c1c31a4930d60d581a3035e30d21abc3c705660d5a170c2e11d653b26326853b0d0d3aa628c84f281fb03640d280fc927b00f449e4ea5809a13aa632c4b71d492f367548c6517993ad62a484f09d570d747844ea9830a2f32753cd3d0b6e333211ec2bd04792f3e147847f10f52b661b18ab3848e0992558cab315b206145584ab3830605fc5594bcd979e05fc5e64c6583063192752c2d50c053a6e168826685c700a417141db85c6076a170ceb505c130be0d38c2e9d2315047484e93838605ea735c04f004e104c7354e918a32160a5e5c07100de2f2a04fc2b5013d3a360128023064239f272fc071055e0a2c72f45f9895617e2742c115067139d60f3893a9cd7013c1194e698bf6171a72ac3751ca708a45674e518c8616aa724c3731c91393e566802702020cca726c245078518962ee86249c9308a40c48df30b560cd41f9804d0202009a6d1c64f1b4538ee0a6826c9c6b07841d983dc9c5b08d41324e2985fa1a44749435b86b63912706c35b1e11381e0278ca48f571a0c08787aa9ba7017c42b80e7004d36fe2dc85b51ab906560ca868685970b2c05a44ff8a7613fa67ac05f00ba33d26d6ccd7067e350a691c369069d34562a48f3899eb079c0878152984711146d54bf186f2056a5f0c6430c760d5237dcf810b59154e0fc86fb0aa50df6346837c802300c400845f78a7e17da3bac5490ee92656349899496d702ec5f8492d8a7e24b25a4c53b1ef92abe330868b06da3fca386c0570e1927fe3498f9a824b069409249f7808238f21ecc3d9079d235e5668f8e8f1f08948264751809a107a3a3c12f062a0cca35dc2790731181e28c86ca8bd70b247e342ff8ea2186a167c58d1fd104a605780b10c05006e00d80b784520dcc567401b8036152c1678129001e02da094c68f0bd6186c80a8747091d02de00d854b059e02ac0c48411004e1a3c31182ff0bd6186c0f480ff0f1e381c25b8167025202dc303904d0b1a093c3be444f889e4122167c01b0a960b3c20a86ba859f003c00d80ab03120b3c2d486410c86163c013854b01fe24b40b780f10a6a04a42388558919304ac1aa441985da17f430f42cf803602ac0c48411004e03fc2a584d502de1c3c7bb819c816f18f431f80f08157106446b401b8312192c05b822505ea1d0c82685af0b560aac321863b0b1e012478680ab00362324167861e936f16344c6c663048e1df249ec0cb012522b62c784130b5122860a6819e8b4f293c2838a2c852f02ec00042058b5e16ac2c7841e816f0a5c76f8205016e405420988290312169c328c00f13ed169e05b8205202a104c4148297031213942d385fb19ea2abc5b545a7852e187a102c1890c9602dc2a4800f105237942d385af0b5213c4321863b020e08122d3c0b7001e20a420989f7052e02dc2098dbf0c9615244148be10a06139427488f3033e057c0a6898d04d609b403085a71a46194433688ac9053106c46b4297927a41341279015016e104c2a4864b0d0e186441488a1052e12cc5a4493d9b7e0bf41768c23127a16bc2d4824f04b627fa49ecc231b7e02dc20d84131a2a0bf41b4893d150a26dc2c8821b047e083a4dbc41b082626da611c0b70a921aec32580b7184608ac10d800f0826169c3328d2390f2009c6f28e2c98470bb42d58591049a190417f85af1cf602dc2a4810f09da26340cf814d04d12f866958092816f02dc46b85a90b1e1c4453a4b799f4e054a53ac00f136f308c01348ad940626da0a7c149028e09aa05bc0b70c9610b205bc14f11c602dc695814f11c602dc6df8e7b14ea086c6d6836910b2147c69188ad1ae129d632585ab0c8618ec786804306d209b205bc14f1b7e0bfc73d8d15016d238e826858d048e37f41158ee6816f2f840be864b0b56190c31d8f0d008602da0a7cf63029e2de42d3900f14ea238a5bcc64b209a16ac321863b0b223c340218267049a0b4c30f4b418d22188a0a7c14f042208ac12e825b1ba6107c1f6851f1ae235642288b78829f14fc17f8e7b05da3d8c325904d0b56190c31d858f0b223c341268043009a09a40cf814f0ade3dec5a0895897c308ac12e8be09bfb198c2e54be1883e0fb428f856e816f147c1b4885917c202dc680828f196d374e4398e71049536fe3258b69885a020a464c84b16d1092e12588c896d315246f28b69004d27fe321863b13fd20a630c88288f9b1f344de4db58376065a6d6cfc31a2136a60dd89449b470c3c7d84d9f860a0cca395c5150e55358e2ed890a9a473404691828d17c134ae372861e9a4b07241cb48e39ec625644718cf4925b05bc4964d1585860a0a67acef508ed09fe161827e9983013c2d44cbf84060a12655c31106650a4e1388292994b0fbc013412581b20492125c517049531f616a8606968312cc21e4a03968222e23e6c9890742257a3cbc7cd078e280a055c207004e02ac3cb47038e06187a611c53f09aa05bc5b58b6d925214d25b5c53f12b214c423b816f040d05ae0b5853096d327dc0838b5f82da03c409c819896bb198c542864696a7) (ReplayFast.packedGroup 6 0x3eae1a58bc49b7f35e46df8cda9f3723c428488ec9eff372c3068d329ed70eec4258944915722ac45a85d1114506e60dc812e9d9b00ac05f8ecc9ebf01c415786c09eb3359c6c7cd8f1ab13d5e34785430c46124c0678eba9e77191426784d1061a3cea626c4f509ee31327a1c63f0c86171a75dc4931d76123a73cc519204a1b2a737c39f1c650a9607982a500ea062a5b5cb6b1cde39e2405c5771ae1088e10b8223004d1ff63fe880a823f386c08f4f2d8bc2210a61bcc49186e167461e438787420e1a3fec3a10ff90c0620284bd0a22138c2b58185091105ee49f830102f50ae615e82b919913ade31f86390c8a3ada78cc0e91c213af6321863f0c8a3f4c74f8ebd0b8d3a4e74985348cbb19744af4f15886e38242598de89e0f040c08980269ccf11247e14e5f88e63e6a14bc1ad052d11b623d846c8b3318d42cc48958a8e225272dc5391efd38f61b98faa9c6b12c410442cb80c20b2a70ac3651c6937a629d8f42979701b45e5479783961e5a4fbc05d13ed2d0e18d8b4293ff14644ff46cd87da0fdc27842739c12124a06dc2730d9a036a37bc04b1c79003636a86f7001a3c626dac04907de122c2104d8f889235c2650c3d70d0d1cc631e8730836b06d47f045998c76190c2cc41bf8d1e06fa338c415115a16a432085911d6a19c46504d2f8d1619e268ac5191a2932ce25b8602880703cc2014cb19c12123a657c58d1ebd31f628e837f0cfd238e471901498132f146ee8394980b2a2454885f1151d0d7e1af8e4f0222391214cc077053117ae2f586229807151c2754c0186423c425e2c2d104992f0e0e083c08cf70cc431f867a96a724f40a941ef83de2d4a316c62d0b412d8e6578cb3067e30da4e2c409080e27125a9c2fb07c918660d281d68bff186434340638d1217fa01ac06316a500a60148033006a2d8a5e0cf11086d2efe010802511c21fac2114bbd809a3be243dcbbb10f60a441468cb09777120423f8d8e90db30246008c03180a0a2c4364045833601140cc40478096011c0ce469b80e61a6a5d9cbb31a5d05861b98541022a13b432284cf09a20582172c2e518fa0e52356c04501210d861b08e448b333c4421c45778d5a15dc2f085db14dd15de356857714f505ae2ab816a8aef16643568576977300941424bb79e8a16b25dac68f1bd12ebe267898c8137105c04d4bad861e0d7c08883349757012c0208158975308847554b3b8c7a19141a949b58d263d6242fc5d10c251c8625986d68dcf3c540cb46e39eae17dc692885e8daf07242ac422d845a047419b46b98d06123a0fec0c503f9154e6168181178d0d5e0c28356847b036419f855282c70cfc39986d70479001624e80bd08fa058c37386e30e421ae4235800500f5260e341819e8f6b07046da4735818e3c1a362c04919491a962458e7a84770c4419b400980122f0a05ac063016900260048e15167507f615a86c0801307f45df8baf13062f0c0048449177500265d48bab034a0ac402c8bc30c22396c4da8bbd0d8a1a9439a8bb7176a002412f8bc504762eb2093c7b5024d2ec607680ef0b992ebe5d88bae82cb0e040b2477188ee14f429845cd8b7a170c3234319863217343b8443d893e0b04360423b97522eac25a823b0b6210f41f68bb884770ac406281f90476399c72f8bc1093a40e44dac0731369397e7798bb9977211545e14ba7878e397a4c1c983174d3ade7e982869cb703140608bab17522cea70ac463177d38460e2812e88db12641f4846c9767095c1ee4bb184b22ed211cce7d1f69003600682389753052c5da41fd976609845da40098c1a16d40fe807100de00245d88ba91c220e441668eb683fb0ac402c8e5b1cba07dc0fe82891c2a2ec25dec499136b38245de498382762ed24bfc2f51ed5254e5e68fe690ef26d44c183a112ad21be4a989b1074225fa436c87710da0e8443748099336202407c88ce82d714fc0b54b298a96123a212c0490c961934212411f809a047a212c3ef08492bde2ad851e8dc307e43704af395e616d42db8b2895e72bdc2d98af292ef012479649418bae11242318aa491770e6c0e0839483c7078c2bd48639176218c109894092df101c7d1493f81da05ea383c93512de0e844ce46f592ee24fc1d089a08d671a243d84161861a0cd206ec0dd0d6e1acc35c86d50dba1a9c37a870702c13f0e225843f171936de22a8db69f73005c01284229e37379c22f8fa282bb0bf4136415582ba3c6c0aa4fb7848e09aa7b0c35f1ec13ece1d083848b17162c2f882710bd11c0622887008d37128434d4fb187ba04dc1a747378c7e1cda7d7c2470b96190c1a8400183020002190c02500460c82682c24705ea34127d5c22112651db615482ab0eda3b2a7cdc02309a61c3c749ce930a5d3e5e0f3810f1f3d3e1e7c0827b115d3e06013817910ad3dfe23885550a5d1d4e20d87529efb0aa406780909ef3164410e8f5e9ed708841514f698352019a2ebcaab0bae2cba7aac44b08ae3d527b3c6810c453d567aa8b268baf112c59345d38ba623f42eb89009ebb030c0608b049eb73b042e3462d8c5a0c9a7aacb21009e3cb2212c48b08493d4632586490c9e240c07c88408af31a1434085789e9f07cc49d4f4786d22c527a0c6490c9a216279fc64f0c921934439864b1592084c3ffc7ff1431281e28a8517140d3ce60218eb09e5b)) (q (ReplayFast.packedGroup 6 0x2d760078c4096af003c5e3435f801e0d7a37bc00f0ded2d4e0078f3a8447003c1114b47801e3c1a59fc00f1ed517ae00785ea8ce3003c3384811801e20420b0c00f02c12c7e0078bb695b7003c5df4acd801e40ba25dc00f09751b1600786c48473003c11c4ac1801e381a545c00f1f0d2a160078b5c93f7003c7c049f7801e3d124c3c00f1da525760078e6a915f003c4574947801e392246bc00f11ad24ee0078e4e9273003c4ae4923801e32920bac00f02e922260078acc90f7003c542430d801e0c32425c00f1095215e00788568fd7003c3f5486d801e405a430c00f1d95211e0078fba9083003c76341eb801e07aa409c00f1c09203e0078de48ffb193c5da47fb86220dcc7c547f781f2391a3edc64f061e2f023e1c15f04de3cd23dec2130c591ece04682a88f073d24335472982021a5e00789fa820b003c08b81048b870dc43498fee8b7b1a4c740459796b22dec2b08b768af3191436545518a763dba27ccd9d19c616dc6c644a589f2314217cc08d055504860868caa81b736b462240d782363ad43228332815317c430940a189fa3182030c4f9189d017e0268946807f0de432684d71f123cc425282271c8a4014322863f0c860c5410885030a32146c01f830d13ee3c5402f8061014202a467a87bd02a6023c78f81cb01ae04843e187b30ad6159c2d2843f08ae15445ab8b4701b62cfa090c06101ae19a432a86570f05035e13585cb05fa15da01fc4a50a360de472280d705f200fc2cb8121035f178c2f08a7c82430be41bc80d71c8a129428d85191f12191444a803f0b2e3cc41139005024206bc2de85df13ea101c2bc45bd8bbe299a2cbc4a506f2391471782fd1e9a1f6c0f0814d1c9a09aa2bcc51b097a22e47d18852835f0de480284a50a363cc41138f890c8a22540908519035d0be61bc90051e62089c7c48645112a0484252851b0a320be42bc81af94ae279c45188410ff610040d74579894a146c7988f890c8a22541088e7f13f10be6798822706f240147c48645112a048425285191c8a0be432a8657108e24e449188610fee12f44b742f985f212920f7c37903dd00fe2bb803f05fa24ec0a6826a8aa7060c5d08c231b71129608a8f70873b143c44442cd859a3ada14bc2d5078506be29d84f083071a5c7338b94824304541b88e450a9223cc0f3819f1f4e2d4a06bc3131f1101766ce8d910bca343201fc24d05a60b1430f40279aba001e6b5844b16f9000612c85c11b6e094c02e806904ae090400080271c1210dc24b84b3007e193432486810d0a123c280893d02fa2234151851f1d3e05b4003403f886e12cc24b85c104ae382402e80690482000401382590b7a170c6db803f1762060c090817d000e053478a851f0cf202ee3418198800f009c06b8e01017621640038d4f08aa359a0d1c60b0c2234e2003cdb11a6e320c6e48dd11b9e371c06482b5035e11ec003412180ba009c2de85c302420c7c6204183985a060678785008243094c73b8e9f054500e62ef89868003000421b4005873a29dc2ef8a8a80030904122824704ae01a412c85c11b6e094c02e84b3040e00040a68e01017600145d8857910b22c4a002c14d027e04dc25984970072001205dcde50aa500e60a68e01027e12b4058805d10b207cc0f483c110ae00e422c8be2807331dc01c8bdb03061ff469d40399842117c60f40059a9e00145fa845517f500160028c8308aa3202002c039000a1154614403980da316c6998dc91b96330c7bf8057035602ec14884a4800b00e422a8dce800309040348207096602c412382591b6e0004099813d20663e9c0748e010af613bc2e6885915a22ccc58f8ac1165a00e456d40019b6e12b42488257048201a410384b30162091412382590b7a170c129805d000a051c01f8f0701c238042bd8cad1bd221641e084b9160e2b7c58f8ac116022b6c615800110f50016120820701ae12b42e084b3016209141238f15052e1a044c18bb1055612e45f1818109223b745e6859703461ca409080048e53115463b459799fe353465a8bcf1ac1001600284551a95001623e80050e52204a0c0c00917fe305c60c8c07182a30d40c08004852f17040ab85c30cf2147c446857f0d0a0aac1f28bb109720f042cb8be3101e00244368bff1822303c6068181052d203e2488edd179a203c3fe8bbb1a752f8e65c8d791a4e2f8c6b58d65056a3ea27dac64d10b22cd204fc49f013d3b765ef845517b5373628f88591ae132b634083e48ac732b42b18dcc9bd3094c12b82aa9b6f1c7402183ed04a63c546d1d04d0845365e2218db69b1336c46dd843f1b910d261a48c4099130324644483180de20c2644c0c71911000605c8000995315042794c699bca13c227cc4f909fa13dc6c344f99b1213e46cb45539e0e13ba1afc55306bd31063238bc789aa2f1a616c1e90a8a06625e3c4d3004d154e1fd8da2834730c46168c41178e311c2a981a30009048609081a5186a06cc634480f901a2054743880e98cf06ec0fa4c3386e20f72525c48d1d8928065008a6714961414514470b867e3b74159800d0e1530be05380a30ab130ae61581ab034a06c46334c2b9856068c0d68c32985730bc615493f83820e3c49f4937938210244f04807928610c449b47fd8ffa201a2afc0131bd1038e2af8ca90aba22c201fc05d007e038a2afc55f1161) (ReplayFast.packedGroup 6 0x99c5a08151029623340e88ca289a30d042ed800f09a224c482e8a0889a30d0400785db0a2a13422f5c6270682003c2f085e30bb61e94281851508b2145c50988811262287c504864b0bd62da44e08f1b10391e962ed8341001e205c1a087a50bc6003c2ed8de712a91e962ed85e10682003c41d868f0f4a151464d882a89a3379c2684893880a24da41dc5db0c4e0d04007883b1bce24c241dcde701061342313c83b0682003c2f185db0c4e140c28a845908be2394440896b1262287c50e85eb13823e8c40e88931cea26623d2c3411bce176c00787a491270c1c7d9483b8682176c46586278bb60d04007883b102e176c1a0800f1bce24c46f18627111f084420085ae9077176c2f0800f1057379c4a547a5926213463d287f88837176c2f0883b142625e466288fc8763057c0c543418bc2178c20d834111ba143c3c78a3c8683224c20d85e30bc20d0446e850f147a0ec420d83410bc2178c46e850f147a148c22f845913a2223c7d1882a8763345445684d10761224e20d85e3112623762f1841b001e1d8a449c50f0a2e28ca413c2291d09106e20d874108361e3c0c947018e022fb45c38455171d20965698b7708a2355a20dc341104a209c80a841b02ab22b40c48154904b209c1a0858d0fea303428b850f0cce4054200801b001e0e746ec88251e36272a427c1c30ab1064e0c98818904f0d0440c882707a6064a413c5e11032117c28784590a06064c44585eb0bc227347d188269033379c2f0800f109d0d061a08c1511b90d064c3878f0682140c3338987182a4054200801b10b217ac287889308be20647d189be8683261c8268229130e413460a8211068110365cd8e190382103260ac515130e40542008626930f261c60649fd8a1e14544fe4c0d801e2efa4f2c40513c92eb60a1814907c12a160538302936f0b2413248818bb62202471c939033d1cae2c6903d07da1df21a1c26d0686099a020c8110c45003e2f185db001e2a1c00780410cc6091c3ef903d1f5a04a425a82ef05921caa470c545204d1d465ab852e8e57198c123903d0b1a0da446482650d970bfc1f685a8879b08a475543b1a09a0bfe0c4822b19f105564078154825714e40954155968e181a095c5570afd047e00a841b02562382007c041001e047c45688290312203c4db85e7168e3cf4365412b915a192c2d486410c760ec208fc00f0d1e309c020800f0cce006c3a883a9023e0844095815505fe358c69a85db14450bfe2ed85151039055602087511819047e007868f0c460104007866700361d441d4812b1e9e0b5c333801b0d1e0bfc05885af040a010c08f8e1b181a140c39583cd02a91d4633190150b1a091c47184110ef90ece76280cf1a550d066f188ec866b0d941d9812d069d074e0e98a10825706241ae830f045237cc2d583350b1e04243a8400f80820624333801b06d21d5c1a088ad1052203c5a3887b19f204ac0788a850a06003a542c15702b201ac629400f801e30321a0c6670681232e28a88ca931b0704771423184622eb2470c5af0b56236620d89f68fd733e44fb8785882216a22c8c5af08221faa1a0c00f10b23032124c8ad082a1e142d48591168d003e333804100364054826898d009e1634331800f115a1df41248a84801f013c2c686630c96238420f8f630a3e0fb481e825311b237fc007834102b126364c680409823029c05881f4931b40542c68411131901062f0804117fd0ea63478f2507523d5a4bcc5e112f1303e6178eba981b179c336483d875620f25ffc5db14e5229642188a500ee27a2542c64d101e2a1256cc52f0d0a191a1dac27b054504761da83b705dd042608e8108959b0fb439e48df8a8e237c27684eb081e2d1a46fc547099e203c5a3841709e51bde2ac81c30a691b3649c810b02a517f675284ec8bd71a3c0df85eb0b050ec637b84f0835f013c46f404197fe06bc0208c15076206bc02086cd0a0617f44c3c515183117f61b482470cc623244c343b1835e0104366868f048e198c1b48c11073e303c6068519027a01ac1aa8f430bf617f44098c191e9603e45668f2c80830d8c17e8fb715b2010412386631192304470a806b09760ec473482ee97ff2ffc2f089049833178450d46cd8d9a30562f089b08d9b06bc36681938a2e17840c946cd98220e7c1b486670cc6091c6078c0d0a3e051c09e806906aa1cdc43d853b0d9930461b482470cc63a5c7d7834f1e8612d409685fd05de20440358fb697ff0da4123866311922ffa607c3691626091c66b866311920cec1cf8c0d00d601a425d898d1bfa171c21a8f110bfa3c1418b82cd208e31146808e6118f530367258fb6980f07241774bff8c9e0c3c5fa84bb17fd261e4c386071f0a044c25d898d07da37f2084c10919f1232618d88c8932b15544ca41cf839e2962432c3ab06c621925ffcdfd1e2226325fdc23f043209a25fac22717592f8e2608fa2979f0de45e345838d1e150c2c14bcd811a152c0cd43d38d1e0f4a5a9cb5309d92f1e3498ff0977f31543364bbb9fa60a120b0c51902c11f7620080f30fb900fe08a803e976f04547b042f385ce0bcc1774481814a37da23fc47f090211f423d8bda8903352c2408bdc88ff2f7c6b0847f1a992ebe7e08004930f19045d7434985f6261a04ac0cf0129003e00783489763003c6344b4f801e2d3a5cac00f1bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x2254440851f04520014289488186de02fc3468ff5200e0d9c72a863f0662086438082d711022a323a3c897148d1b7e0028d7082b31d1c0ac466789c62892289c36f1ae10f0e2f28dd0817f02fc1b885130ca60cc47848339062604fc09881e318662f1413241e386e2194c19c8f091c16051c081866705d635c442c85c303c60f0a329c3710206199c12e8bc71b9910462088f728a2702fc1b886df1e1222a428985030ca522a61b88f090206199c42c8c9c8dbf08a41b880bf0206199c36f81f31b991b7e05f821106e2040c36f8d711fbe27f236fc221044e02fc08183710cce147c34985c3068e385c08088cb083a22a42a1857f18ca1b7a465c371104902fe1e280be83c707240f148b78cc63a5a3edc30f0c9e1f6c788820691532b041f7821f08450d1e199834702a51c061358bc507bd154e380855290fb17642ef8a72904b21f4412846308aa2dca412cb7d08ae354a207c4e90137103c04d41a38346374469b860f1b911a7627e8d5e8cf7190c1ff4341930222a205fc0bf0542169c15085c306e22f1c0f98a2d10a60d04079861789be132c52746018aee35e2171c27111090a861b88bc70d262abc28e867b04ba144a05fc371017e29ac548851f10b2130c6b340bf86e2380c34687a30e7e07fc300869d0d1a0dc47fa863f194e0ccc0a18147026a0f9464c8b7f18960a8405f81a517ca0b8c0ec46018d1a0dc445b8e370622382c0a18147175a0f9416b86010e2a209426186170bbe176472a8a72904b39547fa863d03fe2094704888a904b1b7c412852f14fa14f42ea89c5143e387c52148259dee209245bc68d06e222dc31f8333028e2eb4384843b111522de34683710cf11c260598708912f391c5124895912a14442838a30912b315c505434199560ce41a082a112a5222e4128026910322042ef85d914d9222609f8fda910333945188a0b1d12294a43fc8250ef521f66b58b7708ba3532433c4091077344c2cf483393c622f451d43778cbe0dda415c4cd10560fbc29a4669a04219a21dac02505ea088c1da409b81360cca415c4cd16da13fa08cc119020e27da414cba51246264a413ca1d17f2270a329c1310ca52076162824c903310542d7481788720fdc275409b8c8a026a2f5c3110bd51fe61ae8bfa8cbb195432e47978c723af23c2c53d1cbd0e362c78784859b0e341664347868e3c62267c4cf112908f602c823c8d3715343cb41db80b61a6a0d6c0bf03b503760d680dc8fdf005c56d47ed86c62eca39ac1a90e691e962318f5485c3030417047178e2e2b223bdcd531aba10fc6b547178a2a145c43e403f86de209c01f466d810a259a314c3ff0c7a172a173c40713850aa615582e705510be63d982f905cf0b9c1434161848a0b9c132413182622ea43814131859e05843818663061e091c1ae83550c520d6c09881408c5318a438146258812101c4b1441b8c9e2ef43bd8ef882c3040c312837302c2198c187824706aa19b41ad803f026a35c47068211083519b631481608837040c20d8fdf116d18960b08663061e091c1ae8351073e18a47068865007e08441ce86248c530c3c331835d048e0d441aa81c50c52382c7b08ea30266098a314c35d04320c3c331824711922fd432784bb16b9058662a81030c52058401f839d0cd118a67188717073b143c28a8a0482c33154336850f0a2a0e740b08a048c4b040c31286690c5219544b9888b070a28ea394c227009a0ce21cecddb1bb2143c28b905f073a377c4b8410982120c3419c423b8622193c77c8bbd044e08ea04dc3130212026c444465786e6222432b4717820619a2381c10318aa19aa0d1c1a31efd083e120820e8ce315347fb46579276008434b45eb86e61ca4655451386e607cc2e18717038a2fc2107c27b041d1426200890e89a30bc45e7441b942e142451e41c1838239ca0e9c1d30a261fb21e9c17707a614cc3228d2487a705dc29a417380460054457885704f205cc17743b392d224bc50a887f1bbe265a1d4c17914c50d0649f81c11f060cca0dac11b16a5045e4c883a112c9041608b82270432041208bc3310672045c4444105820a22241994193895606d208fc3111c16047c5e18e18823f0c447058f330729040e1a0811f0206199c05b8576823f040c05b834102060ea408f8a2103250ea6007815592fe088417a8ddd06e6099208fc155023e05840814155823e040c0c988ad105222244a3411f820602dc08f85db0bc20d0450989e10a2a101426e84cb1471047e08f83410751047e0c98103015606243f58315128d040e2ed85e30682003c08189550cae19b42878a428207106c08183d30836040c0c986710a92047c456818914e9040e20d81030e820d040aa84d105ea34b411283b30555134620a8d2c82ab176c2f0800f129641744bc4103883613440818541023e0552081c4d10bb60d042f5810308b2117c28b8833112e3e8c4ec4103883613441a08de7020517ae124841a820722b42ed800f0ff2250c4338829031233e40818249124e12f47d184010aa113461a085e117fd106e2f583410bc2178c2ed841b14de287c11285150b5e100450f84dd0996290a20dc5eb0e8217ac1a0841b09a2176c2f08a1305ea0894313c2f90556021c10244d18cce006c28a8818883717ac2ed8341001e106c26887ef11ea345c17a82250e86163c6ee870304ca) (q (ReplayFast.packedGroup 6 0x114c2208db8834710742a94141806a26ac7178cab0bd60c4432781410cbe380420e8f11028e154a0a0c0350bd600fc4d587fb195603cc7058e2f0622193c20e851f10b2134c0a0825d04a60a1c2dd81a30e0610ca143c593062218a42e48e35081900d60888035050e3e2c18985bc850f00d41108f8b062640140888109050e029405780b30d5a1db20f7c1110f0a195a084cf7d0545025e30b8405143100d601a8f9d1ca6025c01a864f176a00fc01a8109058a10740f742c58e061f3418541ef807e1c0c3e68111006a04241dd86170cae00941428d070e06280a04bc111012e07bc11484110cad07be01a8f9d007e1c0c01a87cd0616042438187cd03de08443a38fdf1a06177c51541ef86720cc40798305062a1024270862b0b3e001401c8385068d025e01f83bb012e3954114833106261c0c14287cd209a133a04bc0351f3a025c01a8109143607bc3648a7e83df141c28a8a3e812f00d408481ef012e19fc3818a8f145a15dc4e789f8812f07bc0888097006a042401f8e010e061f341dd841d0c2e2f9c1628211175e1692162c64f06720cc465e80f30c8a0c1431f8bbb062a341c270828f0c560d1c2cf41ef806a042401f85030a3a1c0c30b86df2046177c01c83471376377c4ad41098a3204542894035866607bc01a853d0f2100d608483331caa0b1453e803f10de00d470081ff077629641d9851105ce366a162c109066600d470082c5083504461138c9e806b07bc088803485cf0f6c53c42c58422276c5118a8319e62a1a01ac33303de00d419c8331028e0c4c3b840358cbe0ddc34180350223086411385bc806b00fc19c83310222051c321826d04d21d6c1628303014e171401a849483df0ccc72a8109007e1074380821103de1acc70082e714b20ecc3dc89e885cf11bc4ed8589108a296c413830113d507be01f83331caa11d41738e410c7e3e4c0a3865f0d120424437841d077607ba23ac33305ce140c38081091c82197c31f8f9301e6084423a41ef83de166e7e2861a88eb276c3298a230812168a173c3330a061c0433b82111caa042401f83bb0b3611d40ff82e714fa0ecc53988330be222945f5447586661c041bb86830cbe089c10c893b004611d42698e9288eb164c3aa84750b89166e43782e788de18ac2c482e70bbe166c26e8a2a85cf169443382e68e030ccc198863f0e0219f23b8c26d103a09a2380c339028e0ccc72a8109083a209220dc3310c7e19f2199c41b0432089c2de803f083608a408487030f9a0ccc18546df8eee2892199ca6b149e27e45308a2c861725f44a88a7706160cca2dec7851275133e60281ff1406343a20dc4cf06620c4c321830506720444080803f02120eec2d587030f9a0a1418a841b083a025c2028cbd17ce35fc2de8d06880b101420489e68c2f101c20489c68b7b0a3c38b44cf86620ce407981090a060c145df803f0f9a185c18a433392fa0e1445143158b7a2212084c1151d0a0ccc10c8645062a0424267853b1d2611d45b746678a6e1edc3b846538c56161c26f8a228c4b10fc6c045c38892110c6be45bd944a0e144b645a190de21dc22d85870b3e2fe4204862512420e844c545798f9a30146a345138af20cca237c5a10bbe27142d1446581662a1222dc8770baa21ba227c0af01460c0a219ca01145229ec47389f488371e1467c440f951e27e451686db14fd0f6e2f88a728787272429843bd8d060f6c0cd43718ba21774544436f88de0ffa1adc9e5142d0d3650a840513c50d1e45185df11690cbe01c897c861b310c6a0833f19a907ce6e383c31a31046e08d814108ca116422f8b8883df07cc0f7844508ae36120f9cd7d1702112c6bd411b8282046c22d84531741046e5c684611b55012e0118422807f046c289836f0236012c01f85bd04ba24ca01fc04b007e04341b7811b00960d6c19c833304ba0c540f383dd1c22055a08dc04b02361a340f942a1881e035a08dc2a1009600fc34981f2807f00fc28f409b8236026a0dac297036a1072150c04b021a23e20a0c1410542115422b8ba285432e7422e8dc8852f15242a5841c83e7079c08682a083df2e0c21f8b84809700fc025414382862d920f1c80f18050786704855282bb05742da85b71abd057666885b319b905666ea89f514521ee4533414399a2112c66a41419b62369c2318b8a817f0134211404b817e0dc402581e306e21a4412e888907ca0f7c7228cab03c20a5c30f404b86e202fc0ae80bf02b204041b8869100960cbc1de8f4f1c52050417e81ef043207840a1826b1e3a21640f98701069a1f6c20d844e83e738a41b882fd04d60b440a081e10d2207bc080830d05de10d42fd87f082b30dc434883330c7e10cc15081e103e6147c0ac42a186e20d1c1f041e3867204fc7a641599c8a056205fc2a1017e0dc4289865311822f1c12e833106720c5407981471ae2078c00285910b86199a329c3710ca62b3c1b880bf05422254289851f0dbd194e05f82a10a2608a43298a770e8f291c7448a248b87289420289f08a270dc47018ff5028e18fc7c942a186de02fc28982a10b8607cc1a380f3118222047068ca704d20c4c3a38bc4910302fc28982a1118208a400288810cde2892440c005118219bc5238e8914ed144e1b780bf112a22042898e0d194e0ce41368269062603cc175824d0e8f04c43a34513817e) (ReplayFast.packedGroup 6 0x91c2928e451d56037c10c82390d2e0d7c7888140807f001401f8373049a0c3c33182470a4a22dc5fa88c9025a0efc25d82d50b8d001600283751caa0134327824d061e1984098811517ea04043d1867d028e2ef43fc810c826300141b0824c800b00141268ba9009a04c43fe8083049a0d740028ba9026201343fe8eab044e086472283111c3214f45ab80e10d2e11cc1674131849a0d740988c0503fe0f343004005800a09341ae81ef0099043608686b8800b0dcc5cc800484531984697410584a60d3a026c373000a0134330867d045208641b98005009a0b8c176810117ea395420e830f0cc2193c0a381050aa508a61b98eab0009013609882ed009a0844114840e809b04c417482ed05c601346f942ed822a0b8a174ca7f13f22fe454442e386e6391400242d3947e28647cc8a56809b013410242cf981e14ba150c8111dbd04c6098824d001e2492126c37300090886799815882d705ac1774159872a22ec1e04155816609320a7c5071041047e08f8d4482431c0c3e6411f823e2e042288d7a823f11742218b828223025c17685db112504363cf8cf880bb203c30340359baa2a42002c03500ba288400241059e22081c4eb4005800a0c447c68034800b017432780050d1638fa002c00503fe00fc38183bb0af1001601a8121006a3e3401f83bb00ba044401a8545016e38f4086893303d204140cc8fa702a6094c39b8bb907da1c0c3e68d45000a0cbc1a382711a0e115468441118d160dda02ec0350242017206bc9c506b5026e059890c80bb00d4082805d01363e2c4bf879702a9026e01a805d05a6006c04d870301ae10041f6815914fe404c54440d7804a0a1401f87030776035c6f982d30f9a29fc42c851f1afe342c20482ce80bb026c01f803500ba04441c6811f080208840a782e705c6177c2ea8a86844321dc43785d50541047e04d805d006a044408f822085cf0b9c53e4221807e0eec1c6822114fa0b9c6a3422181ae00941108bb9007e0eec17483330812360468385d50bbe0d0454042e9807e053e1dd8d46823f00d406b805d071a044401f87030f9a21dc43787070b0e1bd432c814f0996391c08f863085c716941088932859f2894171896c8443088417c42a190de404443b4111813601741678035007e1c0c1dd81110f9a05641f680d710b2147c5488a7f0bbe36620acc18d1f1904462c9854b17a204441f6848e823f03cc6cf405d82b2047c1fc83ed129a00d406b803f0222009404d82a11c7a0eec142805d05d221f453e42e98bbe17544f689c514ba12f46be405d9b02367402e834d058b102419942a1807e16820acc11f07da00d406b809b007e0eec38182a110b2147c0ac42a1886a0fe400c83770cbe1a0c2e382451c7a0434499893911e6094c5bc41598f9a05646c942978b6a16cc66f411f816e00d401f811f07e2193c14b841d0d0e1dd434a411f823e00d47c686450cf5047e04d83fd023e2f4472a803507de035c01f83bb054221bc383887708b610246d284310de9047e01a83ef07fa047a0a7c503029e19f2150c2a10b8635ec22a8d848543362c3128d94823f035c4a6851f0615026e01a8105006a026c1fb811f02230fd4082409b807e0eec01a81110a960ba4150879113262ca4200809b020a0e3438187cd1f1a24cc1828211058a21646c38d9308923662162c7030a061f34162831509c6136426e42a185d2044401a83311caa07fc70082a116521ca4211803502220ba419881ff0cbe2ca41f883f30b8a12dc4ac4331807e00d4088869520950ba6088803508e60412169ce41029f18fc7c7411f8a7e256429a84b7109d04460a78e55023e00d40888f8d0c8a190c3ba841d07fe235a0dac97b13520e844a4414f823e00d47c680b70c8a190c16981b5029d0b4e01a811f05d23e343218e3d0626191408680b70c9e053c20e829710f217fc7d3830104d6054c169824d0bf624e2185c1b503450ba601f8695006a02dc7c6811f0c9e0ba414b8686860324f445042e98c8619140a7c3ff020905062c98628823f00d47c6863f023e3904258903103fe18fc2e2411f806a04141f781a3006a04141f780d70a3d00d601f8111006a1fec2f581410602053c1f6811f014a023c24842879a4a156211dca070ffd053e1808141006a17ac0118311007e0ba42a187fd066204bc269852f1cb6053c11d82ef050e19fc1854333945634c4513430b8e0626ac2f583110c9e0c2c3328577180a39f46e18dd1088236ca185c2450b910a1e5cf8b4f072908ee03581f102b5053e0a082e9060200d401f8cab135638bc3fd8111023e0294047849104760a1c12285c9048a0b240a742e98602050401a85eb0ff600fc174853d09a614bc1858558866300d43fd803f05d10c060a0803508e617aa176c5db0bc2284a143c51d0cc9050601a89ab1c5e05047ce828685d302bc08f42879c160844381840e83470c0417482871b56111c6d24141806a17ac0128cab0ff60c4401f814103463904359865f028e302417641a3806a05042f583110c9e068c1988035135638bc20e8cab0666051c42c830186023622199c0350bd6009418881410346302401f87fb05db09ac176811e8663199478841a38ff600fc20c811e828300d43fd8cab135638bc01f8141034610ec185c0b3023d068e0d18147083a1dec17483019b2e369c2248da0850f))) (q (q (ReplayFast.packedGroup 6 0x3bac16b826f054504060e5810081e30bc415140b5a04a0662033cd770d3a312a030c3ff00c100ee320864301e100b61a68902803f1394211400f85fa0bac659803b00d2019c12e82f1005a068c007893d0472081420e400f86f200b401d8e03000a0bf417582fb05e2003c034825700ce1dcc05a801f04ba043c2bb816f0b21043e01d8379005a35ac1bc80671aba111c1bc80671eb100b600282fd05d60bec1788379001e079c01d806904ae019c3b980b5003e097409e802d021e164409989b507c20c8434685771ad63bd40ad8cb882670bac17e82fb06f2079c034806705e2003c3b980b5000a095c00f814720860f5c17d82eb0a5205ac38487a31dae147a087c2eb05e20de4007806900ce1dcc05a800505fa0bec12b816f003d00b62908226803f09740f3802d003e051c373401f83ce055c0d180ff021e1fbc10383f3003e16ac20e401f803e380c2a585910aee020c141813307ae0af43434133869e06b41c180db03e6246205ac2fd05f60de40f3806904ba095c1788005069207240e181c706fa0cd44da83e10f561a0c1de8199012603fc0a38591035a15dc06d8dc902b6331a033c25d00d20bac17d8379001e0bc4033403b80760de444540678966019c0e480b480cf12cc0f389b507c21a0c17787ab03860ef40cc809301fe16447588b288077003c0f3837905e20bec17584b3069207240e181c707c21b3434183bd1de621aa007c1e706f212bc1a4800f00ca070c0e483e1077a0bc417d86a503c1003e0f384af0692070c1bc81c907c21a0c0cc89b505fa0ef417882fb0d4a00141be87ab038e003c01d806704ba051c2d78133035a364c6788c5b19021b8466141ad849608ec38b887304262d8a099c13302b6036c11d8717042621ca0adc86309861c0c4ad413396c6092c65b406783ce0de42578349038e056c0e489b507c21eac1be851e8077095c412400f83ce0de419a87ed049e003c5b0402d82663c2c09982e4801f08440f38e7502fa0d8c1e28247005a00ec1a5800f07c21a342d780670aee2df2033c067034e15dc6a2400f86960f141b1817d03ce00b401d823f048e08447d5815301e603fc085810f06ce129436c81ad189230dc2ad800f163e0b4a252c36303ce091c11f8fab02a60d9c08580ff042239d45be8b1f0aed0d2e1e2836302fa079c016823f048e0d2c7d5815301fe042c0f3836304220d9c64b800f0b3a2c7c53f434b83ce0d8c12382111cea0f843468c970b5e15da016cc8b16e600b436c8067187a069c1a58d3a8923216428f880a88eb33e443d881a86bb0d7442e446f9bc219aa22dc4f509fa317a19cc37f067108be117821d19f1110606c871e8867140c70e441b99d213dc61d441980b601cc25086c0882f26b441f81d114a90a0e04182828823147c08d440f810632fa101c203000a08ca206c3791f291016704871d091d100e1ce85a687ff313425243f99b520e5a025c01500950fd625584a91ab50f6e010801504650f362758413168d0efe07b8cf9045e16421b7c43506dd0ed63208753101d0ece137887087172a3c50188c3151102ae0c480ab0fd50e162c687df048e37f425a838505d6180a1c2c2470b1a198c3258b431bfa1b2c559402f805e019a1bbc5990e3a16a208cc8d902310dd63309015209a16343248247207a2d0c1f682fe86e7210c48280f914350d96491849286bf1324079860686bb221407c87e286b7063c153434d922617444844341876a33e219fc547091d0ce628d8e008663408c2d290111222084c453432f8a362b0a190c269027a0d3a18ac2470a490c3e1818df51e010146034808b0226105c028424d9fbe244205fc2a31d3e098a05cc043084501e621180bf00f102262a580891cd900ce01980b91df505b60b6839a83bf09045c840c1819203045bb41cf821601e2086c3790499040674c84031d1d03d66c585b919c1037e17680df0e06003c07a8a4081bf001406f810113be231c4ea410181be04042a08703001e043433787830fba37c2086c00f01ea2352080c00501be1c0c0078783020204346f880f90cd619544df410d91a63a1c46a41018fd220341c58df081bf0014080870301be003c3c18df1080203cc086866b0cde195428184f309de15043228a370bce20bc737865a821b003c3c1840b03bd0406381800f1dde19aa06fc0df0e06003c7e4866a81bf037c17681cf01be07bc337800f0bba1d5c3b140df82023834176810d13fe037a086c10109a238344ff800f061e3e6c3374101800a27fc7a782ed020217842f18901142e20fc711894e820327fc17684d102020c3c50d810d10850c3e76a8df1110e03e43f24101800a04020f1c41503c50c2e29d882a841f1654107400d867e00320c9c2c1032508f601b823c841f0c7410741ab835620c215ec6491f69038e2a680e2801b0af4006416b932a05aa06fc843120a003c50d89fd01bd0c0615a88b285f30c843cf42eda09a0b8a174c9230ea10b9649e819685ab216428f82d485c7040c49242d586d235c2167c0b31cad09360f383e48233190408c8eb483df145c0f742398a921f82113c147060108661b28fb083df143c51b414190961524328880f19f213a45af41318a9216b408c86fa821b03e46f84101918a19aa06fc0f90cd1013637a843110ed00fe17288410c3d00163278005007e0c44126835d0cc6) (ReplayFast.packedGroup 6 0x3aec73b80cf04cd067625c8017009e010c5a5417f800a0214045869108e204940098017009e010c2958705062e05fc140839882ff07241e088111d35057601083a8826705746df412581161a3c009847108e614ac36b88568117022c092853d141e004c29581330d0d059642689111b062892099c6390735049629e808b024a14ac343864f00250496045847308e214f409281330aae0a82099c085011614f423981250a4e2d441058d250785049674e86668117384c39786370bee021429e8ebf1d75021629e812502660f4c04582f502ca0aac1518085169e18820b2c1330a7a022c343812502ca0a7c397416585ea18e41538395010a204c30e408b826614f4347872f024a05fc04581650a521bda0bfc2f502fd06064de8a6b03a2214a0bfca710249059638786451da22d5a099c2f5026611cc111814385560a8c045827b19f104ce092847308e2008400a831f13f6349442086230d1e1b5a092c1250a7a37ec29784d30e5e022c1a04125800a004a091c6951dad03f673b826b03be09b207dc95b0ba22542073c279075a0e62071c15f073e3bb2046c54b011a06743d940dd804a0064119402d8ba600b2061c62d0499023e0718563116101ee7538d4480a702941648f5a805733541a4808f16ca335417d81e107da10dc39e871d00f6321406e813903c212cc66c808f16ca33540618cdd092e16c41758c0b0056014c6698073187206cc07d80e719960ad475740fb811e2d940618cdd00a6334c0398cc920120aec81c86f30bf1039e0f084b319b230e40d9808f16ca030c66e80b10166015403d8c8500a6334c03982eb1816039c35586af0da21b7421e8441199a0cec1ea87150772059463540e7811e2d9406182eb208a302a047ccd505520cd403dc2eb181607cc03d81a919aa0494063856117a608ec667808f08f23b140be81d70dda1b540738cd10302092a073c12517a608ec66781f3011e11e4024809307da10843c7871c811f3354047805700aa30e407e8b64811f01ec66a8561018e014c66984a3035201cc1758c0b02461cd436086bf0df21aa437486d51d0605f40bf81d918d6023c6688181028630e40e39040811f04945e9823b199e07cc525804919aa014c03d854d07da023c61c823f19ba3ba430780b119960f242df80fb0265023e0f9812517a608ec6678049011e0a24073858119f22a2c1c0839103ee3a846644123824a2f4c11d8ccf00f633542b080c700a6334c25181a9024630e40c08acd19ba0ad415d8ccb19920a7407d860902fa131c42a81d6830333546688143088e0602091c12517a608ec667807b19aa158406381a9040e332c0918609053a337411f86d50dda075c0ec817d01f60ae41e4423f85d6302c06c823b199e08fc03d429d855a04945e9823b199e01240f98af105820aec6668cc91f9a0a742468ca10605048e1758c0b01b208ec667807b19aa1584063805319a6128c0d484c70e461c9436a86a702460adc0ec833b19a20f141d38ee901363332103c2eb1816036411d8ccf00f633542b080c700a6334c25181a900e60c0466e8207098e1c8c36a823f856e2b34668423b84763352104c71908d5071e0e3807a830304f466b407b80f6335c66c8181199e3bcc11f418185ca01ee66c81e1030212cc21b83f71dee014c104807b0ded08261758ef30aa2147a03dc6831ff5014e66a8053199e10fc03d40dd85d6302c06c820880a703741758c0b057a2f4c7048053030a32140a68142857b01240f9848b012239ec06e83ef083e36d428c851b0f1e006c171803519a9037666a80dd19ad04961758c0b030a014e16982eb1816014c06c8c3919aa03f666d813d08be335a06ec44700f738246684053857a335405e82eb181600c40298b6500f6334c76c8fbc80f7014c704814280a7140c1a5840119aa02f41758c0b00860534642813d18720d34668849b024a334c1f7807b034a00c402980fd08f21ac203dccd5017a158466c84af0a5631ac25e805705d6302c01881f300f6383c06e82ad180e3332092c0bd006211f403d8dc10d6e1b5409284fb09b90d361a5814d190a04f461c81a519aa0bac6058ef319b238242b08cd308fa014a1a5ccd5069308ec6674335829a3212190c6891ff50bf60628ece849730e406c82b6838f13d427e81c719ad060666a818107da1cf47928cdd19b63e74081860b1521060666a8ccf05fa0c8412581a1199e156c66a82eb181638246698073093211ec0a68c85027a031c0298c3917a6015c0c0817d0c321be437586f10e361c9c23684c70bea18240948cdc86430bf46678cd50642115c0a68b6486430bf46678cd5190a092c70481c7199e3354669847b093201cc063855b05d6302c0f98057034a014c5e9818102fa186437c86eb0de20ab438d872705de11b426384b50bea337217ecccf05cb0b9466a42eb99aa0bac15442fb88c2335a175c14705a50b962298cd685a72d9466a846319b508fe11f8cd085530aa466b42bd99ae3354154c45f19b5092e22b8b64847f113466d423b88aa336a104c1391871081e66a861119b507ce66a80a703c2336c22a8ee9199d078666a8cd10892336a0e3c13d187106b61b18384833b1f0c0ce416b8b8e172c25a820881ef0e34046854b044a03dc1df8f530551056e2a08ea882670e7c457401d84f60072080c1010795043e74582110792)) (q (ReplayFast.packedGroup 6 0x44412d8aa28223117422a8aa881bf192c326868500ea0a24147829d044e0a5c139841d058618d4319864904ae0984586845908aa044404b8b2d0efa037c0a3843511c50a5e342864b0c9a2c8c22a846316360a5c5524227853a01d4342864b0c9219345978b2704e610745908457012e114c55580df044e2cd214ec429053a019422885d6853b0a74150caab053f098458a429d80ea1a14325864d0886112458e8aa9052f107402587ef05410a3e03a86850c96193414b841d009609cc14e829f08a21fbc14782a180860d92147ca9b051e2a5a14bc0750d0a0a5c1508273053a110c14f42a18c961924326809702060a7e577828f16050a76574828f15f90a5e573828f15f50a5638181031e8d0a3622a8b0c850707fc6028b1685032cbc55585d70dfe09fe22b8b2084b7118c58e421d95322a942dc8aac832315040c8415d8b12057210ac171024f1334093420784f6087408441d99d1608442c5904d151106ce002803e824f0c2c3a2410d836613f40934089811208ca07ac215040d003e007810c814313d4050406180c2291407a84f882ff1a243d087af0c7605fc2d541bb8376267a0bfc68904b619e412e81d91c56096c6fc403f82fe004e13f80131a4a1e3c17a8a71007d09fe3218d168027345c613864100261a0c297424d890230445ca81f507f20edc1cb420d9032147a07ac29701e9071e0d382b3038e1a9c106408588260212125c615133501b6036869e832701b40c941fd80da07f211ec06d047908fe0368eae813f01b404f423b80da1aa2118c06d0e19087e036903a842f01b45fb420f80da1a62106c06d0d85082e03686bc841301b4360420780da1a8a0fbc06d1cb106560368e5c83230ed41e684ec831f026c36b408f811e201a0c5c18b051e0a4457c418b95c60a3457240fd81aa2182046c08d1a5218446b6408d8c16183469040739aea16dc6ad407181e60232037c22501f901b6036805d82060174337406d80de08243cc8f2b0f7e31f4036406f80e21d72036c2090f2a01c43ac806f00da062c79580f30f76402c3d38f3703ed01c63ec820918fa01c4118808280e308341b58071041a0654037807300da2f7463c819106c2081a038c20d0cc20654118807300da01c4107839f042e0dac5ee8cfd031e2e5c6478351078e082c13f8d1e842f01bc0398216841f01bc039820f042f0db463c420f80e601c4107904f06d633f2107c07306da34fa106c78d0f3201bc1c38786840f1e245ad8764832b08c40ca852b0f321d84103806d00e21d3c14a87d2840f1e343cc83bb0f0e0e84037837f18e906560ca806f00e20e243c64195841a065410781910f321e341d0878706c2081a107c23b042d08360ca82310c9201b45cb8ded209e0a0c057816f0a5a2eec330865f025e3dec3e5820d043e083c10b8bd50b722fa210bc7990f1a0e843c3420f97d62fcc5e484fd0de908361188283050a083429f80a5081e01cc03881910d4a1e4410b85ad041e3a5411f4195846206546f68231049a092c30d87d2849b1a243e9824b8ec23db43cc419580de01c463987bf00de01c45e58c6f0c9215842ae8c6318e2065403780710cea31b211dc06d00e20db45ec4231846203dc11d423f80de01c43c58f35122108ee03980710f8e3a543e742318f7e14fc3c8807300da1f4c797879a843f2f5c5fe85b917dd085e65f828506260cda107c06d00e21d7c3c982950f8108263ec80050d1a192410486a1207e14f41078749117a1d32107c53f0a761d2a104c68d0d423b2429e82090e721eb2104c76b0ece22f43b7420796b61dfa0fbc0050ef102f640a898f03a2277203ec0bd08fa082403e41f393e62a3a0f8ccf910963b420f7c6911dad041612f810482eb347469e83c71919055632e8a4e823705d41cb41158ade1c7408d4025887210ec01281548133212407c8a2280bb1c0c1ce81ef020602640f882ed042211bc47881150462087c02e41f1873a07bc2818103149229048118fdf080208446548bb701e637c447841e183e23a420efc4151691076632f867306ee222a055c68b0155071e0d382fc803f0fc400f41b58b260dba0cec217041d05fe0c4874305ea34420b2c36b06e90576732861308f6167a095c683061d049610984da81fb0bc41e2836711fe3e84432883d07560d8c13d83df07ba3ae434980fd024a040c16a412583fe0a246028cbb1a52351c0bc82b305c22dfc0348491022727dc2d540fd831e07fc07e80df006a30146b640fd9c76237a055c68d0369029e5558b27088a2c8203fc3d919ed0106347853900fe15fc2aa812b0081022e66085aa80ff01fc3478c9a810b163c2d6407f8aea15b46d74017810a0014089807f002e0c5c382808b0a56004a045c53d014e123a03fc08b010a1a3c04180a70a7a044c03f8ebb01161a3c089808502ba03f4002808301561a3c009852b0d121a4438180170e0a0c142348a6b024a0e7c1cc826f0e0629fc74a8164824b1c0c4298e33137901fe03f849482270014053808b024a1ae207ec005014e154408980a7024a0cfa053c53d02fe029c0248492814f067429e808b02fe0014042868f0106057405586910e5e3aec06780a50c3e1b9407e80a7063a0da40ac40a7810a05fc045868f010614f475d815d014e2d5c37b82e8833b022c0bf868f010a0574055808309720674101853d0e5e) (ReplayFast.packedGroup 6 0x37e2a180de807700ec4fb40719d163a6410880708013002417c4227801230020e9c0091ec906be00488e082f700240bd418b80122f020a8c0090b99053e004831882970024746414580122da209dc0091df10446004842c8207002441a40fb801237ba06fc009204d035e00486868197002432340c9922e0c244c440a7800a245a04ec6610cf1025e0b482ee812b3f941af809c809f14246964043898600f6285856a805b07443e4845f0ad100260888009005a18d4319803d009e09642e3403d8012010c3408621007a192c324873b0aee2c9c2238b2e807b002402186810c3a00f4016813d001200b432586350c66192404a403d801200b432586350c66192401e80a7012b2cd42bb85c704b22c4a01ec03d00121cec02186810c3a00b432586490c9a15dc59c8ad716122cbc59382b5093e015c30780c9087e2c8420e814d08f22b840d28af7047500f601e802d1de638240a88685091e192c324864d052a025c586403d807a0252027c04f0012010c34086210d0a192c324864d0aee3dec59c8b09165e2c84247860f01ad025604a86330c6a18e431b8b251c122b6204ac00908521cec01e8b3715aa2ccc59a84fd0b66291201ec02d0d0a1a04324864d0a3e05342bf4009852a19243268a2d022200b401e804300120aac1bc836904b2032c1518289027605440a586850c6e03ec56f8b0715aa2bd43858b1910263e94298403d84be00b2004c02d0222054414a80430c9619243268009110a03ec59a8f67068d00260a5802d0222051434280091cee06641bc8369007a032c0498151052a17bc324864d012a037c08181d301f6160c793824b1451040e0218b07035e0a2c7d28b00812b2bb40818aef1e1a160c2838f26801300b4088814502a2052c14a86850c9219340cf82270316002404a8add156a2bb40c2814f1e1902560168111028a052c342819f052a02540a882270c921934327821306d20de447587f3119e2ac47d280fb035d00260218ac715960a4400442278c921934327888506ba2b442838890829704440a5802c835f010c58c8b07078e2b7a088c02d0c9619345888b1508aa11245868f39161d040e7a08aec81f7141c786402d805a029e0218f66805b00b402182670c96193405380fb15462aa443483ed154a112455540fb814e2aa422a8aaa814f029c07d8b1d02222cba07dc0a7053a192c326802d008606bc75840a78f4a00b407d404f8c9a192c20e8685009d025632586490c9a3d4450c404f92ee09ca016c04f0086192c324864f012a2c14597802d0206096c12a80a704260a2c53d8aff05ba37741b189ae814f010c0278095165e096c128826104ea0a8a04ac04f044e096c05382750c961924327827f005a040c544828106d239c404a42818206193c3258649005a010c1098a7b0c22182c0ff8b0a84ff010c5848aef05162c0a053c25b009e029c13ac3691bb9029e1138043014e3d7402782a304c22c245778b030bae0a047bd8b3904ea2caa130c64b0c92040c455425b844e010c13640df8c96192432780df135d089e0278251162a19240818282814f029c1288a9e814f013c55581030c92192c0218a9d1552184453d87d10c9e00b4064826d152e089c4d2821305560a8c2128ddd154e0d0c1a2849915422a5415981b10329013e053804f04b609842e08b2f167209fc5778251162909fe30782b50c96193422b8b21083a25dc23c8b6b1589098602785d684b7013c55540a7809e010c584404f8086013c54e84631609013e12d804f0c1a184459885c1014d013e027825a84ab2bac1288b10809f192c326811108a2118c5918b1d1d62170420e8977009e2cc423c8abf04aa2baa12dc64b0c9a2aa4308811108922a8c552841d12ee3ac42e084791526013c5568a9704ab0ad45b54227952e1674551418b8086062c55c8ab505162ada10ec1c90781074e32681d31e7d03ee021826681bf084c46740958c96192407d404381be010c12a8095096a3ba410e8111154508761308b110086025413084b51dd20a3412a4095843a095406f864b0c6a18cc32485cb0aee0bd404a8aa5164609741138296812b095406f8449012a2aa210ec0df0439095606f82a08087037c021821d84ae095454f404384b6192c3408649043a0984021859b0aee2c52021c25b0086192c324827f0aee2bcc17a8a890bc2227a13fc29f043b087406f81031555087612d80df0d0a1924544827f080a087212dc6350c66171c12d873a84ff037c32586490c9a09fa12dc0df0d0a192c324864d04ae093c5568aab152e040c12d827304ff107404b8aa284b7040c06f8e09154e192c3248977206a2a8c54d859d0bca29da06fc0df1c121a1413f825b04e509fe325864d083a019413f846302222c7213fc27f165d037e03285d708c6029e2288b228087192c31a86330c9a193c144804301ba0974434824f0efa10e405380df0dfa2a9206fc44308a22a8a021c28f008602561308b1080870a3c06f804305120254554829d96461144597428f81be010c14482271282025606786851c1225dc2478093012a006477886810c9219344468410844f1a1449e82271c12096e4bb848e844f0984587826108922c52021c6850c96193455f8227157610741398493157a0fbc225842300862a4a113c4551589037e03a82890d0a192c326829d044e0a5c139841d01be)))) (q (q (ReplayFast.packedGroup 6 0x9d4137831d0c8605cc29a846905561b142d68e9500b900c6341853d0556042404882cd019a0f8a016c013005a00c4081404f899a14ec3e2403180260bdc15382750b120bc40ce85df0b3e1004203840905420a5429e82a300a219b4266823b017a0b2c0da8b46805b0bdc0a0826f01e1004e04a811d009e017413a85890026005c144828305521e040c080e3099a00b41888b9b0e5a08b4137827b02be05e467c85ed19ce3ca41f38469006201f4800827e823b14e40e940e3800a1e0408e82a9002e0a0c07181ef01cd02560a281550129051618b814e812b05141538275052e001400b82a90506013c02e825b012a099c3c0414f809e005c02e82a90506051415382750676001412d815d04de27cc43882eb0be617d412384e7073e0f241e582df039a07dc0a7415d809e017400b82a905060e6c1ca84cd02be0e7c1e483cb05ae06042a0850d0c0e0844152414f86d200aa0a2c005009e017400b825b052a039c2048800809f077c02784d703660512027c0170506013c14a411d823a0a520a2c295002e14ec26681911935047600b825b040e0a0a088c2110426040e826805c81cf0b0c14a40df860e0a5a06bc407202102de7e08274814f092c15d40a5851603e41464085802e0512040c21303bd0116040804500ba021414b876903bd021618b8005022206bc022805d04b60aa415387bd0ed23efc2bb87d7052d011e0b88396808b005c12f401d82e2005c00e86410c8618ec081401d810214fc00b801d0a6a19141cd8e19002e12e4137863d022216ac0b58046803b020404281af0a7e035c00b801d0a6216142b9819b008a029c1cd80b7109602942398092814f2e4c7138473108e215a00ec081010a14fc00b864509a60e6c70c870508ee09f400e8e2703d601740cd86a50b5902160d781110a7e005c05885550a622d9c3208645095a12c41cd89451c321c14137814f0b56011a040c083002f05c400b404780ba0bac0f94017802e15147ec80170a8a021c04080850aaa011c2ab8260808f005c2a280df010e02142aa80810392011c08e82ed167d0216496853109a607c2023c01701be0214023811100ba15544948c65039209d43aa811d07fa0bbc4a282d10c7e0a9c15085cf06e20bac0ae404783d2005e00b808500ba05c429f816c802f14fc00b869501ad005e29f8171002e08bc053864509a613541cb81f1008e011436383d107aa09b2053c53f01ce14d429887551dc212bc0c68286802f03ec00b86951f2e029a117c171045e0a8407d8017179a079c34a422f8a7e05c417d808500ba05b4153813105d6217a0b6c01307320e5c137864504ea371429a414184ea0bec17588c2816f0e6c1cc81c91e05021605b808502e214fc1178c9b0d2a155c2aa8573008a066c04082ef04f205b41cd89f70c8a0c7429a89230b5102160a0822505e202120a0c22505e2189a098c2a709821e02042c2ab010e0a8c13d8131010a0502117c53f02e22d9c49685310c820fec0f8822f00be16b20f4c17103d22f32176c4d30a690b86204805c8523096c12f821305210a4e7ff8293035e0014161c25b01f20a0a149c9ff05290a4613a825f05260a7a147cbdf1a420a4465a42818b12168c81185df05d909fe29d852e84c7057c29a424b9f460ad2111ca450baa28f20ddc2fb0baa0172086c4a7021901f624c807c80a702bc029412387aa06ea036c05700d901e603c841c8037006c09142158bbe1fd402e42079c460a5a071cce701c638ca0f7c0f3203907b6291805c83bf001412d40a1814207b40ef8c5883db16cc22d40a18142316427b8dbc83bf106c27b85b51b7505264f9805c817b13ac27881470292098a01fc309060e0a3a009c0130e82001417b802d0551004e01f8eff0e820bdc1088005002e00fc1cf8275002602f40b8839b060a0c9c12d416d863e05b205ec05d017a1b6c0ef403f85ea00fa0efca11133a38cc13f40bd817a0f2c15e40b7816e004a01fc26f000a09d4009805d0b120cf42f4402d8f0200fc13a805d03be005c1e281ef0b1200b428581ec83df15342af402d858626841708281005a236a0f6c5670aca02f20efc1df002e077c14f807180e2096a0efc1ef03be085415481ef0242096c087829e83bf096c0ef80c9053e0c9c194821101e60bd4151826f03da3cd20efc3170495064634a851903be06442fe82068287088c179814280ff074403f405d80ba29fa053c05d014d032602e80c883b301740ec415580ba05520f9c05d03e502f602e80bc830301740c042fb80ba2a2217cc05d07150bb602e89a4806b017401a403980ba00e2175c05d18090ba602e880885cb01743ea42e380ba25d2170c05d14690b5602e896085a701744d342c380ba274a15ec05d131d0aee02e89dc8573017441b42b780ba233a15ac05d11350ab602e8874855301744de42a780ba2a42150c05d13f10a7e02e8988853b0174527429780ba257a14ac05d14590a3e02e891a851b01744b6428b80ba2012141c05d10a50a0602e882c84ff0174410427580ba2a3a133c307065203cc7b8850319dd098635d82ee84bf017445c425b80ba245a12cc05d006a35b212ac391209d07b60af81ec84a30c5c06541c7818a071a125c4cd0dc508ee2a38bb083db0c2c2a840df8d2607b420640a7814e28b406f80f301f2414442940df81be28b45358f99149d) (q (ReplayFast.packedGroup 6 0x97c14182a7097e0b7401a4045806200fc150829d0f020a0c285879c807f00fc00b802d008a05bc08c85aa808b00c40938016807f005c266802d007e104c3a2403f802e14ec2668031008a3dc401f816f125a14d42578571032e02b43038c2e808b005c083803f85fe00b201ac299111e3e8a018c0a5005b00fc016805d003a00d4023829d05421e042858407097a001412d856b03020114018829e808f013c03781bb00ba177c00e8013024201c42038047054d01c601682a080df00b402e80af04e900d601a8741009f097c13a81df005a017424382a08063109c0878030806b00740278013008a00d401f404f800a00e612d8039002d00b6002801d002e00b4009807104b500b60ef801d005a013c15482830f0238cc14e802d0f02142c027801d03020a7c14182e5055201d4144806f0c120e941d185670d9e41942a784c5032901d600b80718a8e017400b84cd0f52097a037c01d009e00b414e82a70f020604021402d805a005c002825b003a004c01cc4cd00720a7a016c00504b6097c00b8519009e151c02e8275005a1a3c83181bf03c23aec07985270c0d00b612f805d0426005c140802d0659013e03881de808f341410880b6807f007415440399cf2005a01ac0050506017404282a68063097c040805c805b03cc037401d802e27fc00e80310eae021c0028017005a00d413a825b007e00e420084150502017201cc0170aa203cc1958211195e032201ac039003a0014016801700621d5c043803505420a9c12d803f014e10042a880b5064a09da01cc017099a1d142008005005a1d5c01c841500ba0a0413a4039802e1d5c01a84cd0e8a1004150848900ea08e2016c0870146001412d801d006200fc00b84cd0a7609d42c4818704220bc4151826f0bda0a7c23482631e69007600b8039003a151c023802d04223884247805d080202da023c01d08e600e400e8471002e2614425828709fe05dc0bc8142803b001401c825b00621d5c3c082a70542037c00e8017009e011a01cc01d0eae005c01c863d017a1e0415382a104be0a0c1ac807708d214ec29a804f0761029e053825f17c60a0a053c0a7057102f600b80390c761d5c043800504b60a9c12f8215017a07b201cc0050eae00e402e825b054e097c2ef80bd8fce09d205ac05d0eae0a8412f813112de0a0a01cc087002e163401c822b043622b4407884b019500e682680868063021c331803900621c4a057d023080e0a8201cc0870eae06b40438757048e0d8c057800505e2096c02e803904220a8c05f826f04320e7c775829e815f017412f8757000a096c109803981863a2c01c40878eae0de40ff82eb010e1804052c249002d021e04382eb03fe0de412c408793fe005a028c0af1c71005e00b81de808f0cac108802c802f005c141832300a1005e0438017053e3c5c043804705e20a8c1378eeb1e6a0e7c0af81e707c61a0c05a4087808e06bc14a8781014a0074043858d0a2216a42008e1d0539021e043860905d60be2052c0c9010e01742ef862c810f0a9c3ab804680ff144403ec40900f9011e023807f0505021612d812504bd01fe0028051852a0a7412d84030fed011e042807f014a0aa414a82a100a2097c7df839f010e0a7c18b8046810f0aa4028825f04ea0b741c0800504b60a440ec805c80a3004c14f800504b63a2c108808705ae09d405e805d0f1e0144151408780260a7c002825b1d3203cc7458211055214fc1e781cb033e0664043827502de02f4089805c817b177c4e740a38f1e0172038c07100ba02f474580a280e3001403880a2814b0014051807104ea0014051807f04be09c412d80a5055204446eb40a584ea162c17d40a3803a0a7a04ac5d91ab901fe03f82a6810b00741548121053e077c29f810080ff021403f8295053a38742828780810b0a54002825b0082017403f8085121e3a64745828301e60844109825f185a1f0c77f4085808201fc14f890f008a0a0a03fc00500fe0adc04282ad00260b5404a82e91d310256002807f010a0ab400982b7133a3c8406682bc810b01fc00282b70802025404282d5014a3a2a04ac00500fe267417489a11f32028c169407f852a077c03f8085012a3c8415080cd8802102c02e85af1e2e0a7a04ac005012a01fa064c05d017b084c12f409584be00742008095014b084410985af00b90256064832680ff025414a80bd0802097c00280a504b601fc14140bd81460a52052c00511f60ae415a885b1a6a23dc02e40a380820b8204ac2950026001412d8095014602947cc82e28147001412d8e99000a039a04ac013000a096c04a80e71d3102563a0897a80ff03e403f409188621764233407d8bbe20ea037c40102b5013e079804e80a30ecc17d404f809e03cc266853b1ee213c42818401006a1224241818508d20ae4338852e809f013c528402786da01bc5be80270f461a0c1b6832f1c1235ac22b80511aa501be3d1868306da0cbc003806f16ea2ddc704845516e601461f680510e3901be3d1868306da0cbc22e84631a9a355c1f684391c12014602884930092059475840519dfa413420e4007800e11442248b76806321941b382f71f420bac13a826f00de0522016c013002e00b405180b1075e05dc08d864505e20144341853d00620f8c00c81bd08ee14da028c013005a05dc05180b10236191417883af0732) (ReplayFast.packedGroup 6 0x350201bc01f002200ac1588059008a00dc10582090d560034621813d026a04e45bb8c171d9a324201bc0450362069c62181391921007e02280c1018a05346484003802200ac1588045043e07dc001830d047e04f45bb4011801e00041298b7700aa00442d88247049e34840608d6b006211747568d4d1ada02347748ef3013635a40c98d408023004c129802704a6009401840018026011400083210e9e004409e8147029a310c60b8c91034a036400f806304ae348200fc013001e0114008813d1886051c60b80d9196a00dc0a68c91034a00043a783210a3a00ac0fc80071ac2007c6ab83eb047a01b46a0804989fa063c6b4401f8026003c0158045002204f40008d6b0e9e0c847e2843b1ada026c2da830d12ad004602482688003000411a8269001e00446b08cb5000207e402c8045027a051c0a68c43182e32440d2803701b2007c0378d5707d608f4107806d1a821b4c27e82c70e6635a419d821c80df004c007801f1ad6011409e8c43028e305c06c8cb5006e0534648806900d600446b0800103f2016428d806f0b6241340b18eb11a823534789859d07d20a2407a406f8026011428d8fc50b321c746b685ad009e353200fce2d000100467048001046a0044003c013008a38246ab851b1ad6001c03785b7088604f40a3814d00d22f7c5228d4d1886305c6488f75085e10ac23c86ee802309942e482c91dc100060098045005601240a3814d04ae305c6488d6b0022197c3d7800100de2f7c1478983055606143f240018026003c02480110cbe1ebc3418245048e41346b582571a4201140a68c9100d632d428e8005003e35342ce84431aae3ab4000808d07ee10d41138417012e14d200fc013001e358432f87af0d06091c8268045029a3244062813d1886069402b8069196a146c0028db71b46007c09d8d5702960634250853503820e4c6a08ba719fd0046009800f0092095c6908045029a3244062813d188606940a38c1701b2015c6b58cb500c60cec3d182430e661a0c36986d50d6a1bb40088bdf00de3584038871d1aae128420c81fd1ebe0acc6b68cff1a82181412a853280e3003c03786831a4201140a68c91018a04f462181a5028e353424784430a0224f46ab817d03320a8c77b81d703aa095434d8d6880df004c022851b1eee38246a684431aad018e00980c5196a00dc6b580450a3637740128cff1aae07ec157844303b635346b087ef1eee2f145ef83571a8101260098b77008a146c0138d6b006211740128d4d0cbe413420e8eb10f5e01243418272808b004c700804480bb004c5618024808b01146b3871d1a9a11646b5404f858a0b9a022cd671aae11346b5404389860392020c013008205fc52c800511f61d3c4a4876913722272020c00514d20104019c03314d2284402180450802234407b889d202a297c2ec800f14d226a430a85f114c901165088e1f146d010e5088a6914b210242ef902314c900ce47d8839006600b407c88030a0e28da020c0130a3628dc19c837f14be006c21880948037006c38e88168067004c19c8033002629a451b833906fe297c21885d900820ddc6ae404194d2176452c901108a602a45324033802629a452f85d90a360dfc6b8402f81a20452016c01306fe003c502802d142200bc49a800511da0c1c4ce81d10066286c020857d110d010600980431456018c1908fc5144600d621885d51ab900ce009800f0a1626740e8817f19da28aa017c01306d608a40098a110e9e2814515800f0a1633bc4ce402d98fa004a007c01306f600bc0198409080200b401a800f000a01c41b98f99148100ce0168757006a013c01984c314461764199861280671d5c020402f806600d401787571455010601a8a2a806700d40178a05002600b4261802f006a013c7c885030122288a017c02f001e20bc0208012805f004c0228f910a063172016c01300ba00d4508802d1f22140c27184df080210242658a2f002601bc7fa402d8526003c0228035142203e441c4029968a304c2288c1a801f079c02e80130d1a0f9403a800f04ba0f8401a873f05e20d9c003802d00523b9c833402990fe00a421d400f80261a341f282f1002601d434683e107ca0b1c7c8800f127a034c0a38f230f6a0bbc1b3802981061c22007c013006a1cfc00783670ee200663f78710801f004c346800f00ea1cfc1f2801902fa00d41e2841d10fe3dec23f8033005e2f6c6458d5100523da2017c457005d00ce5bd8b6116b2165c59e81a9006500be5bb8d69005e3242016c013002a1a341f0810b02a60d9c70840198026033c0498e7b00321cfc016402f835200ba03ac0130d1a03ea027c73f00250116002803511da013c2008045000a2414038c0131ff201be31d85a880bb3ffc009404f80263e4428180051c3a23c2023c0130642166c6ae40458eae004c00280351ffe23ec022807f11d90116002803511d210240098035000a23a4477804188663e4201fc02107b61dc201ec18308c611542248b86807335546b6843f1abd00d614d80128063001c829402d887221fa00ec0130cbe1cac80a401b80261a0c3d84017948a275406b8a408027005c3c08005006200740098038802f00b400e80170ab6006c2ad802d0062005c01a82a11ef20ed47598225041900d600e855b097a0a740c0803c806300741548031005a0114020803f0542))) (q (q (ReplayFast.packedGroup 6 0x281403e8a4c805b003c00f8045006210c40168a1b0baa011c0208059145500b6022804100aa00b402cc4c3000100b60168a7c80ab00c42188047001e140c70e84550001011e03a804680a7003c2818005120a007c476888311e100c6004800f0a0629cc00f8a2311062912016c00f0a06220a004c04501ca0024005c10300010026007801f001600b400280e500ee0124341800f0062073c02981010466015402e805904da051c035819900be123c23882ef02ce05a40048cf880bf01dc05c80f70295016634180c90022038c02c8ec301fe0d9445f405d81ca099413480d300b1015612289b70b91014e7588cb0806301dc072800f000a05340f281dd0062004405a8ec100a609a42ca808880630014135826d04820222016c07700921a0c5d289931f72012c1f78ac1105201e40b0866d00be11c45ca400b80ba03940078503000a018c02a802d14fa0184005402d80ba01540078503005a00c42b581d11085018e00784c314fa007c261800b001e140c00280618812214462e8914805b003c281807d005a208a02ec0450081015600f800e809b354c6a4845116e50116042800e808734ec68d83c71915003e0078000806f297c2618a86805f0154261807080370144302400f810e003c38e801b08be111c6ae401b810e003c38e8d8e801f003c043801b1a9e324c21f8d591dee35bc2bd85610081006e007808708a6111c6a4843b1dee15ec2238d49096635442ae8040803323ec2618906801f021c08a8045005e023405280810c7e003c00c863d0d0604fc27680370142011431e80810d06029400d8087000200fc05480af015a01342ea8dba807f382477b852e806f023451b80a5005e030c043808d0102011431f800f00321a0c05e80ab080a010c000402f811a0294022863f001e00640438397072a377464380d102e203d200cc06d012e026c436812301be0d6c07a400f814a023400c806d012e020c007401980c6011431f80a50036021c05e8019072a0e5c6ee8fa7036e00bc132801101f900be5d5820280330294046801b010e02f400c80c9002203547608edb005e10ec030402f800a04dc01f812e8033029400d8005005e0f6c0dc800500360374022863d01021a0c0438bab04660804135813f087213b400c402f800a011431e80810d06029400d808704da099409f805d09da02ac0578027015a1754198401b8312021c05280450c7e006c604808b072e3e9c031802f1a4a06dc01b4063810e02f40ff402f810e011400d863b1a2e02340478083005e018a047c0a5008a18fc00d863b1a2e16ac04780b301ad023e05280450c7e006c04583971f4e06240438c09011a156401bc377008a18ec2d5808d0002045412e8037088e112406d808e806f02340ba806f006e36f406d8dbb19d216d44ab40378a16117c77a80368117006c022863f014a022c0e28fa70129022e022863b0b56023405285a91a2e18fc00d818901161c140028e25017e020c05b815701c2257463f40ab800202a6054845f088e362a054cd990892361a00dc0a500da0204022863b0116062404380a903c6006c00080ef015612f407c40a9808a18ec68b80810b5210040c480a5010e02f40ff8285020e042405580c313de02a2084c06d000a011431d85ab0422351c67d8d3f0bca24447458e711231041e05e808703fe02940368f7b000203bc04080ab018602b405485051ae635642d98d7081df34f42238d4280c301b403040ed81de03b406540198032068a050c5070a162842030c061015a030c0508cea803300647dc40f981f224aa081c0430081006610d8018820301dc48f402781521024057400f801e319a009c027002503e60078116813b0274009404d801e013207bc485002503d6007824c81e705fc00940f1801e0b3a073c00f131903961908012815702ac00940e3801e04aa06fc00f07f1035e0078220819f08a400940cd9ff6004a064c00f089d026e007809a8187003c37a40c19c82004a05fc00f02b102f67318012816f003c24040b5801e37d2057c00f10dd02b600788768153003c38340a78f46004a052cac30025028e0079046812f003c44c4095801e2512049c00f046d02460078e42811b19fc00940879c02004a042c51d002502066fc801280ff198400940778cbe004a03ac689002501c600789a280df003c4d0406d801e0eea031c00f03e90166007830280ab003c4d940498cf2004a022c67d002500de007891c8063003c4d8401f8a36004a008c00f08c9002e016881e800f0dfc00940038a6214d425786d68003004c00180270026003c0038d570062348400f801100560ac4001866106760004022851d027a051c621810506aa305c06c810d062e390c6b440078026000c19d801100560004022851d1c1235840188d210562007c0038b77027a051c0a68c43020a305c64880d90e42069411884a31ad1001e009800300ca009a001c013001e00440158045006200dc02a813d028e05346218c171922000c2d8865f0642058c3d78d410d060eec0038e09031619141c78534800f172416c86028007004c007804500aa04f4621814d192206946b580311a42007c01b801100561474003843b1ac2355c25085b70016012400140558062004413540318026004400080450a3609745bb8d6b006211746a6871d07da00744344037801e125c69080370136) (ReplayFast.packedGroup 5 0x348c082831704ae394404e86830a6a05ec0be80111a5232640e38d468003003c002807f185e000402882ef0ae21b5c0d0812d03862cec1a98d23002e0c6c00c806904ae11d404e86830dee0fbc01c8015005a027a00cc00506762dfc5ac8b71169a2d5424f80c7058206aa004c009000a01fc06081fe8013001403f800f0676006400e813d020a094c0a68be10e6200ac12880f1087604cc0008a4500ce00241fa82bf018e07dc0d481a5188d007600980048033001400c801305ae001403f80c1001e04f412b8be10e620d3c128839f01e210ec0008133079200ba00cc00500fe0304007800d00222dfc694813d028e05346258c1d19320364062809d1af21a0c00c843907ee00fa00cc005189635dc19d8d5f00ce043403782db0445005e02b805b187d005669384551a350046006800f000a01fc060801f0a060b9c027833300fa20ec26e84cb04450036002807f001e007c0098e5104ca04f40348147048616ac1a982050b2200ec0bc80a28013323464a84fd1861001600880e501e601d4004800f000a003400f8019002a175401a801711e1005600c80110012003c09e813501ca0034014801f000a242c511809908120054026401980220024007813d026a03940068029003e03cc0028a4114e60dcc21880151aba2dd422e804c802b0024007813502723e9c0cb8011027a007c07280f3000a3ee420e87711f3e2e42008c0090022003400c888a80230054007801f0032002400e80110b9204a40978001009600f2008c00900ee01243418fa7002230940104015801200541688092802b009403b80091f4e00640248683002a309444580219c1214ca00ac009001e009403b801f0032008400a802301d203ac6e9815101961634025804d004e047a012c019004a222a00cc009027a003a008ce09004603ac7788536801b10e421d8023016204ba004c009001a03342c685a900223bcc3418e0900ee00cc774843505fe03b4299401180120034019801d04a6222a006c00906ee00440078033029a094c12e80310056000401b849d00820064218807b187e32240068216803300cc1088045001203cc0028018808300cc00882530422011400480f3000a026c7728133003300647388956806f0024019801104a603cc0228041003604cc01b404180660044129802b001203cc0228073006d00464458009006608940798025087600441354033808a003c00f80090b5e100401880f30a0600140008033098638745154031801203cc0228a3700b22932016c175087e010a004c05300620024007802d148217540208075003e005e5028409001e140c00b80fb18ba20ba020c503003e)) (q (ReplayFast.packedGroup 2 0x39c7a14003801e000409e8005014e091c50683150d06348c49f80028003001400080650025000600280130012003c77b800500fe030400d8001095e007c09e80690022024418b835504ae094c006809d02761a0c247800a8023003c0048ef7027a005c0a6800500fe030400d8001095e125c0588b3b06a6) (ReplayFast.packedGroup 1 0x7000a033c00280130002003c001813d028e053400280a7048e0c5405d8d230c5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25571 : (runProg 6 (evenMask 217) (s25571,get4 s25571 0) p25571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h104 h107 h109 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25571 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4973,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5758 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z7068,Z1712,Z1712⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z287,Z5272,Z287,Z287⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5863 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1937,(R Z7388 u104 104),Z1937,Z1937⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z469 76),Z5405,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1228,Z6478,Z1228,Z1228⟩,⟨Z2209,(R Z7648 u28 28),Z2209,Z2209⟩,Z3521⟩,⟨⟨Z654,Z5578,Z654,Z654⟩,⟨Z1447,Z6848,Z1447,Z1447⟩,⟨(R Z2505 u104 104),(R Z7774 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5019,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5781,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u100 100),(R Z7150 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨(R u71 Z319 71),(R Z5299 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z7469 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3324⟩,⟨⟨Z493,Z5454,Z493,Z493⟩,⟨Z1282,(R Z6622 u116 116),Z1282,Z1282⟩,⟨(R u109 Z2325 109),(R (R Z7692 u28 28) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3670⟩,⟨⟨Z705,(R (R (R Z5624 u63 63) u107 107) u127 127),Z705,Z705⟩,⟨Z1554,(R (R Z6876 u104 104) u116 116),Z1554,Z1554⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7799,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5045,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1820 36),(R Z7251 u28 28),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z340 7),Z5324,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z6086,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R Z7550 u116 116),Z2044,Z2044⟩,Z3385⟩,⟨⟨(R u76 Z584 76),Z5488,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R Z6726 u104 104),Z1369,Z1369⟩,⟨(R u126 Z2386 126),(R (R Z7736 u28 28) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3951⟩,⟨⟨(R u71 Z745 71),Z5712,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),Z6898,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2658,Z7831,Z2658,Z2658⟩,Z4683⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5213 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5847 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1836 36),Z7289,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z418 65),Z5375,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z6342 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7603 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨Z620,Z5519,Z620,Z620⟩,⟨Z1424,(R Z6796 u28 28),Z1424,Z1424⟩,⟨Z2463,(R (R Z7754 u28 28) u104 104),Z2463,Z2463⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u76 Z790 76),Z5738,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1655 u94 94),(R Z6997 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u36 Z2680 36),(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4989,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5769,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1726 36),Z7073,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2878⟩,⟨⟨Z291,(R Z5278 u107 107),Z291,Z291⟩,⟨Z1076,(R (R Z5868 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7437,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3301 126)⟩,⟨⟨Z476,Z5410,Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z6526 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z7655 u104 104),Z2245,Z2245⟩,Z3546⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5586 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6858 u104 104),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z7779,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5025 u107 107) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z5786,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z7168 u116 116),Z1765,Z1765⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),Z5304,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6010 u104 104),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z7481 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨(R u76 Z520 76),(R Z5460 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6650,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u109 Z2334 109),(R Z7696 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3756⟩,⟨⟨(R u7 Z714 7),(R (R Z5637 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,Z6885,Z1574,Z1574⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7809 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5050 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z958,Z958⟩,⟨(R u36 Z1824 36),(R (R Z7255 u28 28) u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z344 7),Z5341,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z6118,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z7568 u28 28),Z2083,Z2083⟩,Z3412⟩,⟨⟨(R u76 Z588 76),(R (R Z5493 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R Z6743 u104 104),Z1381,Z1381⟩,⟨(R u126 Z2393 126),(R Z7741 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4079⟩,⟨⟨(R u71 Z751 71),(R (R Z5716 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6916,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),(R (R Z7844 u104 104) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5218 u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5851 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1871,Z7304,Z1871,Z1871⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z427 65),Z5379,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z6374,Z1212,Z1212⟩,⟨Z2177,Z7614,Z2177,Z2177⟩,Z3469⟩,⟨⟨Z628,Z5545,Z628,Z628⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6813 u104 104),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7760 u28 28) u104 104),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4274⟩,⟨⟨(R u76 Z797 76),(R (R Z5742 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),Z7002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z5773 u63 63) u127 127),Z864,Z864⟩,⟨Z1744,(R Z7128 u28 28),Z1744,Z1744⟩,Z2897⟩,⟨⟨(R Z295 u69 69),(R Z5283 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1088,(R (R Z5872 u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7448 u28 28) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1268 121),(R (R Z6550 u28 28) u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2253 36),Z7667,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3613⟩,⟨⟨Z683,(R (R Z5607 u63 63) u127 127),Z683,Z683⟩,⟨Z1487,Z6865,Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R Z7785 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,(R (R Z5798 u107 107) u117 117),Z910,Z910⟩,⟨(R u36 Z1773 36),(R Z7192 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z331 71),(R Z5308 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z6038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z7503,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨(R u76 Z573 76),Z5468,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1336 u94 94),(R Z6686 u104 104),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7713 u104 104),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3825⟩,⟨⟨(R u7 Z722 7),(R (R Z5642 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,Z6889,Z1584,Z1584⟩,⟨Z2613,(R Z7813 u116 116),Z2613,Z2613⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z87,(R (R Z5055 u63 63) u127 127),Z87,Z87⟩,⟨(R u84 Z998 84),Z5838,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1828 36),Z7262,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3018⟩,⟨⟨(R u71 Z365 71),(R (R Z5351 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z6154,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z7590 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨(R u76 Z592 76),Z5497,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1389,(R Z6759 u104 104),Z1389,Z1389⟩,⟨Z2408,(R Z7745 u28 28),Z2408,Z2408⟩,Z4098⟩,⟨⟨Z774,(R Z5722 u107 107),Z774,Z774⟩,⟨Z1638,(R Z6954 u104 104),Z1638,Z1638⟩,⟨Z2667,(R Z7851 u116 116),Z2667,Z2667⟩,Z4721⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5241,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5855,Z1032,Z1032⟩,⟨(R u109 Z1899 109),Z7339,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3103⟩,⟨⟨Z436,(R (R (R Z5389 u63 63) u107 107) u127 127),Z436,Z436⟩,⟨(R u84 Z1219 84),(R Z6410 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2187,(R Z7623 u104 104),Z2187,Z2187⟩,Z3475⟩,⟨⟨(R u109 Z635 109),(R Z5552 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u76 Z1432 76),(R Z6839 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2487,(R (R Z7764 u28 28) u116 116),Z2487,Z2487⟩,Z4286⟩,⟨⟨(R u76 Z802 76),(R Z5748 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1694 65),(R Z7020 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5012 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z5777,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R Z7134 u28 28),Z1757,Z1757⟩,Z2913⟩,⟨⟨(R u7 Z309 7),(R Z5294 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5978,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),(R Z7452 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319⟩,⟨⟨Z484,(R Z5427 u117 117),Z484,Z484⟩,⟨(R u121 Z1276 121),Z6586,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2281 76),(R Z7683 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3661⟩,⟨⟨(R Z701 u94 94),Z5612,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6871,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,(R Z7792 u116 116),Z2560,Z2560⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5041 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R Z5802 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7217 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5312 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6058,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2035 36),(R (R Z7529 u28 28) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3376⟩,⟨⟨(R u76 Z579 76),(R Z5475 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1340 u94 94),(R Z6710 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7729,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3899⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,Z6893,Z1600,Z1600⟩,⟨Z2632,(R (R Z7825 u104 104) u116 116),Z2632,Z2632⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5202,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1832 36),Z7277,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z389 1),Z5367,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,Z6234,Z1184,Z1184⟩,⟨Z2145,(R Z7594 u28 28),Z2145,Z2145⟩,Z3428⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1393,(R Z6783 u28 28),Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7750 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4115⟩,⟨⟨(R Z783 u12 12),Z5733,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1642,(R Z6972 u28 28),Z1642,Z1642⟩,(R u36 Z2672 36),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5264 u117 117),Z268,Z268⟩,⟨Z1051,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1051,Z1051⟩,⟨Z1924,(R Z7356 u28 28),Z1924,Z1924⟩,(R Z3119 u116 116)⟩,⟨⟨Z459,Z5401,Z459,Z459⟩,⟨Z1224,Z6450,Z1224,Z1224⟩,⟨Z2198,Z7636,Z2198,Z2198⟩,Z3503⟩,⟨⟨(R u109 Z644 109),Z5566,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6844 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2501 u104 104),(R (R Z7768 u28 28) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z4307⟩,⟨⟨(R u1 Z814 1),(R (R Z5752 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R (R Z7029 u104 104) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2851 u63 63),Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4975 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5759 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,Z7070,Z1720,Z1720⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z288,(R Z5273 u117 117),Z288,Z288⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7393 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z470 76),Z5406,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,(R Z6486 u116 116),Z1232,Z1232⟩,⟨Z2242,(R Z7649 u28 28),Z2242,Z2242⟩,Z3524⟩,⟨⟨Z657,(R (R Z5580 u63 63) u127 127),Z657,Z657⟩,⟨Z1461,Z6849,Z1461,Z1461⟩,⟨(R Z2506 u104 104),Z7776,(R Z2506 u104 104),(R Z2506 u104 104)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5020 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R (R Z5782 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1762 u100 100),(R Z7153 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,⟨⟨(R u71 Z320 71),Z5301,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5998,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z7470,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3325⟩,⟨⟨(R Z514 u12 12),(R Z5455 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1288,(R Z6634 u104 104),Z1288,Z1288⟩,⟨(R u109 Z2326 109),(R Z7693 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3691⟩,⟨⟨(R u7 Z707 7),Z5633,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,(R Z6879 u116 116),Z1555,Z1555⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7800,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5046 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z5808 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1821 36),(R (R Z7252 u28 28) u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z5326 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z6090,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2047 36),(R Z7557 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3386⟩,⟨⟨(R u76 Z585 76),Z5489,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1372,(R Z6729 u116 116),Z1372,Z1372⟩,⟨(R u126 Z2388 126),(R Z7737 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z3959 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5713 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),(R Z6899 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2659,(R Z7832 u116 116),Z2659,Z2659⟩,Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5215,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5848 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1837 36),Z7295,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z421 65),Z5376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z6354,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7604,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨(R Z621 u45 45),Z5532,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1425 84),Z6798,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2472,(R Z7756 u28 28),Z2472,Z2472⟩,Z4262⟩,⟨⟨(R u76 Z791 76),(R Z5739 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1656 u94 94),(R (R Z6999 u28 28) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u36 Z2683 36),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4990 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5770 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z7097 u28 28),Z1729,Z1729⟩,Z2884⟩,⟨⟨Z292,(R Z5279 u107 107),Z292,Z292⟩,⟨Z1077,(R Z5869 u117 117),Z1077,Z1077⟩,⟨Z1957,(R Z7445 u28 28),Z1957,Z1957⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z477 76),(R (R Z5411 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),Z6530,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2247 36),Z7656,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3547⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5598,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6859,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R Z7780 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5026 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R Z5787 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1767 36),Z7173,(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),Z5305,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6022 u116 116),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z7484 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨(R u76 Z522 76),(R (R Z5463 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6666 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u109 Z2336 109),Z7698,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3757⟩,⟨⟨(R u7 Z716 7),(R Z5639 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1580,Z6886,Z1580,Z1580⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7810 u104 104) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5051 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R Z5814 u107 107),Z961,Z961⟩,⟨(R u36 Z1825 36),(R Z7256 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z361 71),Z5345,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z6126,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z7578 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨(R u76 Z589 76),Z5494,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1384,(R Z6746 u116 116),Z1384,Z1384⟩,⟨(R u126 Z2394 126),(R Z7742 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4083⟩,⟨⟨Z758,(R Z5718 u107 107),Z758,Z758⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6920,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2663 u116 116),(R Z7845 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5219,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5852 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1893 u45 45),(R Z7322 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z428 65),Z5380,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),(R Z6382 u104 104),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2183,Z7615,Z2183,Z2183⟩,Z3470⟩,⟨⟨(R u109 Z629 109),Z5546,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u84 Z1429 84),(R Z6816 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4275⟩,⟨⟨Z799,(R Z5743 u117 117),Z799,Z799⟩,⟨(R u1 Z1672 1),Z7008,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5008 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5774,Z882,Z882⟩,⟨Z1746,(R Z7130 u28 28),Z1746,Z1746⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5954,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7449 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z481 76),Z5415,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),(R Z6554 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z7668 u104 104),Z2254,Z2254⟩,Z3645⟩,⟨⟨Z689,(R Z5608 u107 107),Z689,Z689⟩,⟨Z1490,Z6866,Z1490,Z1490⟩,⟨(R u121 Z2547 121),(R Z7787 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5037,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R Z5799 u107 107),Z915,Z915⟩,⟨Z1791,Z7193,Z1791,Z1791⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z6042,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z7522 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨(R u76 Z574 76),Z5471,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1337 u94 94),Z6690,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7723 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3854⟩,⟨⟨(R u7 Z723 7),Z5644,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,Z6890,Z1585,Z1585⟩,⟨Z2619,(R Z7817 u116 116),Z2619,Z2619⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5056 u63 63) u127 127),Z88,Z88⟩,⟨(R u84 Z999 84),(R Z5839 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1829 36),(R Z7267 u104 104),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z366 71),Z5363,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z6158,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7591 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3424⟩,⟨⟨(R u76 Z593 76),(R (R Z5498 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1390,(R Z6762 u116 116),Z1390,Z1390⟩,⟨(R Z2423 u45 45),(R (R Z7746 u28 28) u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R Z4106 u117 117)⟩,⟨⟨Z778,(R Z5723 u107 107),Z778,Z778⟩,⟨Z1639,(R Z6961 u28 28),Z1639,Z1639⟩,⟨Z2668,(R Z7852 u116 116),Z2668,Z2668⟩,(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R Z5856 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u109 Z1902 109),Z7340,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3107⟩,⟨⟨Z440,Z5397,Z440,Z440⟩,⟨(R u84 Z1220 84),Z6422,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2188,(R (R Z7625 u104 104) u116 116),Z2188,Z2188⟩,Z3495⟩,⟨⟨Z637,(R Z5553 u107 107),Z637,Z637⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6840 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2490,(R Z7765 u28 28),Z2490,Z2490⟩,Z4290⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1695 65),Z7021,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2828,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5015,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R (R Z5778 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R (R Z7135 u28 28) u116 116),Z1758,Z1758⟩,(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z314 7),Z5296,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5982,Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z7463 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3320⟩,⟨⟨Z485,Z5429,Z485,Z485⟩,⟨(R u121 Z1277 121),Z6602,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2284 76),(R Z7689 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3663⟩,⟨⟨(R Z702 u94 94),Z5615,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6872 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2563,Z7793,Z2563,Z2563⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R (R Z5803 u107 107) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7220,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),Z5320,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z6070,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2036 36),(R Z7530 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3378⟩,⟨⟨(R u76 Z580 76),(R (R Z5477 u107 107) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1341,Z6713,Z1341,Z1341⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7733 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3911⟩,⟨⟨(R u71 Z739 71),Z5650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u127 127),Z6894,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2651,(R Z7828 u116 116),Z2651,Z2651⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5204 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5843 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1833 36),(R Z7283 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),(R Z5369 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,Z6278,Z1191,Z1191⟩,⟨Z2151,(R (R Z7595 u28 28) u116 116),Z2151,Z2151⟩,Z3430⟩,⟨⟨(R u76 Z597 76),Z5506,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1421,Z6786,Z1421,Z1421⟩,⟨Z2454,(R Z7751 u28 28),Z2454,Z2454⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z784 u12 12),(R Z5734 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1652,(R Z6993 u28 28),Z1652,Z1652⟩,(R u36 Z2674 36),Z4930⟩⟩,⟨⟨⟨Z269,(R (R Z5267 u63 63) u127 127),Z269,Z269⟩,⟨Z1054,Z5860,Z1054,Z1054⟩,⟨Z1925,(R Z7358 u28 28),Z1925,Z1925⟩,Z3120⟩,⟨⟨(R Z461 u12 12),(R (R Z5402 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),Z6462,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2204,(R Z7643 u28 28),Z2204,Z2204⟩,Z3505⟩,⟨⟨(R Z646 u69 69),(R (R Z5571 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1438 84),(R Z6845 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2502 u104 104),Z7769,(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5754 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z7032 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2857,Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4977,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1723 36),Z7071,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2876 u127 127)⟩,⟨⟨Z289,Z5275,Z289,Z289⟩,⟨(R (R Z1074 u69 69) u117 117),Z5866,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7413 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 Z3205 126)⟩,⟨⟨Z472,(R (R Z5407 u63 63) u127 127),Z472,Z472⟩,⟨Z1235,(R Z6514 u104 104),Z1235,Z1235⟩,⟨Z2243,(R (R Z7650 u28 28) u116 116),Z2243,Z2243⟩,Z3525⟩,⟨⟨Z663,(R (R (R Z5583 u63 63) u117 117) u127 127),Z663,Z663⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6851 u104 104),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z7777 u104 104),Z2507,Z2507⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5022 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z5784 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1763,(R Z7156 u116 116),Z1763,Z1763⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5302 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),Z6002,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z7472 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨(R Z515 u12 12),Z5458,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6638,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u109 Z2330 109),(R Z7694 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3692⟩,⟨⟨(R u7 Z710 7),(R Z5634 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1556,(R Z6881 u116 116),Z1556,Z1556⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7801 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5047 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1822 36),(R Z7253 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),Z5334,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z6094 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2048 36),(R (R Z7559 u104 104) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3388⟩,⟨⟨(R u76 Z586 76),(R Z5490 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,(R Z6738 u28 28),Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R (R Z7739 u28 28) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4058⟩,⟨⟨(R u71 Z748 71),Z5714,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z6900,Z1606,Z1606⟩,⟨(R Z2660 u116 116),(R (R Z7835 u104 104) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5216,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u36 Z1838 36),(R Z7297 u28 28),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u65 Z422 65),Z5377,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),Z6358,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2164,(R Z7607 u104 104),Z2164,Z2164⟩,Z3447⟩,⟨⟨(R Z625 u45 45),(R (R Z5541 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u76 Z1426 76),(R Z6808 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7757 u28 28) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4263⟩,⟨⟨(R u76 Z795 76),Z5740,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1658 u94 94),(R Z7000 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2735,(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5002,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5771,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1732,(R Z7108 u28 28),Z1732,Z1732⟩,Z2885⟩,⟨⟨Z293,(R (R Z5281 u107 107) u117 117),Z293,Z293⟩,⟨Z1079,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1079,Z1079⟩,⟨Z1968,(R Z7446 u28 28),Z1968,Z1968⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z478 76),(R Z5412 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1251 57),(R Z6538 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,(R Z7658 u116 116),Z2248,Z2248⟩,Z3550⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5602,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,(R Z6861 u116 116),Z1484,Z1484⟩,⟨(R u121 Z2535 121),Z7781,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5027 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R (R Z5788 u63 63) u127 127),Z907,Z907⟩,⟨(R u36 Z1768 36),(R Z7178 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z5306 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,Z6026,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z7486 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨(R u76 Z525 76),Z5466,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6674 u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u109 Z2339 109),Z7705,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3823⟩,⟨⟨(R u7 Z719 7),Z5640,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,Z6887,Z1581,Z1581⟩,⟨(R Z2611 u118 118),(R Z7811 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R (R Z5815 u63 63) u107 107) u127 127),Z969,Z969⟩,⟨(R u36 Z1826 36),Z7258,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z362 71),Z5347,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z6134,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7588 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3415⟩,⟨⟨(R u76 Z590 76),(R Z5495 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1385,(R Z6754 u28 28),Z1385,Z1385⟩,⟨Z2401,(R (R Z7743 u28 28) u104 104),Z2401,Z2401⟩,(R Z4087 u107 107)⟩,⟨⟨Z761,(R Z5719 u107 107),Z761,Z761⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6922 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2664 u116 116),(R (R Z7846 u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5221 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5853 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1894,(R Z7333 u28 28),Z1894,Z1894⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z430 65),(R (R Z5381 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),Z6386,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2185,(R Z7616 u116 116),Z2185,Z2185⟩,Z3471⟩,⟨⟨Z631,Z5549,Z631,Z631⟩,⟨(R u76 Z1430 76),Z6822,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2484,(R (R Z7762 u28 28) u104 104),Z2484,Z2484⟩,(R Z4278 u107 107)⟩,⟨⟨Z800,Z5744,Z800,Z800⟩,⟨(R u65 Z1689 65),(R Z7017 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z5775 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z7131 u28 28),Z1755,Z1755⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z297 u69 69),Z5292,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5962,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7450 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z482 76),(R (R Z5416 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),(R (R Z6562 u28 28) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2256 36),(R Z7671 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3649⟩,⟨⟨Z693,Z5610,Z693,Z693⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6867 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z7789 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5038 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5800 u107 107),Z917,Z917⟩,⟨Z1803,Z7199,Z1803,Z1803⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5310,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),Z6046,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R (R Z7526 u28 28) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u76 Z576 76),(R (R Z5472 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1338,(R Z6694 u116 116),Z1338,Z1338⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7725 u104 104) u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3866⟩,⟨⟨(R u7 Z725 7),(R (R Z5646 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R Z6891 u28 28),Z1590,Z1590⟩,⟨Z2620,(R Z7821 u116 116),Z2620,Z2620⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5195,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),Z5840,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1830 36),(R Z7273 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z368 71),(R Z5364 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z6218,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7592 u28 28) u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3425⟩,⟨⟨(R u76 Z594 76),Z5500,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1391,(R Z6769 u28 28),Z1391,Z1391⟩,⟨(R u109 Z2429 109),(R Z7747 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R Z4107 u117 117)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,Z6962,Z1640,Z1640⟩,(R u36 Z2669 36),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5245,Z247,Z247⟩,⟨Z1046,(R Z5857 u117 117),Z1046,Z1046⟩,⟨(R u109 Z1908 109),(R Z7353 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3116⟩,⟨⟨Z457,Z5398,Z457,Z457⟩,⟨(R u84 Z1221 84),Z6434,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,(R Z7630 u116 116),Z2194,Z2194⟩,Z3498⟩,⟨⟨(R u109 Z638 109),(R Z5557 u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u84 Z1435 84),(R Z6841 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2493,(R (R Z7766 u28 28) u116 116),Z2493,Z2493⟩,(R Z4298 u117 117)⟩,⟨⟨Z808,Z5750,Z808,Z808⟩,⟨(R u65 Z1698 65),(R Z7027 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2829,(R (R Z4951 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R Z5779 u117 117),Z897,Z897⟩,⟨(R Z1759 u100 100),(R Z7136 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R u7 Z316 7),(R (R Z5297 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5986,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z7464,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨Z486,Z5436,Z486,Z486⟩,⟨(R u121 Z1279 121),(R Z6610 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),(R Z7690 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3665⟩,⟨⟨(R Z703 u94 94),(R (R Z5616 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1499 u125 125),(R Z6874 u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R Z7796 u116 116),Z2576,Z2576⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5043 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z5804 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1817 u107 107),(R Z7249 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),Z5321,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z6074,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2041 36),Z7531,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3382⟩,⟨⟨(R u76 Z581 76),(R Z5478 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1355,(R Z6721 u28 28),Z1355,Z1355⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7734 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3935⟩,⟨⟨(R u71 Z740 71),(R (R Z5652 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u127 127),Z6895,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2655,Z7829,Z2655,Z2655⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5206,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5844,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1834 36),(R (R Z7285 u104 104) u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z398 1),Z5371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z6294,Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7596 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3441⟩,⟨⟨(R u76 Z598 76),(R (R Z5507 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1422 84),(R Z6788 u104 104),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2459,(R (R Z7752 u28 28) u116 116),Z2459,Z2459⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u76 Z785 76),Z5736,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),(R Z6995 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2677,Z4931⟩⟩,⟨⟨⟨Z270,Z5270,Z270,Z270⟩,⟨Z1060,(R (R Z5861 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1928,(R Z7378 u104 104),Z1928,Z1928⟩,(R Z3121 u116 116)⟩,⟨⟨(R Z462 u12 12),Z5403,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1226 84),Z6466,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2207,(R Z7646 u28 28),Z2207,Z2207⟩,Z3517⟩,⟨⟨Z652,Z5575,Z652,Z652⟩,⟨(R u76 Z1439 76),(R (R Z6846 u28 28) u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2503,(R Z7771 u104 104),Z2503,Z2503⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5755 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z7035,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2858,(R (R Z4965 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4978 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z5768,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1724 36),(R Z7072 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z290,(R (R Z5276 u63 63) u127 127),Z290,Z290⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5867 u63 63) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7434 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨Z473,Z5409,Z473,Z473⟩,⟨(R u57 Z1239 57),Z6518,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2244 36),Z7652,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3545⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5584,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6856,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z7778,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5023 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z904 84),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),(R (R Z7165 u104 104) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z322 71),(R Z5303 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6006,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z7479 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3327⟩,⟨⟨Z519,Z5459,Z519,Z519⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6646 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u109 Z2332 109),(R (R Z7695 u28 28) u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3696⟩,⟨⟨(R u7 Z713 7),Z5636,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,Z6884,Z1558,Z1558⟩,⟨Z2596,(R Z7808 u104 104),Z2596,Z2596⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5049,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R (R Z5812 u107 107) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1823 36),(R Z7254 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z343 7),(R (R Z5339 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z6114,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R Z7562 u116 116),Z2054,Z2054⟩,Z3390⟩,⟨⟨(R u76 Z587 76),Z5492,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1379,Z6741,Z1379,Z1379⟩,⟨(R u126 Z2391 126),(R Z7740 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4067⟩,⟨⟨(R u71 Z749 71),Z5715,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R Z6907 u28 28),Z1614,Z1614⟩,⟨(R Z2661 u116 116),(R Z7838 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5217,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5850,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u36 Z1839 36) u164 164),Z7298,(R (R u36 Z1839 36) u164 164),(R (R u36 Z1839 36) u164 164)⟩,Z3071⟩,⟨⟨(R u65 Z424 65),(R Z5378 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z6370,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2173,(R Z7613 u104 104),Z2173,Z2173⟩,Z3449⟩,⟨⟨Z626,Z5544,Z626,Z626⟩,⟨Z1427,Z6811,Z1427,Z1427⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7759 u28 28) u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4271⟩,⟨⟨(R u76 Z796 76),Z5741,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,Z7001,Z1659,Z1659⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5003 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5772,Z859,Z859⟩,⟨Z1743,(R Z7118 u28 28),Z1743,Z1743⟩,Z2888⟩,⟨⟨(R Z294 u69 69),(R Z5282 u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1082,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1082,Z1082⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7447 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z479 76),(R Z5413 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1265 121),(R Z6542 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),Z7659,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3611⟩,⟨⟨Z680,Z5606,Z680,Z680⟩,⟨Z1485,(R Z6864 u104 104),Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z7782 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R Z5796 u107 107),Z909,Z909⟩,⟨(R u36 Z1770 36),Z7179,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z330 71),(R Z5307 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z6030,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z7491 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨(R Z545 u107 107),Z5467,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1322,(R (R Z6682 u104 104) u116 116),Z1322,Z1322⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7707 u104 104),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3824⟩,⟨⟨(R u7 Z720 7),Z5641,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1582,Z6888,Z1582,Z1582⟩,⟨(R (R Z2612 u116 116) u118 118),Z7812,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1827 36),Z7261,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z363 71),Z5350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z6142,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z7589 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3418⟩,⟨⟨(R u76 Z591 76),Z5496,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1388,Z6757,Z1388,Z1388⟩,⟨Z2406,(R Z7744 u28 28),Z2406,Z2406⟩,Z4094⟩,⟨⟨Z768,(R (R Z5721 u107 107) u117 117),Z768,Z768⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6936 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,(R Z7849 u116 116),Z2665,Z2665⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5234 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5854,Z1023,Z1023⟩,⟨Z1898,(R Z7338 u104 104),Z1898,Z1898⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z431 65),(R Z5387 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,(R Z6394 u116 116),Z1217,Z1217⟩,⟨Z2186,(R Z7618 u104 104),Z2186,Z2186⟩,Z3472⟩,⟨⟨(R u109 Z632 109),(R (R Z5550 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u84 Z1431 84),Z6832,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2486,(R Z7763 u28 28),Z2486,Z2486⟩,(R Z4279 u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z5747 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1692 65),Z7019,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5011 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5776,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R (R Z7132 u28 28) u104 104),Z1756,Z1756⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z298 u69 69),Z5293,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5974,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1977,(R (R Z7451 u28 28) u116 116),Z1977,Z1977⟩,Z3317⟩,⟨⟨Z483,(R (R Z5417 u63 63) u127 127),Z483,Z483⟩,⟨(R u121 Z1274 121),(R Z6566 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2259 36),(R (R Z7680 u104 104) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3651⟩,⟨⟨(R Z699 u94 94),Z5611,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6869 u104 104),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),Z7791,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R (R (R Z5801 u63 63) u107 107) u127 127),Z928,Z928⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7205 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5311 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z6054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z7527 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u76 Z577 76),(R Z5474 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1339 u94 94),Z6698,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7728 u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3868⟩,⟨⟨(R u71 Z733 71),(R Z5648 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z6892,Z1591,Z1591⟩,⟨Z2623,(R Z7823 u104 104),Z2623,Z2623⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5201,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z5841,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1831 36),(R Z7276 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,Z5366,Z387,Z387⟩,⟨Z1182,(R Z6226 u116 116),Z1182,Z1182⟩,⟨Z2136,(R Z7593 u28 28),Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u76 Z595 76),(R (R Z5502 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1392,Z6772,Z1392,Z1392⟩,⟨(R u109 Z2431 109),(R (R Z7749 u28 28) u104 104),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z4114⟩,⟨⟨(R Z780 u12 12),Z5732,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1641,Z6968,Z1641,Z1641⟩,Z2671,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5246 u63 63) u127 127),Z267,Z267⟩,⟨Z1050,(R Z5858 u117 117),Z1050,Z1050⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7354 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z3118 u116 116)⟩,⟨⟨Z458,(R Z5399 u117 117),Z458,Z458⟩,⟨Z1223,Z6446,Z1223,Z1223⟩,⟨Z2196,Z7631,Z2196,Z2196⟩,Z3501⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u76 Z1436 76),(R (R Z6843 u28 28) u104 104),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2499,(R Z7767 u28 28),Z2499,Z2499⟩,(R Z4299 u117 117)⟩,⟨⟨Z811,(R (R Z5751 u63 63) u127 127),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z7028 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2850 u63 63),(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z5780,Z899,Z899⟩,⟨(R Z1760 u100 100),(R Z7147 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z317 7),Z5298,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R Z5990 u28 28),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7465,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3323⟩,⟨⟨Z491,(R (R Z5442 u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1280 121),Z6614,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7691 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3666⟩,⟨⟨(R Z704 u94 94),(R Z5618 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1553,(R Z6875 u104 104),Z1553,Z1553⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7798 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R Z5805 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1819 36),(R Z7250 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z339 7),Z5322,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z6082 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2042 36),(R Z7547 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3384⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1358,Z6724,Z1358,Z1358⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7735 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3947⟩,⟨⟨(R u71 Z742 71),(R Z5708 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),(R Z6896 u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2656,(R Z7830 u116 116),Z2656,Z2656⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5207 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1835 36),(R Z7288 u116 116),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5372 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,Z6334,Z1202,Z1202⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7598,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨Z599,(R (R Z5508 u63 63) u127 127),Z599,Z599⟩,⟨(R u76 Z1423 76),(R Z6791 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2461,(R Z7753 u28 28),Z2461,Z2461⟩,Z4231⟩,⟨⟨Z788,(R (R Z5737 u63 63) u127 127),Z788,Z788⟩,⟨(R Z1654 u94 94),(R (R Z6996 u28 28) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u36 Z2678 36),Z4932⟩⟩,⟨⟨⟨Z286,Z5271,Z286,Z286⟩,⟨(R Z1070 u69 69),(R (R Z5862 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1931,(R Z7381 u116 116),Z1931,Z1931⟩,(R Z3123 u116 116)⟩,⟨⟨(R u76 Z467 76),(R Z5404 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1227 84),(R Z6474 u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2208,(R (R Z7647 u28 28) u104 104),Z2208,Z2208⟩,Z3519⟩,⟨⟨Z653,(R (R Z5576 u63 63) u127 127),Z653,Z653⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6847 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2504 u104 104),Z7772,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u1 Z827 1),(R (R Z5757 u107 107) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,(R Z7058 u28 28),Z1706,Z1706⟩,(R (R Z2872 u117 117) u127 127),Z4972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25571 ok25571)
