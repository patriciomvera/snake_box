import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 131953610063926) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 855785093397463048) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070875) (lf 882806693846089776) (lf 14967070875) (lf 14967070875))) (node (node (lf 1155085) (lf 12214255627) (lf 1155085) (lf 1155085)) (node (lf 10846928735012479320070) (lf 14227767368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7121298999747529801888) (lf 7969714092754625363980) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720846502) (lf 7969885260326791331908) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7674638256168252833928) (lf 918820090991411228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (node (lf 40136939708425) (lf 7674737328758622568468) (lf 40136939708425) (lf 40136939708425)) (lf 2007251)) (node (node (lf 12416360585) (lf 864790089333997620) (lf 12416360585) (lf 12416360585)) (node (lf 103915996995749) (lf 134704134553680) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178579089) (lf 972878685319921696) (lf 132505178579089) (lf 132505178579089)) (lf 3211529))) (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 35736342732817) (lf 12482838586) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058221) (lf 7674728314962298044424) (lf 12685058221) (lf 12685058221)) (node (lf 14967062734) (lf 972874283515314224) (lf 14967062734) (lf 14967062734))) (node (node (lf 918828891648401540) (lf 119855827861576) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508041) (lf 16643981384) (lf 12416508041) (lf 12416508041)) (node (lf 1859779) (lf 765688909446594572) (lf 1859779) (lf 1859779)) (node (lf 13282196226605860044872) (lf 999913473465630800) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 1103458883646619656) (lf 12819226791) (lf 12819226791)) (node (lf 57730333745161) (lf 972878684648833046) (lf 57730333745161) (lf 57730333745161)) (lf 8121147447)) (node (node (lf 85232590831888008332066826) (lf 125356405981236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 134704670769240) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 828755800930730020) (lf 14698569923) (lf 14698569923)) (lf 3326223))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (node (lf 106115691405487) (lf 5534689831825006821388) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 999907981276201030) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 10994520702000933650442) (lf 8855464088253328293964) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125908377182403) (lf 855760901994168332) (lf 125908377182403) (lf 125908377182403)) (lf 16175194287)) (node (node (lf 12147990677) (lf 102266124582956) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607919) (lf 134702523580428) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832771277) (lf 828750302701420570) (lf 14832771277) (lf 14832771277)) (lf 136905775325369)) (node (node (lf 981886983818403986) (lf 8486340043499488362550) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361651925142) (lf 8191020976244990836744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 855785095410728998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277083))) (node (node (node (lf 1122439) (lf 819754091852234763) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 125357211287616) (lf 11611185315) (lf 11611185315)) (node (lf 35738289045536) (lf 6272568601973985820684) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731273482311) (lf 8191237178713918963774) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 2214731785) (lf 8043555121041219354652) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309580) (lf 8855464092651374805076) (lf 26391299309580) (lf 26391299309580)) (node (lf 56630687883331) (lf 7305604288900155785236) (lf 56630687883331) (lf 56630687883331)) (lf 132507191877809)) (node (node (lf 12282159251) (lf 119858310889516) (lf 12282159251) (lf 12282159251)) (node (lf 3557187603) (lf 1103490771497566246) (lf 3557187603) (lf 3557187603)) (node (lf 14027448519) (lf 891797395594592282) (lf 14027448519) (lf 14027448519)) (lf 7919616062)) (node (node (lf 103914386137229) (lf 1080963973643829302) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515701) (lf 7305631303900850290696) (lf 1515701) (lf 1515701)) (node (lf 66526426865737) (lf 8191246172719034187814) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)))) (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 10805829783) (lf 8855473083357955145782) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221098) (lf 972878683709308936) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853197) (lf 999900284157935664) (lf 14832853197) (lf 14832853197))) (node (node (lf 81000833945388945089052676) (lf 102263641669690) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 1117009263874179144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933327044768) (lf 7969732107153134878732) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 8191327254005001420868) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422724115) (lf 1026906483658915868) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 9150612001129799385178) (lf 4228243499) (lf 4228243499)) (node (lf 57730333745223) (lf 936830093333495828) (lf 57730333745223) (lf 57730333745223)) (lf 1859795)) (node (node (lf 14563942537) (lf 98961818452020) (lf 14563942537) (lf 14563942537)) (node (lf 9002857885867424759972) (lf 134706147819630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080978823360118928) (lf 7231979448788838760480) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 10805829789) (lf 7822338323837052616762) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 8781532959386884407304) (lf 1564735) (lf 1564735)) (node (lf 14966964382) (lf 936853188446388286) (lf 14966964382) (lf 14966964382))) (node (node (lf 139271) (lf 13690830859) (lf 139271) (lf 139271)) (node (lf 12416589961) (lf 1080990361923141704) (lf 12416589961) (lf 12416589961)) (node (lf 55530505150531) (lf 855785093665898508) (lf 55530505150531) (lf 55530505150531)) (lf 1859755)) (node (node (lf 46732801187861) (lf 9150620974244193681436) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 1103489669972656136) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679555) (lf 7305766419586253045782) (lf 1679555) (lf 1679555)) (lf 7986798679)) (node (node (lf 102815008792731) (lf 8486529193584326639668) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 5903588682303826657288) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 855785095276511268) (lf 48933972369429) (lf 48933972369429)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 819740897712504843) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 9150666026733141884986) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309487) (lf 6124985642184786214924) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 999913478834339920) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 16107044875) (lf 1302663) (lf 1302663)) (node (lf 11611234467) (lf 9150666036628746534988) (lf 11611234467) (lf 11611234467)) (node (lf 125908377182341) (lf 8191246158425383026700) (lf 125908377182341) (lf 125908377182341)) (lf 1080995317645164718)) (node (node (lf 14295670933) (lf 954857684640268332) (lf 14295670933) (lf 14295670933)) (node (lf 106114751766673) (lf 1103472078591655956) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301381) (lf 720660609754202138) (lf 121510062301381) (lf 121510062301381)) (lf 1121531563521802424)) (node (node (lf 18143888236557) (lf 7822284278442500816950) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 7305586267904576503816) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106587207) (lf 972878685722574886) (lf 48934106587207) (lf 48934106587207)) (lf 3277089))) (node (node (node (lf 1122313) (lf 98965106786356) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 8855464081656258527296) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389105) (lf 6272586616372495335436) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 7969885257028256448574) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 9150666041026793046100) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 7305631310497920057364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507124760752)) (node (node (lf 10805764245) (lf 8486529189186280128556) (lf 10805764245) (lf 10805764245)) (node (lf 12148170915) (lf 1103496269324222506) (lf 12148170915) (lf 12148170915)) (node (lf 1827023) (lf 738678306798600224) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 8117414157133615939732) (lf 9150503894947532996662) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 7305649318299359805448) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486494280) (lf 8191327237512327004198) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3178801)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 7822284280641524072506) (lf 12819095707) (lf 12819095707)) (node (lf 855786745484361882) (lf 7231979435594699227144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 8191210149419573297200) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479126669) (lf 954868679756480523) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503581351) (lf 131948912230472) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 8191102043237306908684) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 8191327255104513048646) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (node (lf 57729796874309) (lf 828750302432985110) (lf 57729796874309) (lf 57729796874309)) (lf 2040053)) (node (node (lf 972865490509791368) (lf 1080962874132201524) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9002857885867424645268) (lf 1103500669115629636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 7305793446681575456800) (lf 5839167571) (lf 5839167571)) (lf 3260685))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 8412670162993851039802) (lf 12953329821) (lf 12953329821)) (node (lf 35738356211759) (lf 891787499989942280) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 891820490707484740) (lf 6778806339) (lf 6778806339))) (node (node (lf 90119) (lf 1106006) (lf 90119) (lf 90119)) (node (lf 101166211170440) (lf 8855392030659290234956) (lf 101166211170440) (lf 101166211170440)) (node (lf 55531042054213) (lf 999900281742016524) (lf 55531042054213) (lf 55531042054213)) (lf 62129856897071)) (node (node (lf 10182981059645083369476) (lf 98967589650476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11215908654132681342992) (lf 134699302060040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794243) (lf 7674737329858134196246) (lf 1794243) (lf 1794243)) (lf 16712130743)) (node (node (lf 120409073885339) (lf 9150620987438333214772) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669463) (lf 7969624018563054534664) (lf 135802102669463) (lf 135802102669463)) (node (lf 48384216547348) (lf 1071957877390688292) (lf 48384216547348) (lf 48384216547348)) (lf 3211543))) (node (node (node (lf 11074183301) (lf 1080949679992307723) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 1026926274868215872) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299327646) (lf 7010429357724455305228) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57181383442468) (lf 118759604682840) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695903) (lf 1035953267681312868) (lf 1695903) (lf 1695903)) (node (lf 12550758563) (lf 8412697198885266473044) (lf 12550758563) (lf 12550758563)) (node (lf 1026937276495052932) (lf 936825695286984716) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856716849)) (node (node (lf 117110136283269) (lf 1035922479140896812) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174817457) (lf 1103469879971020826) (lf 16174817457) (lf 16174817457)) (node (lf 1695823) (lf 891813891624452122) (lf 1695823) (lf 1695823)) (lf 2105533)) (node (node (lf 88521223397517) (lf 8486367065097252634678) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 675614717875765256) (lf 12953526455) (lf 12953526455)) (node (lf 52232641470487) (lf 7231979452087373643814) (lf 52232641470487) (lf 52232641470487)) (lf 3309861))) (node (node (node (lf 1188989884648439812) (lf 1026919677798285323) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148056197) (lf 112155958018120) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 7305604284502109274124) (lf 141300197744817) (lf 141300197744817)) (node (lf 4353927054535982596166) (lf 7969930293024530235454) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 15301640278) (lf 97318390243469) (lf 97318390243469)) (node (lf 113263053914246) (lf 891813891221798932) (lf 113263053914246) (lf 113263053914246)) (lf 974931)) (node (node (lf 12416458903) (lf 819754093060210740) (lf 12416458903) (lf 12416458903)) (node (lf 12282388627) (lf 1103490772168654896) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 7305676353091263610912) (lf 16040845519) (lf 16040845519)) (lf 3195139)) (node (node (lf 1302559) (lf 1035927976699150390) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 7305658325498614562824) (lf 34638576050203) (lf 34638576050203)) (node (lf 6308978770) (lf 828759099868315690) (lf 6308978770) (lf 6308978770)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 14966841503) (lf 8486367067296275890234) (lf 14966841503) (lf 14966841503)) (node (lf 12685107357) (lf 8191210127429340741640) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 891809490222497840) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552835717) (lf 12885426187) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416508069) (lf 1117012562409111624) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 7010528436916257636364) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 8781650087062056714310) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 8855473108646722584676) (lf 16040468655) (lf 16040468655)) (node (lf 57729259970569) (lf 7305658333195195957270) (lf 57729259970569) (lf 57729259970569)) (lf 2023543)) (node (node (lf 972878685320413320) (lf 12080300084) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 279253416822489110) (lf 134703462809670) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 6107586579) (lf 891800694129475616) (lf 6107586579) (lf 6107586579)) (lf 3211535))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 1116994970223034426) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 8191327221019652587528) (lf 4362592287) (lf 4362592287)) (node (lf 1876195) (lf 107764488405060) (lf 1876195) (lf 1876195))) (node (node (lf 385055) (lf 14630469643) (lf 385055) (lf 385055)) (node (lf 32438613270563) (lf 119860458373196) (lf 32438613270563) (lf 32438613270563)) (node (lf 97926681079912863791333380) (lf 7305766414088694906892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927727)) (node (node (lf 99516339626131) (lf 819749695013699628) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 1103469879031496716) (lf 11879702701) (lf 11879702701)) (node (lf 5369339972) (lf 936831192845123606) (lf 5369339972) (lf 5369339972)) (lf 66528373178456)) (node (node (lf 120409073868947) (lf 7822257256844736544822) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 828743704423596040) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 7674737337554715590692) (lf 117112149942421) (lf 117112149942421)) (lf 3326231))) (node (node (node (lf 73735) (lf 11543085067) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 12885606464) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 7969660049559096819724) (lf 1581121) (lf 1581121)) (node (lf 134155788370084) (lf 130854232637544) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1140957193) (lf 1117024657037197323) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 126458065109076) (lf 26941055131661) (lf 26941055131661)) (node (lf 47833655337027) (lf 1071933684510949388) (lf 47833655337027) (lf 47833655337027)) (lf 62129789599792)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466419) (lf 1103496268921569316) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 7231979445490303877146) (lf 6375989319) (lf 6375989319)) (lf 140753864720572)) (node (node (lf 103914386186381) (lf 100061330079798) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622839) (lf 7674539163777948139528) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 7674728331454972461094) (lf 1777753) (lf 1777753)) (lf 3260711))) (node (node (node (lf 1187977) (lf 100064618414134) (lf 1187977) (lf 1187977)) (node (lf 125906229436549) (lf 1035940071326974024) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557105825) (lf 828750301761896460) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 972881980096708670) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940553) (lf 9150422815860589019164) (lf 14026940553) (lf 14026940553)) (node (lf 846771849111306380) (lf 1080989262411497558) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1035941177349128326) (lf 1071957876316946452) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 679987)) (node (node (lf 14564139159) (lf 837768491569725492) (lf 14564139159) (lf 14564139159)) (node (lf 29140413874196) (lf 1103512762401538096) (lf 29140413874196) (lf 29140413874196)) (node (lf 12396576851988690042896) (lf 855785095008075808) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293443)) (node (node (lf 6375612447) (lf 8855419040162426601526) (lf 6375612447) (lf 6375612447)) (node (lf 32438948806682) (lf 7305676339897124077576) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967087323) (lf 101166479114282) (lf 14967087323) (lf 14967087323)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 136351656640566) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 882806691161735176) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698569883) (lf 891813893100847152) (lf 14698569883) (lf 14698569883))) (node (node (lf 42334217707533) (lf 1026920777309929483) (lf 42334217707533) (lf 42334217707533)) (node (lf 10847144907794593103878) (lf 1026937269984591944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595545776) (lf 720652913172807692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071983720075411622) (lf 891820485338775620) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 954848888547246108) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 48933703852103) (lf 7969885233938512265236) (lf 48933703852103) (lf 48933703852103)) (lf 2023651)) (node (node (lf 14563844233) (lf 864790090273521716) (lf 14563844233) (lf 14563844233)) (node (lf 99517816152213) (lf 134704671424600) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422773452) (lf 999900283084193824) (lf 131955422773452) (lf 131955422773452)) (lf 3227913))) (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 1026922976333332538) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12685058205) (lf 7969876220142187741192) (lf 12685058205) (lf 12685058205)) (node (lf 122610177917086) (lf 8781623053369664536624) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 918828892453732493) (lf 589831) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416589989) (lf 1035953265466703944) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 8781415867995595816972) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028488) (lf 999917871512141912) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1220629) (lf 131951865233436) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 1103472077786349576) (lf 16040452263) (lf 16040452263)) (node (lf 14698537165) (lf 999900282413105174) (lf 14698537165) (lf 14698537165)) (lf 974951)) (node (node (lf 85232590957988797898440714) (lf 126455917625396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101717107957927) (lf 134706147213416) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 7969759141945038684196) (lf 14698569875) (lf 14698569875)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 774704900767711243) (lf 9463472261) (lf 9463472261)) (node (lf 3422904355) (lf 131953878499386) (lf 3422904355) (lf 3422904355)) (node (lf 106115691405471) (lf 5682263784414951669772) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 108864000032838) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 9150611993433217990732) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377247941) (lf 7305793435686459179020) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058031)) (node (node (lf 14295474325) (lf 9150422824656682041388) (lf 14295474325) (lf 14295474325)) (node (lf 12953460909) (lf 1103490769752735756) (lf 12953460909) (lf 12953460909)) (node (lf 14027432077) (lf 7010483408616565243930) (lf 14027432077) (lf 14027432077)) (lf 1153058410315284696)) (node (node (lf 981886983952621714) (lf 9150422830154240180278) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076626847213796245654) (lf 666607518621007880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 882806693175001126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178785))) (node (node (node (lf 1237127) (lf 837768490630152203) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 126456722931776) (lf 12148056227) (lf 12148056227)) (node (lf 4362469408) (lf 7010438364923710062604) (lf 4362469408) (lf 4362469408)) (node (lf 61029942616135) (lf 882809987549134910) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (node (lf 24741830492172) (lf 9150611997831264501844) (lf 24741830492172) (lf 24741830492172)) (node (lf 56630687948871) (lf 828750302298767380) (lf 56630687948871) (lf 56630687948871)) (lf 141303419117745)) (node (node (lf 12282224791) (lf 9150566939844758159404) (lf 12282224791) (lf 12282224791)) (node (lf 3959873587) (lf 1103500667102363686) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 936833391868379162) (lf 14966989007) (lf 14966989007)) (lf 7382745150)) (node (node (lf 121506572181645) (lf 1116992771199664182) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 7674566185375712411656) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854937160) (lf 891803992664358950) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3244331)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 12819112095) (lf 9150666024534118629430) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221082) (lf 999900281473581064) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 101166881767472) (lf 14832853149) (lf 14832853149))) (node (node (lf 81000834017446539126980612) (lf 102260353220619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282290339) (lf 704584) (lf 12282290339) (lf 12282290339)) (node (lf 9445602263833815416992) (lf 6272640659568023879692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129454243941) (lf 972885278631592004) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5570207763) (lf 1035913683047874588) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 9150666044325327929434) (lf 7449468971) (lf 7449468971)) (node (lf 48933166964745) (lf 999880488116797460) (lf 48933166964745) (lf 48933166964745)) (lf 1859763)) (node (node (lf 14564139169) (lf 981883680853655604) (lf 14564139169) (lf 14564139169)) (node (lf 9002857885867424759956) (lf 1103500668712976446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422773392) (lf 7305766425083811184672) (lf 131955422773392) (lf 131955422773392)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 112162668904506) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356244535) (lf 7674737322161552801800) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 972881985465417790) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 253969) (lf 14227767303) (lf 253969) (lf 253969)) (node (lf 828759099600830600) (lf 1117019159478976584) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 55531042021443) (lf 882806691430170636) (lf 55531042021443) (lf 55531042021443)) (lf 15973761194)) (node (node (lf 46732801122309) (lf 9150666010240467468316) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605713) (lf 1103490769484300296) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794253) (lf 7969849206241004863510) (lf 1794253) (lf 1794253)) (lf 7986798647)) (node (node (lf 120407194837147) (lf 8855464075059188760628) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505339063) (lf 828739306377019400) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 936849888569327652) (lf 46734814781461) (lf 46734814781461)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 954868679756546112) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139264549) (lf 114361558171728) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433735) (lf 16643981319) (lf 1433735) (lf 1433735)) (node (lf 12550774955) (lf 14227783764) (lf 12550774955) (lf 12550774955)) (node (lf 1026937276964839618) (lf 891789699013197836) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1974385)) (node (node (lf 99516339626117) (lf 94563771940908) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607917) (lf 1103478675661520916) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724033677) (lf 828753601236353050) (lf 114912724033677) (lf 114912724033677)) (lf 1153058410180837560)) (node (node (lf 15944730714125) (lf 864791189785149494) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 7674521149379438624776) (lf 12416639157) (lf 12416639157)) (node (lf 52232775721031) (lf 999900283486847014) (lf 52232775721031) (lf 52232775721031)) (lf 3326241))) (node (node (node (lf 1188959098322862084) (lf 98960878764043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 9150611986836148224064) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389089) (lf 828747003226963980) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 8191246185913173721150) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5436219409) (lf 9150395794262824747036) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 14630469718) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217821735768226848774) (lf 828753600833699860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1153054011731607728)) (node (node (lf 10134659209) (lf 9150611975841031946284) (lf 10134659209) (lf 10134659209)) (node (lf 12148170899) (lf 1103500667370799146) (lf 12148170899) (lf 12148170899)) (node (lf 1958095) (lf 828753601639006240) (lf 1958095) (lf 1958095)) (lf 141303889133760)) (node (node (lf 8117414157133615939724) (lf 116560447045686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 738665112659066888) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 972868785957175334) (lf 16711885013) (lf 16711885013)) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 864793388808405050) (lf 14966579355) (lf 14966579355)) (node (lf 12953559227) (lf 7305766411889671651336) (lf 12953559227) (lf 12953559227)) (node (lf 995415378645057692) (lf 855780693203468336) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 112711552868493) (lf 105562176667712) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503646887) (lf 136347495612488) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 747674510937079820) (lf 1614019) (lf 1614019)) (node (lf 62129454243913) (lf 972886378143219782) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013707411) (lf 9150539909450900865052) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 131956831289446) (lf 11879702699) (lf 11879702699)) (node (lf 44535120437257) (lf 7305631311597431685142) (lf 44535120437257) (lf 44535120437257)) (lf 2007269)) (node (node (lf 972878685320429716) (lf 112162266251316) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1499191) (lf 134703328591940) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 882793494874718240) (lf 6107603027) (lf 6107603027)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 9150539925943575281722) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356211743) (lf 7969930263337716285448) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913024067) (lf 936856486981271620) (lf 6913024067) (lf 6913024067))) (node (node (lf 253963) (lf 704523) (lf 253963) (lf 253963)) (node (lf 101166882275464) (lf 9150539935839179931724) (lf 101166882275464) (lf 101166882275464)) (node (lf 55531042086981) (lf 101164465848332) (lf 55531042086981) (lf 55531042086981)) (lf 7584211023)) (node (node (lf 10537312403) (lf 9150395803058917769260) (lf 10537312403) (lf 10537312403)) (node (lf 11216124826914795126800) (lf 1103512759717183496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119860593524930) (lf 7969885235038023893014) (lf 119860593524930) (lf 119860593524930)) (lf 16577781943)) (node (node (lf 102815008776339) (lf 9150666023434607001652) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841255) (lf 630578721601978376) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734747664404) (lf 7231979450987862016036) (lf 46734747664404) (lf 46734747664404)) (lf 3227927))) (node (node (node (lf 13221666949) (lf 1116978477548142599) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 7822338327135587500096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299262110) (lf 7231790286609372577804) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 55531914428452) (lf 1071975470918910040) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695919) (lf 1080989262411497483) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 8855419056655101018196) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8412670172895966150788) (lf 8191327223218675843084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129454063665)) (node (node (lf 7822230220957683957892) (lf 112161729380396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686353) (lf 1103500666699710496) (lf 16174686353) (lf 16174686353)) (node (lf 5436465223) (lf 936849887898239002) (lf 5436465223) (lf 5436465223)) (lf 2007261)) (node (node (lf 103914654638235) (lf 9150449851752004452406) (lf 103914654638235) (lf 103914654638235)) (node (lf 136902151184567) (lf 5903651732698609958920) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 7305766428382346068006) (lf 52232641372183) (lf 52232641372183)) (lf 3162407))) (node (node (node (lf 1188989885118226438) (lf 1080962874132037643) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15369412773) (lf 981896874993221704) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744801) (lf 8191048000041778364428) (lf 141300197744801) (lf 141300197744801)) (node (lf 4353927054535982596134) (lf 8191291221909447508030) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 14026940557) (lf 8412535038512355262492) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123812) (lf 15435874390) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1035941177349128326) (lf 936849887495585812) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974899)) (node (node (lf 14563942551) (lf 8043600170231632674868) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 1103496269726875696) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 765699904562872352) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 2214846491) (lf 1116992771199778870) (lf 2214846491) (lf 2214846491)) (node (lf 34088820293674) (lf 7674593206973476683784) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154083866) (lf 7305703380186586021930) (lf 51683154083866) (lf 51683154083866)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104918) (lf 9150449853951027707962) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 855758702970912776) (lf 12953559221) (lf 12953559221)) (node (lf 6376087631) (lf 7969930285327948841008) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552966797) (lf 1035933476472012864) (lf 112711552966797) (lf 112711552966797)) (node (lf 11208532105) (lf 15301640264) (lf 11208532105) (lf 11208532105)) (node (lf 14161600707) (lf 7305676342096147333132) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 8191327260602071187536) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 8486484144393913319452) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 9150621013826612281444) (lf 11745452199) (lf 11745452199)) (node (lf 57730333810761) (lf 882806692101259286) (lf 57730333810761) (lf 57730333810761)) (lf 991351)) (node (node (lf 1269787) (lf 1116991671688151092) (lf 1269787) (lf 1269787)) (node (lf 531458844581576742) (lf 1103512763877933126) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698586323) (lf 936836690403262496) (lf 14698586323) (lf 14698586323)) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (node (lf 4228341815) (lf 972852293282758664) (lf 4228341815) (lf 4228341815)) (node (lf 15369789635) (lf 1071964475802632260) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 125358016593996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943860034904068) (lf 7674701295563557027852) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 13503521126143398363182)) (node (node (lf 117108525670547) (lf 100067101294636) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849709) (lf 1103472078054785036) (lf 132503030849709) (lf 132503030849709)) (node (lf 5167939596) (lf 972859989864153110) (lf 5167939596) (lf 5167939596)) (lf 8121139304)) (node (node (lf 837756402579759250) (lf 837769592020877366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135801968320663) (lf 7231790284410349322248) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 936838889426518052) (lf 121510599237829) (lf 121510599237829)) (lf 3162395))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 1035933474257289280) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738356162593) (lf 8191020978444014092300) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 7305793463174249873470) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731789) (lf 6641602571436743295004) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 131955623329876) (lf 24741897609229) (lf 24741897609229)) (node (lf 56629748359235) (lf 828747003763834900) (lf 56629748359235) (lf 56629748359235)) (lf 62129386946608)) (node (node (lf 10256777044239291965446) (lf 9150539918246993887276) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691421747) (lf 1103500666968145956) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 7969849208440028119066) (lf 7449731143) (lf 7449731143)) (lf 7449862207)) (node (node (lf 121506572230797) (lf 12214403126) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526453) (lf 693629116385280008) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 882796793409601574) (lf 48934106603593) (lf 48934106603593)) (lf 3309863))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 1080976068271767624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 7010483400919983849484) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 999903577860980798) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 8043645193033766928412) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580074636) (lf 1117024657037197398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535120453701) (lf 8191210134026410508308) (lf 44535120453701) (lf 44535120453701)) (lf 64877763379250)) (node (node (lf 10805747849) (lf 8043618184630142189620) (lf 10805747849) (lf 10805747849)) (node (lf 3557179428) (lf 134702926594110) (lf 3557179428) (lf 3557179428)) (node (lf 101553901283135817486237712) (lf 882806692772347936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3318163)) (node (node (lf 2080595991) (lf 9150566945342316298294) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559979) (lf 828759097586614280) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853147) (lf 855777394668585002) (lf 14832853147) (lf 14832853147)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 8855464076158700388406) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 891813890416492552) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 936849889374634032) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 42334217805837) (lf 1035927978913873974) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 1035944469373550664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595545760) (lf 828752500785184780) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108012517094375590) (lf 7969930296323065118788) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 85767678918684) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 8486529214475047567450) (lf 7449485359) (lf 7449485359)) (node (lf 57729796874311) (lf 8191246162823429537812) (lf 57729796874311) (lf 57729796874311)) (lf 2023635)) (node (node (lf 14564139157) (lf 105565196386356) (lf 14564139157) (lf 14564139157)) (node (lf 103916265447589) (lf 134705074077790) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912791199888) (lf 101165808025632) (lf 114912791199888) (lf 114912791199888)) (lf 3260681))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1297054836638056464) (lf 1080966172667084858) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12684992669) (lf 8191237149027105013768) (lf 12684992669) (lf 12684992669)) (node (lf 14967062686) (lf 882809992917844030) (lf 14967062686) (lf 14967062686))) (node (node (lf 918828892453707908) (lf 1105992) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879620745) (lf 1080989262411497544) (lf 11879620745) (lf 11879620745)) (node (lf 42336097181763) (lf 828759097855049740) (lf 42336097181763) (lf 42336097181763)) (node (lf 1958115) (lf 1071975465952804952) (lf 1958115) (lf 1958115))) (node (node (lf 29139004465171) (lf 136349911810076) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 1103478674856214536) (lf 16040583343) (lf 16040583343)) (node (lf 1695949) (lf 101165136936982) (lf 1695949) (lf 1695949)) (lf 974935)) (node (node (lf 85232590957989897410068490) (lf 131953475846196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 5460866824533992112136) (lf 101717107957911) (lf 101717107957911)) (node (lf 981901281160872082) (lf 828759099465662500) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 810733698323546123) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372719) (lf 5903624713299868942348) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859779) (lf 1071965575314260038) (lf 1859779) (lf 1859779))) (node (node (lf 1433745) (lf 16107044871) (lf 1433745) (lf 1433745)) (node (lf 11745468587) (lf 8855473095452583051340) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 7674737324360576057356) (lf 117111747289221) (lf 117111747289221)) (lf 16040911055)) (node (node (lf 12147925125) (lf 864785691287486508) (lf 12147925125) (lf 12147925125)) (node (lf 11879686289) (lf 1103496267310956556) (lf 11879686289) (lf 11879686289)) (node (lf 14832738501) (lf 7231844337501482516506) (lf 14832738501) (lf 14832738501)) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 864791188845625398) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 828744803935240200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 891813892429758502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553))) (node (node (node (lf 1368199) (lf 864790088797028363) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 131954281152576) (lf 15369281699) (lf 15369281699)) (node (lf 106115691421881) (lf 675616916899020812) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029942616103) (lf 8781532989073698357310) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 9150359765465805717532) (lf 5435957257) (lf 5435957257)) (node (lf 26391299260428) (lf 8855473099850629562452) (lf 26391299260428) (lf 26391299260428)) (node (lf 98530627489893313900199942) (lf 7010483405318030360596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753663541456)) (node (node (lf 100615985488019) (lf 125355869110316) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 1103512761730449446) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 8191327230915257237530) (lf 16040730831) (lf 16040730831)) (lf 17249018097)) (node (node (lf 6936696433977169445004) (lf 7822338321638029361206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 720650714149552136) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495457864) (lf 8191291208715307974694) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3260715)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 864793387868880954) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844155546) (lf 101164197412872) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832804045) (lf 1071957878195994672) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743109) (lf 1026922976333217803) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503515811) (lf 125351037157448) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 828753600296828940) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 7969930297422576746566) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 112160655638556) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (node (lf 57729259986953) (lf 6272586621870053474326) (lf 57729259986953) (lf 57729259986953)) (lf 1728691)) (node (node (lf 14564139145) (lf 12080185396) (lf 14564139145) (lf 14564139145)) (node (lf 9002839869819446395028) (lf 1103490773510832196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131955422757008) (lf 7969849211738563002400) (lf 131955422757008) (lf 131955422757008)) (lf 3195149))) (node (node (node (lf 873787397950718084) (lf 3342697) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12953329823) (lf 9150503897146556252218) (lf 12953329823) (lf 12953329823)) (node (lf 35738356244527) (lf 7969885227341442498568) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 999903583229689918) (lf 1859683) (lf 1859683))) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (node (lf 101166882275492) (lf 1117024657037197384) (lf 101166882275492) (lf 101166882275492)) (node (lf 46734412161093) (lf 891813890684928012) (lf 46734412161093) (lf 46734412161093)) (lf 1957999)) (node (node (lf 10182836931262867980292) (lf 810742495758942252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446957) (lf 1103496267042521096) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695939) (lf 8191210135125922136086) (lf 1695939) (lf 1695939)) (lf 7986667575)) (node (node (lf 102814874558611) (lf 9150611980239078457396) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 7231754255613330292744) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 999900283352629284) (lf 48933972254741) (lf 48933972254741)) (lf 3326229))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 105558888218688) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 6493920523659648335884) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731139018789) (lf 1071971072872398928) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 11745452195) (lf 1117009263874195540) (lf 11745452195) (lf 11745452195)) (node (lf 954875284410613892) (lf 8781541968785162420236) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856913489)) (node (node (lf 117108525670533) (lf 981879282807144492) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833297) (lf 1103500665894404116) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510062301325) (lf 7231889373497756303386) (lf 121510062301325) (lf 121510062301325)) (lf 2105589)) (node (node (lf 18143888187405) (lf 105565330604086) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 7969669054559328321544) (lf 12416639157) (lf 12416639157)) (node (lf 52232775720983) (lf 101166210678822) (lf 52232775720983) (lf 52232775720983)) (lf 3195173))) (node (node (node (lf 9740205138888510980100) (lf 12080021511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 8855473088855513284672) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744825) (lf 7010456379322219577356) (lf 141300197744825) (lf 141300197744825)) (node (lf 65428391780423) (lf 891817186803892286) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 9731940489) (lf 6863008536317934354460) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 1080983764853276758) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768159698950) (lf 855785094202769428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140753663295664)) (node (node (lf 14563860629) (lf 9150620983040286703660) (lf 14563860629) (lf 14563860629)) (node (lf 12550856883) (lf 134701583761450) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 7305658338692754096160) (lf 14966972615) (lf 14966972615)) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 12214517814) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2039993) (lf 828753600028393480) (lf 2039993) (lf 2039993)) (node (lf 16644776148) (lf 999890383721447462) (lf 16644776148) (lf 16644776148)) (lf 3244337)))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 105565599039546) (lf 12819095703) (lf 12819095703)) (node (lf 12685107381) (lf 7674701293364533772296) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 7674737344151785357360) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 105558888153099) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 14630469704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584323) (lf 8781397853597086302220) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 8781623065464292442182) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161191059) (lf 10469687324) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (node (lf 57730333745221) (lf 720658410730946582) (lf 57730333745221) (lf 57730333745221)) (lf 2007253)) (node (node (lf 972878684649324680) (lf 9150503893848021368884) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 30239992635415) (lf 1103496271203270726) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 7674737335355692335136) (lf 6107619411) (lf 6107619411)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 12953329809) (lf 12482953274) (lf 12953329809) (lf 12953329809)) (node (lf 4362592311) (lf 8191291192222633558024) (lf 4362592311) (lf 4362592311)) (node (lf 6913024035) (lf 972885284000301124) (lf 6913024035) (lf 6913024035))) (node (node (lf 385035) (lf 125351037157387) (lf 385035) (lf 385035)) (node (lf 101166882259080) (lf 13690912844) (lf 101166882259080) (lf 101166882259080)) (node (lf 55531042021381) (lf 1071957875780075532) (lf 55531042021381) (lf 55531042021381)) (lf 7584210991)) (node (node (lf 12147925139) (lf 6863008545114027376684) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645491191824) (lf 1103463281961631756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1679437) (lf 891795196571336726) (lf 1679437) (lf 1679437)) (lf 136356019617974)) (node (node (lf 120407194820755) (lf 837769591081353270) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 5682263782215928414216) (lf 105015642742935) (lf 105015642742935)) (node (lf 48384216432660) (lf 7674701308757696561188) (lf 48384216432660) (lf 48384216432660)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 810742494416699403) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 7305577262904345001996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57181383196708) (lf 122058139566174) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 927837191354318982) (lf 1117018060974129252) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 9150566961834990714964) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 999876090070286348) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 62129789796432)) (node (node (lf 47832447049751) (lf 9150503889449974857772) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607889) (lf 1103475378200330276) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376005711) (lf 999900282681540634) (lf 6376005711) (lf 6376005711)) (lf 2007229)) (node (node (lf 121506840682651) (lf 918834384642572342) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515703) (lf 828747002958528520) (lf 1515703) (lf 1515703)) (node (lf 65426780905495) (lf 855775195645329446) (lf 65426780905495) (lf 65426780905495)) (lf 3211559))) (node (node (node (lf 9731907717) (lf 1116991672695062580) (lf 9731907717) (lf 9731907717)) (node (lf 15369281669) (lf 13690830920) (lf 15369281669) (lf 15369281669)) (node (lf 106115557171377) (lf 8781343810401557757964) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 936853183077679166) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715081) (lf 7084387479601361141788) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 16107044950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 126457193447558) (lf 999900282278887444) (lf 126457193447558) (lf 126457193447558)) (lf 811091)) (node (node (lf 12416376969) (lf 100067638165556) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 1103500667773452336) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 7305703374689027883040) (lf 62127843434573) (lf 62127843434573)) (lf 3252619)) (node (node (lf 2214846487) (lf 119858981978166) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293658) (lf 7969741112153366380552) (lf 34088820293658) (lf 34088820293658)) (node (lf 6107578394) (lf 7969786166841337839658) (lf 6107578394) (lf 6107578394)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 918836583665827898) (lf 1318945) (lf 1318945)) (node (lf 12953559213) (lf 8781505937789120135176) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 936845486496284720) (lf 6376054863) (lf 6376054863))) (node (node (lf 774704907479523460) (lf 1080969471201902603) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416589991) (lf 15435874376) (lf 12416589991) (lf 12416589991)) (node (lf 15235342531) (lf 7969759128750899150860) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642313) (lf 972891875701358672) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013756563) (lf 9150566931048665137180) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 9150666049822886068324) (lf 12819226795) (lf 12819226795)) (node (lf 48933703852041) (lf 891813891356016662) (lf 48933703852041) (lf 48933703852041)) (lf 8121147495)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (node (lf 531458844581576726) (lf 134704133898320) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295916739) (lf 8191327234213792120864) (lf 14295916739) (lf 14295916739)) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 8486484160886587736122) (lf 2885984291) (lf 2885984291)) (node (lf 96111964126363120197550110) (lf 999873891047030792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 936857586492899398) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 15301927012) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 136353133035596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117111747289283) (lf 7969849200743446724620) (lf 117111747289283) (lf 117111747289283)) (lf 16175194343)) (node (node (lf 117110136283283) (lf 9150404810258172526636) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 1103475376589717516) (lf 12953460911) (lf 12953460911)) (node (lf 43985633050636) (lf 8781623039076013375510) (lf 43985633050636) (lf 43985633050636)) (lf 8121139288)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7010591510958326464662) (lf 7305577260705321746440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 828755801064947750) (lf 119311307415701) (lf 119311307415701)) (lf 3195163))) (node (node (node (lf 319495) (lf 1116987274648551468) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 1116998268757917760) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362584112) (lf 666609717644263436) (lf 4362584112) (lf 4362584112)) (node (lf 134155788124324) (lf 7674728344649111994430) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 3288473613) (lf 7084324429206577840156) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834058006599) (lf 7010456383720266088468) (lf 47834058006599) (lf 47834058006599)) (lf 141303419363537)) (node (node (lf 84023517546408279781031942) (lf 11543429164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 134701181108260) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 8191210137324945391642) (lf 7449862223) (lf 7449862223)) (lf 7919747166)) (node (node (lf 103914654638221) (lf 1026920777310076982) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 828750301493461000) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882133) (lf 7674737338654227218470) (lf 66526426882133) (lf 66526426882133)) (lf 3326247))) (node (node (node (lf 221195) (lf 100064618528822) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 1117004865827602504) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 7231844329804901122060) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 1071961172301643838) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 48933166964805) (lf 7305793440084505690132) (lf 48933166964805) (lf 48933166964805)) (lf 2023669)) (node (node (lf 12416458901) (lf 102266661453876) (lf 12416458901) (lf 12416458901)) (node (lf 3557179412) (lf 134703329247300) (lf 3557179412) (lf 3557179412)) (node (lf 12396716465226540187664) (lf 891813892027105312) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326211)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559963) (lf 7231916385199915925512) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070931) (lf 7674737340853250474026) (lf 14967070931) (lf 14967070931)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 9150611981338590085174) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 936849886690279432) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 972878686393663536) (lf 14832853205) (lf 14832853205))) (node (node (lf 80999653353768227677749252) (lf 1080963973643681803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 1080980466318344264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602264933595480224) (lf 7674584201973245181964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720617126) (lf 936856481612562500) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 10469572636) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 8855464095949909688410) (lf 3154468903) (lf 3154468903)) (node (lf 44535120453641) (lf 891794097059708948) (lf 44535120453641) (lf 44535120453641)) (lf 2023603)) (node (node (lf 12416458889) (lf 9150449850652492824628) (lf 12416458889) (lf 12416458889)) (node (lf 103915996881045) (lf 16443179112) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360118928) (lf 1071957877122252832) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 1297071879269629968) (lf 1116994970222919738) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7084401006900703232156) (lf 882780300735184904) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610177917086) (lf 891817192172601406) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 139275) (lf 112159246434380) (lf 139275) (lf 139275)) (node (lf 12416491657) (lf 1117018059967332424) (lf 12416491657) (lf 12416491657)) (node (lf 55530236715075) (lf 7969786150348663422988) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958059) (lf 1071978764487688286) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 9150611967044938924060) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 134702523547656) (lf 1450033) (lf 1450033)) (node (lf 14698520771) (lf 1071957876451164182) (lf 14698520771) (lf 14698520771)) (lf 974903)) (node (node (lf 87421711769747) (lf 136351522422836) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091751) (lf 5682227753418909384712) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 7969786163542802956324) (lf 1744981) (lf 1744981)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 819740903148535836) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 9150611983537613340730) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372703) (lf 6051198665889813790732) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859747) (lf 972891881070067792) (lf 1859747) (lf 1859747))) (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 9150621000632472748108) (lf 102815948431523) (lf 102815948431523)) (node (lf 125907840311429) (lf 7969885229540465754124) (lf 125907840311429) (lf 125907840311429)) (lf 16040911023)) (node (node (lf 14295408773) (lf 9150449846254446313516) (lf 14295408773) (lf 14295408773)) (node (lf 16174686381) (lf 134699570495500) (lf 16174686381) (lf 16174686381)) (node (lf 13758931085) (lf 7305631313796454940698) (lf 13758931085) (lf 13758931085)) (lf 9445854497302812229816)) (node (node (lf 18143888236565) (lf 7527136373262611120182) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 7231799291609604079624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 936849888703545382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244321))) (node (node (node (lf 1630343) (lf 98960878764039) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421857) (lf 8781325796003048243212) (lf 106115691421857) (lf 106115691421857)) (node (lf 65427989127239) (lf 7674737351848366751806) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 3288604689) (lf 810733699665920028) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 9150621005030519259220) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 7231844334202947633172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541424)) (node (node (lf 819742003734659206) (lf 136350985551916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550840499) (lf 1103478677137915946) (lf 12550840499) (lf 12550840499)) (node (lf 1695943) (lf 7305649331493499338784) (lf 1695943) (lf 1695943)) (lf 17249018049)) (node (node (lf 8117288054694580748428) (lf 112162400469046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581241) (lf 7231862342004387381256) (lf 1581241) (lf 1581241)) (node (lf 1549304248486510664) (lf 936839988938145830) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3309867)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 7527136375461634375738) (lf 10671579287) (lf 10671579287)) (node (lf 846779546229620890) (lf 1071957875511640072) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 7305766433879904206896) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293082253) (lf 105562176553024) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282355879) (lf 126450683002952) (lf 12282355879) (lf 12282355879)) (node (lf 4765294659) (lf 7305658327697637818380) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 936857581124190278) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 9150503880653881835548) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (node (lf 48933703852101) (lf 828747003898052630) (lf 48933703852101) (lf 48933703852101)) (lf 1108019663920054450)) (node (node (lf 828750302433935496) (lf 1035926877187407924) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9002857884217955877012) (lf 1103496271069052996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 855771897110446112) (lf 1728595) (lf 1728595)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 116560715481146) (lf 10805813393) (lf 10805813393)) (node (lf 4362592315) (lf 8191246156226359771144) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 104465953521726) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 96768164659336) (lf 8043735291414593568844) (lf 96768164659336) (lf 96768164659336)) (node (lf 55530505183301) (lf 936849886958714892) (lf 55530505183301) (lf 55530505183301)) (lf 7584211047)) (node (node (lf 10182981046450943836164) (lf 8043591158634331406380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62126769446929) (lf 1103500665089097736) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794255) (lf 882787997316579350) (lf 1794255) (lf 1794255)) (lf 16712130791)) (node (node (lf 120407060603027) (lf 8855473082258443518004) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669479) (lf 7674476113383164837896) (lf 135802102669479) (lf 135802102669479)) (node (lf 48384216547396) (lf 101166076461092) (lf 48384216547396) (lf 48384216547396)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 1026906483658555403) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 12885491776) (lf 12013887651) (lf 12013887651)) (node (lf 864796144299327662) (lf 828743704692031500) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57181383442500) (lf 999917876880851032) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433759) (lf 16643981323) (lf 1433759) (lf 1433759)) (node (lf 12550791339) (lf 119860995244116) (lf 12550791339) (lf 12550791339)) (node (lf 1026932878448541828) (lf 8191291194421656813580) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856913457)) (node (node (lf 117110136348821) (lf 11543314476) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460881) (lf 1103500666028621846) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989720716) (lf 828759098794573850) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105565)) (node (node (lf 15944663597068) (lf 8412580088802280210486) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 8191029983444245594120) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 1071957877524906022) (lf 48934106488855) (lf 48934106488855)) (lf 3227941))) (node (node (node (lf 9740205138888510980100) (lf 12080021515) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 9150666030031676768320) (lf 15369347237) (lf 15369347237)) (node (lf 106115691323553) (lf 7231817308207136849932) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 8781541996272953114686) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 7084369465202851627036) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511141) (lf 1117012562409111638) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007486173379) (lf 882806691967041556) (lf 127007486173379) (lf 127007486173379)) (lf 974947)) (node (node (lf 10805764233) (lf 9150666019036560490540) (lf 10805764233) (lf 10805764233)) (node (lf 12282388643) (lf 134702523875376) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 747685506053357600) (lf 16040714439) (lf 16040714439)) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 1026920777310191670) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 7231871349203642138632) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8781650069469870669862) (lf 1794139) (lf 1794139)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 8412580091001303466042) (lf 14966579351) (lf 14966579351)) (node (lf 12685107373) (lf 7969849198544423469064) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 7969885249331675054128) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112710479093893) (lf 981890277923356683) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879637157) (lf 1026940568519524424) (lf 11879637157) (lf 11879637157)) (node (lf 15235326147) (lf 828755799320117260) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642341) (lf 999907975907491910) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403111059) (lf 1116978477548617756) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (node (lf 48933166948361) (lf 828753600967917590) (lf 48933166948361) (lf 48933166948361)) (lf 2007221)) (node (node (lf 972878685320429704) (lf 116560312827956) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638307581975) (lf 1103500669249847366) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 7969885240535582031904) (lf 6107586627) (lf 6107586627)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745649808) (lf 1035930175722405946) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362592303) (lf 936823496263729160) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 999906881764573252) (lf 15504023779) (lf 15504023779))) (node (node (lf 647179) (lf 126452897726550) (lf 647179) (lf 647179)) (node (lf 1400875) (lf 1117004865827684428) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 7231979437793722482700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927759)) (node (node (lf 14295408787) (lf 7084369473998944649260) (lf 14295408787) (lf 14295408787)) (node (lf 11216124835161333678096) (lf 1103466580496564236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388872717) (lf 8781541974282720559126) (lf 44535388872717) (lf 44535388872717)) (lf 2039929)) (node (node (lf 120409073901723) (lf 7527109351664846848054) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 5903624711100845686792) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 8191210142822503530532) (lf 119311307530437) (lf 119311307530437)) (lf 3293463))) (node (node (node (lf 1105927) (lf 94562832187399) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 9150539929242110165056) (lf 55528894275619) (lf 55528894275619)) (node (lf 860289795624386718) (lf 7674512144379207122956) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 134155788370116) (lf 1071978769453793374) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 125358553464916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 8781650055176219508748) (lf 1630279) (lf 1630279)) (lf 62129789796400)) (node (node (lf 10256632915856606773254) (lf 8043735273822407524396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 1103478676735262756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449747535) (lf 1071957876719599642) (lf 7449747535) (lf 7449747535)) (lf 1810621)) (node (node (lf 86322065875085) (lf 954863182198407222) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 7305604282303086018568) (lf 16711622839) (lf 16711622839)) (node (lf 4353854988144777773126) (lf 8781505954281794551846) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3227943))) (node (node (node (lf 1122437) (lf 837769590141796363) (lf 1122437) (lf 1122437)) (node (lf 125905692565637) (lf 1026932871938015304) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171361) (lf 6493974566855176880140) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 8191327250706466537534) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580123788) (lf 16643981398) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 126457663250566) (lf 101165002719252) (lf 126457663250566) (lf 126457663250566)) (lf 811059)) (node (node (lf 14563860617) (lf 9150404814656219037748) (lf 14563860617) (lf 14563860617)) (node (lf 1482805) (lf 134701986414640) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 792721502327144480) (lf 62127843418185) (lf 62127843418185)) (lf 3260675)) (node (node (lf 4228128799) (lf 8412697182392592056374) (lf 4228128799) (lf 4228128799)) (node (lf 34088820228122) (lf 747672311913824264) (lf 34088820228122) (lf 34088820228122)) (node (lf 51683154083866) (lf 999900283755282474) (lf 51683154083866) (lf 51683154083866)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 102260353335354) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559197) (lf 7305793433487435923464) (lf 12953559197) (lf 12953559197)) (node (lf 12913148743045081579550) (lf 8191327243009885143088) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 918820095555379332) (lf 116557292929096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637129) (lf 16107044936) (lf 11879637129) (lf 11879637129)) (node (lf 1728707) (lf 8191120057635816423436) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 8781623070961850581072) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 9150666050922397696102) (lf 16040452267) (lf 16040452267)) (node (lf 57729796874249) (lf 936849887629803542) (lf 57729796874249) (lf 57729796874249)) (lf 8121147479)) (node (node (lf 85231410240267290920763402) (lf 8855419039062914973748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581478422) (lf 1103512764549021776) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14295916691) (lf 828753601907441700) (lf 14295916691) (lf 14295916691)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 9060401163) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 1071931485487693832) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892579) (lf 972886383511928902) (lf 1892579) (lf 1892579))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994520702001000833034) (lf 8486529206778466173004) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 125907840311491) (lf 8191210129628363997196) (lf 125907840311491) (lf 125907840311491)) (lf 16175194319)) (node (node (lf 10537312389) (lf 7084387488397454164012) (lf 10537312389) (lf 10537312389)) (node (lf 16174686383) (lf 1103478675124649996) (lf 16174686383) (lf 16174686383)) (node (lf 14027432133) (lf 6272613645666841002010) (lf 14027432133) (lf 14027432133)) (lf 8121024600)) (node (node (lf 981886983952629915) (lf 8412553067204515938358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361651925158) (lf 7674512142180183867400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 828759099599880230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244315))) (node (node (node (lf 581639) (lf 819754097288069172) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 119859653066816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362584096) (lf 8781316788803793485836) (lf 4362584096) (lf 4362584096)) (node (lf 1892455) (lf 7969876249829001691198) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 774704902646890524) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309604) (lf 8486529211176512684116) (lf 26391299309604) (lf 26391299309604)) (node (lf 56630687899719) (lf 7231817312605183361044) (lf 56630687899719) (lf 56630687899719)) (lf 141303419363505)) (node (node (lf 10671546515) (lf 1116987273641639980) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 134702523793446) (lf 3557187619) (lf 3557187619)) (node (lf 1712335) (lf 7674737332057157451802) (lf 1712335) (lf 1712335)) (lf 7919747134)) (node (node (lf 121506840682637) (lf 1035927976699035702) (lf 121506840682637) (lf 121506840682637)) (node (lf 136902151184565) (lf 7231844327605877866504) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882121) (lf 7969885243834116915238) (lf 66526426882121) (lf 66526426882121)) (lf 3162411))) (node (node (node (lf 352267) (lf 12214919222) (lf 352267) (lf 352267)) (node (lf 30239724199971) (lf 116554004594760) (lf 30239724199971) (lf 30239724199971)) (node (lf 141300197630113) (lf 7305631306099873546252) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846534) (lf 7674737355146901635140) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027202705) (lf 9150449837458353291292) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 57729259987013) (lf 882786897804951572) (lf 57729259987013) (lf 57729259987013)) (lf 2007267)) (node (node (lf 14563942549) (lf 9150422829054728552500) (lf 14563942549) (lf 14563942549)) (node (lf 3557064724) (lf 134703463465030) (lf 3557064724) (lf 3557064724)) (node (lf 132505178595533) (lf 936849888300892192) (lf 132505178595533) (lf 132505178595533)) (lf 3178761)) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (node (lf 103916399648923) (lf 7674638242969750470664) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 891806191687614506) (lf 122610245066907) (lf 122610245066907)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p31684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d123a4c7110e911d1e388874689eb019c27a44f780ce13da3a1c72f0e853bce38b8ef29fef12647784eb380ca3aca3efc7df05793fd639586fa9fe701f408381c7033d3dbe322802c83cf038c7b741e583ce1d5c0f247eb8606039c22d83308f8301fc0fe83f10f82067a3f0c7eb0fc13e860fe805d072e3e8227cc06709f11f063e082c08fcb083431447c18fca1f023fac8250fe912263a7875709051206244875109011eee41d87ba9f2b01ec06e82dd0076021a3edc0171f2a1f6a7f8c10502ad3fbe01484d29fdb00a400d84d09fd704440164fe9841203527f3c16102413df67be82c09fcb187c3f4c7250ebd02fe05f86d10fd10a0e02e82828f3b1e7405f4fad80ba3eb27f1c0ff0ac203527f0c0ff11eb158c06a48ed91da10d447a4fdf867a03527eec33f01a91ea641987a89fb7116c1114fd990021dfa7ebc00300d701640354fd58efe01ca7abcf57017d3cd61838f349fa70c4c06a4fd1869a03527dfc0591f7d3d6605f8f5902b13efe7df84e49f9f019418a80d49f9707f403e8fca9f9b0e5c7a14fcb821a0e5c7ba4fc98062022a7e3c7830fc53f161da82b29f87016428384e69f8320342bd4fbf800e01b23d0c7a1017d3ef602c81589f771e0c4084fb98a1a1dd602c87748f2f1e5c05f47e98fd20cda79bcf3705053d861cb8f60937710d44dd4fb580b23ed27dbc7830fd901ce02c80729f6b00d40354fb381c20c047a14fb180b23d3a037c05900dd3ebe22d83369ec30c347a1c0591ec220943ed8281002200147a14f6180b21e1c3db8f609eaf3d5c1434fad821a07ec03f83f1072e067c7d087b30f7d3d1e00b80bf1e8e1dc27d5c215077d3ea6069858a8ffb20e43fe480b8fee202a3ccc799017d3d261f880bf1e92067a76dc0bf0afa3b6c3cb4fa786321b927d2c05901b2021c0368fa38f061e3a7d0c10d02ad0aee1f882ba9f3f08447cec31708a53e6e03f82ba9f3310bc22e4f9780b203840fa822302ae1ecc3e347e590661f923f3c8150fee1e523c9c7e7104a1e4a7b6c0f105e23db27cac8250ef13cb605f8f2d00d91e7e3cf80be9dff0d741be47df8fbe3bfc1984f9387aa0efa7c8c43508b93e3e10884569f1b0f9c241406f8a3200dc0374f8b8d1a1cea7c4c36308760fd23d2c7a5107a1e027c3c35d07e93e162b280d49f0715c4313477b81da1dea7c0c35d06f53dfe15e8f7d817e3d1c3f04f7b90761f7a7bcc23f0cde0a223ebc8390fad3dde3e3878390721e0a7b7c05d1edd3dd602d80bf1eb205727b9c0d108ad3dc63f087eb06653dbe019806a8f1b20f43c64f2f9e5e0cca7b6c04d01393d9603f805d047e3d9415e87d51ed720f43f04f579eae1f5a7b4c05d1ec93d4e2578654900b07cc0e480bf01121e5c41d878a8fa7037416e83328ef7010c04e476f8fa61f6c3b7877b0efe20247a9479b8f3602fa3bac0bf0f2e1e6c3b787750efe20147a9cf5300dd3d9e41c88049ecb08fc1414f63821a3d527b0c06b0006055a19ac335017d3d7e04383311ebb1e343f5c83d0fd53d6e2af80d49eab3d5405f47b390721eca7acc7b31eaf20e43cd4f558f3a3bd40ab43358f3e0cd43f7c77b0fdd3d4e00384e68f5f20ec3d74f5180b600d40708f4f80d602fc796cf2d0efd3cfe79f87d29e9b07ec0ab4f4b90761f4a3dec83d0f79200641d88009e931ef47a3c83d0f313d163e182248f6b1ed441987d89e87055c0358f418f5e3cfe41d877e9e7b1f1479dc83d0f493ce63bd87da9e6f1f6c05f877b0f3d3cd611f82809e67045c0e14f3186623cbe05f87e98fd23cb641d87969e57030c06284569e531c8c3af4f278e361cea228c71b0ebd113e22880cf089d3c96393875e9e4703442294f218d3a1ce269bcd371a32199469a4379824609541bc4f1f80f2065a78ec71b0ec13c5638b8f149e370c9c22e4f1981fa08da78bc5910b611ca639484df0bad3c561b2838a9e27086478684529e231c443b287448e871c443b287429e1f1c441ec87489e1b034c3144f0b8e4e1d82784c71506ce05241c543558e221d0a1a0c355068203522ccc31d05a516362c98599096e005c3fc883b0ed9160e2c180c70b193c1e393843507353c162ed8ed78b2216ba562c01b00521332175c24705d60b4a561c4991dad2b0638b83db08360e2255fcabf15821a2c34b8ac695832b243468ac4957f2b0c5608691157d3c0e7818c330a0a30b2781cef9186e14246154f0186661f4c77fc83b0fd13bf620b840e9df7030c06386229df3146c2818c3089e3019c2784ef7900e3bd641987b49de710541b383888497033401642498492092c3874ef180ce159c2784eef8dca1bb418c8eed8ae20352775c1150b493ba610686228e971d9c3a54ee78e5e1d22772c0c1019208da771c7110e953b862b1858a9dbf033c11b4edd88f203ec1ab4edb9076203276cc3190d913b5e2b385329dab1c5c139865c9da3124c76846258ac213ce033849109e5188631280d10c413b4e2b186269da314fc767c55f0a6509e62b084f084d309e4134802c9d9b1844765c4250eb13b2630887589d8f09341694ec58cf63aca761c11f03793b0656d8ebf8bba2bd275ec7210e793aee2ce859f00593ae639e86f306f53ade19686da9d6b0d8c21583f29d67093418d82949d6316542f84eaf94b2177c5274ead93da177c4ed4eab865a0b7a754c5771579) (ReplayFast.packedGroup 6 0x8f416b82bca267156c33184e6a2631b4419b512f841e045c0b3512d8ace13da895c36508460e2a894c211080a0c742265127880a1662892c0850a79448e07880a0a24310fc1b68408a23f184404d81eea23b15c476c511b8c5e194288cc3e30715445e1f4874aa22b0f94889c141071544461358388a21f05241ee838aa21b1d9c3ac510b822206ea884c7090cad441e18e8454a20b166c2df50fb8e2243ea881c5710d9144062c885db0b6143fe04d82fa89ab1bdc32944cb8996007c26a50fd8a7e160a87dc7650eb143e62a18582a1ef151c26a50f581e60282879c04f0a8e43c624984cca1df095485650ed86aa1c0c32c50eb8c0e166c2e050e98dee193a2fbc6190bed439e2cd85c4a1cb10bc1fb50e380f601fc17050e1836207b286fc273071943763b483510dcd436e38d90b8a1b318543ae50d786b610d41ce50d58e12196432b8055092a1332869c36507194346261865aa19f0b2c77e50cd8c1606c430250cb8c7a00b2864c7510dc9431e38d873ca18b1da41a8848aa1870c7422950c18ed21d62378c5b10de21cf285fc14d0b893f4631e863b00590cee19d8fd0a17b105c3ac50bb8e3e1cf285cc5d90e790e3e0a7838e85c30cb417050b78252073a85ac5dd0e7942ce214845ea1630b2c35550af830a07a2856c6390cb142ae1658408a1530d741fc50a787b60e42852c34309053e3e18e84051f1d428e02e88091ece3ce4850c79b001a0a0a84fc0ef01a94276027809e8bff15b410385ff0c45426e01c805b01b6426c77c87af0f15426e0e68086a1330c0c22d843ca12f00dc071851900d94256181845b0f3e1fd421e5093806e1404848c4e71fb33f64036508f8086027a846c20f022e06ea845c6cd0cc61aea844c74b046d421e1ea8166a10b08041cb81569ee30b5c11e8f70a10740f43644f6f8c8e3dba840c5ef0c4541fe30787588f2707243c9449d862e0d5a24dc49d09361c3a7a4c07f06123d2283ec42307113df603f830907e23df283dcf3f05053e861cb8fa10f6a0a0283cc497099911e623f84790eb141de2c985f0a0eb08ec7da8f3f050141ce3818744a0e30d941c4506f8aaa1e5a836c063042a035223ac4750eb141ae01885130a6e01b4834cfa30111419e31c8656a0ab114c22a841920a93fa60318fe8a0cb14d404446e38dc61d62831c62f0ca540be06c902ea0c30c2c3cd505f81a6161282ec0fb0b09416e1f883090f763dec82c8011058141661f881fd033d415e22a905586da103a829c44301a93bb610c8eec9f8708f415e8fc304bd414624784e4a09f1afc06a504d821e059a825c0550999412601484f0a08f0894044878d0f89411624b84d0a0870c0433286cf0d753bb61928eeca08315b427b503f810e04b43d3878ea07b18fc342503b9eee089281cc4910ada13c281bc7bb03411e4e16d8792a06b158481450338a6e0222818c393089940be018806a8eef056477a8776a05b0d741f9502b818a030c229446d88da1d62814c49109e1409e24884cca04b00ac267502386c60fd2780c3010cca1b3c7808282a043174c0ae4f458f2e3d127e0c7971f81407e2d6812ea03b158c314501b864a1b221e2c2d5078940663c1806c89e715bc2795017891e139a80ac56109f1404e19290118ade03527b8c2ff1ee20af2807c32508a540363d78f4ca0170fbc22c844ca013021c803c78f200b1e0c035500381e6152c0505001892213427ffcfc700d51e4e01d823d010e1e4c15e47df80fe0b5c11e87de9ffb3d040354497892e12543874ffb83fe1e5a7fcc0e300663fc60358f411e993f8e19284549f970d6c1bd4fc98eca3b8a7e1c7cf0fc53d5e06e803b05ba3d5a7dec0fd0b093d7e2bb8538878b071404e43bd877a1c1c1e247df85fe1f7a7abc07b1ebd3cde02e8f36900b01747ab459781b620122c6c5970b191dbe02f876e9ea307d47a847c186121f0215dc07f05753ece2aa857c9f5f0c0c7d74fa5861a3f2a7bcc05f1ef13d9603d8fa49d5f3abc5334ef983ea3fc241ec0671fc520ee0fa8fbc907307d47d948378aa63f0a41ac07b1f9120ce1838f64905f147477c407180b201c2036c05900d9067e03e819e85030174140408b80f6022a15ec07f0579068603e81a0834b01f40d244e980be13a2273c05f09cd021e03d808689cb017c27244ed80be13b2275c05f09d50a1602e828485130174144428780ba0a1a0aec05b02b9056602d815882b7016c0ad415780b6055a044c07b01110b0603f82c0857f01fc15f41a380fa068a3b9c8390ee520a641c8828903720e440d47cf90721f3a3d3c8390f4d1e5e41d87968edb20ec3b6482d907620ba3fbc7f7106d20ae3fb882c904f1fdc413481f8fee207a40ac7f710291ffe3fb87fe904b209441a481d904a20aa3e8c8250fa11fee419881c8f9320cc3e44771907a1dc23e6c83d0ff51df641e87cc802f1df400b47798ef2005a3bbc777002d1dce3b980168ee31dc400b476d8eda005a79ac05d1e693d36086805b1e993fce0f98ff29e1310547844ee78e223b9a3a5c7110e9509e603382788cb31c4c32c438d8e2e0e321c7c717071d3b160328ec4852b019414a45c18e2a17020b3c06302cd195e38986568cbb1c4c32e465b8e26196a2e3c7150b8d170e38a85c28b7f1c542df45c58e2a17121c5c71707150e4638b839087131c5c1c447458e22)) (q (ReplayFast.packedGroup 6 0x483e0338061242620bc90d920f1855486e284850b186d484e90d9213241d486e03380611e0630ea90cc23f1e6d485e12c837ea42b142c909c50d0a0e3a727b4c3071ed148467b08de2a41f019c904520d84023f32905cf031876019c0308f030a0630da902cc3109fa309a901cc2d2403308c27f8c3a9a8f009400c87150e2613425e0c1b106da102a5dbc50d1c9522f628f8e42916f147c74148ad978222b445b88bd10fa01846a381851753303427f8c02917b21f40338185240122de45688b70a1a481245bc0cd019222c431488b6915b21f4466806700c222f45db88ad0bc22ea46168e811a1714647494bb79a162f045db88bd00ce06148ff4d0b97822edc0338061030a30125dbc06700c22edc6858c2c976f22f406680c90182019c6858e911d02144c74685850c1a2edc2df48bd90fa233445e88ad0bc217b490148bd978221f4466920b00ce16f426188bd0d363a4c685c87d1a162332905c0cd0182019c03080250032161426685bd241a482c9048c2aa41b03340608585004a006426685bd00ce01849048c2ca417019c030882ea413482428e851f1d25482674685211d1d341628f8d0697832f046824d0b8bbe22c2682c0671bc234125e0cbc10a1a37846854bc180c237845e04c3f89fe3082614cc3f09fe30a2903c6370cb1165e2ad830f00fa00ec2cb48d18d2a1a6c46852058a1637847515203819a032403386291d211a1e3b491c08d071a1c381868299ef00c47a74cf199e2143467b52018bda16f48ffd1ff0a32140472151ff9c62143471c51fd801e13b26a3c5bd0bd931c66388d47039631fa638c1cd038e31c28fdc6f90de6175a8fbc7af02ad47d63898758a3cb18b4327516d8c02189a5e9c09b0a9d2ede2cd8622976b08ec8f24ba990fa17b246ac1fb22d921d62c985ae90bb217443a825911a92e9e5d38bb7174a07245da4ba7974e2ea40e58bd2974f07340e38ba6a3e7096432a483f907e3d628f7c06700c230142828c0ca127019c0308bc30a0a2ef2848c015000a4242753c06700c601845e8850517913a5e033806117ca14145f04c2f9bc230ba61ec41923dd0f4e39883d3231530be0338061187a3a5c28f8c2e987b141c2828c3c9d33123c8494def9f6e0cca5e7c7cd096d22de033806300c230e45e785cf185d21f61f6887d1bc222da6f6c7230d5e1d7245bc06300ce01947278e411a46372c2e787490e5e22dc3348e549bc30334064862882bb0a243da815c91371b84159488f911e37b46f086631bdd223e4478e970cca3a62447c6690cde3a9a43ec3ed0bd617648f991fb111e21f4442488fa3f647cc06480cd0c52032c8fa91f708aa38b444d888f09be22c2447c435111d226e21a889aa3f7019c03291f98e5e40f28fbc0c9019a18a48fa918b0e5e22c445284df118147d60338e40a3e7032c064806500c60ef439883c323160db422951f1886a3c2a88fc425223d47be30581b103d147a6305875890fb21e443e91e910f547b6033806523d718dc34251e98b221ca27dfc785100e141c7df51e78d4e1aa433f509983ee42628f2c3011e6d1dbe3b78282a3c7105c20551e1891e13f427251df847647761878282a3b715e480cd019102147662b784f8a3af151c8eac4930a65474e08381cb0341474618280dd0f353b2620c8ec8a39f07ec086815ca39b128438751cb8c022b0a8e4c11b02cd471e3fb86ba904b209435d51c58992014432d5121882644828e1c19d0be547062098758a37f1c7439c51bd8e620f5c3a3512b879a44aa8ddc69723731944377873aa36f082c8a351b58e361ce22d5c6f50b56194a8d9c1eb03d2012c05051b18c6e195a8d7c68f235b18bc32751ab8cb2195c02a90f0a1d343a41be51a9884a026c17b4fef80363fba8d3c43508bd469602780a4a347120c8d0c3270dad467e5f68dc30a0237128cec72f2315466e1358390a0f741ec036519988360e228cbc2dd192d46561a891938ed21bb28c8c5770da9463e3978744a31b0f9c8c5c7670e894626259864ea30f12cc2d751858d5a1d7a8bec43b0ebd338e35e86e699b7338c66d81c9189d3636390873a9a870d6c1be4825904a1e7a672c2591f0133763ab874f091205c42434c7b99ba45f467281cb18f5337666e8d429ab70a942454cbd9ab636340e48cbca30700c40368fa3106946062c985b0a2ff1d5c2454cdd99ba0734636517d838e0724628517b9e82055a8bcc04f014145de37786f50bad093e12782510e1d45d687a8425013d45ce31480c30b1145c607f8588a2df017411d876ca2db04347ac516b9b1207246ac5169861a08143cd5167828a0e428b2c0f105d202828b1c211080a06ea8b0c0fb22bf082c06a515d81f6456e10680d4a2b315bc27b515786260b9c8a4c24705a5365e6cb8e691c2e455c1059148a2af11ec2358e0e95531a6c34b8aa8a2ab1a4434a868d1549454e2c985f2a2a30cb422e4fd99fb213928a7c0fd01de315a1cfc5530a0e3f64275439987321bcc1cf514d8da23dc28a5c67b0529452618b844ca0cb03640188f190b0a0714832501f8082407a8a3c31d01a91e9628b85ad0f4a01b28a2c105021a310a3d2c7a5025d450e08e81c2a2831dc43c04f5980b63d627e3cfc71f3544fe16c913d847e3e6a89dc055005944e632087330e1d44de1a4841d01260bda3f0c2ff06621f847cd513585fe) (ReplayFast.packedGroup 6 0x174c25288930f621e3404480dd08c52ea60308b7f240115260308549175247bc6034ba980c215240e99225175109fe01c807b020a07d469780db0f1e1e2c3d987730f2e09fc0ab4bb7819a03042c24b7f819a03042a5858490ff03040128019099e0284661864905aa1eac3e8c7d104bd15260e9850d0a0e0334060806723fe33c472544a5840611ee2e9815883a7019c43f81d323fe21fc23e806703a62dfc2528033019a032406080211c86147c71e85850b1614d42a4854b195a036403587810f1a02240e281cb1dca35443b491c10375074e252887f00ce074c6b08e191ac2129423e887f08f62eda661c0c1004a006404f84cd038a330a23dc067019a0304689847a976f359c08280cd0192030403380652412331c5db85211bc6079c3bf87810f5e1e348428e6d08d641925dbc0cd0192030403380651bbe2edc0f3846b0f021e348324d718a7e3b446b6d0eb0999331e6658521198d359e0338063244535860c584a49a8f0b740434cfd865a118a5dbc0e300ce01940318d331bbe39a4180920c83a733f40e948b7916e144c28c8e8e83a7019c06680c103a6062c23dc58524111136151865883a711ec6a38067019203040c59209243e08dc21281c500ce482423d8d47176e0c9c10e80cb01920304032806300460d5c37181d308320f54169844d1ace14846f18d351bfe35847d68e6c9acf019c03280631a66331c6cb8ddf01b237725dbc067176e062c6894d478192030430882369a2748242a58d0a9a0b07743ac4cfd80ce351c9164c7f8a322e325dbc067019a41740c59208894b21fc23e8067176e35f467e8d75094a31fc6cc8067019a030428f85851b2931fe0338d051b31129603380631a2604140328d6d0066015c012801918fe01ec06c8d711b161e3c04485350546359c7da823b0f021dc479d84a5025e36446f9c5a70999362e0338c7f01b240126b8c06718fe03640318d1300ca35b401981c518e235c46c58ddd84023d826b8c021019206ec1f7806722c635c46ee82db0546359a6eec06500ce35b411f830701b23ffc7cd4cfd88fa019c0318bb71a2604140328d6d10fe032401081e706021dfc7bd87af210a362c67e81c51bba31fc6389163037635c41f7913e9bbb11f443f8bb700ce33f40e280631a2604140328d6d03ce1dfc3d790850f0e1fbc18080e30182006404e82d508be0cc2682c51f0a3236542a58d9099fb019c0318d13020a01946b681e70f023cec3c680e3006604bc2d38cfd1b2a34146c885191b31341603380250032133429a854b011231fa67ec0670a3e3662661c5a7025d2ede5db887f0a3e341423e80e1006633f403380631a692ede6828cc310fe11f40338e3d00c6019c698810501c200cc907806b0f023cec09785a7176d3416661887f08fa038406480c100ce01940318021003207140e681c71a0a37746988cc51abe07d404e81bb05aa0fbc6f98f6d05d236e46fe8fb504760c1c7e34df3804203240dd83ef00c6019c69880651bba38546f981e71f9a1dfc7338f7b22c644f46fe4d0588fa071443f851f039a019c665887f0182006404f85470a3e144c6824df380ce0084180830d060e383c8b18df299fb07d467e500580664012916c7150e222e3428b91098bda2e5a661d093019a03042c2853510fe11f4070803300ce330c28c8ccb200f401c6974cc3a126033406085850a6a21fc23e80e10066019c03587810f1a34bc29f8cc2a127033406085430b0934be0e68d2ea08f00e4697c0db0111342609787a70f7d341e0e69046977f1c242e24bbb8c1a130c88485c490ff0194033806117e2018c5e48c05019603241ea83e708aa21fc1cb8c12915b019c0308bbb115a307a5ddcc3f184e13ec61b48ad98561444618447d977e11f40338061115a2ea460248ad977e22b40338061177606145de4c3f8a0a30fa5ddc47d177e2eec4564bc389fe2f425ddcbc300c213fc0c28bba978701840c28bc299ff0e5c41c4cfda07601aa5dfccfd0a322efc67f922d00ce341a67fc47d19fd022e16e808a916f22dc73f4cfd80ce11f45df8e31115a061467e4d0580ce3a0a67fc06723fd2efe23e806723fe22b423e85010a1a061467f48278c3e209c3dc48bd80c634ba23ec8ad019a030401280191a0a11f426685bd117a141c28685851a1122f60308025003213342de80cd0182424c2c28bbe88fb22f44568185245e3414919850d246911d623e8474a46b14fc684523380c214fc5df522f9a0a01842838505178534160338061244a48bc6808d05177948c611d8280a45f22f4916c185115948ae3578670a4531abc21a8f28a44b03340608cf18a7e16125dcc69b0e7d2ede1f685ec917b009400c88bd176e14fc2664bb780c222b403385bd19e22ee245ec061117a48945db8c06a44b22f428391ee917b01840338c05117a38f2456c8ad241d488e69985211a69386670b85211c3122b691188ac9faf038c18087971eb21dfc7eb5223819a03042c292230a7e486a911c0cd018248942c252218efe01aa456c8ad24524884033806300c2488a914c0cd018216140338061185a30ec27f853f1845489e2848515183d4896033853f1a15488e5e485cd116148862e588b0a417019c03092152415487e06680c10dc6162a90ecfa31f69342e6858e810a423a0a685c5171a15486e280850d0a163a2a909c5d31161))) (q (q (ReplayFast.packedGroup 6 0x64a44fc019113d3a9e1a1841d1f193a5e09485b49c3b081c11b4e19868e1bb270ac5b11c1f1be41be4dff81ca476a6f1c1fd1e9137760fe8f7c97b301045ec4ddb8d1a15223edc0e70fb5015e06d80569bb31c8c9154d9981ca3efa6cbc07b23a1364e25791ae9b2303ac8984d8f80ba45a26c5c0e1044935de2b19172873f03941cf4d738ab6422a6b7c30d1f412b1e2b98ac6811700ec0454c3f8a1a30fa685d21b1a152aa63468aa89ad3037c8194d67862e45822fbc5950bed358606f906a85770c2415d4d5181d23eca6a4c0e71f5d351e1858f789a5f00c47b24d15842621fa26dc21309b5344e21191129a0f00e46974bd38c222f4a678c41b221d3356211911499a31a2c88d4ccf8646452a663c2191fc5330e0799174995b083478c4c8780b63be241ac0d910692f7e1b38bde87f70c741fd4c83828244aa63bc31b1d8d3196026827a987319bc3b74c35836230be302870d081d30a603e807f21512ffe2b8831f01a92ff60a185c497eb0db41df4bef87da3b8a5f5c7250eb92f9e1f6874497c71cbc8c64bdf882a10225ecc5ad02612f368488284978f1c2c3424bc38e1a0f0a5d9c367082a102a274c48f09d12ec68268198975f03cc0514bad85ae1faa3b7d0910edd2ea6028815296ff1a64349869d16352b1e28388b691a32344781482f91a230dc4178c3a91a3485490448cd95ce12cc56348c78d161a6434b8aaa91832a9c8aa8aa2914f00c445348bd81da423a458c59b0c09190e321802c915b115c22a8413081d229e06c90089127047c30181c290ff15a48b643e587ca1d1243ec21508a921761228294907f0b2c179471d8d5e1d7a2a4c71d0e7511de1ad86fa83a719bc8ee401980c6074c00c84770a92142c2868d3a8a93018c0308bcd0a122f4223ec61103dd11de00c81d300c6018423b8501178511de2a4806300c200640e9847d019a030423b8bc7107e33c45e5483f80323a9a23bc0630a0e143423b8d388fb707346a344778a1a018c0c588bd1a2a018c5bf80cd0182161429a850d006603848038c64872b18342e241e783a2027a02bc0391a0d00661ca81e708ee15240c5847d020a074c09180cd0182019403080250032489402b84cd0a66169c2dd885d17e62f8c0fa887d17fe1f6c18080e7175e028404f842503d2180461a85590ba620fa43ec05700320e5401284cf0c7211342a4485d83a6217445385d3185d217603380650aee22c446384df1182211e35e86828fb700e42f7810517c607d40e6812f0f461ebc3dd84a5034230d43008bd880af11dc1ca922503ce15240c5847d020a074c032806100ae14d42a3885d108e21f45f98be303ea073406d90470f1e1e343d987db02b202f426c827e90fb11f401c81e708ee15240c580df1d2e07d4683484783ce074c030884690bb018403d8847975e14145d944db8c0206f21cac1e708ee15240c5847d020a074c06680c100ca018402b84db108e21741ca81f50b0a14d42a1887d17de2ff45d6830101ce0734823878d0fb521f606680c10b0a150c29a81f5020a018402b848f008213fc43e80bd015e1f6c3c68d2f176521f606680c10b0a150c0308bb3019a03042c2853500ca018402b827f17ed0fee1fd82ea90f707d40738f5890bf1c5438885ec90bb424c03d8061175a13fc5d947db8f621f6c3cc484783ce22b2420c39322511f6e26e815889b7079c2a481d308fa22b403084db0dc230a403280670d060fb4030810500ca015c1a382a307c219744238bf7184e2fac337848f008208ec42087db23bd211e03084ff11a221745f344db819a03042c5439580c22f7c27f8be483cf11dc2a4818b03a614042868395108e079c5bf8d9283cf211c0e9850d08ee15240c580651ade211c0e9847d006611dc2a4810503ce14340c580571906036426d82a31ad1079e423839508ee15240c581d308fa079c06c80e318ed079e5db853503160334060885f03ce1b2c2c5485f8a1a35da0f3c50d03ce0c043c387ef0666320c16a810503ce1dfc3d790850f021e3428680330046022416c81cb1a92363c8938d72908f0e540e9847d019a030442385850a8603840198ffd019a03042c2853500ae143408280c9094a20ec26c84dd04fe18a466a4847872a074c2868501019a03042c2853f00ca376a1cac1d308fa00cc23b85490316211c070839510be01ac283850100ca376401981050f023cec2a38cc290bf217c28685070a0200cc0828e871b7608ec2a3887e90bf015c42f85070a1a0a8c70e485f83ea038408281e706021dfc3c187af1e9620ec26f84dd21410e56283850d10be3344286850700ca379c12a80e100660e5242fc0e10a1a141c019810500ca015c42f8de709b636ea42fc0e10a0e03340648c871f6a1dfc3d784a50c52333a1cac06b039a00cc08280570efe1e043d78f3b1df204b41ca837a89b701ec26d48478a0e14346cd44db8476136c7da84d92281136e11d807b01b23ed43bf87af1e9645bc0ac84db01720a0a23bc1d308ee2334909887c88ef074c23b850b0a1a1cfa23bc1d308ee173c458447788fa048c03180610322074c9058061165e01945fa854908fa033406085850b16224c3b4846b08ee305c3ac839707a20f74118860d10f6211c094885e912701840e980c9018208dc066858517522ec40e28535043a224c3148c38912711f401c810503a6) (ReplayFast.packedGroup 6 0x8fc6ee51ed885e3eb27b2c0630192114c1de4c2f8b461812012c4250c720b2c35580251eca06c43058c2f081a0c9410c90549ecb3d941658425013609bc17c4fbf9ef61f0a012c63905961aac9698f650e260b2c31c86ab0ad60d2401287071f7e46a4294932525c247b476c4f65859618e4355856b1eca14ca829c44120a54b4e1a484250362182c617840d1bc337847764025884a3bf420481a90362110406a80250a664b4c23891a886931094047834905ed26be3468697135d36166c28e0b08b638ba9a6c0c5018611529a5c96d04b226c29a4c28b07854d1e24884f4963f1a3c58f534587b643129a1c31708a94d069958388a67f03840364a7d896629f299ec96f04b226ca99dc7250e4e27ca915c62f24554ce621a915094fb12c453e4a73896612c4539528f8b264a3a99bc60f265d190e3208642a66b09643285333897a1712998c3cf24e71da4939532f84b24cb61bf837b02461bdc8b985c4a657098c138802ca6530c941908682a64f0f9c86253258ed23b22991cad7200a2bc2990c0eb0da20c147974a7b896612c453d531f896612c453a531d812e11f298dc25919a14c6630a8760a62f066c0f453158c2243ea92cc76524b145ce2518652a263050c8b945f3a26217ca808c06720214c4e347911aa623126c27c530f8946195a986c0d10b094c2e13983e11de54c26139865a90073cec401530787d24312982d2f72607013c0f653018e0e1d12883c40f220e102a97fc723151d4bf619686d6a15f062c85752fb88523eb297cc4ad1e094bde0f481ed01de028297ac01d00561332979c049055d4bc693590c6a5df09d432e52ed86b61c841cd52eb934e26342f08996a5d327ac2f089daa5cf4b84204526ba5d249ac97352e995962b742ef8a80a5cf2a842ed8af6a5cb15a431452e388164b861b9837500594b7e38f872113d94b760978f3d04494b0630792c0a5b70a643a24f6380b63d8a96cc3ed1dcd4a2e0a1928aa5af1ccc14986370d0149de38f9276a4af1ccc92b4beb8c322faa96ac6850d0215bc27852d38e263b22968c69d1e4d4b3e30c875ca59b130c8d852c18bd64b02965c69d23694b2635686d6a58f0cb436c52c58c6e196a6ecc4df1bb147462ca91d0a37709648dd473f8bb21cfa961c71f0e7542e6306871b09864aec38490b8a583050c2e352bf8d361ce295ec5eb222d4aee261865693f70a7c341496393f6492c4b152b9809603c404e52b78c322bda5fec60f17f94ad631e8656a567183404b92b1898a153a957c7150c1a1a1a956c5d90e714aae28d85150a1239fa954c70b08114a9e2ef8af0a17342e42df52a58246073a951c69b1b194a8631e82650cb14a7e7fb8682a53b0db42248408a537350c75e81230bb2170294cc6070b364a5e02a80510b894a561938f90a5271d945f352918e220db4398870ea51f1654566528d8b262bbe2c88aee84ff017413f528b846207ba26ac4d506f54a2625885aea50f015426852858e461d72941c61915e148f6149923ca50303bc04e527f8dfa1bfc33f527d8e0e1c2c33f5057837a415c206527b8ba6316a93cc81d101149de2ef873ca1670874859527586a61bb2865c65d0cb2131c8654f1b88523c6a939c35109053e9e7d386eca4e30db4937c733078549b612a8658a4d717742f08a8aa45f1ccc91752698c061c3a933c35301a9499612c8f78a4c71d9492d52619a8627f292fc5e1177149762f08ebc9fbb0d4c7ee52598e66496292dc73124b30f5c3a2525785263e4a92ac72b1f15494e12c9062a4a30134052524f86b63c1a926c6ad2229492e12c8fca986b182c20c8c34a39b127c8e65249a40e491e34182970dd149163a786e4a4871d9437252418e8a0a74373523f88260db421f840aa47b1ccc5fa523b84b248e604282e2a46f021429d5235809a027a919c35b243d46fe34691bea45f0a4c342522d896648960948e0ea447176470a521f84aa0dea90dc2b5117a0bea90ac55f0ad61baa909c5a303721812707ce0f0b651bc609486f0a30f16448c3520f9ce239a427d8e5e9ecb124c7b25057837a415a906c5dd1229482e1b6844b0811482620482110379229600c88a4a403026417b51ff98da31d43ad8c72a3df42dc4264ea78ece3a9a8eec5df0e71402620e9008a3b73aec2df85c1092604ec01651d18c3217c24c8c6970d3626428d7c7250c321d82787c7311e1d45d606884549fd716fc2e084931fd542fe30684c5217d45ce2f585c0a2df10748235169863a45861088452a2ab048c77f514b885e0fca8a0c5730db544fe2148760a27b087422f51318df20dea895c34705f5445639390bb886a1d7a803c22901a9128625090ba84a3094480351138d223c9a887c20f022e06f2886c0fd0b1542ee2498656a14310a43af50938c6e41aa848c62f0d16193a7fac35b1fe9423e14a82b0a117112c1e0506b8e5e19fa468c981086a25c2417c8d1105d419630c8af2a0bb1a6c7934bb19762065a823c711221940ce2588f04a0130d0c17d5007848e1962802c5dd21753ffe02a854e9ffb04a46a14fc7825216c27dfc4c704ee196a676cced19f21d6c67a4fb38dea16ba7d7c92b02522ba27d6c6af1e513e8610380d49f1b04a41be4f7d8d2a2c327bcc12906fd3d96137865a9e930f441de4f03885e117a434c01910d13be6137865c9dcb09bc32c4ec78bb2)) (q (ReplayFast.packedGroup 6 0x23dc856891f06a2502c6fc89070d1e1a6c4908be3124937e64718f27124a0fa4a0382b50ef637e247bc25528222484391941312461da41a89409124a376c48f86e704e61ab4474875f08523e0447b837b08260d6c24183cf11e150261a88255281a5022a09d4111242095488989252826334448f541384aa09cc47483d31f9623c2a08cbe3124a3c9c67189230d3a241a906d20d1221338e3b4835119c5503e209840d090e081c9e4540d8826106c47b8f8111d1502e20e834325a6247ca0489251e4e376c34b892112461da46715409914a2f8c1f487671242120c245842904163eb449186ed0dce0c949e4540797c60fa41e98eb3055950161e8823109010f261e490709e6303ac2aa8f30a80701549c5540180c64b8c08b802ca7ff19bc3328e42a0b3081c07e8f5a9a0b081c0dd43c583be341215dd059078a0aea9fec1d703793cb602c8f2ca7f73b8c3b2858aa7f303ac199857b102a1fc29dcc033020e071c07081a1277201b29fbc2030b9a4e129fac55923c14fce2a985cf23c104c63d88f3b026123d607c8061043223d29f8c31b01a94fbe08381f30341362e0fc8d8aa7db045c26d47a58a862ebc04f804d107d11ce01987a488cf11cc2338758a043080c81053eb891e13f42d684b6a7d318e435548b18c0e22c29f3cdc9072e38aa9f2c0e300d910b6216845ca7c718fc85853e18e1a102a9efc7070e0a18143ab840aa7bb0f541de53db83624f6620c840aa7af140474353d587ce065a9e9c70b0e060f0a9e8c36308560e6a9c8c76906961b9a855c41721552f7e1658bdea55342c416592a88fb700e43ed4d91860a36429abc42326ad4d1620d9344a263183c898483f882e20fa045c0dd011530be3058c2ea20b10549c850958c0e44127aac05b1ea93f660fb90949b33144c01b806c907736642838ef51076004c0018fd8a79f09bc9035111884244429e6c4210eb14f2e0b3836b07154f2607e8f84a78f0c648ae46898d5631dc344401980324d9e211827307c24d9a9e2c42f0ebd480e6859202a7871d4437653c187820a641e353b182c20f0a977c3c121830a3c8b0489f855220ba065c7050e0e048200cc0190c724aec0654879898e4bba065c019113e430495086390cae1964263825521e614fc29293bf276221e41ea80caa7634e2c9ae80d5045e0d4c9d853bf867e1b0437450c18c221c4c860489f803214ac00c86390cae130c25192a124d6227c25f84c7083218440168133035a151c0f64019a5a600629dec63726db1ccc14992d4998703b40504bb78c76130432b48698cba196431d84cc819b10bc4bc4019a71e37d43078869254200643a886ed26d218e46618bb701fa195c76891db271616f40d781e48033033400c938e9beb132497740198c1e18e432b86590982132412a82651bea00649ad802d0b7a4db29ddc70b0e060f02444c18b03120ac2434c33f06a64e3c06686390cae196426084c922f209541328df50a5e4eec00cc86900323e0444453bb8c1e4d6c9c580d50b7a30bc0d7820d03c94ee63de8780a76f0794897818ea76b19e438753b38432114a860c41f21814e062af8584a6f71ccc34240cd8e26106431c86570cb2095413a8265271e183c2608759019a1b7c09d806100ca21e46f8c3d5056504ee970813a90f321a400c8fcb10f103369c7860f0c72195c260865904ea1aac6f880c9019a4dec9c053b180f204029d7d2e914054eb6861820b042207aa09dc60f1d7604ec01653ab840e070a9d4c20b03c94e9e2c286e8a74b00b40d692e2a74704cc7f353a1932e21d44ce539f8416441a9cec36522714e1e36086aa9bf336bc65982db1bf14e0e16b845ca6f313042ce85c4a32f1af43554df5a7064e0412393869b531d6c6d44df185a24b8475d935b271616f49bc4da798ee4a7a6d1c75103dd36866f891971b41329e7128e370eb638ea313c627193b345410c840a99131d443734935926a37d465382db1b4d24d649a82d705ba327249acc8905b2368a450c435085e24d21fac42f07e9227e44f801910ea22829cdc70525a930be0d78c2ea7330c4c18c86aaa72f0c4c169539581864c329c9c0550cad35a601e8d68a7230d9c1c5538f8c7246aa9c6c21103854e2e249802ca71328842f08a2ea70f034c1695385820a05629c1c6390d561afc9c0c4a10a654dfe24f8532a6fb4adc581528f83a2075c0cc50d78e4e435a46ac5d311a9394e7158e4f0eb6394a577d28f15de2b520d5c1ab0c094dee30781b10b3618a4302413ba6b604ec9bcc419035a04840b981e8a6d31bb49b486e6a6c71ccc1b7870ea69f4d3c9b15377885e26d29baca57085e28ca9b9c3c326e3046c387536f8a0a147c602536d835e4bda9b3c6590e160e2209cc13900593d961b4836b00590dbe1b79366819701940658f64a007013c801536b842e065a9b4c5650b094d9e1b8802ca6cb158c2c24fd780ba3f5a9b1ca1b0876274a9b0c3c3077e0c7410a8452a6bf05841de535d834e04cc11481e48e53165430c8728a6b7183c75d802d027617029acc1ef03da08a40e1535782820e429aac70d077d26ee21789baa6a7299c703ca550bc2293a6c0ce2b1c0e116c6c04acf95961864567535195b62bd42ed8a9e94231cd438749c9942210ec4e4534f886a10bc4e1533b8226045438750078e364cea117c22f200d4b4e31c8ee49bbb) (q (ReplayFast.packedGroup 6 0x227ca5b8bf30cd20e5c1e385d5146f1ab486c43c793e20f4c39883c714b60db42178a3697a31d9437286ed0d7e3e9c452926697972f843b286e50d7a410401f8bd10a1a14145e54bd197c21d9437286bd208200fc5eb850717a12f863b286e50d7e085c3144bdb914a1d9437286ed0d7a410401f8bd70a0e2f6c60d83531dd92f6e3b286e50d7a410401f8bd70a0e1bb45ed839717ee0a746064bdb8eca1b9435e9041007e2f5c2838c0d114a1d9437286bf1f4e1bb435e9041007e45745eb850717ca07d4074855306a60a747778bf704262f6c186807d1f4a137c4024bd7914a1d9437286bf1f4e1bb48ae8c371b3603847258bd71dde3bb410b82131cea34e46b18be1054636ec01a8ff097c31bb41cb829d1bcd2f5e3b29274913f1d9437286bd208200fc44f8c3f17923a1c2808c369793141c27d8c26913f1d9437686e50d7a410401f82a9113e392c27d8e38913f13fc2828e328f83227c771403f914a1d9437286bf1f4e1bb4933803f1d1e1f0461880e50eca1bb40f88217043234d47368e43053a48423e0c03f0eca1bb41548e42807f1d94376803f0c421f045dec2a5215a0aa477185eb0a56132a3e0cbbd031a1f025ded2ab1d0222de2888e8c8f8338c42888e3c807f20bc45b8c2b0a22307c31087650dda1b947d386bf0d7a22948ae8be10bde1f045f88297296e2fa42d385bd0c522ef40f88217042600fc5e48bd7021a071c68481a097f314ac3528cc48f831d9437686e51f4e1afc452915d17c21f0410983531ddd1f065eb852b0d4a1a9c5fc823f198a16f43148bbd0432041c0e387c1182533168d584ca8a8b15142fc9438916f22943b286e50d7e3e9c376915d0a3e365445b8cc50b4e16f43148d01042e086410980331a62399c6af81050d4e071c6fe812f20b61e8a662c8a50eca1b9435f8fa70dda45746ca94b9099614d4a5e8db929760384029804f1a02331490e8d06a97b0154a5dc49309a152e63b286ed215a0a8c71e54b7852e42b492d8295210f007401584d08c97192c37d41918332421c0c854b585260acaa59c7250bad52c61a386e6905700c43518d4510561e22a57c7510e8952b628688b6a9571204670c16f077931c66388ce0a95348cc32c54a78c6e1cbc34292db240d52961538658978f1c1c5e354a3988e193462954a183920892852c41d2149527e209840ca2e7163c37a9173289152761359356977f18342618bbf21a1526e20b82e9062e103c10880d4a93300b40dc92e2a92f18e401482cb06ea42c477e856b037214caa4ac2cb082e20fca49c2f901e2027a1b0c42104d60bca092c361024a0df24d5cb3113562e72a48c3250d553e8e2b5901a906b3e8c41a49af8a0e144c4d754818e9a1bb24d7d481173126ae2838b98935326bc4d4869113553ba63008ee8a91f03940718b72848308ec120837aa91b08ec142548b8a8e4272a44c6f706f5521e4008816a90b06c491f548385964482a40cb9300aa519aa3fc517172551f61808282a8f7024c17d54798a96132aa3bc8010ff151d62a5909ca8e71c4c3888717135a04a44935471852a0aaaa37c0e51b3151b63a686e6a8d724940948adca8d31c5c388871525d61c4c4b382591621519e38987152001519638987110e2a2b8c57486991511518e38987110e2a2b8c574868b15cd518612a8f8095bf1c4c38a94610d221a5c56f54618e261c54570868d15c9517e494868b1255517619f828f0565516e388871524d551669e386e4a7d701049f540bf81d602fa8bec72722f9515e31f86aa9a4b373469283971c5d515699d802ca04b007481254538aee3a1aa28c04b01494f1e2b893c69eaf116c1818f56a89f00ac011801d08324b9a7dbcfb71f69513638a86070eb14b7608281f525b9330e0218cc2a88f014c2df526988760d8c1f95197a4d2103a6a0c63f232d31e6a238d4118f1512e16e8015000e1f543c6877d0116097c31884a90c9d045608881150c09512630785c4a0e30f2c8385447839a31e2a22ce270cd23702a21c30d050d4d563829354943319a4a1349d1943210ec4e84c398ab630e26a2c0d900d931f62b084f696a30a4c1564b398c1a171a59bcb3916a2073459b4b398396071c59c4c6f98de072c0e38c7c98df31bc0e68d4499c3338462a544199be07246734ce199d207246704c7998f2071c6354d4183963502a1fc031010d50f60868158a87715a430091d4a87315a48ea54378bde06f2a1ac24f0b313ede7db8330a8671c8438f89d8a85f006ca17543180aa00b4260941898d301fc03e8c68817f0c1405f47e1847a0b5c3f047df989a311c3ef8c4aa85f00a4267542d9b8a0e5c713542b8ffe1e52a14c0e90449509e85184e7284b003c00a8f36a847140c2bc5421882618142b4849320a64b8aa0fc149072137be0718def00d95076191885ca83708c420f9326a833015413d541787c609cca0b83890ea241ce8398658a82f1c2c32c54159eca00b409a838aa8270a4422b54118c1643ea9cec5690a65208638b939c8c3f187c0d087bd1041468e21491a2a81b195c29f938ea8170a4ca04c733280f18fc3404df98a4a162a490c2b7205923f635f86aa91ef08b422384808793106c1e448e391fa502c47188f71bf2248ca0389251e4e444c34b8921240e247aa03cbe307d2462c49087070e062b0432c88e9123e09643458dae9bf3) (ReplayFast.packedGroup 6 0x310c62d855d299a00d462382972086038c62654cd841a316c2ae831100b607c47a780e32997460c626430ba4223172064c7f10432316c2ae8211188601f40f880d1174a0384064830aa423460c90854b99e9a310a908d21118be3ede6268ba518a2116c18180e119b6311c7db82d724431a9c6255211974a03846289183189a1b3c6a487ed19b61e0c7da8c46a3070a7462750758d9e0cda821c07d03e23cde8c18fb08617235479b8c548193034406180c906160c441828c4b18a231348db8215053a063a79bc07d1f6200dc8148c528fef3cdc199c797000a4882144c06701aa451c17e8321062e312c6248c4d047e0a2414187dd0fee410a011c24d18960914623802320ea19ec199921118a941d61268c4b048a311c015802323b231542e98c5b0ae23bb410c90750fca52e408054a38cf647629b8c30b18be0bfc626833320e9473e10a8166a30700d450b4bcd8a1a19a45e6502b844e10c422e501388423c527a8c29f205631323f8c2a1189d1a7e28c84f90922314a144c6690cca31548098c5e82bb080402d839702ba1e6c7ba87d700220a220aec00b001a05721cfc2890f6a473a199c07f0cf6315402f8c5d01ae031c06180c5073e2e9407c80f5297e315c6228c4d0aa61b4c17f82d71e5e0ccc3f88815250a2fc462c439f8cf6315462e80d7006a1434036877f1ef60e7c89a8c4c873f03fc62b839f0aa6155c62a867b18bd0e7e07d8c4501fe315c06b80c7018600d432f807f166a1a7c62a839f1ea20c241858c5118be19d433c918329a231028c1c3b502ce04649b84f5180b23d443cb8c4103e607dc6218c51076a44ba34fc0ff18ae031c01a8c5d0a3e460c32f82550efe1e1c7a5881d2996312433d8c5f18ba147c366869f2052528aa65c23d060e0a0a79fcf3f00d941d607f8c572996035c07b8ba501fe315c07d8c4520ea312403f80c7018a2cd4a698c55299a0a547a8830918a20ecc1db9310a9a703ec62280f7174a03fc62b80d7018e030c41d94d18ba6533e3148c5aa99b00ac06384f8a997154c8968c54a0eb01fc0fa830720ea3d447b083930aaa155c6278c5118b6317c805c469198d3e6e17f82d71f6e402c7cd52198ba64862a64c801074e3b147598c550cbe13aca63c50d18b93b6e2aa8edaa98b08643144a17989e0a64623410d80c21f543ec8f6b0efa3bd40ad8159072e000c0869145189e31441538211228e311c06a8c4b062e285c62654c39ac6311aa60c013002a05643da82829013201c4048ef51e7205640088282a97f018407b80d4a97b0fbc0e281baa8cf01fc184879a832306440bc946702e305c4627417982f2313a0c8c177032152e62b28628832305bca5c819118ad52e62a994b79fee3152a33c199075a31245d28393015e154462c8b3503320ec41d283a918a2064462b85530a3a315403993110efe197ca5b419182c2058ca3380f90321519e0b180630726316459a8bf9174a06641d683b1074a3124a338c55093609e2a5bcf4b2885519e05780bd0aa2142c2ad8c5f01aa0c7c625823f1a6a0a02a03c49904f14dde62783ad189144ee24b913aa5ff313c1d68c40a50b07d40bb8c40a4f7141462e5279988249d60bb8c58a4cf19a462e521d81ea453c5d29019006a460a90cc16718814846776927a91eb156447a8c5aa38f0044140518381ca01b27e6cfcd09cd442e0c38c4ea1ef313486cc2a9189d41ee07586d30af940ae4168c5ca033141c2818ba5031231627eac3ad189d3f3693c869e9ddf4c4462a4dfd840e31121d3c3a7189d379e03f92189b77312c8948c429b730a1c4028f4b000248826cdc01503a5365662c818d189d35ce075830f0a0e30e247ac55311ea315a6afc6cf0cca0c046b9800d1abe0a0a6b9c30100ba20926b1c2a7189d357e8e387dc9a730004006907a9a6b3d2c7ea4d3180e62e92680cfcd188120b6368830501d614142a98d73105a20342be4b9b989a0c140758507187231245cd8cdb8532313a5cdcc4d0a0e1b442a980eb188e00d45cd4c79989e05d40bc8ba50a163162619cc3302e23112619c1f3225e310a611c1d318a92fe60ba8c4e942f08f416b825d1f0e3e6a4e8c425011e07ba4e7c143221527064e08c230a0e3a124e0c4fb0a0230ca1b0c34706c126fe63c8cda927f24fc4e7843b142d24fe21a842f137d24de4e88435085e2702450c8a1126e10ec49f4bf790ba0ad252dca5b139a10ec50a422381c2088a53cc41714f1295e52b88ff0252261a0d5c60b03552fce2479132919b233458d4bf18aa6140c2be4bef820a3d525f4c0d923052f9602787130e2a43da0a9c05302a52f86072851d173740642be4b65842204825b0cb610cca19a45cd4b6196ca198c5b04bdb82be04823f3c7e70af52f5e027946697a31cbc5e5c6bd280d2ef600984e494f33bf4108840894b710bc21a89bc946f04740dd4355886a4dda01fc355007d227e3b28bee8bab4e641e3c6c10dcd0d562b186210c5214ac9ca403f8eca1b9401f83550e3228da01fc5d520ce00fc3b286e50d7a1ab430a86210a5617ac1e347c18e4a4bfa1e3c5d9250a2a141e38a7909662a8a1fec3fd205517563b286e50c4217ac5fc43c7951e3b5c542403f8eca1bb444f803f177a188201fc7650dca1bb435e90410f8217ac3b286e50d7a410401f8be117a208645e58bdb0a1a141460a86ed1f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c43378bb5298519f60148775051210c46af8c5c85130cc406980c5022e310c0038021015602ec0ff81f303fa316c6228c511dda442c1908c5f174a31241448c55298e30e2144c02305123172198c029106e0cc42788c54866319f462f8021004620dc06a80d70662312408b8c43000e19bc2ad8c33188a07cc6ee4c3381ae442c8a7901918722e9233ec0230cfa314408b811b02322cd435286a718661c3a6eecc79284d366e1d48c4e98670ee44564837a28a19f46288837189e0ea461948378aa20cc4624805d022e310c03e80070f3e1e6c79c8f670ad6317c2b3855f18aa315c3378d9b0aa2139c41b850324ea2e9233ec67d0ad619f408b8c43066231246ee865f24424a16003823f07e23da493dc7d524233dac1604ddd8cfa3d4408b8c4306623124014921100ba1a9c6ee8c4aa423057462d855922bb476462a4f518042008c06b80c901aa159462b47758aae156c62b827918a919f662f875b18b615a40ae43319faa0cc233bc55b1ea22e9428387750cc63172198c11b0232009c59a82950662315433ac6770cfa1c3a198c11b0232009c14a81171886001c19891450cea07fc2b48c5aa28b032486cc55f18ad19d659a86750fe22e9462f855b0cbe01f486c4331966a046c08c8027052a19d462f8021004603541988ba51ea203e462b43318042008c06a80d7166a046c08c8027052a19d462f855b0cbe045c621807d000e0cc486cd4c70ee90cc6010802301aa07fc0f98c5b188a453c8ae8b9a800f009c59a82fd0662436462f9211052a001c6208119023619d2003c2fd21b2317c013833124220a54362914518aa040c003862b80461294a67400785fa008401190d918be009c1989211052a1b1406a8c5d0cbe451462a80bd015a00a400d87b91dea202c3c292790a0a139c1858007091e316c0368c530c562e9429584cf0536481a93ccc5701f22e942868072a4230cc48c18c4d060653528a2c331228a436462f51458052528a86cc331060a532a33ac6752769425e3158c5a866331241838c4b061e0cc2821c56b18bd3e960b88c449db707e476d439f861e174c337839e9bfb080402d80c90efe002c3cb830d0606532c6244d958cbe19ec41b8c5497f300d43eec297188d0a1e624823b18aa074c3ec87dd1e723bd44058bf9050e316c2e585d324f10a1e1438c571b2a03246248c550476074c3ee881517e21b3462e4bf98ab60c3c337805d2216311427684eb001e004c5fc8c5b050e315c06485030f3e4a1462c4bf9894a31040bb8c590a12317223dc7dd1e96202c3bf84e7000e01c2143c56302bb008c314410d97f23102011c02318aa034424c84f08193039407480c88047008c624815d18820854628830d021a315c1048c4501d211ec5d285070aa61dbc3378c5f021a315c0ae8c4104123114074820f188601f40f880231892017410a8c51061a085c62d847b174a141c76d86cb01a2033c143447b82ba31040bb847a9adf13ec828447b821a315c0ae8c41042e316c62c85030b962a2a0aec10d18ae154c0118c4903e211ec62280e902ba174c62d8219042631446219145061a0e5c03e8f5482bb043462b847b188a03a42a98023189201740f8815d18a20844621807d1bfa35bc3cd8f6724f613aa6b7c02318920c04626810d18ae11ec622855301d220ec6b74dfd8046499c624415d821a315c23d8c450aa603a40118c49061a499c0ae447b821a315c2a980231892442c103820d04162e946218c5b18a203942e98fa4821b0434626847b1adf43645d2410d81a2030c086858a850f197c364410d8d96008c624847b174a31746b18c4704760c9c156910b188a039c180805d03e20344061818d02ea31646208d6f0fda352462882110432310c62d807d0b9a1e6c08682870506315432f912c9adf008c624830101a21f5c141865f0cd2185e27b8c5488f731740118c4908f603846228209040e082c6208c4318a20e5ca5c8d6f0f6e3bd40028f390f0a535c32f944288f7185c0118c4903e23fdc62a86690a1a509c1868c5108f63d040394ccf8dc2162a30bc0af0c2e316c2ac94b68c2f008c62481f1042e08646208f6118a10a1e05e8023189219a42ac828718b6085c10c8c41072e3142011d4cb004610c607380e3019331148858ba48047313c1508299174a317462390970f0e1fbc0118c51019231041048c4508b62eb483a8c4b06631a9c62f40c9989e0a840118c5106062e9484b87870fde3174a688c5b0f0601646fe8299188e410c3dd87af0192484462f8c45040e10c48a28331094a0b5c62a8ec51895008e82187af1bfa07c410a821108f631048a28c550192056462f8023199d10c60f88209040e082ca5c8c411886451462884310856056403e81a50c2e1e6a23dc1f1042a084410c8c41228a11ec62d50438efe425c8215075860a41d284bcc5d29960344071909700e6314c28694d9a05231526feccdb1bf9535e035807101ca14642868c5718a6189462a4dfd988e37f4a6554b98412081ca5c4dfd8fe22e9401a839301c601ac3bf87af29ae313c1d68c5d18823fc49088dfd1885535e10a8211297352e462054d5874e3142a69c7b9101613aaa68c219041a484462254cd8ab652da185c5d309d50326185820b01923112821c7f117490c2e3f8904300fa310c103830b1889410e5d28c5106220c2c6228207041a) (ReplayFast.packedGroup 6 0xa1c62f856501aa0c8c18f83251892312c6288f690fae1fb45d694c2850f358c62387f1050d18ae07c8c5d00c2008c33486631892317c1918f84821b37740868301086231748858c4503ea3fdc62a85530a0a28622b1c56b063252fa276c55309f6405a273c6d318b911ee1f7909883a73d2c40081d3002a44ca0c5cc4104023402056c0e11f4901c62188c4d0192315c0118069062620f462a80e1188a310403885cf18b2062c6274071988210c462680c918ae008c0348313107a315428680af015602b40388c5b1fc201946248669298220242734071988210c462680c918ae008c0348313107a315428680af000619fc18580650cd23122001c50d100e202c77a8789094a000c0384313974a10c462680af06320c541898c5f1892312c3328f6909da3154286847a89db2e940708c4502e231042188c4d062a312418b8c51072e0c6462f86650626312c7b48f4b0efe1f6477a80c918ae02ac0ab800300e2146481a8c52873f1434899423f9ec231220aec55102b9001e61c8c55047e310c00385591a2a316a199c5710fc90a262b48ee8800f001c62d823f1886008c43f40218ac645b2003c0211892001c21894ca800f08fc6218333073e0e4c7c78c4b00fe0a246208203187231542e9800702063d621cfc02118920ccc19082891882080c61c8c550ba608fc621811f023a001c0818027166a40843dc880b0f3a3dd403f800f189613b432f82950d520edc3874333804231241998431189a0c543ce433398a230e462a81030512310419982030ba6001c7ba87750fc10cce0108c49051231041018c3918aa174c003839323063134627843105420a641998ba5188e00d403687891a723cb4405865f23f90cce1508c5d0a1a2e92010c021188a18ac6268c3918aa1e8462f866f051231040038c4f0666038433e43338406174c19940218f42317c3158c4d00420c5c3ad8c50804308fc6218021073e032482c8c568f4318ac62682891882080c61c8c550ba6001c08183191ea23d643bac07f244119f61548ba48c5710c41cfc2891882080c61c8c550ba6001c9338333a1465094276423f866608fc62f862b18920a2462081fb00fa30e462a80070206008401183191ea20e7c06a80ff18ae154c62788d51eaa316c1c98397201631421cfc23f20850cce1448c410c5631241cf839718a20e4c6268333047e317c0cd80290036008401186a708ae4b84456439f989a0ccc3158c49187231541448c410042008c1cf8c510cfa15442a988f501aa453c5d28839188919f662684311f6d0e7e19984310c5631247db8c3918aa0a246208021004615442a980d518ae03e48a78ba519fe3112199c431047e317c3158c49051231040fd8c3918aa001c081802301a60c9418f8c5118960e5c1f8867d1f6e06942ac85ef212d08fe3158c49051231040fd8c3918aa001c337855b066608fc62684310f420e5c6f38c50847f0ccc0698c3918aa18ac6248289188207ec081802306260c5c6258c51047e0fc41cb839f1a8e316c3ea87bd21020692199c79d187231542ad862b18920a2462081fb00fa016c003879f1e723bb4626877503a60ccc5d24eed851231043158c49189e30e462a855b03f6001c03e805b0f3e3ce433782a323be311a3d0cc3918aa156c1448c4103f6001c03e862b189219bc402479d804219fe01180d7019219de86c80d48c57008c31580d7019210c462b8c4d0abe3f3a315c19b0c5619dc1448c4103f601f461c8c55000e19fc62f8c4f054231745d286631f7119fe03e8289188207ec003805b033618ac33b879d1dea040c0138323052a0e4c0ab4677987231541448021004e008c2a8855b0ab2317c62d8323052a03541b881210b463bea315c19b051230e433f867718ae066c776832120920a246208c3918aa040c01080230aca317406a92790efe1ebc31546778526460c626819b1dda0c84824865f051231040fd807d1872315402d80070aa619dc3cf87a118be1fbc4058c5d0a0a1b4c185833718b61164663504998720a247a8867e9ddb3bb462e4fb78512310403e81fb0206001c7aa4eed833630e462a82890042008c33f83231dda15442a980d518ae453c07f80f91f6e3112776c2891872066c33f83231ea2197c1448c4103f601f461c8c55000e313c1508fb9174919fe065927d0cfe1c240904de7862e0c746268c4b0862379a6eec7f1189115ee064857b0a6a472a6afc405189534e60038eb3189601fc7964c398ace4122619cd391009308e28f8c5c906f460c62447e18eb6317a33ec7bf0fae08fc198c39705010a26014828918be19f48ae83310512317c1918c49063e312c11f80070fc2499c14147e186620a2462f83231892045c621832518a20c7c62583f1047e001c93d467d86620a2462f832318920c7c625832518a2045c621865f25090a261988289189a0c4c18a8c4b189219f43ea87e10cbe3da23f0c67d0faa0cc41448c4d062a31241898c4b047e308c19880d3005213e233ec11718860cc41448c4d062e31441898c4b07e20c54624823f000e4842144c28918aa19f4624833101a600a414884f8851319f462487e1174a016408b8c4306620c846288431051201f4003855b0f3e1fbc41b845b1f4920de218907518b91f8608b8c43066219f4624832118a20c6c62583f118a2442c622845b08621f8414d8c468eeb)) (q (ReplayFast.packedGroup 6 0x8cc8944171847a3e6a0abc00f000a3124080800301ae043479b8ba4820302b4620800301ae03140868ba5000e008c59a807f00fa02cc000800b1896310c035824d080a458c3bf912703861ebc2fd815713a2119c8184005801e02b4620800301ae04345d2805902021164002877f0f0a05c43e48c4503ea088c3cb807d039d001600180d7021a2e940358179000200120b8c46b189d04060808c4d001e02b46208003018a04345d2802302e200140fd820303ea310c62d8c45229e05e43bf87891e9620540c58c551ae6317c663839308a63cd46af418b800602b462081f5188a453c1018c5b03f6310c0c584e70af5062e00180ad188207d4622914f0406316c0868ba50a2640e46294179800602b462081f5188a453c1018c5b01ae04345d28d9900e6314c80c903918a900160808c4d015a310400180d7018e04345d280590f2e1e6c7a78fd70efe1f5c00280730506137c32f861682e302b4620800301ae04345d2807f00fa02cc6258c4310823d0a080c00f015a310400180d7021a2e9407d8c4503ea3d0c627839308d2030403f807d1b7503060568c41000603ec62281f501fe315c06b80c7021a2e9402c87971e9e1dfc01b807318a6141ca6c400f815a310400180d7021a2e946288201047e532c00180d7021a2e940568c4118a2080411f80ad18823144100810d174a016400180d7001e1e5c3bf810118a605c40178035188e091400180c1000e4e2a0b8c0ad18823144100810d174a016400180d7001e3d3a080c10d174a00dc080400f98a202b46208001001a003c62381010efe3d2c1988cdb1891040600180d7021a01ac5d2400f864e043412a82af000631440808171188a453c03f8c4b1d6604345d2800f001602b462082010006035c7da818b0efe1e1c40087ef1b2a317c21a8d9082e304345d280ad1882080400180d708b63ed43c287c9044d04060568c4118a2080400180d7018204345d2800707260404624817100fe002c625824d02f2314ca018c470317055c7a08fb482f305c40058001072602b462082010006035c0868ba502f2313407f8c570a2645ec036417982e201f4621800b072602b46208201000604345d28007004605e48a78c4508b6055c7cb87b7038a1fd423d4179872602b462091f7021a2e943bf946e82e30e4c0568c410402000c06b810d174a01643cb879b0efe1f0c3d9817902e251bc6294179815a3104100800301ae04345d28059000e008c62b914f01fe31146268f4d08b63f6462194bd044505c60568c41040204345d2800301ae03040038b35189e0e8c1d7815d188e00d46118f2c82bb091489d4101815a310462882010006035c0868f61174902b6003802302ce4ddc0568c5524ce04046268301021a2e940568c55000e008c0b381910006035c63c876e8203001c01181670202366c6284101815a3154003802302ce06441c981011892499c00180d7021a2e9418680fb188a07dc07f8c570a0e30ca080c00700463f540b340ad82f2001c011816703220e4c00180d7018e04345d28b35015a315c8a780ff188a066462683ad07520ec41d28c4918a24c4418081f70cbe36e2056cc59000e008c0b381910726000c06b80c7021a2e9459a851d015a313407d8c4503320a741d483b1074a31246289311061a07dc32f8c32815b04342b98003064e05c4080407183ea3112001d4b7000602ec0564003821a2e94001843100e2312418092670cfe3172056c00300e23124180810d174a10c4056865f18ba19fc064c55902ba316a056c00300e23124180810d174a10c402c80ad18be19bc2ad88c30fed02b60018071189204345d2843118ba19a428686a7189634d47b4407180e20c6c625832318be000c2188c5d0d9e336c7b88c4680e30194011867700ca000c0118c5d01aa159c62a882d2085000e0018c4c80cf14fc2c3400398ba20dc00180230cca19a462f8c5506324042001c10d174a02b4031806500ce31040388c4918aa143400180c9110a0e5c6288c4f0546311c11d803500da1dfc4008f4b03a60a0c62f80bd20160c2c62d40c9815a04345d2806718aa14340328c4900c601c41c980c9188e0a8c6274003821a2e94056806718aa14340328c4900c601c45e3800307261ccc1e182a3188e0326a4680351e7d000e62780ad0192019c0328683021a2e9462a850d00c631048058c5b0ab2000c18540c9821a2e940328c4900c601c4628830d031502b633e8c5f021a2e94011862b0192312434180ad1fa603546258313062e01fc7b48c510fae3d2c3bf8073021a2e9428c8c53207253346c78c5a8193008c7e7856718aa4364064869f0fb918ae31588368d3f04345d2850d006a1544003802300da1dfc2b4880118b613ac18592ff243118ae33e8c5f021a2e94011830f015a3f4c06a8c4b06263da47a5877f0c5631542ad867e8c5704345d2869f0c5502b6187810d174a1544056867f0ace315233fc50d0edd02b60868ba5015a01c233ec023063215ac06a462b821a34c2143c3050f35043687b8d630c56317c030810d18ae03e401182870ac203546238ddd18ba1b3c17e843122163114332823b05063c043eb82d70fda312c6a4831d18a118ae030810d18ae03e401182870ac2035421883272216311418f832518a2116c6b187de88f711ec0dd4287821a315c07c910b188a01840118c550c56) (ReplayFast.packedGroup 6 0x2662022c061008a51526ddc13303c9366e02484d29b33066c0bd806102de14c46cd87091b31366e6cd8db9863a52426d1cf0b275d366638586471b31366e07a820b00c214bc06a4d99824201dc0164d959d3e1b3c70d496d92da25bc345896a9b2308240b34d73820e072c81f406b806603840354d6f80fe0bfc3cd4c9b80fe01ec64d4d6385964fa2189c70d0b3a167c99583129abf172c2e68d289a931c1c38586809a8f1d44a584d45856e452a69cc56b23a934d61b88fe69a63109449247d3842606fa045c08b1eba1f4a680c56b0a6533fe0ce8f8899ef1b3c22e48ef856e515a476c8ef11d90986130826d005923be217843b11dd336e21787610de60fd2667c6a90e1d0c2618683091b793276759829506464fa21d0c3a1089d31060e38f028f6b10bc7c343f3a0460fcc62087b51ed131e608e81c0828f1654a594137826e051c0164c4383e6310a558c0fd156131a60f993b88cff0f9c33f479d806e1e725f8c0e917e12f262828bc88f4b03cc3d24c458e1231123bec0ff0ef91f6603087d898bf154c6b740b981fe02e262ec60d2665316e1f0949c95bf2b7ca314c598062351262bc5cb27e931560e393ee80cb01949f848f787a223da629c07b18d131461078f32989f03cca3a46278ad2189a626c4192749312e1b893729893155c9904c478e5e1a02622c5a127352fde30791da904f209c9c241e797ee0aca077c0ef03cd310e06d94a0988307eca1e4c39845a1202619c7b30fae471c8424c2185b250fa5f9c04f0926151c26740678abe019a5e1c4ff17e527063828bc286670ccc4e0850b0a0613f46104333866630cc28b850f185530ce73f851d183d0cce1998e80985b42245d846b186521ac436b4c23864e45025fcc4a31e09101e203920125c128669c88a1908d12f363979207053247aa5d6c3d924792e968e4904d0b812e6e091931696ff10bc8d74b358e5e18dc90392db25a92c7e35786d4963308440df4ab18aca05e2554d3d110663ad2199c3331d1929ee4608eb3081129de03d805901b233da3bec565199d00ee11d805d05ba00ec03d87d528961e343be87711f2a049412e43cd879a50540a28f149433159420e9273218a03f40bc46778eae1d3c1f18676942f0c7c36449d1a8b21bb22dfc60d0b7d23d603f8f7e87e336f41f88dc091ab0aac460c321052922b614b86e6910b330c0c74839846a20e201ec03d096e50ac044487fa9121942316c62d0dde21068c286aa907b12c42da47e18a221f8241dca7b150e12bc5584839869e122a41bc553107520b60fa822490131b7c3ac47f78eca52c23fac08105b236823f8c49b09e11f8629b864d14ed1f7e013802b25ea432c26847dd80a641123ecc0f5236d02be2f18817103620043e384e5017602bc11247b78ab2172c27287a1a90e178a3cec5171b163ddc99f4775a8523cf480f4473820e11ca3b7c1eb009607a234fc051009a07b233fc2351e3d19f608881bc8cf3012c04f4677a6020e2a315c9bb1395185e17c856b23ad01c60388b7f0bfe1a6c34a8b188bff2dfc58e864916fe2c7a2bdc2cb082e0be2273c26d2255121e6a08ac323cd11ee0b1836d211511ae35e93e288d31da41a586ec88631b0482743b1898a0e521d7c41b214d0eb61b283cd028a0e321d5c42503d10ea6028804703290e9e210826b20e10e962b4915a87471abc5f5438f8eae1212199c9c10a2630b20aec06502b90cc638b93cc86371ab49f4431388460e3a185c7a7025d08fe20c823e860f0d6c90f90ac850f0e742e68f0a847f4334111cc9d25c9074e34d8654832303cc04e418b88321c5483f4179864a457a0b8c11127f9055e0738286821b07347ab4101872e321c3da94428193107c24340c18e9e368a05ec211275102e618c86e106ad02b6074906e80e3230455488c71559008e027938a800f15ac36440058a8e45e2001c0c91892460c0018393019231240028c4d060a0bfc0388c5f18963acc33c91e68007032462480ad188204345d280c1000a000c06b8007004602e462682ff060601c46258c5118aa3174126850d00e604043bf900d188502e60648c49000a02b462080030172312c9b887dc817302e462880c9189202b4620810d174a030400180d7000e008c126810118862fe47f840b9800603fc62b80c9189202b4620810d174a001405e80b901ae2fe4035877f1bfa47da080c40522c6449c0e1860b13a103266278005060e312c1868c5100060c0462680ad188204345d280c1188a02e406b84690192311c01a8fb50f0a1f240809129188640ac7f84101800a31740868ba50006035c0648c471f6a1dfc7a5830d18a202f40638b3507260eac1d0948d179a197c77740c9800a0c041518c4c8183001400180fb189a0c0c62882ff18960c1462f8301189202f40568c41021a2e940388c5501821dfca6485d30666316a060c00301f631340388c55000a0c04624921d142d01c6002830318a20bfc625830518be0c0462483a71d89001600280c9296d003e33d9158800b02b4620815700e2055c0568c410406316c0078005189204040608171076605e462a8003229e04345d28b9b0666317a0bcc0ad1882080c62d81fb18862cd489685ff0ce905c6001815702f21dfc7bd80ad188207ec621800f000a312408080c1189a035c062810d174a001c011818b189605c450b418ba2c6))) (q (q (ReplayFast.packedGroup 6 0x42ce02a92f29f0b3e145e5c2930e662f2a840c05705c941d608881c0987b42cc61e4f7f8d2e3dfa09ec13d005916562ca8619238540161b893b0952f10fc1e7923c94470a2c13182b093c309c41d649b5865a3e624c5c417255125367938a9b0d2e2a7a46fcaa107e727848cd89b507e6237c5108a9b144633fc030898b24960f9c50c894c91bf2784802919b136a0fcc484806111ce0f9c50c924b11bd0fce4da8a97210241d41b1843b0e420fcc1438a7e87e717741b1843b0e420e741cd8ddb07e52a5e75e89b593c2466c4ee89b5152e01844b883e71432458a8cdd00506aa4bc44ed8a210e42241c98c8f89033606744588a94a0eb41d45415005a00a506c4f0500586aa276c80287211d7a17640a190eb22fb1d848a7ca950c322a2a802c9db24d63af2556c4251557026c30881ea952f275c80289d8944710ec78586152046066c4584313862617022dfc5bf01362a5a4f0c9e1155a278c5139269056e45f435686af28ae2aaa4f0d14f14461c6c4f0843b00e2460e3af86ad11de49a24f0c9e113b91b1636286c701a928360388e2e86ab0d544e28355087628328bdc211116125464c7924b12a1458e6728938a2bf3f2c4e24f1f82c23c7a8aec29b031d456e925894a80c30524030514fa8661cea7efc339068a035276fc0c51dbd2a5e30790eb0b82167c9ac45bf8c1e43ac2e085c70b3e16742678a97009e16fa611cc2317a52a5e67884ce85f3109417c4a239446289a539ca73152d3cde1a78fde914b229479b4bff914a2ffa7d0c8a51f41208645288208b4322942d0449f914a127a189c8a5062509864528260826f229409b4ab1914a2ac21e6c8a50799274645289d0880f22942034a19914a28627eec8a51fb90e9645283a48fbf22943ef4643914a190a218c8a508613d6e4528f5a80472294011513b914a44ea8a3c8a5280505e64528178a28b2294a4d5141914a4d8a899c8a529313f464528fd09fbf22947ef512b914a50c2885c8a525cd43fe45293c8a1ef2294a1050e7914a5052870c8a5278d4366452940e989b2294626422f914a08ba09dc8a502754336452938aa0a7229482950cb914a4d6a7b2c8a51ec90dbe452836ea18b229497050a7914a4b8a851c8a521953fae4528fea97ef22945fb509f914a46da7e9c8a51fa5426645291469acf22946b3433b914a0cea84bc8a5213d0d06452834084d3229413440d5914a0352016c8a500593aee4528ebaa1230d9c1f09110a1173dbc858490189662402844d26313b142160948f168fe31c5c1b287f0a1034e24513507f83360adc85446898c7e1a22823c41f0c22411a512c25910fd288e511869714490be604d82f893c3278434b89e2a0eb1774546506f8d9a14e282cc4b3212130de20b8c36998f1c2c1b68cc70d55413e458852f298941364528419036214c49715049899247142e25045814a4694026865ca0874e640788356954f10648f44a7d951229f4553503f914a14c4016503188324382815c70f1edf22947b75021826a40664529340a02f2294131932b0c8a2082808c237176140360478e8ca01706b46dd45bfa75607ba25ec4bd0b7d3fee39984f8827322940a581389fe31d9c20d930107113f8624784b69fb3181c8734fd78e9e1baa5e0c419178113962a984e49fab17bc2994fb98bde06827dbc2732159375e73e8dd70cd239ba7dac42b27063ad27d2c42505e53cce35692fc9a5b3ccc6964f9b884a43fa7cbc14122093e560fc82249a434f9c6904f71829e108ca248f618e1a0e2a694d42d1a5134f62e98d3c9a573ccc6954f5385a2103a678c053260530de16590cf081a1c2c1b682191fc642c2030ccf1075e0dac0308ac7914a4caa030c0610bd633c438683e708363c547b88c5d186e2b1c7b08f531f0b3e1434b869d15353e165878f7f8d362a7a7a9cc3707ce106c7b88f1500c217ac678870d18ba2b1c7b08f5315421a6458b4f6180c20f9c20d8f151e120d448629273045a0624a0982b29ea701842f58b10986f01842f58c37162201842f583af19e21c3462e82551ec23d4c55e4f6180c217ac5504c3787ce106c78a92df255a018241cc3e710712b1e0388f6106a24c9c0c482b280c72b1c61b93d71d1d01860a483dd1efe018403181949eff05241d78cf10e1a170c1b58f7128053dde069845697930c9422b4ac7958e2f246184885a25e22127b8c36919e13da61b1835d12e93d8e30785c69ec30a5406280d306460c549d34f5d8c7a091432c4f5792ba17744ac4e238d9a1b4c7114f558ea207a26eecddd13393d4638a926b174102fe2ab80be990b0b5c64248b789fe22da7a7ce8b1d2613ec74e4f4d9d223a6c2828ea29aeb03ac6ba4f4b80fa3d8a7a1c5fd0ad24dfa6bac0e91ae93d06a6981589e7f156c2754f3d882e1022640c0df01d2320279bcebb0b893cd6259853c9e673ccc2e985cd1cd13cce73585cf1ced3c7e0df8120893f127c1e648218e1e16862d185a10059127e24f8820866b116c19a4efb87ba12026b9c0391ae53bd62ab86d10af93bae07d846f06ad16e62dc8eea9ddf15ac85847ed9d822c5a3f5c3970fd60c0c61987ec9ddb031c06186289dd3191c16486aa9d8b3acc3554e9f80da316401980029d1b105c16582f69cff10848cd4e1b80fa3fea51bc211080628da6fec9db13fe137c4f64de7818603442c54ddd8c32) (ReplayFast.packedGroup 6 0xf245608ef306d208b43b483510d862352116c3af021e0f245608f6506d20dac1ed8ef302d243341ef88df0bda4b8c0c2cff7066505a6866865c821f106c0878769268a20e4116843121b9043e13183af07b6106c08782b302d217b4935818509de08d4116900b00520cf40f38eb306462f2219ec2910a5a03520c2c41b07b6098c0b48273296a0ee20b4c76707a62f8c615410f84e60ebc1ed841b052e06148be810f045a11bc9358e8b070605a43ee8d2120164b8c19e894d13c50cf61a7882f067a4d1c038877c821f45f40c2829704e60f6c9ea81990706043c238926b0fba2ec48978de71766237c7fb882e8fbb09cc7c983b980e230ea087c3db22fa06641c1871704e64f5420d848523b60ee43ee8263075e043c3f88123030a49ac9018c3b076648828bec5ed030b0ebc1ed841b0ece462c3a5870720160e2c0c291c308521c648be51c388360ebc80592e307b62f8c8e193471c414b8e2948582a2fb14c48be52e19c8e38fc27d8e34a5bf3aa458b52db8a62184a88ccdc50a0e371a7f8c0070d55393e8a78e4e9df70c7c1694d5b800e2f267b786aa87bf0f7c7f84ab180a613421eec3dd0ed2106c1528d5b0916120c78a9105045a2ac45e486e895632ac486e4e8b9e2a3a2a74ec3dd08361d2c8c581830e0e4462745d3cb032930ee1ed8e508efb3a2c61d92030a2631f474e44ef87ba3bec2f691da867b0cf414b80d509de1a0c3be882e9f271ccc7c952a9818a030c07b84571df51fc61b287170fe2126c1255221a4d62a4c78b8a8898570acc460848280c730ac03148d591aa120a902cd0b2409470e8e192210a3e14446015221981a144c71c4e21a4424aa211dc4c30b0500ee11d803b28f936566ca8ea51c421b4474e52ad8ba63912954cc0d1c96141c721413d827a0e2a604cc091c694a2e57a861916013dce0698f729eef08647bb94c4a4e739146e786691cb1356e0bd8d5a981330242808e3ea433488461f51c39c96301c28c8e32a37312c47d9cfb30c9d0f9639783e498831ed46208efea1bf09548dc50d1a5be1cea236c5ed1b9109a60a48268886710ec7d6439587c2437a0aac43302aa0e72134c4c308da185c13483949f3700ac1a38261082e470a5e9d0cd17a5308e6118f9a862b0c5414a4bbf81d24b72236d0d108da2efa810c367204106ce1ba81b294470f2c51143f38e6e0fca77ac0eb1de9308606c8c20a14703a4939483781c220da818cc5d2145018620d80608b73182c8184495892a16e2775c3171dd5317631d92188c2f167462e42878e4a0a1a203c6170d550ffe1ff84068c3f07fc30f47f5864e1fd23efc01d0fbd02b60fc80ac935f147c4d752738aa6508a7abcf5712cd30fe71c8e4309f6392a030c3db187e0182361c3e108361b0c93952858e1a167c2ce8ac7071928a625884af145149ee0b582aaa4f309c4029839087631c3462e83b0a03304f4563839087630da409e83b11ec9402e1f08f652031388e118900a9b2b388c6ca5275a5d2431a80cd0e7004e4062933c75105e5448e1789122a3b7065c08791cea0430f8420a902122090ebe1388145075d043e0cc810f032d3f8e1088fe2a0fb06a416780d489cf109404a84e6a0cb02342734affa0ca2bfa189c68d126d053e1a882b50566217419191da8297053c1894139829609c413181388297108c83e839102963d9209cc42302723d941c55163a2c612243768ab109150d861b0826b068e3acc1f082aca43b487417942698b3e09a261fc273283d2216307841f028608c40f7888503d130aea568c3f183e14446155221a6de301c2868e3c97b703cc91a41b383662f6a361c44f268a08b422b86c321b906160bf81850909487e0638356a16b046c1e04f85809a01440f74d9d845e07ba572c63723d6124496a43b387661a743488ae51f0a367426093bd153936768338f8487670ecc6ce8695153d36761d98f8520ce2b945db92a11b3a2c4a75fc59f23892b9675f8ae50d3a1a447c2921115093afe572921f0e361a7434890b5151d2b961d9921f1d7e2b9434a8a869d7f0ecc75f90c6a43f3e14908d0670c721ccc14991eb09224db28e2d2a104ea00b231ec445077911b631d863d02791196232846c9b3b18dc26491c49acb25f4217898499a7334c6b281c91b39338635f91d48cff058c22583bc888f0f44223816307790ece7c292a124221cdc00c83d5076616dc5db8df51d7604dc1b7802d02c2048486d8193032a01e470e45b78e6e4bc21d9c3d50e261da433f835121ba1bb49b48ce101f20acc31c9067271e0ecc1db85b70e1d403e108900e9e334e5478c521da46a0bda7e8c02d1fa2486625f8656a4233e1439b8bbb25e119fe3b483510cfe43725ddcbb709862eec32b863d026d48062c0857f01a947f606380d1046d3df634d8f7c9f0b47f47c28695153530f61a3883e978330f45e04f85a3fa3e1458651fd9f0a4726346869b15393f16209843f266123de20f928a8cff3384376844511ee0f442b280d50cfe03e47e24ce186a223dc1e88481239251741918ce0a393472487f8480a3ef4a0c57e51df82d20ef28edc7690dcd472e2c28fbd01fe12028e4c7692786120a8e3c7150b361c3a8e2c7151d7645028e1c2c705e546de224844b01a93fae1df83c3089241b20a8d19b1fd504f60a8813ca34b084406a519ba88e17028b1c74f0dcd)) (q (ReplayFast.packedGroup 6 0x126493e46c3a9260bca277c5ed24d618849be8e7686630c541dc8330872324fc1c4839110790cc6030826b197a0c54030900b04d6507c022876b25b60cc21d7ca47163a29ac8f68b1a87234d3c2f08389939210bc21a89b8862b09c48b3424ba29e3c2c4ed4169856a0c54158413d94520d52030c061021f05a41c88145077101861d7806104963fdc1c4853104aa04f444f85831dce505c08784cb008a113c36c8739241e4aac3618e62871304f403083890e0e1d22030c061075f20e41c88389026a05141b4802c80c304f41259417021e132c02287170052007c41d80a50b060ebc2778ff70a6209542c1844f03821b6439c8061030606240bb829b18f63a7469488f28e73453c4ee91f114a11b663ee86ef13e113be3228045089e1cbc29887390c422a7c8a78ff71cf639cc34286d3052e38421d7c24b003e04f438b810f10760e440c183af282e132c31094170b06011400f80a5005200ac22782b5064e4e5c7fb8bc900c21ab454f914f0db21b5c6db8cbf0fc23982125c10f027a505c0228355127e092c77389e48497011409e941706aa043c26584ef049620e6131827121cd092e1c88389026a05140c1870706d2092c78884f10b06018a277c13d021e1c5c277883910771d9496d8758907309540229417127e0d5426585830e7224dc3178e8a8e7319143978ff700c60a6c34244ef827a0114a0b8355021e132c1c8838903061c1c78885831fee018a1c5cc770d5504f609e827107722acc022934f021e0e2c09e844f10762acc022810f027a09cc92884cb0716369c9a788df04e209542278717225a402c01485310a5a070430984ef10721ce49898061196e24a40c4916a956704f413883b90716011409e810f089e296c86d883ba4a209cc2658da711be09c438b912d201614c429686131072018415286e90d4e483c7ab92ab198120e62c286e3018a01e40f3438b808a0e2c9a7813d04e6237c087844f02d2132c2c192df1cba1d1e39c8b108717011409e827311be043c2278a5b02d20e2c30bc4cb0e8e397c5dc86c282d309c41dc413d8c2e0e241b4870b0722051409a810f027a19640b48045269e237c0a28135089e0ee41d790cd09de1ce49358e5e8e7312bc2588ab282d3011432c88df089e369c1dc83af1586433438d8a5b02d24ebc7be8d8c82d339a439c84ff1cbd04f630b838906d20e440a281350246043c09e8169008a237c9a7844f07720ebc2658583014a13bc96f8db51ce232ec72e864d1eae0b7436d883a827b05a41d788df027a1d1e9d78ec10d3a363230bc391028a17648638045269e2b041d7c53120150e2e08785ec83933aa4550413d97724b2c41c410f808a113c0a4941f0716098c386870706d6043c09e934f2032185c298925118f24df43108d5d19f632fc0e58917235e247209ec5eb0b821d3c3a3410f82920e2c1b5941f04e209cc1318045089e1cdc6fd8c79021e176446f8621174e369c1dc813d1fee406492883af0a5a1d3c0e48d0b127e46fc49b4d0b9a163f747b0818f1e3201827b0c07926d1342e061821b0312342a0e4c17302ee059c9ca81c8821f04f40874e138bb22e9a6fdc53120312e9e38d87390d362e9c49f8f1c93e31d843ee862f15fd1f7632887dd0ec23c2c392872313e133066fd8e1305b23302189c93f06264d3a65ec347243524d62188bc891bb360465e893511b93a766c98e4b1d3713ec7314d938a0a13fc72e4a53819e33fc0f34a29927e279649b8de90c5e193c6c984b1145227942158a529d17194434c883b0ca5393e49f8de90ca9387e069921e9bd324dc347893e9b4f350435e8da69a170184296858499ff033c061835699d306f488341c9889e07244768060982f305c2808e6899cf033c1698d41211d337e1ab9470987731dc1554c2ba51a16c25d9c5291ec91f763ee928a974f4a2c34b91f695834df45604ae185a63fc256ac3b323692b36241829707792b068038760943b080c6aa49e38b6a2b344898ad50b2a28ca4ead1df090123f6972860491ab5314240483995c2460458347f189662ba23eecaff0d1647da3bec4b3143a3e244ea46c395ae12b455d45c392d61a644b745878ed2458a277c9271612291c67f8a0688e3480c68592272409018623880610a02144c73344719cba30442838e5a839331c45d3850118de000c23881c919bd04c60828131270911c6673850119d1106e89680628297106c0a584ca8837183c30884ca87bf1af43444061982613ec60a404580c2011209ed279092604f21eec8fd0a650f6e88c8bec87930edc159413d9eca04f21d7cf610b89043e7b085c2808b106c38b83db021e0ebc1e491991de60e44383870b06d205ec022932725523a740c183dd1fee124c294852d0cba161c46f807124d63d3a1eec10f07b6106c1d783910e2e4664385870703063a741e48ef302f64aa49938369008a3fdc24985290a5a14c432e858711be0f7c24094c524d60f721efc29f178d0f767a6928b1e9e1a6434e8b10875f043c139829b054a011c20d8e9d07ba17b493583af07be160c2658ff720161234298914f0c42387c74d8e891bd23a8c74886d30cd2154c41d8fcc87bf106c02383b98a52402a1d7c41b07b63a7493585ed07ba09cc023900b0a52160c2658ff725c10cf63108e4e845b08b433286691c8908b66e286631b9d043e1ed841b021e) (q (ReplayFast.packedGroup 6 0x1c3c29f86a50dc913460308075082a10846d3438180ea052427780610eae10842118415008a165c812942f250a17042f58da70e6a13441c090cd0c2e01242d5818e8c2f47f43f28d05116247522d5cce702cd165e0a4824a89df09cc32c870b0719134638b913b07190e46481890112110c568e6802c83a70c540e98c16862b396c608850b1cbd0c4e72d8e651b6632dc6ac8dd11b12017c2cb424ba50a17120e9c51709fa304a0c8ce7909fe39a209ec13d087610d4507413d936e10bc4e34075827a018403a827104e610842118415008a074c12581910a5213420c8c25503220c5454f8cd11539064612a8313225a113c49481910fc2031407f80f903cd0c4e1aa893f071212c4727424b80c2105403a8263027a074c3ab827104e60e1c12a80451d7622942e084a3049617ac33b424b8bd60c4a0e9c273008a1054227875107ca237c29581d324d6296c5d384ee83a718847fb8045082a09cc46f875704e2098c1c38255089e229475d84a30a7e17040e9824b1c264df2125ce731cd6141473d41d3927e074c9a7413d80c2108403a82730b0609c4131838704aa011420a844f0eae1d441c8814b114a04f489689290db20c5439c87451dc61c1438185d915c2092c2d580cf11fa066c3be439184e609c41318387008a105422787570ea20f9446f883b0c2e22940a5d42f219904e68fe910c80eb04e41c683690e1601841c88421084610540228bb300ea1b0c0a58ae10d564e6461d46c380c2108c210839102720e345d98075076201143a883e50d8501d63bd804900ea1f8209cc14900c20e442108423026a051409c877b00f21f84294802d25422ac209cc061072204e40228757082a108c2108149028a04d44dd8f6f055633fc9cc816715c21a2476e819700562ac4a0b85ec93773acc7b78bc913730c8c7f84139808a018420a875107ca0524227926b0bda481c46f812302711f863ab8df90a9d1b0e2f687e10d862ec407d82b48fc333fc15a4689a5720d5c07f854e872301841c887510d124c041c64689808a01841c894170ea20f9409181490d121ce43f08ee291e7483c4798e5d0a06396a479c4fd0a1e399a344c391282e052426580610846011420a84210ea20f943448583089e3fdc494468991da0d54087893709be1a241c6870b06d20dac7fb8ae1018a033c76f80a3037631c2344c1490fb90e461c8838d06d60da4383870d008a018420a844f08421d5c85688df1076185c2e290cd009205a47fb86890d8e23ca30bd26b0bda185a479c7570b8a433402482b51dba33fc45bc167031d20ee46f934f021e1c6c2ef8355257e24fa1c8d0ad024601140308415089e237c0a4926b0bda0e4430bc4cb0c2e1d1c72f46d991be132c4944677889e28320ccc5a10c09052e315883919be0c8c1554139872238aa030c0611f2e04e20a0c0d322e904e60308139029606640a0806086c339f4737850d183905060a091110db20d820a0c01f005200ac2948bc90a6214b41699397018a02842c28fd70281052e294814b116e0182135c6650cc6374a0a5c14b00c209ac2ec883b0e9109ae2c181990c8a052c835806109263dc4298826b18b6160c76a80450052113c661813d125223cc091867726b124a64948d931cb6144473349299cda3a6c73a426b9daa3dc400f802900560114031816904d6294c47981c3024619dc97b48f392521ce20a5c061092619147b893090bda052a0ccc061033222de24c8138907b1a3c71745ab8b6a16ac2d74199833201842948138828305049ac483b8e0e3352315c0c5018e1b220a5c583029618aa320c655075d0c4e189864090730c641ab46418caa24fa0ccc0611a261c1c0cc8f1126ae050462d8139003e00a42b5867725ee44bc32086c9019e14c40e1464180522f1c298829b2756063a0ccc06102824d9c09c84930ad6190431585851f7a01e40cc464180c204e42498f710bd918ae30988de821f18ac21d89bb1425018608780608c2722dc955883d1d0e140c741431595462a944ee922914a1018603090211e121c5c309883b00c2184c81083670e2e190447980612042184c320930b1e12132c02291051de626e40c182a5062a1ba435689c91072275c9d7911526a5275e88281231251272693588b6862b01843098641204200a47798367062a011438b939519d21cd480b48b7916e3d3a4dcc0612042184c320930b1e12132c88281230bda11c441c926b125316d48c0853114e523ce39a849a90732a145448a8324aa275a320cef320423c2402285ed0d7a1264341924705363c649ca8bb08c2701848488ef304aa4084015910526163c241b380450c8229ec309912d0b06132c0918839030624a44798a9b263e418c54e48f38b0623cc2c18f4f0bb620f455a945326a124a62c184cb0e7230fc479d2ab116f22dc74285051d0120f628784fd1d1d20e62658a530566018c39c87e1185a03ec5d847e18bb216d42d8859114e212cc5464739950a2a1c525922913ad1906030930b1e124414091902106ce1c5c32086130e5e3b9c26585830e1e126c2ec818300c6163c2d88a808c270184810853100c23c24022876b0e2e184c3ac46c38bda4042198cc1b1cea141c7364061862a0ee418a806104d61b0c888870706621ce43a4911106d239fc135818302d11f7649f838906aa24dc6f484b123591ce67fb91e68db3) (ReplayFast.packedGroup 6 0x1c5c8388757026a051422a90750d123dbc015828b04a6108c16686c30e3223cc900862126fa05ac0bd913f043506560a4814b02ca0da41e583a7008a434c131827107fa0a3c14b829b032905260a4814b04d20da41e590d30496098c138842106d20f2c869826304e23aec0a583650d123f9c0b081bf040e45744344165829601141b483a7079605940a48387026a05147b789c70a52402c563875709de52ec1f2438782ca05240a585ab1daa128c2958123072105960a5852b06d20f2c869827106ca0e1c38487031ede059478f438786d20f2c869814b06ca0e9c4e38529158e0584434416582ca2d949e0424b8c1a092a0a5c14b00c30f84030436b864a185a030cc8300c109ce11793b6829709cc0a58531204109ce0a5836707c209cc030873120421c5c8e642eb85360ef2139c14b07c23bcc13985ab05d6132c1c386210bda49ac1b542eb87c23c240a541c18e061c146dc861682970f84030814b0e6207041b2871705d60e541388135202d0e56030873124c60d941d3804520e2108c3a88757051e271c8de87090c2e05b41e042eb87c201840a588cd1e29052e1d6813507c201840e089e10296098c81f414b875a04d409183e100c207040a5839513c201141d383650e2e41c43ab845505d63dbc38284ef138e185c158816b07790eb62d583e100c207040a58395008a434c12a864100c2434c13189e106ca011426885a11fce05841d687032776430480243ad80c23c5486989e109a20d9413185a11fce06d40b080450a5e3f741d6829b11b90eb63ab80610e720ef436083fb0d550e564f083650e2e09cc1ca81350cba196c83c42eb8b560f8403083a7070e0114175807104aa108c1d791e5138d0e1e3a38a7c85d7194c1d741c183820f8403082eb04c60e1c1d6873106ca1c5c8e683cc875b0704091814b0b5649ac6158adc85d70f8403083ad07c201840e083a705d6498c3988423138e04d47b742eb87c201841d38fb70296070409183650b561c5c896813505d619dc0168bc9239a1ab438c89c90e8e0e4693589e285d701142d58061074e04d47b7907528a2048c1b2828b04a60b34511816b02f6060c1de90c327664df4935939513c6334c7a68390838301141f0806106ca434c13881c10e121c0c7b78161200a4bbc7f341c193ae0f840308f150ea20d9438b81c1239a14cc76786bf0dc907061f0806106ca1c140e080291fce14cc06881be83830f8403083a721a6098c4eb85ab1f6e052c78a8271119a1d44563852d03820a6c14b83bb27863ef40c741c183821c64928912d0db217541698bc90d5a27243a3889b00f224d417581630ef90bae2ec8189136e0bac489489b9136018a4ebc14b07c201847db80451e2a434c46682550b561902466c75124b519060388641119a446c1d7414b8292052a4e4ca93259e2a624e3c28b051e2b820a5c3e100c23edc78a90d30eae098c138814b0495196e381865b25ea4332329c653119a18bc4e386508fe31fc456449c7919a2afc34587f08ca7194c37a862f0b662b9a486c577121926ee3848645099e17124dbcc6f2882000a494cecf0dc9242635586450a652406a4a804b0af523ce511802c91bb3c540c78f19278521a64e0812116320ef23f0c6a70dd11f761388263008a1f843ee83fd9e2a1a240b0900501960ef438183fd0422449c41dc4310d551f86138828f052e0a6c0ca87dd870e0ee20cacf15278617b4900816303291df60c9817907791ce61388263008a168430b935f09a11b667f7914688470d941e18fab08451b0e35390c88d1314a4016467798ee16649cb927b077911567b784550e0a14c4297802d0516094c1668617077a05ac0b18fdd0555185e8b093b30c0916be1d9873a88470d941df804521a63bcc7ce84228b570da42cbc3b31e4d13be1479399055913462988ac688ab2084145936104a5108e93d83c2884314c4016852b285d0f9634482ac871b18bc33943818d5e4bf21b5d37d1d11074e20781d30cf90da61f08060862710240e9845485d74a342d741d388120844207419181a60a5203ad15918fa1b92030c07503223c4438381d3071a011403084150ea20f94a0b83810fba1c6438185d505d621020e9c04500c210543a8819107ca505c1c087dd00ea3c4438c8fc9070e04d40a2818305623acc8c28bc8832301140308415084201d41c081d309de296c46f8597089e369c896831304e252ec2f6926b0322397a189c38d0e160da41b58529005a149403b8ce71fba0aac75993870529074e0308387215a0e040228061082a237c26881d300f2060c0bd816b0842108c3bd8075070e296c0a281350b2e14d42278751225a52ec479852b1ede41d42ea8f5b0436185418986e70d4e368c46e431391e60a7c370831303224ebc27e8d2883a701841c384d103a64a840b441d389a2011403084150702296c0a2844f11be44b4a5d85ed03a5165e30b80610b56134403c841509de01141c088df14b6132c22785970ced16ae0308415084201d430b84ef008a0e0446f8a5b0996113c6d385aa8c2f01841c0804500ea10542278421070e051443484cb11be185c0c180791b4e296c33bd12d270223ca30bc4d100c20e040228415089e132c46f8a5b0b57165c89681d28b2f17b41c0c07507020ec62f58fc88703018403a814907021d5c12587510e2e134439a92850762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c1894ab384b201844bb40dd81ba35ba558c5eb22621c143a444038806450a552c7af1002174c2ac8bbd09492a8e6af8d2c9533147c2828c1295174e7c8f14a89a39a14ca543c0c520bd2a162ae855b1c810cf6604833c95071d3c8bf4a779c5e382c6068e431caa32cc1818559040a29da53ec027003609ea539cdc50ab2372a491c71f23b92436483890d1245294e85a870e94a3027400d804d206121e6251863d84aa19721eec9c70c7a2b821e4d2a110f23f421cac3510ed21bb45098395176e43743538bbb0c720f721cac3950791065e2de8196949701349404a138c7250321e4c3510ed2437437693690aca284c8e580f907910e5626192b50a4e0e52514c27504ca2edc09b8ebb1a6a4712511c7312362481c31b8711052647ac6258a1d89224712509c59b0c0e18e48e3853120920dba507c4bf098e0dba0a2c5310289283621886e493e3256c09488e487bf1ccc1ef49e79bf2160a4f2c907151626348428a8093c70db485590cf0892278c1dc83452019278e32281ad1ede098404a857a93c3312c01649df83a20bda4eecb171bda2c524ebd21501a92726307814d19e251221b5d27124de0ef44e0836b1a91271685f813a936f101c86584c5029a171a4d9c63f1fee4dea4d8c9b30d1626c24c8c36d215520e6315883892cb160c0e4895180e23a821c7c74f071d07260e48b16926b3e6c01649018bd63b9a47bc59b11f923ce2f58f0e91e3014413d43df9fee0f7a473cbc90ad605e246ec2c910d10b1e163944e86d302541b4489b806237ba0d7c01b035e04cc97b4835868e3a32117c34b045e026c41a8649068e3a3482e83f2845f20d41a5864900c23c9c34d868d07e608bc4a889de8e731064959852908d108be31f8d410d7a1ce41678525045d1ce620c86110e7101ce7dd807290d7184404b8ffe8e8f06b420747398e72209c3a34869985e40fa433c34b283620d67bf8f26904f06b409981e8904b3aec81547dd8fba287468747dd83f607fc691477d81d6038c60347478a521aac168802c8e7304fc98e46d98a56070a363ceff17363e1a361d025285e008a234c469189919de30781b1209a05346788fd88cb70b2c1a4434b80c20d2a329cc930cde332a2c0ce6d0cde37521a5cf270d3619241a5894c89df105c2bf85810b550d2e329865b0d7a11ac1a58f270d1a1a6c34b929f04fa19dc4ed924f11ce219c43584ee8cef26044e2924b1289196e8e48f268b0314a42c046539e4e1a6c32483f28b030dd4130457f882e0b2c41f857b0a520264862910b02820f2a25ec2cb062511a6168910a8697018425e8f270d36194c324894d0ed20d2c23493910afe160436083f320a60b2c86c46539e4e192425e869b0ca6253495783f28ca71cdc86392eb1eae492c9d7464b8d5a4f8a321c2cb21563bbc89b90528b570b2c9f186c7062512f603084bd050e095475c8fcb1d5912f63218459097a16ac4c84643850e190c32582551f962732325c643097a1a6c3468697050e09543258fcb1401192e6718fcb13bd190e25e869b130212f434d868d0d2e2694671898e897b437c143c0610b2e190c3258653215a12f44fe835b050d194e85684bd1341192e85684bd15e1190e1e690ad097a2982143d0c7086a0a1a320d0ab1e3620fa30bc63f228112f62cb84bc8b7f17bc56144bd897a3c9c2df86170d2e1a3446288c909de248a30bc697140116fe1e6869714c912f625e8f270d360184856873713ce264c9258953187a237a25ecf27079a16ac2df835b218e492c7e58257097a10d47c88f07222a117c0738f00897b3f2c32687210d1a298c35e8e070a7212f42b992448b7f0f3479385ab139a16fc6a082b711e231044de8c3d247624ea2dfc68d13fd16ae346806112ea1b2c4c288e910da21bc277d1a7086a117410f822108a23c74182855d104912f61ad929b0b1e192c7e5449f819e0c7441d44558c5e4cd21e6c49f097a115479390c7215a13bc1f383cd014617641d9891f157625944fe80851a86048c875862123ee32c2277c061215a268224fc3e7093d13461f38a18897b42b422a9322893f10741a1921a88ab11548568f270d36253222ac3e706a21da41e69368884718bc6ec44218da24fe21e6c079069e0ad21cbc397079910561f683b0880f167425e43fd884a16fa1fdc405209d0f960748eda87c7100466343e183f63d2a1e8c7111ea10f361868c32879703c48a241658596525412589010036007c7ec83bb0e16059486743bb9dde14ca1dcc2cb216229e43628ff0875f1abc8c843ad883e47a21d3c59b22810e5609b8fd8872333849f4438781a63c8a18ac3d106290da6307801b029a4d621b2c60f11ed0c56155828b87a252aa127c24f286a4e5c2404271882e0b2c2034269906a40ba131c10f06aa137c49b42538eae0bea125d495009e15ea0e9c9990bbe26320dec203104d06569f482d301a647520b2ca790379052e0269122826b257c0428ab680c3018409a841506d241c4131849e82931a648dc413580c201141f0836906ca1ccc149926f1f262784802816308a6190c192868080c301841f1871706d20d94398814913c204d43a4818314460c520a4c06106d21cc41f194af1e2901860308369082a41c413883b90295051616581d280c301840a4816506d20f2c1d3814b0fba06540a58165008a0da41b283cb0b56) (ReplayFast.packedGroup 6 0x7543a7912105a2520c91f8413092e06b48a384cd08fe3e1483386f6899b125c21f9404892f48fc68a83cf152e3f1489082cf290610fc1e984970902292c2668f49053644b411a8fa10a5e29dc1d9937d13b9133689082cf247e443c29782351f41125e1e7923f087e0a5c241c3bd0cfe443c2978f3683ab448420986a7079e0b3c91f843f090a120c103834f1e6e0e9429781d5221e2b3424b41d588260f3c21f8485247e07548e08b89170a1d6c5bd4497887e104c1e78485247e120c1038f370a5e149489082cf069e0e9454b8fc507a60f34856937d12c908ce11980d488eb053475d432b84324262138c55d060a07e41958f44849718e4012865d04e214ac12543918e4e0e6a1c2c47507222a341c28a8f099a287c24b86ad0d5e2a446b1894b0b0e00644828a9307222a349f482b7215a419c12a923914e2130c53f926b0de1161e31c87652486419c01f86e70abe14fc7688fdd235606dc4584497870a1f0485085871f9627642668a1f0b462a442dc8a930e620db41c88a8d0c724a4438990ad20ce4f0413a8265092e046c01645b9870a444c54745a38b0e3f2c4ec85a30b2e2a4a2d1c5871f9642222c3c255072242b454644cd87222a3431c849ba4da3e021c8c391143e33941c28a8f0f820e4450f849b0b0e2a44266894a8b0f10bc38e44cd870a2a3c24d8ddb1526498c3fb924d13b1126e1c287c1151e293424d83850f822a3c3b384cd15221abc668825907d2252c85090a4899b161c26645a187d22862266c38507d2498c26645878722287c20e8ce5129513360a7874b03124c1a1c8c3850f822a3c1c8849b9f162a4a1c8c39124c627648ad923318790e461c88a4d070a2a3c548868b0d5e4bf44a591a1070a2a3c41f82551f963eb44ec8427885226421c8c385151e0e4454984271522334412a82591296520c55d883e884f0fa4388841306a2161c3434391870a376c5474385870a0e445f18a4c8723109c4ec924d072111d60308988884f0a4c4d94385884e0e1435e8390884f01844c484270e6618dc389829326da4dec572849b258a0db412a8f81143d0e4631f8391152235047fb8475249246c4768853f235604549e783fb1b4d11d6177863f00c22624546847513b2237c858915a88eb0e445e58a9087230bbc549806113120e444a5847523762a3223ad2d7084f01844c4830713b10e469e786cb05de0e164a68a9285df18fc7fb906a85cf172c2e98d3a84a3141c74f41af87da240209ec4170596415a08ac4f1094204542999067215a031c068856b00aa0e4450686e9219209448ab82e7054a018c3b490a7280247f4151867d031d045625084f1022a1ba435286570cb2015426684f1022a1ba43528659027a091435e8c9d05360a648968e211dca1bb43b2801924a228a468a838514ed065e09b90ea827b13c408a91930dd21ab425086a70dda1a9432b86592786015488582ef032e128c3a78ee504ca47142d081af0c0a18543b188a111da48dc09e42ef89e2045437486a50cae065c177438587662a82177c659094228a48258658832f128427881150dd21a9c9e186a50cb2195c0cb805522161bb43b28019211a4f72066c0cd1301065e27881150dd21af437687650e261a9432c86570c061cd41244115a71e42b42d185fb1a2a128408a92132389045685685a30bf6345427887130b721d44864856b0d4a195c1528115075a11d423c908d032e063a08ac2a50ea23e9c177929904ca40fc4348115036a045c21380d5070a03ec0c745b9a15a455c2d185fb0e2620249f445a38c72196431c84a10b8e1d443ab85b90b451b6690689248b8f171c36f944d2355171e25085c68b4718142d191c48b8f18e483386ab00aa429c8ab45b980c213c437286a50cae18042fc90ad23ea1a9c24989d10cae01542dc82ef029647141a88dbb084d16e6862841089e3419c856855f23aa16e431c8cc51f7a161445880f909e209148a38111022e0a640c744f18abe161407f80f91be2419c249855f0e2618e485691d5198a166c2dc88b1049213c4423858501fe03e43038a870b8e1cd233bcddf0b9a34622e3c26503ce1d040a842498e1e092408e91468b734e5480e4401860248c2126c6490e6e09341d9869b0c7e35042dc8401045e121a200d1c711be106420086768b731c6412685b90e790f1e710914f1ca909368da85d90d7a35041e3824c8b7317641d98d410d7a08bc126c5b9049a2fda2dcc60f029a466c8758705090d0f1e30789b7049b093494f433d86a62832139c1730b8e49ac19e406384e6091c03182d322ae0f1c06280cf01a61b049df8c890e9e161400c86f700361b6434f406384e600641678abf00c2091c37b88f118ca007c2dc80630e9e24a2031c24700c2319447885b90dee007c1678abf08321a7c76780630d7e3672031c247224e1bdc023806111e250641398255056e1ba486e8327052e0a8c5618063158e17149aa8ac0958f0b7c4b38f57218d2b0616f89451f2224e255fc41904e6184455f9201003206a434f86f6957f21ac00c86f692531a9c49442738eca09cc1e387111d92062c9c742738eca09cc1e3c24705a6455c1e3427384e61bdc0268051003e1d943888ec90b723b3a139d2630dee013402880470eca1bb49df86e505461afc13946f7848e018413d462d8dee35143164abb8596105c19c83431fe2)) (q (ReplayFast.packedGroup 6 0xfc20abc1f301ae3d6c18c8dcf08da370418e81571b8a1264355863f2029055e0f9807d00be156c0ab431986320c946df846d1b811a8624980491ae119e601b8ceb03e650a46e380e11b1611cc6e58dc320723b446e285ef0a1631a22e4c5ef1da1087610e80371d8d15c6a038dc488db039c7ed43dd98ae200c80f43838b96174c36f8dc884f31b4c6df82a52159078e06b851328de03943c48815225a15f46e686cd0d8a373a0f0c569273a475c29a8c8d01be15e20ebc51f1b9900c606c8c5900621e146e587c91f2904ce6de8c211b7d037662c80d920d101ce17e80d4806303a40188c590f021e143c687c90112310c29a80dc80df03a4039405381d22a943e1882c806f04cc01b817f1ad500de099818317da014c6e1806f03ae1a8401b41d780a6370c06b85350cf2323429b82791b8d00de1c280531b8600dc0b5c48f0ec500de099818317da014c6e1803701c201b43c087cd0bb2048c78b84b680df04cc0c18bed00a6370c0e2806f1b8e05ac6b08c8c82d707140eb8d4b03e6060c0748bed207651ba037c16b0266060c5f680e100de07840f190fb21f101be0298dc30266060c5f68037038a323413c80890f1e1e0c0378dcc84f3035c29a938082d704cc13c85ec82a70e0c5d4413384f204cc9358dc8826737240298dc301ae04cc2368dc70a1e0e140a9816b1b8a3b9c82041538ad21f949b586288267372c39b8dc900a6370c1ee876280a7014c6e281531b9215c46e585cb026515c60a982791b9249ac0298dc50946048c06b846d1b8e140c1c285c90b662a02236c89f1dc1054e0a9853f04f205fc6b5816d1a2e060c5f680531b8a371c1ed88370ba6372c6e3846d0bd9054e0c18bed04f205fc6b5816d1a2e17b40298dc502a6371c1ed88370ba6372c236c03f153e373436986cd1b7e373c18c8571223a1cbc841415381ae4d946e58dcd0ba614341c241338e960e12029c05304f22d7c800813302a64d1c31b933b0e5e49ac236415380c2054a099c13304f2014c8008491005a28743ef47578a36373213cc7630eae372413c8dc70a060e142e585cf1b96345c10b92e48eaf1e1c29a87568f0f09e46e385bd1b861e1c2d3818317da00dca3787810f9a3f843b147878a26060c5f647578eae1d8e7fb8dc48eaf16f46e182791b8e169c06b84fb091e050c0c1867917da323401b946f0a6e2f3c3c045e5a90e179213cc2790e3b035c9c0440785ba09a213cc71d080e372429f82788e3b14d40bf871d1ad509e66e1909504f2371427e83850b9e172c68b8dcb042e3b4a3a5c5091b991c762d381830b7a2fb46e186a101c200dc03687810f9a3f8425b8dc5091a09e2378cd6705651ad618c856b1fd119fe06f87e7011119f62888dcc8cb705cc68b45638aae15546e790e11b9500f629b803c87cb158c6e742ff98d2352a0b5c5cf02d6345a06ed43b1a95035e7768dcb1fee37143ab8c8d01ae35ac07a8bed0062196c33e8dc70aaa1bc46ff80fb1b7e03d45f6867d1b8e155437885370d4e370c6de80dd0e3a1f8a06ec2d905fe017c15e91350472367c8a3871d01ba07fc1018d4b022e345a06bc07b00be19f46e385550de2035c0fc867f07ca1e6c3e08bed01ee1d8c6df467f8cb61ad45f680f71b7e0bfc33f46b583f2196c356867d1b8e155437880d7018e1f0440888230af214d429b8dc323aa1a9c2f783091fc9196e6e787871b7e03dc5f680fb1ad6017c378867d1b8e196c35a874b1aa11f06378871c8cb735ac03d867d1b8e1bc4056877f0cb51e1e03d805f0cfa371c37883050da23bd41f288111ad61e0c07a865a8ec71b4c6e6475781e203b4159474b90221c763c18c588de319f46e380c70de2373428890291b851bc633e8dc71b8a1b962828dcc8dbf05dc68b46a18a323732343cbe905b219fe3538dbc8cfb03e407f82b28cb731645f645ff97c62b622e3d07f03d9168e0d882cb0b4516e621282fb05e6025446e44c78e621c448d88637098e283c38788211eba3112090c16f0241168e61b8c348b0f3e0412a845d205a0c9c15b8fa4899b455489e911e892f3c0c10e86c68907196c82943ff883a42ac165898b0a5210342b58ed907fd11fe8aa81e8888b395c9568d26887f0c8c7598ff0887b2a8c69543dd8b9613f462b88070ff6179a1e6c60127390e56384870b02410c564d889ac851701fc83042738bde18820b0d2d325420f3c1e9839524223fdc31c81d507ba271c570816102c611149cc940519ba0c549aa848113aa0a2c0dd914711fa09ca1e3c02d06de4d221a7c9f1126507561e78a971f8a4484a41923f087e0f4c1f784590d4e075468a8497078e11fc1e6834f087a36a46d8434f878e0d3c1e7923f087e120a21ec061053e42b421e83b31cb21d6c717443d887a361c6078e59006a03842ff806d0f0e2074266933d0d451336588868b269510f62ae875b1af238bc60081f90bfe00d4070806d0f0e207421e8f2d11ae236434588c2887b1ad435c86a0879b0e4c7168e571b5a360c0fb8311087a1fcc3c187d72462372c14f90ad1caa302c1d985ff006a4cfa1e3c34f092e48fc68a83cf22420b3ca41843f07a6120411a8fa10a4a14bc05183cd26fa36b47048cb105ba259a1a7c43f280a48fc0d6912105a206a479b852d005a159c167834f1eb63f14a428497152e0f4c8568d15079e01dc03883c6892f) (ReplayFast.packedGroup 6 0x150c6e481d1185e35ac0fc806d010e2fb40708012810f0bf40218cc3005a0b5416282391dd236f415e8fbf063101b601b8ceb091a124c24c8dc31b8a16b427e85cb015d015e06b8031191a00cc6e585430abe372401b8ceb23ae2b0c2998dc31b8a12342d684fd0f6d00ce2a1860104260f34014801f0c8a070c0508f83216100c60188d6b0066372c02b8d151a95015e0188d6b0066372c01b8ceb039a00446e4810703e6087410b80390f4e407c1f88dc30f8a3b443de8fb880731f1c0ab40319b9200dc675803917da03647fb8dc50a1631640188d4b039611cc09980110b92370a018c0390062014e1448dca80733fdc6e480371b8a00e46e186a11b8e140c02940399b8a37240b78d1709fa37346e2848f006e33ac2d6805f007201ec06b81050b9e015c6e5820d00da478427480bb045a04c43bb8bff06be36f411e837a80db16b43d04057a7ee3bdc62b40539b8a372401b8ceb1b8e004406f81cb1a9605bc68b82891b96173c082855304062a947a0880d102e15f488985e6806700c401b8ceb1b92036c0fc81cd0022089435087c71b863d9c62b857080632fb406c80139b9200dc6758bed0066004c6e3851d0aaa01b45f0877f0f0a20043fd803d0062370c62b8762807b20042b3856b1b8a373c2e586cd1e7e19b439d85e6806337240098dc717da14742aa803719d600cc0368789102a15e429a877f0f5e4fdc68b805901ae47542f790eb0062035417e8e1b1a96045c26592f5228e42b2018c03719d6082410782ff1ad5004e6e48bed01ae157c2c2803719d600cc06b8b5f0a6a150c2a0853f191a370c28b80dd038a07340e58d6b1a96387423c84671b7e3704343875b1b9d004604382b3010e2fb46e381d7010e015c16a8bed0026004402a803719d600f40838d4b020a345c004810300a6371c06f803901ae037462c85350f06124c86683cd048e372c6de8555006235ac35a8eeb1b9e3704102828a810f004401b8ceb007a041468b80531b8e37341528dbf0da62a7c0bb851b1b91004601b8ceb007a041468b81071a96083c0298dc71b3e0ac400882dd1b7e37340bb8dc90a362a7c36683e4802337341588d9f006e33ac01e81051a2e00440298dc701be00e4043878f0f9e206c12e825f024e05dc6e4851b153e1a5c2f44057914e2fb201ec0131b8e00dc6758039007a3724249875700ae2fb406e8c590a6a1e0479d812f0b4e412c15840579fee015a044c4931ada2b0a02bcdc7002600f46e48757006e33ac01c8dc500ae14d4044812f0f461eb43dd881f02f2372c2e585e282f3124c01b8ceb079a50e46a585ef18aa474c6b581fd1b323702044c0570a6a371c6e28553002600f46e487570926035c2d38d9b0c92373404485cb0b9e17746e58d170ad2085c31c80d5273236fc83d86d3102220a435140899b8e00f4009849300ae14d42d38dcd1b3600dc6758dc90b5209e46e38dc50aa6004c01e8dc90eae124c06f803719d600e406b857d08da20444078d6b1ece1e9c7b584eb09ca04b411686610cce00542b586a702f21bec6de8dc106ba0c2416040579b8e37142a9803d1b921d5c06f803719d600e40448795102a15e201ec03d17da004c6e380df006e02047fb8dc507b609443bf87af00ae35ac0f08dcb094a196a0f0c03701be02047fb8dc504a21e2440a85530926078468a867e80af371c0188012807b004c6e380df006e33ac02481891ad605dc68b849303ea00e402b92dd0a6a37ca009cdc71b8619f46e38dc31ad21e3c3d38d6117da00dc67580390026372401e812d0ec635a43c787fd1ece1e2c29b807b00be0b4c24784ed09721db4185c25719a100f601b8ceb020a1b7a009cd690f1e1e9c06f85ad203e004c01e40539b8e037c01b8ceb0072014c6e486791b86143c2d68d69007a1e3c009830a8cf33fdc33c467f8bde04cc6a5467980a637243658dc701be00dc67580390102371428185530cfe14d4249846d1ad619e42a283cd1e8650e46a585c10bde1b745f6813304a11b762498d99022a366a33ccdc71b8a154c6e485030d96372c5f0857d17da2034552816f1a2d11b62a9803719d600e4281867f0a6a037c5f888130f92089462181f91a960f346e542d38aa60b4a029c7630d96371c01b8ceb0072154c0298dc305a714dc27d867e80a70b4c0bb8d17031235ac0248dc70dca124c6e385530d9600dc67580390cfe014c29a8dcb099e15a41cfd4c502290b4e3658dc7006e33ac01c8bed1ac2370c1698c5901ba1dfc3c485350f7620547fb8dc5073e372c68a94391a9617bc62a81331ad50e7e6a88aa50cb635aa169cdc703ae2fb215cc53f0e3900c601b8ceb039a00c2099c03719d6072c083877f0f021eec3c681330341067e01b8ceb1a96072c5f6803300b2041c03e80d71b8635846e3855f1fee16246e2919f091e34bc62c8dcd0efe1e0440087bb0eda1e341cf82390266373c0cf86a50dba0fbc15c85d505a636f2099c03719d6072c06b81ff03fa372c6e08569213e359c099431d8eca463a010c543063a32343c787910f1a01ec06d87b30f92310c6a5940708da084c010446d9b8a017c01b8ceb01ae372c53981f907061e649c282fd1a2e083c7ad43f1806e33ac0e381071b9219e480f8bed0d42370a18ec03719d614d42a18d071919055e06b8f5b0abe00dc67587bf1fe6055c6df8fd3062e))) (q (q (ReplayFast.packedGroup 6 0x246a58dc9006e33ac06b809f0a86151c59c8dc71b86143c2d6803d0bc617a42e687371a2e1b640b781c71ad500f601b8ceb020e206440b8f3b0f5e407c9fb81c71a2e05bc6b54039806232340098043002a372c6e4803719d6035c6e285cb0072027c29a85430a8e371c6e18c5f28ee4faa01cc0151b9637246e285cb14e600dc67580091a96041c0188c8d038a0f746e185470c3e17bc6e68d39045a1a0c5794013802a372c0188c8d1b92035c5af8bed0026015c07180e11b8e36fc6b5855f0a863fdc0a58dc50a1600e40ef81dd0dc6162201cc5cb006e33ac62782871b8616b42f28c56802b01b40188c8d006e33ac6e485471b8616b402085431b8e143c29a803d0012352c08380151b3e00e480f87ad0ffe373432684ba807300dc6758d9f1b92370c2d68b391b9a19743268a31033a14ac568401580da00c46468015013600dc6758dc90a8e370c2a18dc70a1e00246a580d71eda36fc6e686d30072071c6b583a51dbe286454f40398062323403685431b8e005404d803719d602bc6e44015806e33ac6e48031191a01b42a38dc30b5a01042a18dc70a1e2ce429a80091a96041c06b8073013a071480f80390f461eac3d687a91ad63dec3dd87ef0ffe1e141d284bb096e51bc17e8649002a2fb404382a50dee36fc6de8dcd01d60aec369845f066d021e01b8031191a01b42a38b391b86035c67580091a96041c29a85431b8e01cc04e81c51b92407c020850f0b5a1eb43ff84bb1b3e19346e64073806e33ac6e485ad0082143c021804d17da367ca3787810f9a3cec25d8bd904b22522036c569006e33ac0048d4b020e00c46468dc901ae01b46e180730146028466181c5003e2fb480f84730a661e8c05585ef206d01ce01b8ceb00da370c02085690012352c083807d006232346e480d705aa01cc00f8043009a14cc5f68d9f0bde016428b8c691ad60e9417e82c51b7a08f415e87e302d61dca039c06d1b8600dc67580091a96041c0188c8d1b92035c04f81c5203e1e8c01c8d6b03be01ca01cc03719d637240048d4b020e407c3d381f30eea371c01c8217043901ce0e28f430ad2352c01b80d707560e9410682c51b7a416c6e08de111fa2422036c569001200c4646803701ae45e42a2909d0fca0eaa01ec009006232346e4803719d6035c01e85fd0bf2021c03685ad1b86151c8bc804f00e5021e01e85f90bfa00240188c8d006e33ac06b802f0082370c2a3917900e743dc61b406d87de00dc67580091a96041c0188c8d01ae01b46b580730f7e1e0c3d38087025e370c0e2948a810f083406b83a5007a15a401b8ceb0012352c0838031191a372480f81c5010e2fb4a378dc70a861e9465683410b11021e021877b117a0b0c29390c51df901ce10680d7074a00f42f783ef006e33ac0048d4b020e06940d181fd038a37042208236807b0fbc2b480091a9600c46468dc9006e33ac06b91d71b8601042d6806d1ad600f41d2406d820e071c6848ff2807b00dc6758dc9006232342b491d71b8616b4020910507de00246a5810701ae0bf41678dbd007a04bc3d18f7b20b601b415f8dc1047208f416a8de11b3e4fa4632403d8062323406b81c5007a027c00f939c807b00dc67580091a96071c6b58031191a0714294803d0e1643149cc8043009a0aaa01ec2cf0822433c18b8a4b0ef60aaa019c01b06ea433c04e4009806232346e480d70066371c0048dcb0ad2180410980d523ae0bf46e1850f007a071426d81bf0036047404f809d215614d416a8de1062e373c6df8557084100f60198dc71b9200c464680091b9615a430091d71b86143c01b8ceb0b5a010410980d701aa00f468b8105203e1e8c3d68f7b10021ffc9f98dc5158614d425b801500da1f4c0e88bbf1ad501b617e83ef059e0b046de403d8012372c0188c8d27da4a3c0188c8d0012372c9f681d11ad607643008c51022e15a48eb8dc30426035c06a80331b8e3724021803d0a6a01b416784691bc22f22036c50f006e33ac2d68041091a126425b8dc50ffa2044851403d8062323402180091b96180462881170426330c7c1908a801300cc6e38031191a372401b8ceb00ae02a405d81d11ad607e403680e9044a1f1c3e187cb0f66206c40a93f71a2e083c08b80091b86151c3ab8d51007a035c04380d4801303a40fc82250f9620543e3881b0f4e1f0c01b8ceb01ae143c80f8d510012002c01e8073015902ee0548031191a00cc6e380571b9200dc67588bd015f151c6e18b390b5a143c48140a9806232340198dc700ae010c6e48555006e33ac06b81c5117a14d42a38dc3008216b428780a90af220447b387b30ffa206c62b93f7096e12ec2f48dc51a2e12341a58567211a3fec1b78fea815300cc6e38dc9006232340e28057117a151c6e1850f006e33ac02085350ef615540cd80a9014e03a40758d6b1b7e05bc1748f6d1a2e36f46cf85cd047a06f42c685f480af2fb40728012806700c464680d716be150c0198dcb00ae17ec05781c5117a2fb400980e301c236fc6b584791c3902be02b860301ae00c464680331b96150c6e480af0356081c45e8c4f1ad62fb43ce8dc2815f015c2fd803721d6035c0188c8d0066372c2a1855f1b9233ac7ad80af117a027c5d78c4f246a2fb4009801b1b860a1c07181bb0b5a244c6df841721f645c2057c05701ae00c464680331b96) (ReplayFast.packedGroup 6 0x52451f40e5a5b217ac0108a3514422fe48d840e3944229043498bbb075e28aa070c5eb008a25f42ec83eb07a646748c589bd14821c0c51a80210b2228847fa87290c5e28ec51f852b235503763b38a5a81b310bc53740d78ca6336205dc135122d02be59880ad973214045c94087810e24f2055cefb032902a634c84228147166c86a4015a4b6005204ed3930cb102264a1842f128d021e5598a0680e71b149f1406f88263caa036ca0b0d16281a02cc3311532399c2868c1480af180c761405384ce09dca4b903e808704a448f403d8c22109404d85c705f100de015801f04f500c64d483148043010c010803114a900860298061132e010c0108959006e27ac93183d715b600f49e7829315ae21fc12a82ad064e4b24a04403d808600dc4f5926315b601844cb84590042256456c803d25a62b5a01bc05715b2016402183ed0042256401b874480af00844ac8057122201844cb8727086a1d7c62086ad27c628ba02bc05715950166021876524522b6a02bc72d004225640308997086a3f2c7c8876104aa0c9c30a85b9159d014e010895900ae29540298429086a10bc4f58991145d015e02180318042256401885fe80a701844cb804300a6015c4f583d708ba1d7c19386f30e460dec56c825516a1015e7928053808600844ac86ad0fee33dc56d4043804222ac4578add00b227ac390804315ae219c52a843508ba3c9c3af876108be0c142ae80e703f21a5c797404380424b4c4ac4021804201640298a5507a600864f5805314aa015c010804315b6014c52a85ff00c21a2c036899680af27ac030899700e601bc02b8a2e80e7363456e406f80a62954209804315b61d9c2ff83e90d5e468c7d64043808627ac0298a5500de008656e886715ae18e4010406f80a629546718ad900860d443b482d5222e46341f48703029e17543769215159603e40c184f71502275c26f941b031230e410889110ef631c2021c05314aa3f149318a2f00862b72029c061132e014c4f5924b00db0c1c56b405388b2014c517836d00b21c44398806d15b60cb403083d7132e11742148bad077e2b6401e8ad70c72294c856815d20cd01b693180598b2e2b72029c05300af3e0412a8259215a2b5a029c061132d010e1d983ef05aa0f7c2a48ad8807b2954345887f04aa09644ac803d13d647b4517836d0c8100f6345887f04b6096412a835b0e56350c01e8a2f0856408c22e845f073a0cbc0e392dc807b2564320883f0e160c9c96490b080732b6456d803d12b200e456e80418b2e219a01ec0612636265a01ccad90d5e1c8c8508ea6806f00c439889eb0e46295421a922915b646143fb40319d4e16842148fad15b5008603094a9132d005642e83231159004e00493ff24e50046a228e2e80133fdc00a8c8d001235ac01b8ceb039a00440098dc300821c7429a802117da467c06e40158ec600dc67580091ad6010c6a581c703e6041c03e8015006200e42a18dc70a6a004c6e180d700a60bf406a8219007a3702029c4fb0aa6123c02f80e900821e5c3cd8fc11e8e1e8c3fc8f67025a12e418584ec808700c400a821322d9005601c85431b8e004c6e184fb0aa600246b580e90a6a372c2bc881100de3d9c00a8bec806300e42a18dc70026370c27d8553001235ac0748535006e33ac2b485231b9600c40fc82250af207140e3880d1a962a948878d16807300246b580131b861c746e380e9007215442b385690ad637146e580311b9e13ec0fc8225038a22f45f68e9900de1abc6a840398ec6014c5f68cc305aa22f40e280430e3a371c2a9805f007200246b580e9006e33ac68a8d4b075601f408381f30c16188c10c8dc11bc636f435391651b9e36fc18886d10669014e38e8dc70026370c01c8615001235ac01b8ceb28de1dfc40087bb18be34546a5810703e6071c75881a0807300246b5871d1b8e03a40098dc3006e33ac06b8dcb0aaa07e40188225044e07140e38459117a027c0518d4b17da007c289946f00de14cc6a8877f100200e46e28aa509da345c7d6908d084e44ba01ccdc70026370c0f18211036e083c6e083bd14b500c63b180131b861f1c3c1946f17da3d9c6e580158706317a004c015191a00242af85431f7900260098dc301ae371c0188bed00b20394a37877f007237142b3800901aa0e947d0820b1b96352c6e085551c3600f618883090d4e373a004c0091b8e00c401c8dc50ace05cc68b80131b862fb4a378783019e371c5f680e500b2035c3788dc104020acc2b18fd328ce36f201cc0090cb6154c00480390026370c0188bed28de1dfc3d7878301ca016406b84a51b9634541d28d4b05fa01f40fd879a807300dc67581050cb500c60c48008802b004c0048189002a3fdc8cf4015806e00240098ceb002a352c0e5818917da370c02080dd1a5e14d416a819e802b004c6e18009006e33ac0b98d17020a0a246e58ff71b8a29cc25285d30f72202c82884ff1b99004e004803719d6004c6468ff71b8a0ae46e3801101be07340e58d6b1a9606245f683db1d3e1dfc0b98d17154a014a009c0d70a8e45e49698bf2801300dc0188c8d0026010c01c80091b86151c0444009807a071401c84990ace00246a580151b9607fc01b8ceb020e00c46468dc90b5a407c3d187ad0f76207c0d085ef0a66150c6e3850f0c32178a01ec031191a004c02180151b96)) (q (ReplayFast.packedGroup 6 0x35e461807b00fe035c11f8c8b191e1a9c3318c9481af230c03d807f19421a9c06b423f80f619943348ccd0d4e326a11ec6390cae14ac08a8cc522f6115a117c62115fe3952031c06327d107463248737047a08fc1a5822f03a108f611e893b2546253a0e8c1d117fa50bc812824d048e237a126cbf3228e15ea0e8c7090b3e166c2ce82270776074401642478d36434211fc021047a19246ed925f129e253454e846b07e508f6020823d00c202a467280de847b1c6c11e85af069508f6030823d047e3c9c1d9868d0d2e037c12c8247049a092e7e589fe848f4a2c50091f114c9090e1679200847f10642cd8531036208fc4e490c4847b018439b823d25d6431a11ec597249649d211cc6110a9e025c344422d81fe279a113c02b0c8e0b2410c42258b7a20ba10ec2a705d5086668086aa8423380c713845b1af9083e829840a841b03147d44185905e4d1c0c2419189ea13dc015819084131a2c3478a9e83ff01844d241fda54e2a6a0fdc06101bd078ea2f892683c31d9470c41df80c226020e3cf87038e3bfa0eec1ad0a523dbc8858fe30d55076622e8f81064e095449082f2829310d47c8845f065e05220ebc7411fee38820e8c42506d1072e20c882682a70dc49d141138226054a0e1c69d124506fe1088402837b18e44dd41ab8e2a0e9a0aac72d02a90696335839a834310bc316419593b62a6c0ca819d870a2a841d992c2832b06541b687130e620f5c9508639215a419c948809d104244ec24a811b229e1884625811f19ea348c14d82971aaa302c7fc8e08832b06740ca92a107ae1cc4389863925a6419c04e8a23138e124c4f0419da4c6065685682551f02165c513417990f2383a0a5c4a30cb903ce079930d1eb505261ad911523e23f2c783855d03f22ed2096c9ff086a298a06fc0df02622694268812c826b037c09889a50b4204b2098c13501be269c098886702f2268209ac0df026a05241e989748293037c3b3814913460fac8c741498d96037c096865f02924bec1ff4149886602a209ac12d0342264c4c684af1ebd037e09a897501be02a47b48d65130a052c09682d51d6a20cc1c841358262052c4d1863f026a1ab41498c46826b037c6b287e91331037e06f814b134618fc096841721620b2c77786ad026a11444d387110e5e05241b69291232e4dfa0a4c14b134604b44c280e112e904d64c28435032a25d2097d1b713210386325911481bf038406f89a50296268c09693cf13421a5c4d38985025e05244ba412f886a1c9c3b0852b1bb903860a589a301c225d44c2812d025e0adc1658134825f4934a2b40e181be26940a589a31e4e269c070899d098e05244d040e1832a3c9c4d3814b134618fc06f812d01c202a4165836d2522433c53c89e300ad038679389a7029604bc4d1812d05aa20cc1eb80e0825f261409683f7033606744748425227a2aaa06fc14b1346037c0d289a70766052c4d1812f034b1af417740df81be052c4d186bd025a4f3c4d0822f0fee269a06fc12d0296268c23580a91a820adc06f926912e9037e0a589a30e66121c0a589a30e6604b406f846b0152350415b863f130a471c1ac914a81bf264c096814b134600849e789a1096604b40a589a308d602a46a082b7130a0b546b285390a760fdc8a580df0df235cc2d9419f8bd61d0a0a5c14b02f2067a0d1c12d0d1a068696989a0833f2684347898c8297052c0974179a5a604b20a5c179134a26140a58179134a06547d64179a4c605e20cac12d085226446b24179930a25d4096816ba49a1fda0a7c417097904b6096898c829748a44ba412d825a261408e89a50296268c4988693070104b609689a707d204744d2814b13462634349899909be3fdc721411d823a419c2518639025a269c3b2814f089a3b8c2ec8999082a055e76b8020829f419c376853f09e104760a589a3131a2684347862f025a269c32784b10239052e09689a7029e052c397876524822f420a5c14f0296261449889a528164ce44ba414f82961af44d286ad130a04b44d38931222a25d41eb9151085248f46b2414b825a2f8c4d3414987ae3b9c2ec88f3131a0524010413387ae288a096c93110da21bc09989a1025a25d41a588670e4207144c284350ec23e443af827108bd04ce83384a3126204cc474814b246e264a0a5c4a30e6e130c975852b274104ce39b80190266269209ad269015104ce38d898d03a63c82098c597134d04b61d9812c825f269c096c73b0e3e2662071ccdb07ea439430d824311e90386149800880a7014c12540a981c2038c0548a452712018475c897c81cb13e49a3863b0cad02a605480e300c2498c4be8fcb137902a6521812f01c602a4072894104de0fb46d740e5825a285409780e507022902097ca210d26039452040e384aa42b405440e181c62914070812f1d7a26f2097c0e3148a038456a40e3835e02a420a80e281c3038452285d90152039444f80e381c6290a070ca210bbe28d2054ca210152291493b8a348153288451f80e101520f6492c8a430d3206bc77380210bb246e2054ca3f144203849318a43148202a451a40e181ca29041f680e11f92445c5218a5b025d03860708a5b089e20f4510412f889e1a2c717412d81c2445a08ec4150041041e39787650e8a46c45e684911669039639780e52526290a072d2d90bb217ac0108a2101ca) (q (ReplayFast.packedGroup 6 0xd34a3d41a7a22a47c42ae843506b6117422f8fcb1e0e039c0fc81a6849b09ac2c0424781d61554069423f8e461abc345862f19a21004339422d8e0652a20a4ca13232900060008148845300045f7422780023d120f6c0011f6102fe00080be83b700047a341c380023cc20dfc0011891069e0008bb48347000443d417d8002363a0acc0011eb1005e000801682a700043b840e380021e5a070c0010f35034e000879e816f00043bc40b580022012059c0011ee902c60008f2e80cf18ac03340a7a8ae2c5203fc141298901f630c89ec80f701ec16d82dd16cd01ee5aa82d916ad014e6d087f505b63692020c0fb1fa500f672a86691c81008e8d88ed1249100367c686f91f8d002e091803c800300042cb80231102002c8568255001a010488a86ad1ac63f2c029400b801a002c000802311021c8439d869111861a5c02080e110b5003601190e30017220400080230e421cec21a911523e2002c33292ed000201840d1400b80023af4006800b016e02cc05a86bb10621ecc3eb8283073217340ac4041815201f403f90e50047226401180a700f602c400040238046000444c80a70082234a053c023014e0004793806110e600041d990ad2466221a053c0a71132465476890668047000406986cb0e761a744a688990002034c2d788670e761a74030802301af0c1c0ca4023804621c2069c71b0001029e06988c90002029c88988c2814f000444c807b10ce034c05388b503862532053c899014e0184856827504ca18dc9e780d70c0e104c32b8bb7225644cc0dc844311ed035e856826504ea18dc20986572356182425f83c9242644cc2b494c4814f01ec030807d00fe029c430886306c60fe2011d0ad04aa09bc0118854814f018403d80011132219c053807d00fe42a4183887681a700042cb889901a643748ca92d3215a419c671941d225a400c06b40d380022264058c8671536220c39080b10d2a338c46140b18e76000203dc5970001013e2cb81d0804701ec03f82e280030184011804f047e233c20a81af113a230c3578001112e2fac44a40018046018402788cf0bd6000403e807b254a43aa029c06110a9008e011885900f601fc170806101be233c1f680011192014c20a889f1e22492c01085d90e063a5c98788be80a723249318880800300040588849047e212c0118843119e498c02940b180020184422802310863f2c12a8259215a213a029d0e310a1013e000823f00fa01ec425804f10c9008e0118246809f42dc4484023847e226400080e30a56014c45488bf109a01f403d853b039e128c25981231fb20082000c8cf047e000444c822701a622e48d788b28003034c0ed87110e620db4011804f0002473435485a5252100060ed802301a6000403e807b003606b431081530e120f646358d550d4e02c46ab8d532486410c94586d11a9d054e0d68152809f076c01182d106da1cc4388804f027600a4412404f82fa013c960417d83b6183c0be80d30c42008c20c807b03da10141eb8cb119521a9c3ad8cb482fb076c01182d106da1cc40698711239a1aa4948933b08ea1692011c1db01a60f5c1b6841900fe189c6fb80231171034e0ed871102fa1cc41eb80d282fb076c00088990832504442c88c926722202069c36d083201f403d860b27b606c4225844918d6103c297909705a21aa43b788208163150c87a4001837e05f412880010e2201ec05880d301a215ac2b3845304be099c628914311261aa438787310e5e08b44618eb304ba0932058c1bf02fa0944000822904be314c03d807f201e326405882f923523f7c0d38260816301fc03d8c5318a2318464f8ac31936174c05842618a52098212fc00118a605f4212825f1f3e0bda12fc07b000201fc65181bf193e1d6c64c4229837e05f4128800100f61a9c11487310e5e113c461912d1d66099c1268c5104bd08a60be82510d4e1c4411490c304ce450c4498cce84cf06fc000807d00f647fa114c1bf02fa1a9c000842500fa01ec1148611275a47fc21285291dd2000410381a708fa04fc016425f84ba08b2114c1bf02fa09440008711158614cc5448029045231449c6822d038a226212ec0b100f61d6c66685d318cd08b603d8cbf1972318c2e988b2845306fc0be800100fa01ec6398c750eb631b41d08c6a837f0944310417d837e05f40d48229155905f600081bf084a18441168aad03da01f403d817d18d508b60df8001045a10148d4825f268508b616381ad000206fc1168bd310d615ea116c425262a08b47464227886a22020dfc2cb04a2000462981a904be089c0df814104b9097e03d807f07b2325a12ec71115123a343989342844f3a34165898b18a615ac0d48fde838b10bc05440b1912a10bc44540a7911a30a4438400180fa01fc12e80b104a20002011c6191165000604d88a9011e025421281c5014e000403e807f219e089c01282cb0e160db41ba8367004622fc5e4840d1a9a3bbc44088e7026a12cc192906d1a7e350c96e8d0c84a3168c0edc89901c701f403f82508163076c3b2808f05aa029c05880b3016a01f444c88c904be22e407180a9035201cc46183a31165097e44c807d00fe06c4128425d9132094687280a883b7076c3888eca849b324466b866f199108fe11f824780fa22e42fb88b2847f01f403d88cf0e221d9c88b8061026a17ac01083ad23dd) (ReplayFast.packedGroup 6 0x1c54072946883471584006902903ad055603a82ae81a709644c340af815e0154069406d8e261c440364153a13e1aaa057c00d1fee02ba069c7130e2a124c29f84d2815b143400640958a32003203acff7012a055403a80ad0e261bfc37e87110d0a01c437080d316560a940a940d380ea1c4c388815500e21b84056800d0a0a068c5964095815a025203ac0ad00ea025614f829d164d01d60e887130e9a1c4404a82a901a601d40388b8681a70744069800d0e261c440aa807116c20d1c58a869b12d105560aa8095815a2cc40568ff71656003438987150a0a070c04a8b2c83a33fdc93f40ad9fee01a4069800d0e261c5405684cb0a6a07444d5854b04d22d1a0e8c7130e2a132c29a80d3001a147c2868b950a9609a45a140ad80d2074405640d3801a1c4c37f86fd0e2a1c5c16a80d3006e0a94943829725aa13d405741d78a4251fa0e9cb910a322e82057c0af03a3070c63f8b2a838713fc2868b2883470aa45c04195972a14345ce40f38a32144459640d381e606540698ff702a700343898715172a144428f8b8d02a62caa069c00d0e221c547fb80d3171a1454884419581e63fdc5cc40f3801a135c07980690a1a14044d580d3172503ce0798b3102ab0aa45c340f3801a1c4c38a84ff0a0a03cc5c78b2d02a73fb43ef8049219903ce006850909fe1c4438a80d30bda2e42069c7130e2a025629f84ca808b2e74598800d135613cc2898b9280730b149cc82f6801b025400688f30339003604a8061033a00340698a9b008a228c09a8a9500420e4c01c819d07ae0a4c77380090bb2090443a9181050a12d4255812702a61f5206bc42f03b1034e01c80d3012a01844c783930c920652069c09502660672006c095033a0f5c01c8a9d01a606740fd8ee70bb2003401040d38072067438880d30ece2f8c1d6890a81a702540ce81fb00722a7452789070042496c1498ee70c161d441b585d91c2a048c5e080a902e6075a04ac19d008a2f8c52789db00720252066c4351e0e055422e91f1222a0c3c073861d044d02560d381fa808b2a7401cc0450072034c54f86af0e460254030898124521d7c4b8842913220332022c0d3008a082454f86af0e46025416a8cd1163e1d7c3ae8257040a0e3436b805d061a070c12380011e720a0201cc039008b02549698a9a8073034c04a841d008a06743b38a9f0cbe1c4409880f314ea035c54a83ad289a241c916803881e72a7c0228131033a445c2ec916f0ece1c44766860d120e003401c40d7953e0e8c1c240d3833a1d9439180950b4207841a387f724c61ab436080d3033a1c4485e8e8d0a9a03ca069c3550ebd02560ce80d7012a005454f87230d5e42ec79493c5085218e4324819d0e220184950819513b642b483389790e620f5c1b68a532275025654d81d310ae074406b819d021624e49318a9f0412025435786d71f5a1ac4197823f08723ce4069410b8e4618bc23b91151a8610d486b91f108be3e4408586b90d6e17440d141d39536074412c81d3033a498c7e589da83a3035c030892d03a22a7c104838083a3018422c819d0eca498c46889711e521ab494a86e681af035c0e881df808a037a0e8c0d703a2253a0e1c6af0e461d7c36a875d040a0e3436b830d038507460e8819d03a62a6c0ca822d2319074e104845483a3067488b92bd0bb20114a0d89e481af06744a280d7153601844c0845504b20824931915e81af077c32480d6812b18bc35787230ce215646f6408f811e02544c8836d236e433c77781ad1edd06760e98a9b154206740e8423d8286367210dc4190816102439c81a90485075e21786c683a72a842cb8aa100c2276c390873d13b60c1c0e94001a4520002059c2030ba602ca0bfc69f04f5041e1b98f5281f33ae44d240e58bc2008205bc6350c661f4405b40b9948e09644bf40539b42014c6428ca4807f42041bf4015807e0052031c5cb1a79016621e8af3049a375a00ac0590a561d9400a806305461d14381865700b209d407c92a10172097c2dd91aa81730054931835104d5018e00a806325420cfc9318107052a0fb415840638eca0a94154907280b31d94083807500b200541f68be70e0619641528e41002a453c3b280f917ce1c0c32b8ed103ad01669508015067e498c08382950eca03e40728889002a0d44931876501f20394151815f0e8a0cfc1a9871300b208f49ef8aa71c39016600a835124c61d9407c80e50546057c3a28705054a4a8419f8107052a0d4c96987370e2619243658063017201640bf82631d9208dc0d983c882bf082c9a140b98e260f145284063802a4b4c3b282a30e8a1c0c32b80f901ca0d440318d392485018e05c80631e3103e687682a31dc503962f580e50eca2f9c38187190cb209548d5852b00c2498c214810701f23f2c6fe40f99bba1d82072c3ed01c9016626b805881cb4a843b287450e06027432b83b101ca433202cc15f00b202e41b0824d15fe03e20afd14f04e103e660c850d1cf503963b287450e06195c5628015067e1d943a287030cb20a940729201067903960af821b0222063a00ac7650dda005407c936917ce1c0c29f8656802b00543b286ed0dce159481a91b101c900563b294a707da1d941598015056909c665f8c19105639ea135c44f0229099e2f591aa84bf484c866425d882e3b7c8fe8fa1046e2a2c225840a84a3))))) (q (q (q (ReplayFast.packedGroup 6 0x382414f8c0a82632bf4098807b002a00045804131826227d209ac693001904ce2178586826304c457e92d312c104c6098813515fa0034001832d00f61cc4018813d0d261174214842f07ae04cc51e836d27b22fd483390ad035a057209ec32d05aa01ec22c83d71c1604cc41c8e590d5e08ba09acb010263498c03d40ab843202ac1669148806b00d44cf410b895e0032079c41906da46dc204907d27b1029e35686af014d034e2bb800c80eb176c006404989620032018c06101be00c4024807b002a034c931807513ed034e024807b24c600c44fa80af8216069a018c03114bd01ee581800d0e361cf42ef8aea8093018406f8031009202a452f8c41123101260248b010062297c030800101bd01d68fb91f0809327d41b6859700ea2474398807b00920f0488788cd081501ee2148075006223ec580807b22a2238203dc00308961124214803106da433c09e8ec3003600a430b8fad123501d62cb806101be2c0c47980210252488c78740718d320032024c3d7123900c60248b030e3616bc018404987a600c603a8049006100d60308130806300c4038803516160d2c583403580e201ec1a58f2719c600d4582407b80e207ec0188b0909a200c44b1407180e201d60188b0280e307ec038828704aa3f2c4fa407180e227e483384c315a6497400640718c724aec0a44031a57a018409a8919006227d2036c41713220b2c1dd844b089200a482b4055804e0b441b981070a564822024d2d1001900d634a800c80633ff4010400380621c4c38a80350006011602494ba8007015400180310e261bfc37e8711008a01d4038404580aa00c4036800d008a000c37f86fd172613f45cc807518f901b602a800300621bfc37e806d225a01d6150868080db000c03a874d0dd6003402287130e2249fc0388b990a062e72022c00300621c4c37f86fd0e22217c01a8ba100e21a041508b82806b0114001c055006200d403a875500060bec0c680f300da516c38a87110e262b8c03a8b5b174251943269481015e2e42036c055006200d403a875500060bec1f383d5054203b417982d502ea06340bf800d01e61d4c38987110e2a1c04a2d8b5316ea2d3c5b187eb17163784894860516222bbc9444035854e00c2001c03100aa063400680f300ea1c4c3888715000600d44b5895b0962516c5d08b910b8602bca40403582fe00c402a81810ea61d54001877b03d20f9c1ea818d01e601b406981c300ea2dd40aa82d722522daa001c03100aa06040c6817f01e61d4c3aa81ef030e01ec001806d0eaa00c402a818102fe1d4c0f780f3006a06340c387110e2e09641ea83e711d6261c59b912928b60552001c07516922d2c16e8002830f003438887150e2e256c1a78b4d0bb6257a0bfc055030e00c20aac07517162dd422d8b5281e7516c86340af8e261c54a3c408b8a1e0032022c07528d900c63888715008a003442f803124d62e5c28683d08063217c00680450062075c0e94031a06a00c2036d45b16b50156388871524d61c4438a85ed17050116388871510be49ac5974031806201d4a404031801a00c403a82af0e261c540228055165202bc596928709222cac2828b3080ab02bc0228b2d0a222cc2022c0af008a01545c780f3173901560578045032a1c4c38a803100ea42cc8004045935e00c40aa40358e261c4438a947315c500c601a80af00ea1c4c3888717008a2dcc5ce803103a201b4104805504b20b5c58e8b69065a3acc1e78a6a80ab01d40578035008a2e7403682990eaa068c02a82f280db02bc5c08045806a022c0bf804500aa1c4c388871703c600c40e88b15047e0f547e5806c847f074438b87130e2200c403a86ff04b22c7436986cd13722de20f1c07516ee2d7416b8b6c808b05fc01a804500ab0f547594045811601d40578055291e00d43aa82f303462ddc5ae8b6d008a45345d141a38e261c440e8896c82ff022c03a82b481a71c4c388871701a629aa045c055006a02bc03a829901162dbc14c8b8703a226bc12286d303c60b540d1817f05da2dec5a083031135078e3888713163a1d4c38a8717283231945be854f0fe105fe3888713163a2b7c38b803104aa1d4c3aa8f8114921014165896f02fe49940f141a3851e1bfc7f8408b806a1bfc759941d0d55015602a8299164d015601a8b3103a21c443898075164a02bc59686d3163a1c5c3aa8b2303464cf45f282fa806b08fc02a80af0486090433d8b9d174600d45ae8299170d00d636883050e261c5401a85131726132c5eb853501162d1a01ac03527ca1e2440a8ef4848302bc02a82408487015459842419356003211fc05500ea2dda02ac07500aa2c940578b73045b147c0064055815e08b402a86cf0da62e7c33d80af015a2e5202ac22d015e0152104cb5905322e0202ac7130e2a0034079850d0a3e2e545c790010cf6132c5eb8055173e14d45a2820916b108b605787130e2a2cb4369800d01e614145948b2b09962f5c800867b0a6a2c8402a8b3316460826182808a83c30a4406a41d18dfe0ecc21f8ec4815f217c057800d03a2082429f81e08413145428c8b2e83c32ca42908b9083a31c4c006885f0e2a132c7fb847083472c8c3268b2880f701d403d8b3f16760b5c59e40af815e217c5988b5d1742068c00680750e261c5428b850b171a2dc4265854b0a6a101c5a141c3801a) (ReplayFast.packedGroup 6 0x112c0368e8d0af60d3419d829700f610c4896852f05c6223a036c2cb02aa04bc0c6836d082e103c0478165009a01b40dc8531126901b60aa82cb025e06340478165009a0bc45ed836d082e103c22584d102e201b4376874f037906361658155025e13440a0934d106a0c1c0c681c10a650c1e91a816483834d3400f859d09262ff404f412f89a23504176800d025e0954969931305f100ce20b80550132151c01681c1022200ca181c3750e8d073e214836d081e11740cd822505b6073a0aac15504a34b4c17c4155801a0b2c6a0815505d904be20b8251025e15fa0aac68f0c5e055432742ff872a3dba17ec0af0499069621a872708ee069c1ad81a50ebd011e023946a85f3011c58840a7808e029a05cc04701710bde0238a4481b3011c06c4087808e021a05dc04701750226023808885df011c1a742ed808e2c52175c04726790ba60238fae8393011c0e442e3808e4df2170c0471a610b6e0238a5685b3011c9a742d7808e4dd2169c047256d0b3602388528593011c46542c7808e2bea162c04713e50b0e0238a388583011c57b42bf808e266a15ec04714350aee0238a668573011c53742b5808e27a2158c04712a90abe02389948553011c55b4299808e2b22145c04715790a26023890e850f011c4924285808e24aa141c04711c90a06023898684f3011c4bf4277808e25da138c04713a509ae023895a84d3011c4b74267808e259a12fc047128d093e0238b16849b011c5014249808e28b2123c0471285090e0238a488483011c4e1423f808e28ca11ac047127908be0238a0a844b011c47f4223808e23e210cc04712bd085e02389328413011c47541fd808e245a0f7c047122507b60238ae883c71a3c00641e1880a45a20ebcc2f0061074e2cd803083a30db405540478b2e011c2db417f8a5600c20a4c0ab1dde4dfc20b82cb0291045608a84290b320c6c3af40f981f205fa0e1cfd90061070630688a4825f149409741b58c1a4ac20d6c8b1006106ae194842c81630c1405841a3961a00545894199895a00320cbd101001906567da8f80831b06c416585a3293e0d242979052830f0ccc006400b9f023bfc12a800a8303297403089831e4e0ecc18389ca8007000c765417f8006185a0bac00308c905ae001880882bb000c33a4151800645020a4c003232d050e0019434827b000c766413780064cea090c003264904760018ec881f3000c89c40e580061d62055c0030e1d01ee2b4812e809f3ccca05404781ca04f4152804700c2013c08e86391d7609bc5dd94a520ce2edc895813700f6436c31c804721d61704055821909122a0c8628f8f024101ee08e804f027a03945db813704de018431c9067225603e43bd8079294a2eec0238ebb001a01ec2ec85df21d602ac0d982370326045c4df8914815718e4055407b80f6039412a8061001a3ae496589a4827b013c85c90db009e01ec2c1813d09820034778882e827b419c02740f981ca013c307814326f203e475f8bfc81f3013c07284c9023a183c0a193792196176403d825500c2003409e869d01f104f6307814326f21cfc865411da542013a072d0ad009d01ee006807b01ca431a03dc04f00f618e495d826b0006013c39b90ad20ce008c31c92a1176e37d475d90c5142101ee0278bbb00df0f9c86e8769232a0d442b28fbd26d2472c03793268047099413782750d7a369c25090cd253e22b47fb807b0045013e027811c82633e6416b914a823b003408e927713dd04760fe8ebc81971cc43a240358062032c95080350c720274051d0cd20cd00d6001852b014618e43a7811d215a419c3028249006a1cd4001852b004e028c3a7811d20ce18e404e825f215a18141248131022e0ef40b081c0826318e464e83b71dca04544e3411d8a5e047409886c9019e18a2098c52f0a560e7a08ed2d30a5e419c2958ac5004e028c31c80350d56047408a83fb0b31047631c86ab20ce2b143b58161000600a401381370e6a18a43f281b3049d032e01893cf215a18e404e852b271e2edc0d591c500f63fdc06581b5023a4ca422b411d8a564e3c051874f215a2edc8e280cb036a18e404e92a100f605442978da7006a1dac79b8481031208d40f082b2819742b431c809d0a564e3c5db81ab2542471403d8ff70a5e369c01a874f20ce066406591eb052e1f9446a876a81971d3c0cc8d77001a3ddc3b586290fca085c24080cb054a089203dc7510e9e43141119212806b4a8431c852b235614c431c8267032d00c601a807b00624af4010403195d600c497c800c80632ae403d90470061026e90c800c806b297c0308131013625cc03d92630069026e0308131023a267c04d9339125d026e0308131013625ec08e899f05aa1c9c9148aa8813700c4212839308b2026c09e870b249a42c209ec2cb1e7a0c4c0a08325121100e62778eef216200e4364409b81360dcc1ba839308b204f4344409b8062026c1c98459029e0ce4746413d84da15fa08ec07b02d604c4030811c826304f40578130827b01ec4fa926313ea04f4098800d00f623cc569903315d904f6098807113ea04c40a4813d065a21fc12a800d02ba00847828aea82bb00c425184af09622abc611895682ab12c4010414980f60f645588030827b01ec09889f507b2118c22e86db0dae03a421b84390eb61abc35980b5001221fc12d81ed0c42)) (q (ReplayFast.packedGroup 6 0x134025901300ae02640468307243a0c9c0e74057804a00e4025804d06da433c1658417253a015408f811701f23fc49e98057012601cc12e818e80e70a7c14d883e80af22f4077818e80ab0db486782cb082e4a749058f6f1fe2015c07c404b86da433c1658417253a04440a2804b005a3dbc02a8ff10e660522026c3d50073401c0398039269a009496980c505960be420b8109107e487412a804d00aa14a4862802d219e070408882ed0f4a151c089910501be3344142822f1ffa07b2089c2a7033904260398039028210a416583cb0e162102039c039004a0314165857b1d1a057c9a18a79042a0a941518113031d00e601282cb082e262c79e840d0d4a15ac01c82cb1e7a0dcc1ba898b0ad6105c206810700e606dc04f80990d11027e04f801f1fa901ce1658f3d06ea262c2b58417081a01cca1b8ed902fe4872083c2cb1e7a0dd420b813b081903161658417018a0dd408e840d0212041c09dc0c3011a50dc18a90c482130b2c38586ab1dde00e620b857b1d1a0a5c76c8345007201cc08481b6823b0b2c062870b0d563bbc20b934d146e0f8c80d81ad020e15ec7468297007204262df8bc6820f00cc18340c58596105c0a790ab14f203149a1921d1d1a00ce294803281e3021414340ed84b2099a072ce25067e389a063c2f9235a338c17640a3821646b2050c06104ee47c4140409782c20a2a048c223025208fa00ec30b003a41dc3078020805f2964163915104310076169830a800b00ac00e80a1000a00840ba819b018d007615d80a1000a0084015801d0b2600bc11781a503fd00be00b81eb065a42b412a827504ca0b7c15b82e7014500ae00c8016803b02841b68419003a102c21481eb002e48fc0159151235e0b1a015d1af030100760cd80a101ca001600b90ef00c200743078017060600140cd80a105a617cc06f401d8316005c181876a802f07ac17c801d005600bc05080610122053404b917305920a2c06f837b144a485c26a86f302120d7c25184a9002e3d8c16982c1101617643ae8bc30bad025e17c825901bd024603080968057007403080a10056024404bc02105f207ac07880de8057009c015822a81230be40f580df1d764cda00ec0ed0a4a077c08e876b0832025c00e8647020e0b440d481dd253a20ec048823c812f14a40ef811d0ed610644e2813b0e121c3404b821b05e208f2167c2d30be1077e0ea824d05f207ac92581de847309dc21a828084671abc176422b805a0b445e4856b1fa9083e0308280841742b417c41eb804a099a0ebc061042d061e25984d482eb001405083e704620e3c2148121a35e0b02076c61101da05d4090800482eb009408e81fb0ed600640b8c2f904ce0084078c25900921352076c19b0142039601080c785a6454a050c1b101c900160128419000a031c11885252365001620c8025041605c40f5876f21f2001407680e501223f54078923f014205d41699077110a0082050c41903d643e42498499030e42bc24040058832041c00280a1041e0dd411c40e588320c2c072820b0632075a105c419059e103c206870b2921075e18583150832041c105876f189a4314016840f03ae3bb4195420b82e21dac0b8830b0832082c07d80fd0186106411587e120a908ae3f0840c841703541d2820b27c200c20b8c22b04650096012830b036210641658003081a0c6403684830ed50096012824f0596029c5f582c0804b009417c84d100da05c44c880df05fb0bf415d42dd84aa481c043428d80920be211dc0491dad034e4d280d3055d067e6578e0505ba36aa011d0fd0046067c11d4023a1fa157c01184c905f21314146823b0b0a0d5483286bd1a8d0d56030857309460e1429c807a804714fc11d835505f2008c90343558c9250bc81290cc851b08ec307828d003e13140a684e706aa369c0d8841926090a3611d838d05220a342498303099e00b42a5935d24010e3681a884704750e1626a82af06d3085c8928208847708ec1768573094604d41b1824f0986006414592d3050e0586892826680df0584037436784aa402211dc415257a160c3068de704760da41c983670c4a0e141b585eb203a2e9421e8382870b0d9c11d8385086a0da21c2ca6d03c629a21c1caf303c62be21b5d34d0282162a1b4c36706d21054479823b03c628121b4c36711e6105450443678d9604d4038858309862c321b1c2ed03c60be21b0c33d1c950d562af8fd486a701841a8810b0c9d0d461578a250561003626c800c869f1374006434b89f600321a4c50500190d06281800c867f1404006433d8a0e003219cc51300190cde28d800c866b14240064333894e0032198c51100190c9627f800c86471454006431b89be0032018c60500610c662978030836f06dc01843158a6200c2189c5fb006106e60dc8030836306c4018430b8c1600c2184c607006102ce2ac80b2847b183c11e40db81b61e4a107c413041d068e0d182ec82bf11bc0af4303802a0062178c0c5093d0b9e20c8302833b106c0ce42e3882e2a2a0e0c4170b55051620b8144837b502c176418d8c6e1ccc0e840cd886a033422f40d781ae088a0b8c06d17bd018e031818d02e234da0c6c66305cd018e0318d370b9a3a520c2d01d00b105c633b85cd0cca3a4a0aac613001904be0c2800c811f0d741ad824080f70abc12c82b080db0b2c6a082ed031a) (q (ReplayFast.packedGroup 6 0x8e01984d705f201c40568325004601840ff82eb09a9008e1b180230d7a211c0bf89fb053a09cc1698c0a8047002c1b186bd02fe211c374827305a6008c61282a11c6d00ce00f804b0152007c14382bb00c2310406f401d90fe095c12d801d024a076a00fc2c1010600cc00f824d087646ba019c0330151007e0bf808100660184044800b010601bc00f81c901be023c04b84a30386024c1bc92c4810305fc005806f0392074c5fe84a3051614f404083648113007c04c806f02fe0a2c0e4810b049e14f4038865501020d9a019c06f003e002c0028089013e18fc1658eef0c8614a489b90c50066162c0da409f8112007c9f186ad001600140b28083200e002c3ae875f05a610a418481d3062a42ac94b90c4812f025c14340898112024a03dc2f904b201ec06983688127020c03082f901be093492582668113007c037800b0c6e4b3432b81c9094614e4145408383aa01bc04181c90016007c04183cf0112024c3998293088e401404f92e50359027e0e98309139e06ec2e286c306c902261e7806f0106160c0444093a422007a046c1d302a1022616982731c91020e00f863f0a524db2037cce3003d01b6157807b09a9011e18481d3265900e65dd800a803f00e4005801f09ea0bb41f38bbb06c6390c18d82c0807300e41768047026a093a023c039003e13d40e4858305da3a3c18d8b1f058d00e603782f906c60bb431784d106a5007e24980470a520c5413982d3003e134477c81c912a1007e249800b0b3a2ff41f38529062a09cc169912d003e0bb40528038808f011c29482ed00c2160c25082f90c5e0d8c0638651021601ea023c52909a2160a01cce4119620c6c05d4025819e3c32005c1fb001600e4054400b801607540128021050e3ff4126403986ba0df402380258072009405494610072002c1a1841f05e60adc81690a90852066c118841f01921d3c23f403f826a2c7a01cc0ef02e1006603082ea8017006401f81ff00da002c00c803f05d23bfc01c824280db006401f81ff00da0be400c803f001609a4142926503d901b6005803f00320a140f68f79001600fc00c82e902f207b201fc03f00da097c0fd800b044a008491292651ef2128c04f406d83f60ddc005803f05b6006477f8039057900fe00581fb00da00fc025808c807f002c03681fb00423de4166828319fa3aac196915103ee0adc1728437007e029c04182270aea4b1a036c021001607ec1bb825500da43bc17c825905de065c10c406d83f6002c025806d00e70b8406b406d83f600840948e0f09461974146402b809201ca00ec32f0442118a005c061012600ac0f5806d00160074123826b042e02241ae845d08be0df47c0832902561ed40d0902d01b2036c8c486d31e690076005802b03d601b400e823f01720bb482c825081730b0c04c8075230d02669e782f8803b007406f84250132024a005c093005607ac005801d055e09241588425013310bc24b40938056006412f8057803a1dac001402b800a00ac10782bd00ae3e02015c00500da00ac049800b065a117421782d704920cb422e842f013243bc196845d08520dec1ac9257018502661bb82f90172061a049c06d000a26d4049400b80da0264030800b018a0a044da8216818b0314077c6390936026206cc25f03563f0c8a540c58132002c03682f9018a0964135825f034201c4024864e818b3e0404c400b80c2026400580de81870bb409a838081330014054406d803207fc00c82b9000a090c06c809905323e0412a806c8133090c1ae84cd22963e049c182688057001401082d9003202640fd80c5005603bc061822e81df00640fd808f01320b64062802b01f208d4196846123da0fd417681f301de14d416e803e81df026400c81fb05b2031407c8235056a401c07740f985b20004015c2b904e21c9c01582330ebd03be3af86ad205a0adc9f482f9096641bc8f940c585b2006404c81fb018a0ae413887270ebe1ab4357902d11de0bb2062c2d9013207ec212801d092d030e0ca8268813307ec00c8243057a0004120409380c209e2015c7272305006603080df057600ac049801906ba3e0404c813104d502667c0835d01323b5c0988f56813304c410c402b813200ac05440998032008491282868127012c054802101260aea00cc2bb00420264024801905f1026604c80210946018406f828704ce49947bc809f8c7a0be204cc0610096037c04c823f188207ba049c0610126037a04cc04b00c2037c05480939dfe04a421782e103b102465e582ec811b3e04048837e80e701c47d9406d83da0b1c3f691871dae052c17c405784aa0964105405586360bb2028c3d924b61d940288c0d1fee390c19f804d21fa38e2028c3d900a2013402a8ff7180901561ec822d1fee38f2028d25b0eca0f642c180511fee301404a853f1c61014692d87650b060f6419280ad0a7e300a026c04d015a0d24603404d86c23032025c03900da009420b82cb1322262c855840d06ea012c02680c304c20d1c90e404d93161afc218833b020e3a32025c6bf0596105c179857f0af60d340b5809f062500e6012803906da433c025857b009a04440288054809b012c746857b0546012c74682cb082e00e494e857b054a0db4026818f01f60ee414b93d2809b012c2bd803906da433c012811704da0152025c0390596105c4c880250102) (ReplayFast.packedGroup 6 0x392c00b80951c664d1c248801d250d01ae01185511c0a01ac0a08e2880d70154007800906020174023806d01c603843bf83971a3e05dc0b68173180e33cc0358d7e80db011c10081f71a3e05cc6bf4055808e1df407381891afd003e011804d0536301c02a82931c96005c04a800f1c6639348149039028239243ad8e2880ab001414d80510536064400b400d801a0022026cff700aa09f4037800d800a011c7fb8e3d0bd6392c026806d0cd20c940bb8183031201dc6578af31c66347c6798d7f21e20d3c006853504fd01be8fc800480ab00146d5804700c2002402781770306062414f8d1f19e635fc7028e4b00aa1cbc5f3875100da32bc0cf80c105f604340e6909b11b60d6c1c84055809e0a7c7028047031235fc0bb8d1f030633cc7258dab00aa0e4c64387b10f1a1f6c657806d800a011c2f590f31fee38cc1928e3c80ab00146d58e4b008e17ac0c88e3d064a38cc3ef90f3118232bc0868e28809f301c7fb8016808f001477380471c8e4d1c71983231c95011e7238e3d066a392a017c0f5025d008e00283e9000a008c010802f222e17642da85b1094601242c88af1000a011c8c5404380860082017c02f03f61164027812911c5013e011802080971c8c3928af2805f08c4a0d804b0b06001420f87670916012c02a82a500460134027806d204e00ba036cff701350156002841f0ece122c1a1800500961d9c20f848509160c5ca0d911700aa330c07b818303ca02f45f180d507a601dc7b98f8f1c46356a02ac00500462f8c02a83d302d2015e3ef92b480ab0014a0d804b0b062f8c01184cb225a026a027c00500361d9c20f8485027e063c1e991ce8097411c00240478e06195a01fc02714fa05a201dc03b045a0cc41a48c1e807700ec613834b186100ee19c833d1d0500e671d8e4d06963912019c04d005f005c6024023a57a001200bc04d002e390a00fc1af00090076002872f15ca46c200ccde7027222da00bc22d1c79002e4f6922915e9001600292d3002d0016030801f0576037c002801d0032008c00b92a100160c249bc81d3063242b48e2825506f61bcc08a81b9036618a40d64023802e048c877837e803300740e4800b000a0c240e9801700320bb431b8bb72092023406f824f0002093200cc03f049d00161608019000a0074011802f05160b4c139801705da3fdc822831b01e23322017c0df0cbe006400b91d1034e0b140c6858f059d008e8e88218803b00e400b4019803247441614019803e005c2178b7f057e00bc027830303f9005e0118019002e02a40308f8101bd006617c8019003a01c401182c1049e46bc030808101da037a011c01d05f2007c019800b050e0b048d780610612074c06f8c4105ee012c02b401d806610d400c836305f201c41278bcb0499006600f803b009600cc036805505f2018400c802301be002c169801d0c9e43a48bb81230bb20ff4023406d8046006416982f90c9e1bbc3b040238076007c0258019004600cc17c810b05522dfc124403b80c2008c00c82d304e600cc17c83510216028c32a82ed23e2021c5e582930b0607241758de50a7a00ec36d4019803e0be4005830903a60064025806100af01b406f401980c2015c00581d300e62ff4251802300660be48d6865505da01bc0e480191d6e099a039c02305f20d4408580a30caa0bb4037807b04cd015e03980570103008c00581d317fa50bc81284e7219901ce03080df0066008c17c805700de0bb4051828918820922037c01d003e2f2c16c844f1fee39b202bc02305f20724145810b0a71008e01182c104ce018406f817f05a6007417c8259144a13541bd832323f5015621782c28047007c0258055038a008a02ac17f05a6007400f8a591d5e051a011c01f0096008c03080df02fe015402b80a916fe07f2036c00b265e099a02bc04f0151011e00f804b00aa011c8e88c410585015600f8a59044a165415e402382fe3fdc1698273002e007400f8e4107aa0b642278e6a803b007400f81fb05fa0be200ec0551796007c00e80570045015600f8055003a008c0fd82ed063604cc52c4055803a005c054402385f207ec133825910fe0c9426a401d80c200cc01180df003e012c03980df1882008c06f801d003e012c17c82d50d960b0c0378429015e0904161806d00a901be392805f08ba117c3af821f0442156c058401d803e008c02582f90066018406f80471882090c16180af0e4a090400e875f1f5a1ab40de401d85f210a421b8439003a01b614984d7178e495a027c1c708bd011e00f804b00e500ce00f82ba803b017c17688c709c6138400e402384ce0be4005802303fa0184104825923a2011a011c02305f200cc027806100d9013e01182f900c20c941a8403385f20214085853a8047008c090817e804700cc00f802300de0d2c027808105f2007c8f991ad05da018435e940b0471013e037834b0aa6008c019805f05f2007c3278631009e097c1348283086e10e4041404f85f246b41768655003e289400c80610472013c140406f80de008c00f803305f207ec512808184be086421a831b012208d2037c02300660be40378269144a07fa037c2f90066007c011806f0666017c040825f04320a0c21b8439069e020e00e81d68103007c17c8b1f0daa289417686ad0eb6502c050406f85f2193c32a80190dea1b543ad85f102fd)))) (q (q (ReplayFast.packedGroup 6 0xfc009808301ae00bc108403d8056007c14d80091c5a00f406b4041802a379c7ad401f808200cc000802b04de0054106801e80830004015826f002a064427b8047056500ae00780010cba0134251800b001e17640ab400b8016020200fc01f03cd002e000800b240e0954030802a806304dc87f818e805726647e589ec80172bcc000801515ea27b43578135086a38bc0208e5880030004018802b15e6002c040402b8062018c000800f009601842ec804301be0124589802b1619012618d823b009e2c3c45d9261026a1abc1c0812b024e3f2c05b867080870164038403180c6003c2ec8031010208ec038403180c2037c00780630062012404280010bb23b5c0248af303c6494c051895d1d2e2ad409e8914806327f403080df086a02ec38286cb00aa00048f8861515e2068c93092830636010c18580311fee06c403d8e2680c70154010405184220d2c0284059801e176411d401f81fe01ba000c00f0bb2036c00f8021009e018406f800100b1013e500802b13f90006010812906b6013c015800100e1013e462804f019a2bd202cc06101be488c0074055809a003a01ace391c6202b4601402f869238ba016c0e51801003e052802d011e020c05c802d0102023c017831b001d00b60168099006a003406180a080a33894700845b1af500b601a800d011e31f401680510422360419a8d8480a300d400680ff0abe0282020c0c3203500fe0129102806b023c01a9347007e0cdc1a08e42807f023c01a93471c7e0d247284035814a023c01a8e35069638fc27b90410ade030c7294035814a023c04583411c6213dc0618034806f06640104035868238c42b7856d194d00b604780b9005a04bc07e89e6805b01ac01b80a5011a1d44383802d006a1c143a780f502f6170401f8063014a00bc04780b913ce00347fb80d9015e02a407881e31d2500fe01b80a5011a1d440358707005a00d405c80bd13ce00347fb80d8806f0294046875100d61c1c01690ab006b01ec04c80c3213e057c06989df01dd00b60358703014a00b401a80990186054a01ac02d00d61c1c0468751014a00bc04780b9006a10242058eb3225e081c01b82ad008e010201bc3a90ded00b603587030e0a02343a780a5005e023c05c8061019210fc31582ad056600dc53e807702f6476401685c100ea15ac2c54035814a00bc04780b9006a031c02380fb1f9e1f9401f84f700b100fe030816f007e059a01ac0a5005e018401a8a7d1b220184017803700d61c14046874f014a023c05c83a904f6091415980f502f613d42e080591dc201d201ac06b0e060e2c156402f811a4a8404780a500d61c1c3a880a714f602e4028840b225e00d40178de7040e025a01ac0a500d61c1c0468751014e0144205912f01ee10240478ff7254229ec381865709463b9432c80b900c20c7c03380c9142e440c006812f006a01f40c98111225601cc10880810042015476b407d811a00d42a8800d225e05ec03981091a423a446ef8d331c2e340c102830d01d608a2039c00d06820d24690807d1d4500be028808f00d6029c381809d0cae4a8405c80c501f20374017807281f3124c62640c5814a01ac383808d0ea2029c028840b225e4a8438186570cb2064c0889146812f3fdc03587030cb2003409782a5012e0d046908dfc812f084402a8e951a423a4c6ef866513fd015619b8d2500a90146053806b0e0e02343a880a500a20854897809680a3023403587030cb2023c7fb80b9014a014409786570132003477280c50186406c03f87510e0e029c9508a7b0e0a1d3c07c8031081e025c3ec81f10926451c7ea8547020604040838109866e390a083ce951b2a3a4c6ef8665162504061a083490aa637ac69d8c811d4a3a8c18785d302b103e689393e881ef02340478ff72542029403587070ea2029c53d87030cae02e420580d9225e00340338de70309036606c8337068239b206cce79069239a2053c0a500f6023403587030cae023c01a912d0b92003406c8e27068238aa02cc07b00b101d6053815480c701d4010405980b202a405e8063111d029e843805784ca015a011c0a7009202ba00cc02300310146011836a800b014400240cb81960012078c02304c503be011825c802b005400240ed80460e1a071c02303c101fe011807e81bb008c09c40db863a001206cc0dd0009035e011812c81a7008c17140c9804620e2063c02319fd0316011849c8187008c0a040bd8046043a05dcf11000902e67e480048163008c7ce40af804624fa054c023126d029e0118388814b3c3c00240a1a7f6001204fc02322c10266011934c812f008c8834095a1260012049c02321850246011887c811f3b9c002408d9dc60012044c7310009021e3978004810b1d9400240838046298a040c02314b101ee011844e80e7008c11b407180462982037c02306ad01b63a2800480d71d24002405580462732027c02314c901362f58004808f008c70f401787da0012007c02314ca29844e68a6300e21c9c915400d800a0034028800500463fdc71e80171c0a01540078009060200343988393009a011c0bb81831a3e08741e18cf3020a02cc1b68f131c910036002800f0012011c00b806b009e05dc0c181891a3e33cc6bf800d0cbe0c740808e291fee001439786832652420a006c00f0019005e002800f009a011c2f582a5180e) (ReplayFast.packedGroup 5 0x39647fb80011a4e395c1c98e45088a02cc04083290705000e85680010006302c1558bfb00220ed43ad8c008023000404480bb001e01345e28011225a0004101805b0aba0e4c04d8c050ba6056c3d98d9721f22eaa008c20300b60c142ae800107264d1c2658c050ba6056c3d98d9701c22eac2a5877c800742b40018011002a20fc16a8079001e01dc0bb8001011202ec7fb8019003e43e4006401f803a007c0f881bf1c160d24701401f800202240498065078214b41b7401d80b6017c68e401b9c160cc47004019800200241de805d01c643e45f987dd001a06fc700834b1c05005600180110002499c065401180f2003c0bb8cc30ef600541568611001e06240c1807702ee000414780cb0022006404f93bb0d5500660e58bc8802b000400a8c770a4a03ca00ac00101124f4c4e083bd03a2050a001c079001e06240c18001011202ec026800305aa014c00e800d002a006c010401580f201dc00781770002022400f400380f242b400080890176006400a825313ce005400781890306000404480bb009a003401180210182000a010c06101be243401089bf0252038c6764023808a153a00ac079001e06240c1807702ee0004044804d002a007e00f8c770a5240141e3401f800202241b6847b0782112429280d4803b000404480bb13cd00660078189030605dc856804d05ea006400a401b8182032a00ac4cb002a00dc4a940198002006414782ac803301e4007818300ee05dc000808901763fc49dd82ff0a4a469200ac0010726346c6778cab213635ea008c74f1ea9002e6be8d830ba63442000c00b002a0002005c00b1bce083400c801d056603fc7ad400b8016006c008801d0065006e00c80871fee40f200cc00b00320c840484019803e021c007800b02e605b4897801d00da1d3c3a881e9003600647fb80328037002c007801f010e01b43a8804d003a009c00d80290232046ca00815d015618dc7f68035004600b200fc00b003a064400f8167004e0a541068032803f003c026801d019e379c14a800d00ae421c01d401d801605dc007401189ea13dc01480d102cd002e0158001002a002c0438637003a0a4414d80110b06379c7fb8c5d012a00c48e240119fee0004005802b003a0a6c019400b800200ac0058015001e007c152829b03123fdc01e820d001a010c004802f0aaa004201ec01f00f2003c000802b03120a6c152800b00120104006802f0aaa010c008c03d0636004468e8d75072e05f201ec02b04aa018401e40438056007c14d82550002005403080c32036004c01ec24b01bd00be017807f1caa0d24720402f801e0004015801f03120a6c1528015007a)) (q (ReplayFast.packedGroup 3 0xf049ee801d06e2001c03b829f078e124c01c801b00a202fa003c0010726303c5ee8c01178a2f542ab80e906220f82001c001000600140078001011202ec0bb800900160a3c003400b8002022405d82ad27a627041de8ed903a2034405840098002022405d8fa30439000e00080890176003c1c98003002205dc10e829b031201e49e989c10012074407684f70b16004c0068af3088a002c542830f01d202d40fc81f51a4500460028000800700040018005064e0004044800f02ee0a7c9e989c1077a074421480ed09ee004c22e80828007000404480bb001e42b40018c0f1c1a05dc0c181891a4e33e46c3810501ce) (q (ReplayFast.packedGroup 1 0x22414993d325aa126491740038002000c03480048007000c8208001011202ec01f85690002022405d8eed1dc2003401280d50fca53140f881630426) (ReplayFast.packedGroup 0 0xb8001000a003c00181770002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31684 : (runProg 6 (evenMask 217) (s31684,get4 s31684 0) p31684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h100 h101 h107 h112 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := (R u101 Z1871 101)
  have u53 := (R u117 Z2719 117)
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
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R (R Z5491 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,(R Z6839 u28 28),Z1484,Z1484⟩,⟨(R u101 Z2336 101),(R Z7689 u28 28),(R u101 Z2336 101),(R u101 Z2336 101)⟩⟩,⟨⟨Z247,(R (R Z4343 u48 48) u112 112),Z247,Z247⟩,⟨(R Z938 u20 20),(R (R (R Z5665 u48 48) u100 100) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1653,Z6942,Z1653,Z1653⟩,⟨(R Z2661 u116 116),Z7799,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z386,(R Z4991 u100 100),Z386,Z386⟩,⟨(R u7 Z1135 7),(R (R Z5820 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1822,Z7153,Z1822,Z1822⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z586 76),(R Z5340 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1319,(R Z6550 u28 28),Z1319,Z1319⟩,⟨Z2072,(R Z7449 u28 28),Z2072,Z2072⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,(R (R (R Z5525 u48 48) u100 100) u112 112),Z772,Z772⟩,⟨(R u126 Z1544 126),Z6858,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7728 u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4482 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1004 84),(R (R (R Z5691 u48 48) u100 100) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6980 u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2691 u20 20),(R Z7846 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z436,(R (R Z5037 u48 48) u112 112),Z436,Z436⟩,⟨(R u71 Z1172 71),Z5954,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1838,(R Z7253 u28 28),Z1838,Z1838⟩,(R u57 Z3022 57)⟩,⟨⟨Z621,(R (R Z5397 u48 48) u112 112),Z621,Z621⟩,⟨Z1368,(R Z6694 u116 116),Z1368,Z1368⟩,⟨(R u121 Z2126 121),(R Z7502 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R (R Z5567 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1581,Z6884,Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z7751 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4654 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1049 u53 53),Z5740,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1746,(R Z7007 u116 116),Z1746,Z1746⟩,(R u117 Z2855 117)⟩,⟨⟨(R u76 Z478 76),(R (R Z5228 u48 48) u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1217,(R Z6062 u28 28),Z1217,Z1217⟩,⟨(R u101 Z1952 101),(R Z7297 u28 28),(R u101 Z1952 101),(R u101 Z1952 101)⟩,Z3107⟩,⟨⟨(R Z650 u69 69),Z5426,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1390,Z6745,Z1390,Z1390⟩,⟨Z2185,(R Z7588 u28 28),Z2185,Z2185⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4255,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z5632 u48 48) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6905,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2616,Z7773,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z339 7),Z4929,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1779,Z7061,Z1779,Z1779⟩,Z2914⟩,⟨⟨(R u76 Z522 76),(R (R Z5285 u48 48) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1245 57),Z6422,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2010 71),(R Z7381 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z695,(R Z5451 u100 100),Z695,Z695⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6786,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2256,Z7615,Z2256,Z2256⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z736 71),Z5500,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1495 u125 125),(R Z6844 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2382 126),(R Z7694 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z269,(R Z4374 u100 100),Z269,Z269⟩,⟨Z943,(R Z5670 u100 100),Z943,Z943⟩,⟨Z1657,Z6955,Z1657,Z1657⟩,⟨Z2665,Z7812,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z395 1),(R Z4996 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),Z5826,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1826,(R Z7165 u116 116),Z1826,Z1826⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z590 76),(R (R Z5354 u100 100) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1336,(R Z6566 u28 28),Z1336,Z1336⟩,⟨(R Z2080 u112 112),Z7453,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z785 76),Z5532,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1553,Z6862,Z1553,Z1553⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7736 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4527 u48 48) u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1013 84),(R Z5699 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1718,(R Z6992 u28 28),Z1718,Z1718⟩,(R u117 (R u101 Z2764 101) 117)⟩,⟨⟨Z459,Z5049,Z459,Z459⟩,⟨Z1191,Z5998,Z1191,Z1191⟩,⟨(R u117 (R u101 Z1903 101) 117),Z7258,(R u117 (R u101 Z1903 101) 117),(R u117 (R u101 Z1903 101) 117)⟩,(R u57 Z3032 57)⟩,⟨⟨Z628,Z5403,Z628,Z628⟩,⟨Z1373,Z6716,Z1373,Z1373⟩,⟨Z2140,(R Z7522 u28 28),Z2140,Z2140⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),Z5584,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1590,Z6888,Z1590,Z1590⟩,⟨Z2560,(R Z7760 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4663 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1056 117),Z5750,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1758,Z7019,Z1758,Z1758⟩,(R Z2876 u127 127)⟩,⟨⟨(R u76 Z482 76),(R Z5248 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1222,Z6114,Z1222,Z1222⟩,⟨Z1961,(R Z7305 u116 116),Z1961,Z1961⟩,(R Z3121 u116 116)⟩,⟨⟨Z654,Z5433,Z654,Z654⟩,⟨Z1421,Z6757,Z1421,Z1421⟩,⟨Z2191,(R Z7593 u28 28),Z2191,Z2191⟩,Z3472⟩⟩,⟨⟨⟨Z141,(R Z4266 u100 100),Z141,Z141⟩,⟨Z899,Z5640,Z899,Z899⟩,⟨Z1637,Z6920,Z1637,Z1637⟩,⟨Z2623,Z7778,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4945 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5786,Z1105,Z1105⟩,⟨Z1789,Z7075,Z1789,Z1789⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u76 Z573 76),Z5298,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1270 121),Z6474,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u101 (R u71 Z2018 71) 101),(R Z7409 u116 116),(R u101 (R u71 Z2018 71) 101),(R u101 (R u71 Z2018 71) 101)⟩,(R u126 Z3305 126)⟩,⟨⟨Z701,Z5462,Z701,Z701⟩,⟨(R u84 Z1438 84),Z6799,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2268 u12 12) u48 48),Z7627,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z5511,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1499 u125 125),Z6848,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),Z7702,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z288,Z4431,Z288,Z288⟩,⟨(R u84 Z950 84),(R (R Z5677 u100 100) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1689 65),Z6968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z7827,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5014 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R (R Z5841 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1830,(R Z7192 u28 28),Z1830,Z1830⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z594 76),(R Z5360 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1340,Z6614,Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z7461,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z796 76),Z5545,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1558,(R Z6867 u116 116),Z1558,Z1558⟩,⟨(R u57 Z2515 57),(R Z7741 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5714,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1726,(R Z6998 u28 28),Z1726,Z1726⟩,Z2832⟩,⟨⟨(R Z464 u12 12),(R (R Z5201 u48 48) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1203 u20 20),(R Z6022 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u117 (R u101 Z1914 101) 117),Z7273,(R u117 (R u101 Z1914 101) 117),(R u117 (R u101 Z1914 101) 117)⟩,(R u121 Z3048 121)⟩,⟨⟨Z635,Z5410,Z635,Z635⟩,⟨Z1377,Z6727,Z1377,Z1377⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7530 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z5592 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1602 u127 127),Z6892,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7764 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),Z4674,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1067 117),Z5762,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1762 u100 100),(R Z7029 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2888⟩,⟨⟨Z486,(R Z5253 u100 100),Z486,Z486⟩,⟨(R u84 Z1226 84),Z6234,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1977,(R Z7355 u28 28),Z1977,Z1977⟩,(R u126 Z3203 126)⟩,⟨⟨Z680,Z5438,Z680,Z680⟩,⟨(R u76 Z1426 76),(R Z6762 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2202,Z7597,Z2202,Z2202⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4291,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z904 84),(R (R Z5654 u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1641,Z6925,Z1641,Z1641⟩,⟨(R Z2634 u179 179),Z7787,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4959 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1114,Z1114⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7130 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z578 76),(R Z5315 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1277 121),Z6506,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z7427,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319⟩,⟨⟨Z705,(R Z5476 u107 107),Z705,Z705⟩,⟨Z1461,Z6811,Z1461,Z1461⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R Z7633 u28 28),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),Z5516,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1536 126),Z6853,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 Z2413 63),(R Z7716 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z292,(R (R Z4443 u48 48) u112 112),Z292,Z292⟩,⟨(R u84 Z998 84),(R Z5685 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6973,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2678,Z7831,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5029 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5854,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1834,Z7220,Z1834,Z1834⟩,Z3018⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6646 u116 116),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u57 Z2102 57),(R Z7472 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R Z5557 u107 107),Z811,Z811⟩,⟨(R u63 Z1563 63),Z6878,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4623 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1028,(R (R Z5725 u48 48) u112 112),Z1028,Z1028⟩,⟨Z1735,Z7002,Z1735,Z1735⟩,(R u63 Z2843 63)⟩,⟨⟨Z472,(R Z5210 u100 100),Z472,Z472⟩,⟨(R u84 Z1209 84),Z6042,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R Z7285 u116 116),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z644,Z5421,Z644,Z644⟩,⟨Z1386,(R Z6738 u28 28),Z1386,Z1386⟩,⟨Z2171,Z7547,Z2171,Z2171⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4227 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R (R (R Z5618 u48 48) u107 107) u112 112),Z882,Z882⟩,⟨Z1606,Z6897,Z1606,Z1606⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7768 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z4723,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,(R (R Z5769 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1767,(R Z7036 u116 116),Z1767,Z1767⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z515 u12 12),(R (R Z5270 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1235,Z6382,Z1235,Z1235⟩,⟨(R u7 Z1995 7),Z7362,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z686,(R (R Z5445 u100 100) u107 107),Z686,Z686⟩,⟨(R u76 Z1430 76),Z6774,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2242,Z7607,Z2242,Z2242⟩,Z3503⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4322 u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z910,(R Z5658 u100 100),Z910,Z910⟩,⟨Z1646,(R Z6936 u28 28),Z1646,Z1646⟩,⟨Z2657,(R Z7792 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z367 71),Z4977,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u118 118),(R Z5804 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1817 u107 107),(R Z7136 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z582 76),(R Z5328 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6530,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R Z2052 u48 48),(R Z7444 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3325⟩,⟨⟨(R u7 Z714 7),Z5485,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6822,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u101 Z2323 101),(R (R Z7650 u28 28) u116 116),(R u101 Z2323 101),(R u101 Z2323 101)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R (R Z5492 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,(R Z6840 u28 28),Z1485,Z1485⟩,⟨(R u101 Z2339 101),(R Z7690 u28 28),(R u101 Z2339 101),(R u101 Z2339 101)⟩⟩,⟨⟨Z263,Z4347,Z263,Z263⟩,⟨(R Z940 u20 20),(R Z5666 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1654,(R Z6944 u116 116),Z1654,Z1654⟩,⟨(R Z2662 u116 116),(R Z7801 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,(R Z4992 u100 100),Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R Z5821 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1823,Z7154,Z1823,Z1823⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z587 76),(R Z5343 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1322,(R Z6554 u28 28),Z1322,Z1322⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z7450 u28 28),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z779 u12 12),(R Z5526 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u126 Z1545 126),Z6859,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7729,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4485 u48 48) u100 100) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1007 84),(R Z5693 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1712,Z6981,Z1712,Z1712⟩,⟨(R Z2692 u20 20),(R Z7849 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z440,(R (R Z5039 u48 48) u112 112),Z440,Z440⟩,⟨(R u71 Z1174 71),Z5974,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 Z1899 101),(R Z7254 u28 28),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z624,(R (R Z5398 u48 48) u112 112),Z624,Z624⟩,⟨Z1369,(R Z6710 u116 116),Z1369,Z1369⟩,⟨(R u121 Z2128 121),Z7508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z828 1),(R (R Z5569 u48 48) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1582,Z6885,Z1582,Z1582⟩,⟨(R u121 Z2548 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4655 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5741,Z1051,Z1051⟩,⟨Z1755,Z7009,Z1755,Z1755⟩,Z2858⟩,⟨⟨(R u76 Z479 76),Z5233,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1219 84),Z6074,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u101 Z1954 101),Z7298,(R u101 Z1954 101),(R u101 Z1954 101)⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z651 u69 69),Z5429,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1391,(R Z6746 u116 116),Z1391,Z1391⟩,⟨Z2186,(R Z7589 u28 28),Z2186,Z2186⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4259,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5633 u48 48) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6908,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R Z7774 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4930 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5777,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1782,(R Z7072 u28 28),Z1782,Z1782⟩,Z2924⟩,⟨⟨(R u76 Z525 76),Z5290,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1248 57),Z6434,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),(R Z7390 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z696,(R Z5452 u100 100),Z696,Z696⟩,⟨(R u84 Z1435 84),Z6788,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7616 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z5506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1496 u125 125),(R Z6845 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z270,(R Z4387 u107 107),Z270,Z270⟩,⟨(R u84 Z945 84),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1658,Z6959,Z1658,Z1658⟩,⟨Z2667,(R Z7813 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z396 1),(R Z4997 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),Z5835,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1827,(R Z7170 u116 116),Z1827,Z1827⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z591 76),(R Z5355 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1337,Z6586,Z1337,Z1337⟩,⟨(R (R Z2081 u100 100) u112 112),Z7454,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R (R Z5535 u48 48) u112 112),Z787,Z787⟩,⟨Z1554,Z6864,Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7737 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4561 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1017 84),(R Z5700 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1720,(R Z6993 u28 28),Z1720,Z1720⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z460,Z5054,Z460,Z460⟩,⟨Z1196,Z6002,Z1196,Z1196⟩,⟨(R u117 (R u101 Z1905 101) 117),Z7261,(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,(R u57 Z3033 57)⟩,⟨⟨Z629,Z5405,Z629,Z629⟩,⟨Z1374,(R Z6721 u28 28),Z1374,Z1374⟩,⟨Z2145,(R Z7526 u28 28),Z2145,Z2145⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R Z5588 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,⟨Z2564,(R (R Z7761 u28 28) u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4665 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1759 u100 100),(R Z7020 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2878⟩,⟨⟨Z483,(R (R Z5249 u100 100) u107 107),Z483,Z483⟩,⟨Z1223,Z6126,Z1223,Z1223⟩,⟨Z1963,(R Z7322 u28 28),Z1963,Z1963⟩,(R Z3123 u116 116)⟩,⟨⟨Z657,(R Z5434 u107 107),Z657,Z657⟩,⟨(R u84 Z1422 84),Z6759,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2194,(R Z7594 u28 28),Z2194,Z2194⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4267 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z901 84),Z5641,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1638,(R Z6922 u28 28),Z1638,Z1638⟩,⟨Z2626,Z7779,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z344 7),Z4950,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1107,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1107,Z1107⟩,⟨Z1790,(R Z7097 u28 28),Z1790,Z1790⟩,(R Z2928 u118 118)⟩,⟨⟨(R u76 Z574 76),Z5301,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1271 121),Z6478,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u71 Z2019 71) 101),(R Z7413 u28 28),(R u101 (R u71 Z2019 71) 101),(R u101 (R u71 Z2019 71) 101)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z702,(R (R Z5466 u48 48) u112 112),Z702,Z702⟩,⟨(R u76 Z1439 76),(R Z6804 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2284 76),(R Z7628 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z5512 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1530 126),Z6849,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2396 u112 112),(R Z7703 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z289,(R Z4434 u107 107),Z289,Z289⟩,⟨(R u84 Z952 84),(R (R Z5678 u100 100) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6969 u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2672,(R Z7828 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R (R Z5844 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1831,Z7195,Z1831,Z1831⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z595 76),(R (R Z5366 u48 48) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1341,(R Z6622 u116 116),Z1341,Z1341⟩,⟨(R u57 Z2089 57),(R Z7466 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,Z5549,Z798,Z798⟩,⟨Z1559,Z6874,Z1559,Z1559⟩,⟨(R u57 Z2521 57),(R Z7743 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5715,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1729,(R (R Z6999 u28 28) u116 116),Z1729,Z1729⟩,(R u63 Z2833 63)⟩,⟨⟨(R u76 Z467 76),Z5206,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1205 u20 20),Z6026,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u101 (R Z1919 u69 69) 101),Z7274,(R u101 (R Z1919 u69 69) 101),(R u101 (R Z1919 u69 69) 101)⟩,(R u121 Z3059 121)⟩,⟨⟨Z637,Z5415,Z637,Z637⟩,⟨Z1378,(R Z6729 u116 116),Z1378,Z1378⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7531,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z5598,Z859,Z859⟩,⟨(R Z1603 u127 127),Z6893,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7765 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),Z4683,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5765,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1763,Z7031,Z1763,Z1763⟩,Z2897⟩,⟨⟨Z491,(R (R Z5261 u48 48) u112 112),Z491,Z491⟩,⟨(R u84 Z1227 84),Z6334,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1984 7),(R Z7357 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3205 126)⟩,⟨⟨Z681,Z5441,Z681,Z681⟩,⟨Z1427,Z6764,Z1427,Z1427⟩,⟨Z2207,Z7598,Z2207,Z2207⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4303,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z905 84),(R Z5655 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1642,Z6929,Z1642,Z1642⟩,⟨(R Z2635 u179 179),Z7788,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z364 71),Z4960,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1814 u100 100),(R Z7132 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z579 76),Z5319,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),Z6514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R Z7432 u116 116),Z2030,Z2030⟩,Z3321⟩,⟨⟨(R u7 Z707 7),(R Z5479 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6813,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7636,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z754,Z5519,Z754,Z754⟩,⟨(R u126 Z1539 126),(R Z6854 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2415 63),Z7723,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z293,Z4450,Z293,Z293⟩,⟨(R u84 Z999 84),(R (R (R Z5687 u48 48) u100 100) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1700 65),Z6975,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z7843,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z428 65),Z5031,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5855,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1835,(R Z7249 u28 28),Z1835,Z1835⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z599,(R Z5388 u107 107),Z599,Z599⟩,⟨(R (R Z1363 u28 28) u155 155),Z6650,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2115 121),(R Z7481 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R (R Z5559 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u63 Z1566 63),(R Z6879 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2541 121),(R Z7747 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4649 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R (R Z5732 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1738,Z7004,Z1738,Z1738⟩,(R Z2848 u53 53)⟩,⟨⟨Z473,(R (R Z5215 u48 48) u112 112),Z473,Z473⟩,⟨Z1212,Z6046,Z1212,Z1212⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R Z7288 u116 116),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z646 u69 69),(R Z5422 u107 107),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1387,Z6740,Z1387,Z1387⟩,⟨Z2173,(R Z7559 u116 116),Z2173,Z2173⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,(R Z5620 u107 107),Z884,Z884⟩,⟨Z1614,Z6898,Z1614,Z1614⟩,⟨(R Z2611 u118 118),Z7769,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z336 7),Z4921,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R (R Z5771 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1768,(R Z7058 u28 28),Z1768,Z1768⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z518 u12 12),Z5275,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1239 57),Z6386,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),Z7366,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z687,(R (R (R Z5447 u48 48) u100 100) u112 112),Z687,Z687⟩,⟨(R u84 Z1431 84),(R Z6777 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2244,(R Z7610 u116 116),Z2244,Z2244⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,(R Z5660 u100 100),Z915,Z915⟩,⟨Z1649,Z6937,Z1649,Z1649⟩,⟨Z2658,(R Z7794 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z368 71),Z4983,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),(R Z5814 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1819,Z7142,Z1819,Z1819⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u76 Z583 76),Z5332,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6534 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2053,(R Z7445 u28 28),Z2053,Z2053⟩,Z3326⟩,⟨⟨(R u7 Z716 7),Z5486,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1475,(R Z6829 u28 28),Z1475,Z1475⟩,⟨(R u101 Z2330 101),(R Z7658 u116 116),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z5496,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,(R Z6841 u28 28),Z1487,Z1487⟩,⟨(R Z2344 u125 125),(R Z7692 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z267,Z4350,Z267,Z267⟩,⟨(R Z941 u20 20),(R Z5667 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1655,(R Z6949 u28 28),Z1655,Z1655⟩,⟨(R Z2663 u116 116),Z7808,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4993 u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5823,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1824,Z7155,Z1824,Z1824⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z588 76),(R (R Z5345 u48 48) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1325,(R Z6558 u28 28),Z1325,Z1325⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z7451 u28 28) u116 116),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5529 u100 100),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u126 Z1546 126),Z6860,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7733 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4486 u48 48) u100 100) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1008 84),(R Z5695 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1713,(R Z6982 u28 28),Z1713,Z1713⟩,⟨(R u117 (R u101 Z2757 101) 117),(R Z7851 u116 116),(R u117 (R u101 Z2757 101) 117),(R u117 (R u101 Z2757 101) 117)⟩⟩,⟨⟨Z446,(R (R Z5040 u48 48) u112 112),Z446,Z446⟩,⟨(R u71 Z1175 71),Z5986,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 (R u101 Z1900 101) 117),(R (R Z7255 u28 28) u116 116),(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z625,(R (R Z5400 u48 48) u112 112),Z625,Z625⟩,⟨Z1370,Z6713,Z1370,Z1370⟩,⟨(R Z2131 u107 107),(R Z7512 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R (R Z5570 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1584,Z6886,Z1584,Z1584⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7753 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4661 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1053 117),Z5744,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1756,Z7017,Z1756,Z1756⟩,(R u117 Z2863 117)⟩,⟨⟨(R u76 Z480 76),(R Z5235 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1220 84),Z6082,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u101 Z1955 101),Z7299,(R u101 Z1955 101),(R u101 Z1955 101)⟩,(R Z3119 u116 116)⟩,⟨⟨Z652,(R Z5431 u100 100),Z652,Z652⟩,⟨Z1392,(R Z6754 u28 28),Z1392,Z1392⟩,⟨Z2187,(R Z7590 u28 28),Z2187,Z2187⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4263,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5635 u48 48) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1633,(R Z6915 u116 116),Z1633,Z1633⟩,⟨Z2620,Z7775,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z4935,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1787,Z7073,Z1787,Z1787⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨Z531,(R (R Z5292 u48 48) u112 112),Z531,Z531⟩,⟨(R u121 Z1265 121),Z6446,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),Z7392,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3301 126)⟩,⟨⟨Z699,Z5454,Z699,Z699⟩,⟨(R u76 Z1436 76),(R Z6791 u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2266 u12 12),Z7624,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z5509 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1497 u125 125),(R (R Z6846 u28 28) u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2391 126),(R Z7696 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z285,Z4399,Z285,Z285⟩,⟨(R u84 Z947 84),(R (R Z5674 u100 100) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1659,(R Z6961 u28 28),Z1659,Z1659⟩,⟨Z2668,Z7823,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5005 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R (R Z5838 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1828,Z7176,Z1828,Z1828⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5356 u48 48) u100 100) u112 112),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1338,Z6602,Z1338,Z1338⟩,⟨(R (R Z2082 u100 100) u112 112),Z7457,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3373⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3800,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z790 76),Z5540,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1555,Z6865,Z1555,Z1555⟩,⟨Z2507,(R Z7738 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4562 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5705 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1723,(R Z6994 u28 28),Z1723,Z1723⟩,Z2825⟩,⟨⟨(R Z461 u12 12),(R Z5196 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1197,Z6010,Z1197,Z1197⟩,⟨(R u117 (R u101 Z1909 101) 117),Z7262,(R u117 (R u101 Z1909 101) 117),(R u117 (R u101 Z1909 101) 117)⟩,(R u57 Z3034 57)⟩,⟨⟨Z631,Z5406,Z631,Z631⟩,⟨Z1375,Z6723,Z1375,Z1375⟩,⟨Z2151,(R Z7528 u28 28),Z2151,Z2151⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4095 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z5589 u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,Z6890,Z1600,Z1600⟩,⟨Z2576,(R Z7762 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4666 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1062 117),(R Z5759 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1760 u100 100),Z7021,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2884⟩,⟨⟨Z484,(R Z5250 u100 100),Z484,Z484⟩,⟨Z1224,Z6154,Z1224,Z1224⟩,⟨Z1965,Z7335,Z1965,Z1965⟩,(R u126 Z3200 126)⟩,⟨⟨Z663,(R (R Z5436 u48 48) u112 112),Z663,Z663⟩,⟨(R u76 Z1423 76),Z6760,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2196,(R (R Z7595 u28 28) u116 116),Z2196,Z2196⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4285 u48 48) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z902 84),Z5644,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1639,Z6923,Z1639,Z1639⟩,⟨Z2630,(R Z7780 u116 116),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z361 71),Z4952,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,(R Z5793 u107 107),Z1108,Z1108⟩,⟨Z1791,(R Z7128 u28 28),Z1791,Z1791⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨(R u76 Z576 76),Z5305,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1274 121),(R Z6486 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),Z7416,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317⟩,⟨⟨Z703,(R (R (R Z5474 u48 48) u107 107) u112 112),Z703,Z703⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6808 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7630 u116 116),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R (R Z5514 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1533 126),Z6851,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,Z7713,Z2401,Z2401⟩⟩,⟨⟨Z290,(R Z4435 u107 107),Z290,Z290⟩,⟨Z969,(R (R (R Z5680 u48 48) u100 100) u112 112),Z969,Z969⟩,⟨(R u65 Z1694 65),Z6970,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z7829,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5845 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1832,(R Z7200 u116 116),Z1832,Z1832⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z596 76),Z5371,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1355,Z6634,Z1355,Z1355⟩,⟨(R u57 Z2095 57),Z7469,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z801 76),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u63 Z1560 63),Z6875,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2522 57),(R Z7744 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4599 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5718 u48 48) u107 107) u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1732,(R Z7000 u28 28),Z1732,Z1732⟩,(R u63 Z2834 63)⟩,⟨⟨(R u76 Z469 76),Z5208,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1206,Z6030,Z1206,Z1206⟩,⟨Z1924,(R Z7276 u116 116),Z1924,Z1924⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z638,(R Z5419 u100 100),Z638,Z638⟩,⟨Z1384,Z6732,Z1384,Z1384⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7534,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4191,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R (R Z5610 u48 48) u112 112),Z864,Z864⟩,⟨(R Z1604 u127 127),Z6894,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7766 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4686,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,Z5766,Z1076,Z1076⟩,⟨(R Z1764 u100 100),(R Z7034 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z512,Z5266,Z512,Z512⟩,⟨Z1228,Z6354,Z1228,Z1228⟩,⟨(R u7 Z1986 7),(R Z7359 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z682,(R Z5443 u100 100),Z682,Z682⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6769 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2209,(R Z7603 u116 116),Z2209,Z2209⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4306,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z906 84),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1643,Z6931,Z1643,Z1643⟩,⟨Z2652,(R Z7789 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z365 71),Z4966,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5799 u48 48) u107 107) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7134 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z580 76),(R (R Z5320 u48 48) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1280 121),Z6518,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,Z7437,Z2033,Z2033⟩,Z3322⟩,⟨⟨(R u7 Z710 7),(R (R Z5481 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6814,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),Z7639,(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R Z5521 u100 100),Z758,Z758⟩,⟨(R u126 Z1541 126),Z6855,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2418 63),(R Z7725 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R Z294 u69 69),Z4459,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1001 84),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1701 65),Z6978,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2683,(R Z7844 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z430 65),Z5034,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5860,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1836,(R Z7250 u28 28),Z1836,Z1836⟩,(R u57 Z3020 57)⟩,⟨⟨Z609,(R (R Z5390 u48 48) u112 112),Z609,Z609⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6682 u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2117 121),Z7483,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z5561,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1574,(R Z6881 u116 116),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z7749 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4650 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1046 u53 53),(R (R Z5736 u48 48) u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1743,Z7005,Z1743,Z1743⟩,(R u117 Z2852 117)⟩,⟨⟨Z476,Z5220,Z476,Z476⟩,⟨(R u84 Z1213 84),Z6054,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7289,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z647 u69 69),(R (R Z5424 u48 48) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1388,Z6741,Z1388,Z1388⟩,⟨Z2177,(R Z7568 u28 28),Z2177,Z2177⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R Z5623 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6899 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7771,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4924,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R (R Z5772 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1770,Z7059,Z1770,Z1770⟩,Z2912⟩,⟨⟨Z519,(R (R (R Z5278 u48 48) u107 107) u112 112),Z519,Z519⟩,⟨(R u57 Z1242 57),(R Z6394 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),Z7367,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z692,(R Z5448 u100 100),Z692,Z692⟩,⟨(R u76 Z1432 76),(R Z6783 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2245,Z7613,Z2245,Z2245⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z5661 u100 100),Z917,Z917⟩,⟨Z1650,Z6938,Z1650,Z1650⟩,⟨Z2659,(R Z7796 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4984 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R (R Z5817 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1820,Z7145,Z1820,Z1820⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z584 76),(R (R Z5333 u48 48) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6538 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2055 u48 48),(R Z7446 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3327⟩,⟨⟨(R u7 Z719 7),(R (R Z5488 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1476,Z6831,Z1476,Z1476⟩,⟨(R u101 Z2332 101),Z7668,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z5497,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,(R Z6843 u28 28),Z1490,Z1490⟩,⟨(R u126 Z2380 126),(R Z7693 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z268,Z4359,Z268,Z268⟩,⟨(R Z942 u20 20),(R Z5669 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1656,Z6954,Z1656,Z1656⟩,⟨(R Z2664 u116 116),(R Z7810 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5825,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1825,(R Z7156 u116 116),Z1825,Z1825⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z589 76),Z5350,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1331,(R (R Z6562 u28 28) u116 116),Z1331,Z1331⟩,⟨(R Z2079 u100 100),(R Z7452 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z5530 u100 100),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1547,(R Z6861 u116 116),Z1547,Z1547⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7734 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4518 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1010 84),(R Z5696 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1715,Z6988,Z1715,Z1715⟩,⟨(R u117 (R u101 Z2761 101) 117),(R Z7852 u116 116),(R u117 (R u101 Z2761 101) 117),(R u117 (R u101 Z2761 101) 117)⟩⟩,⟨⟨Z450,Z5045,Z450,Z450⟩,⟨Z1182,(R Z5990 u28 28),Z1182,Z1182⟩,⟨(R u101 Z1902 101),(R Z7256 u28 28),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z626,(R (R Z5401 u48 48) u112 112),Z626,Z626⟩,⟨Z1372,Z6715,Z1372,Z1372⟩,⟨Z2136,Z7518,Z2136,Z2136⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z5575,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1585,Z6887,Z1585,Z1585⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7759 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4662 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,Z5745,Z1054,Z1054⟩,⟨Z1757,Z7018,Z1757,Z1757⟩,(R u117 Z2864 117)⟩,⟨⟨(R u76 Z481 76),Z5245,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1221 84),(R Z6094 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u101 Z1957 101),Z7300,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3120⟩,⟨⟨Z653,Z5432,Z653,Z653⟩,⟨Z1393,Z6756,Z1393,Z1393⟩,⟨Z2188,(R Z7592 u28 28),Z2188,Z2188⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4265 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R (R Z5636 u48 48) u112 112),Z897,Z897⟩,⟨Z1635,Z6916,Z1635,Z1635⟩,⟨Z2621,Z7777,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z342 7),(R Z4940 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5781,Z1103,Z1103⟩,⟨Z1788,Z7074,Z1788,Z1788⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R Z545 u107 107),(R (R Z5296 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1268 121),Z6450,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u71 Z2016 71) 101),Z7404,(R u101 (R u71 Z2016 71) 101),(R u101 (R u71 Z2016 71) 101)⟩,(R u126 Z3303 126)⟩,⟨⟨Z700,(R (R Z5457 u48 48) u112 112),Z700,Z700⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6798,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7625 u116 116),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z5510,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1498 u125 125),(R Z6847 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2393 126),Z7698,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z287,(R Z4422 u100 100),Z287,Z287⟩,⟨(R u84 Z948 84),(R (R Z5675 u100 100) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1663 1),Z6964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z7825 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),Z5010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R Z5840 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1829,(R Z7178 u28 28),Z1829,Z1829⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z593 76),(R Z5358 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1339,Z6610,Z1339,Z1339⟩,⟨Z2083,(R Z7459 u116 116),Z2083,Z2083⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R u76 Z795 76),(R (R Z5544 u48 48) u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u63 Z1557 63),Z6866,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4563 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5709,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1724,(R Z6996 u28 28),Z1724,Z1724⟩,(R u63 Z2830 63)⟩,⟨⟨(R Z462 u12 12),Z5200,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1202,Z6014,Z1202,Z1202⟩,⟨(R u117 (R u101 Z1911 101) 117),(R Z7270 u116 116),(R u117 (R u101 Z1911 101) 117),(R u117 (R u101 Z1911 101) 117)⟩,(R u121 Z3046 121)⟩,⟨⟨Z632,Z5409,Z632,Z632⟩,⟨Z1376,Z6726,Z1376,Z1376⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7529 u28 28) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1601 u127 127),(R Z6891 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7763 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4667 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1064 117),(R (R Z5761 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1761 u100 100),Z7028,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2885⟩,⟨⟨Z485,(R (R (R Z5251 u48 48) u100 100) u112 112),Z485,Z485⟩,⟨(R u84 Z1225 84),Z6218,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1976 u118 118),(R Z7343 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5437,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z6761,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2198,(R Z7596 u28 28),Z2198,Z2198⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4287 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z903 84),Z5650,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1640,Z6924,Z1640,Z1640⟩,⟨Z2632,Z7781,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z4953,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1113,(R Z5794 u107 107),Z1113,Z1113⟩,⟨Z1803,(R Z7129 u28 28),Z1803,Z1803⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z577 76),Z5310,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1276 121),(R Z6494 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),(R Z7421 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318⟩,⟨⟨Z704,(R Z5475 u107 107),Z704,Z704⟩,⟨Z1447,Z6810,Z1447,Z1447⟩,⟨Z2295,Z7631,Z2295,Z2295⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z5515,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1535 126),Z6852,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,Z7714,Z2412,Z2412⟩⟩,⟨⟨Z291,Z4439,Z291,Z291⟩,⟨(R u84 Z997 84),(R Z5681 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1695 65),(R Z6972 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2677,(R Z7830 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z424 65),(R Z5027 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R (R Z5850 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1833,(R Z7217 u28 28),Z1833,Z1833⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z597 76),(R (R Z5375 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1358,Z6638,Z1358,Z1358⟩,⟨(R u57 Z2100 57),Z7470,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z808 u112 112),(R Z5554 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u63 Z1562 63),(R Z6876 u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),(R Z7745 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4602 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1023,(R Z5723 u107 107),Z1023,Z1023⟩,⟨Z1734,Z7001,Z1734,Z1734⟩,(R u63 Z2842 63)⟩,⟨⟨(R u76 Z470 76),Z5209,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1207 u20 20),Z6038,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1937,Z7277,Z1937,Z1937⟩,Z3071⟩,⟨⟨Z641,Z5420,Z641,Z641⟩,⟨Z1385,Z6733,Z1385,Z1385⟩,⟨Z2164,Z7536,Z2164,Z2164⟩,Z3428⟩⟩,⟨⟨⟨Z88,(R Z4205 u100 100),Z88,Z88⟩,⟨Z873,Z5615,Z873,Z873⟩,⟨(R Z1605 u127 127),Z6896,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7767 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨Z1077,(R (R Z5768 u48 48) u112 112),Z1077,Z1077⟩,⟨Z1765,Z7035,Z1765,Z1765⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z514 u12 12),Z5269,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1232,Z6358,Z1232,Z1232⟩,⟨(R u7 Z1987 7),(R Z7361 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3209 126)⟩,⟨⟨Z683,(R Z5444 u100 100),Z683,Z683⟩,⟨(R u84 Z1429 84),Z6772,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2210 u171 171),Z7604,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3501⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4315,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z909,(R Z5657 u100 100),Z909,Z909⟩,⟨Z1644,Z6935,Z1644,Z1644⟩,⟨Z2655,Z7791,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4972 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5800 u48 48) u107 107) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7135 u28 28) u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z581 76),Z5325,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1288,(R Z6526 u116 116),Z1288,Z1288⟩,⟨Z2042,(R Z7442 u116 116),Z2042,Z2042⟩,Z3323⟩,⟨⟨(R u7 Z713 7),Z5482,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6816 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2321 u37 37) u61 61) u173 173),(R Z7649 u28 28),(R (R (R Z2321 u37 37) u61 61) u173 173),(R (R (R Z2321 u37 37) u61 61) u173 173)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z761,(R (R Z5523 u100 100) u107 107),Z761,Z761⟩,⟨(R u126 Z1542 126),Z6856,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2423 u48 48),Z7727,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4474 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1002 84),(R (R (R Z5690 u48 48) u100 100) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6979,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2689 u20 20),Z7845,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5036 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1837,(R Z7252 u28 28),Z1837,Z1837⟩,(R u57 Z3021 57)⟩,⟨⟨Z620,Z5394,Z620,Z620⟩,⟨(R (R Z1366 u28 28) u155 155),Z6686,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u121 Z2119 121),(R Z7491 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R (R Z5566 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,(R Z6883 u116 116),Z1580,Z1580⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7750 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4651 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1047 u53 53),Z5738,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1744,Z7006,Z1744,Z1744⟩,(R u117 Z2854 117)⟩,⟨⟨(R u76 Z477 76),Z5222,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1215 84),Z6058,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u101 Z1951 101),Z7295,(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z649 u69 69),Z5425,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1389,Z6743,Z1389,Z1389⟩,⟨Z2183,(R Z7578 u28 28),Z2183,Z2183⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4254,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5625 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6900,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z7772,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),(R Z4925 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5774,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1773,Z7060,Z1773,Z1773⟩,Z2913⟩,⟨⟨(R u76 Z520 76),(R Z5283 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1244 57),(R Z6410 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u101 (R u71 Z2007 71) 101),Z7378,(R u101 (R u71 Z2007 71) 101),(R u101 (R u71 Z2007 71) 101)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z693,(R Z5449 u100 100),Z693,Z693⟩,⟨Z1433,Z6785,Z1433,Z1433⟩,⟨Z2250,Z7614,Z2250,Z2250⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4342 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,(R (R Z5663 u100 100) u107 107),Z928,Z928⟩,⟨Z1652,Z6939,Z1652,Z1652⟩,⟨(R Z2660 u116 116),Z7798,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4989,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R (R Z5818 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1821,(R Z7150 u116 116),Z1821,Z1821⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z585 76),Z5338,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6542 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,(R Z7448 u28 28),Z2059,Z2059⟩,Z3351⟩,⟨⟨(R u7 Z720 7),(R (R Z5489 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1479,Z6834,Z1479,Z1479⟩,⟨Z2334,(R Z7671 u116 116),Z2334,Z2334⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31684 ok31684)
