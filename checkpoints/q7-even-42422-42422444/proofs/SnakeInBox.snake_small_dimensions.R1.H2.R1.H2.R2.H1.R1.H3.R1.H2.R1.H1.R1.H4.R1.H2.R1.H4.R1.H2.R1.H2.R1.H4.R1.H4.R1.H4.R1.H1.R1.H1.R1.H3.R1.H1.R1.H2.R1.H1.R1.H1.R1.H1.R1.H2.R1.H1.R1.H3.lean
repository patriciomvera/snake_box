import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s17153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 134701986119728) (lf 90117) (lf 90117)) (lf 12819243183) (lf 7986667575) (lf 12483231802)) (node (node (lf 112711552966797) (lf 1071933684510261260) (lf 112711552966797) (lf 112711552966797)) (lf 32439015923739) (lf 3211569) (lf 983152)) (node (lf 12349284502) (lf 1053962173263995018) (lf 12483354682) (lf 138000520839188)) (node (lf 11611185285) (lf 15034212510) (lf 7822230220953321111580) (lf 134703730999328))) (node (node (node (lf 1204363) (lf 138002266783818) (lf 1204363) (lf 1204363)) (lf 12953460909) (lf 3195139) (lf 13691191372)) (node (node (lf 783713206245867654) (lf 93461307195412) (lf 783713206245867654) (lf 783713206245867654)) (lf 96111964126363120197550110) (lf 3293515) (lf 138000520839176)) (node (lf 8043618172539877081226) (lf 1843345) (lf 119856096542810) (lf 1130493676490096662)) (node (lf 12416589989) (lf 1925227) (lf 954857684774584364) (lf 134701180813348))) (node (node (node (lf 11074117765) (lf 16442392644) (lf 11074117765) (lf 11074117765)) (lf 3557064724) (lf 3293453) (lf 1053958869091172436)) (node (node (lf 1812127763) (lf 828753601907441700) (lf 1812127763) (lf 1812127763)) (lf 35738289045536) (lf 774704907143184412) (lf 1130485979237498892)) (node (lf 4228112411) (lf 52232641372183) (lf 774702706844860440) (lf 1103472078994309146)) (node (lf 8633859947400709554314) (lf 62129856929871) (lf 954862085102796852) (lf 1130507971215212582))) (node (node (node (lf 614411) (lf 76967156219912) (lf 614411) (lf 614411)) (lf 105015642742935) (lf 3211553) (lf 15704342614)) (node (lf 711652314142883974) (lf 11953940565910645915652) (lf 819754097556504628) (lf 137998105100300)) (node (lf 87046201075363972919787536) (lf 52232909840411) (lf 83569595301912) (lf 1130534358689366042)) (node (lf 1062946280693907596) (lf 2023669) (lf 12214648886) (lf 1130507971483648042)))) (node (node (node (node (lf 286731) (lf 1130514568956166192) (lf 286731) (lf 286731)) (lf 16040452267) (lf 991320) (lf 105561170034752)) (node (node (lf 7527046286980976582794) (lf 6272586616372495335436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 105015911211163) (lf 3244351) (lf 16844488712)) (node (lf 50031738724379) (lf 42336231399437) (lf 116557561380948) (lf 138001460477972)) (node (lf 10846928735012479320070) (lf 17181712606) (lf 100066027552796) (lf 138003608223776))) (node (node (node (lf 1597603) (lf 134706147819630) (lf 1597603) (lf 1597603)) (lf 3959873587) (lf 3293443) (lf 1053958868151484500)) (node (node (lf 3288473613) (lf 104465953177620) (lf 3288473613) (lf 3288473613)) (lf 105015911309487) (lf 3318163) (lf 138001460477960)) (node (lf 15944730714125) (lf 6107619411) (lf 128649974824971) (lf 1130500273559961622)) (node (lf 101166882275492) (lf 60480320978986) (lf 11543429164) (lf 1130514568150859812))) (node (node (node (lf 581639) (lf 138002265882694) (lf 581639) (lf 581639)) (lf 134152768102564) (lf 3260687) (lf 14630469718)) (node (node (lf 46731190542357) (lf 855785095410728998) (lf 46731190542357) (lf 46731190542357)) (lf 140750441922744) (lf 85771235917852) (lf 137998104789004)) (node (lf 10671579287) (lf 48934106603545) (lf 100065759117336) (lf 1130496975293464602)) (node (lf 1417261) (lf 110620845065368920025317422) (lf 12080300084) (lf 137999849930790))) (node (node (node (lf 1663115) (lf 12348751880) (lf 1663115) (lf 1663115)) (lf 9076653868811560468630) (lf 3195173) (lf 14630568026)) (node (lf 1253401) (lf 12027736550504384708614) (lf 864791188308672523) (lf 1130525561656688652)) (node (lf 2886000675) (lf 122610245001371) (lf 981868289704280088) (lf 137999849668640)) (node (lf 3288719403) (lf 2007219) (lf 8043645209526441345082) (lf 138000118366250)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103512762401538096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8781505959783715651750) (lf 2105595) (lf 12885721152)) (node (node (lf 1187979) (lf 828753600296828940) (lf 1187979) (lf 1187979)) (lf 1126002723126591642) (lf 3195205) (lf 16441933832)) (node (lf 85232590957989897477251082) (lf 5302214727) (lf 123154631229526) (lf 134703730999316)) (node (lf 12282355879) (lf 15772442819) (lf 954848889621086236) (lf 1130494776941264932))) (node (node (node (lf 1409359877) (lf 138001460543550) (lf 1409359877) (lf 1409359877)) (lf 12148170915) (lf 3211529) (lf 1008922871475208276)) (node (node (lf 11879456909) (lf 855785094336987158) (lf 11879456909) (lf 11879456909)) (lf 864796144299327646) (lf 3187075) (lf 16844898312)) (node (lf 10537353356) (lf 48933972254741) (lf 128652189565034) (lf 1130507970141470742)) (node (lf 58827831894059) (lf 9224444023324234301610) (lf 11543560236) (lf 1103512761596231716))) (node (node (node (lf 9739988966106397196292) (lf 134706147213382) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 30239992635415) (lf 3162391) (lf 123153356161110)) (node (node (lf 1237015) (lf 101166210547750) (lf 1237015) (lf 1237015)) (lf 4765294659) (lf 819749699509993516) (lf 1103475376589717516)) (node (lf 14966579351) (lf 66526963769429) (lf 864774699392434200) (lf 134700509724698)) (node (lf 26941055082509) (lf 1958062) (lf 12080578612) (lf 137999850078246))) (node (node (node (lf 80999653353768227677749252) (lf 738667307118788620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12416639129) (lf 3227943) (lf 123153356193888)) (node (lf 18143619768329) (lf 58829979639883) (lf 981884783653765174) (lf 137999044263956)) (node (lf 11476983971) (lf 1126020317460381850) (lf 83570937610264) (lf 16443179040)) (node (lf 3154468903) (lf 1728691) (lf 8634058113476532584506) (lf 1103503965905731626)))) (node (node (node (node (lf 1597573) (lf 16443179076) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 140754267570412) (lf 12885819456)) (node (node (lf 1433739) (lf 738675003700232212) (lf 1433739) (lf 1433739)) (lf 35738356244511) (lf 3293511) (lf 134701314785288)) (node (lf 6862900449933387776138) (lf 7449731143) (lf 1138774) (lf 138004682096660)) (node (lf 1368229) (lf 6778552356) (lf 85769960947740) (lf 1130500274499485732))) (node (node (node (lf 2483134469) (lf 1130525565012131902) (lf 2483134469) (lf 2483134469)) (lf 12550824083) (lf 3178765) (lf 123159530176596)) (node (node (lf 1543675923) (lf 792718200034033690) (lf 1543675923) (lf 1543675923)) (lf 1581121) (lf 810731505138958360) (lf 16845045768)) (node (lf 2214846487) (lf 52232775721031) (lf 702645112806801432) (lf 1130525562327777302)) (node (lf 129205167038635) (lf 15906480301) (lf 7822338320538517733428) (lf 1130500274633703462))) (node (node (node (lf 1138699) (lf 1130534361910591562) (lf 1138699) (lf 1138699)) (lf 105015777091751) (lf 3162395) (lf 128649974825046)) (node (node (lf 84023517546408279848181766) (lf 8781505959779352690736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 124258908455107) (lf 1053936880133685292) (lf 138001058463756)) (node (lf 53330676293661) (lf 12691792317210438565912) (lf 954846690732048408) (lf 1103492969715548186)) (node (lf 95119232770189) (lf 925744) (lf 112162400469046) (lf 1130534359494672422))) (node (node (node (lf 95117487743109) (lf 101164465160204) (lf 95117487743109) (lf 95117487743109)) (lf 12953526425) (lf 3195179) (lf 983140)) (node (lf 48929945329673) (lf 129206375243971) (lf 12214255627) (lf 137999715434516)) (node (lf 10773132750418740527108) (lf 12913148743045081579550) (lf 774704904660156444) (lf 16442228768)) (node (lf 7449468967) (lf 8121147495) (lf 12483084346) (lf 134702523875376))))) (node (node (node (node (node (lf 155653) (lf 138000521003056) (lf 155653) (lf 155653)) (lf 16040468655) (lf 8121139288) (lf 954868679890862144)) (node (node (lf 6346382602072256233604) (lf 5682272791614206427148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 34088820293674) (lf 3244337) (lf 134699569741832)) (node (lf 1507481) (lf 8634058123378647646346) (lf 12483387450) (lf 16443179028)) (node (lf 12148056197) (lf 14967062686) (lf 810733701679185948) (lf 138002265882656))) (node (node (node (lf 1335435) (lf 16443179096) (lf 1335435) (lf 1335435)) (lf 106114751766673) (lf 3219847) (lf 1008922871206690900)) (node (node (lf 1187857) (lf 12348293140) (lf 1187857) (lf 1187857)) (lf 11732417495893935505438) (lf 3277145) (lf 16443179016)) (node (lf 1286173) (lf 15034056848) (lf 14630838362) (lf 1130494776001740822)) (node (lf 1450149) (lf 61030076801099) (lf 8265096202707324796972) (lf 134701180829732))) (node (node (node (lf 73735) (lf 134706147213380) (lf 73735) (lf 73735)) (lf 1098979476296319140) (lf 3162383) (lf 128657088397396)) (node (node (lf 10403111059) (lf 8781505953182282924068) (lf 10403111059) (lf 10403111059)) (lf 4362469408) (lf 810733704162213916) (lf 1103466580496564236)) (node (lf 6375596059) (lf 4353854988144777773078) (lf 94568200896536) (lf 1130493676758532122)) (node (lf 8633913991695816810634) (lf 62129856929839) (lf 116560312827956) (lf 134701315031078))) (node (node (node (lf 1155211) (lf 101165136265224) (lf 1155211) (lf 1155211)) (lf 9076653869361651925158) (lf 3244321) (lf 8053981270)) (node (lf 819738705199775878) (lf 56630687948871) (lf 837768496066019380) (lf 1130514566540247052)) (node (lf 1335331) (lf 50033349713947) (lf 83569729519640) (lf 134701180551200)) (node (lf 1062944631225090188) (lf 2056437) (lf 128655075131446) (lf 134701583466538)))) (node (node (node (node (lf 286739) (lf 134701986283568) (lf 286739) (lf 286739)) (lf 12819226791) (lf 2056427) (lf 8634058116775067467840)) (node (node (lf 385041) (lf 828747003226963980) (lf 385041) (lf 385041)) (lf 1126004372998078634) (lf 3277119) (lf 137998775795720)) (node (lf 50031738740763) (lf 5167939596) (lf 1008922874092453972) (lf 16442228756)) (node (lf 10847144907794593103878) (lf 6913040483) (lf 102265050841116) (lf 134706147213344))) (node (node (node (lf 7158066364012550996100) (lf 138004682702958) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3959840803) (lf 3318163) (lf 116555749441620)) (node (node (lf 2214731785) (lf 828747003898052630) (lf 2214731785) (lf 2214731785)) (lf 105015911309471) (lf 3244399) (lf 16442228744)) (node (lf 18143888187405) (lf 14698586323) (lf 9060679782) (lf 134702523662358)) (node (lf 1400875) (lf 131407411765419) (lf 8634058105779951190060) (lf 134701180977188))) (node (node (node (lf 1237127) (lf 16442392646) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 3293455) (lf 123152013983830)) (node (node (lf 46732801155093) (lf 101166210383910) (lf 46732801155093) (lf 46732801155093)) (lf 140750441922736) (lf 85771236081692) (lf 1103472078054785036)) (node (lf 12819095707) (lf 66526963769431) (lf 837753101628162072) (lf 1130500273828397082)) (node (lf 26941055131685) (lf 1958122) (lf 1008905280631341108) (lf 1103492970520854566))) (node (node (node (lf 1155085) (lf 1071961172301299720) (lf 1155085) (lf 1155085)) (lf 106115288719541) (lf 3309861) (lf 128657491050586)) (node (lf 18143619768341) (lf 98531217821735768159698950) (lf 918834388870463542) (lf 1103512759985618956)) (node (lf 6644097059) (lf 120410684874907) (lf 119856968712216) (lf 138000118136864)) (node (lf 3288719399) (lf 2056439) (lf 8633941019886220738618) (lf 1103492970789290026)))) (node (node (node (node (lf 1138821) (lf 1130534360165761072) (lf 1138821) (lf 1138821)) (lf 1450033) (lf 2056429) (lf 1053947873035337792)) (node (node (lf 1302673) (lf 7453250294686092181516) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 3227973) (lf 16844587016)) (node (lf 85232590957989897410068490) (lf 6375989323) (lf 9060532310) (lf 138002265882644)) (node (lf 819750800901554310) (lf 15772442787) (lf 119857237147676) (lf 1103475378200330276))) (node (node (node (lf 2483101701) (lf 1130514569895690302) (lf 2483101701) (lf 2483101701)) (lf 12148170899) (lf 3227913) (lf 8634085149367948017748)) (node (node (lf 1187981) (lf 101165136805910) (lf 1187981) (lf 1187981)) (lf 864796144299262110) (lf 3219847) (lf 134703730999304)) (node (lf 1286284) (lf 48384216547348) (lf 1106040) (lf 137998776188950)) (node (lf 90067113590792198824411146) (lf 9224435015574619766954) (lf 128654404042796) (lf 1130534359360454692))) (node (node (node (lf 1188959098322862084) (lf 138004682096710) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 34638307581975) (lf 3227927) (lf 15033172054)) (node (node (lf 47832447000599) (lf 999900283486847014) (lf 47832447000599) (lf 47832447000599)) (lf 5033730115) (lf 954857688331354156) (lf 1130496974353940492)) (node (lf 14966841503) (lf 53332287332377) (lf 954846689658306584) (lf 137999044608026)) (node (lf 26391299260428) (lf 16040935598) (lf 8633913996089433210934) (lf 1103503965637296166))) (node (node (node (lf 81000833945388945089052676) (lf 747674506507747340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12953526453) (lf 3260711) (lf 1053965466160939104)) (node (lf 48930482233367) (lf 99739700883462732043010058) (lf 1008906381418037302) (lf 16441933844)) (node (lf 8338730055520019054755) (lf 1826911) (lf 83570937692184) (lf 16845832224)) (node (lf 4228243499) (lf 9224480056518695862450) (lf 119859250413626) (lf 1130525563669954602)))) (node (node (node (node (lf 1204359) (lf 16443179078) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 17248821441) (lf 12885884992)) (node (node (lf 1302663) (lf 765696601867108372) (lf 1302663) (lf 1302663)) (lf 35738356211759) (lf 3342663) (lf 137999849668616)) (node (lf 8043492070650799079562) (lf 7449862223) (lf 119856096395354) (lf 1130488178931875862)) (node (lf 12416589991) (lf 61029808365607) (lf 10469965852) (lf 138001058660388))) (node (node (node (lf 4630618117) (lf 1130534361105285182) (lf 4630618117) (lf 4630618117)) (lf 1482805) (lf 3195149) (lf 116556286427220)) (node (node (lf 1812111379) (lf 828753601236353050) (lf 1812111379) (lf 1812111379)) (lf 35738356162593) (lf 837753102903230488) (lf 138003608223752)) (node (lf 4228128799) (lf 48934106488855) (lf 7822194189957278826520) (lf 1130534358420930582)) (node (lf 102816082649251) (lf 130307833036972) (lf 918833285802065972) (lf 134702523793446))) (node (node (node (lf 106507) (lf 134706147213400) (lf 106507) (lf 106507)) (lf 105015777091735) (lf 3195163) (lf 8053899350)) (node (node (lf 84023517546408279781031942) (lf 104465953390654) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55531042086981) (lf 94567329103916) (lf 1103486371706159116)) (node (lf 87045020344130017658339344) (lf 12691900403601495457816) (lf 954846691940007960) (lf 1130514567479771162)) (node (lf 97318390243469) (lf 974947) (lf 119858981978166) (lf 1130500274902138922))) (node (node (node (lf 112711552868493) (lf 855760899175251980) (lf 112711552868493) (lf 112711552868493)) (lf 1531963) (lf 3244331) (lf 15704342630)) (node (lf 48930482233353) (lf 129207314784459) (lf 102263641915450) (lf 137999849668628)) (node (lf 11611185315) (lf 15034212570) (lf 774704905331245084) (lf 16844881952)) (node (lf 7449600047) (lf 8121147479) (lf 128655343566906) (lf 138001058758704))))) (node (node (node (node (node (lf 286725) (lf 134701986136112) (lf 286725) (lf 286725)) (lf 11745452199) (lf 991350) (lf 954868682172563520)) (node (node (lf 7526974222789667537028) (lf 693631310576697356) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 34088820293658) (lf 3260721) (lf 137998104625160)) (node (lf 1269787) (lf 1053962173196812426) (lf 12885426187) (lf 16845832212)) (node (lf 810742502000967812) (lf 1843297) (lf 8043600157037493141532) (lf 16442392608))) (node (node (node (lf 1335443) (lf 134705074077790) (lf 1335443) (lf 1335443)) (lf 3691421747) (lf 3252619) (lf 116554944135252)) (node (node (lf 1140957193) (lf 104457765650452) (lf 1140957193) (lf 1140957193)) (lf 11732417495893667069982) (lf 3342681) (lf 16845832200)) (node (lf 18143888236565) (lf 1728595) (lf 14630871130) (lf 1130496975025029142)) (node (lf 1515685) (lf 61030076801067) (lf 954857687056285740) (lf 137999715713060))) (node (node (node (lf 188423) (lf 138004682096708) (lf 188423) (lf 188423)) (lf 134152768102578) (lf 3211535) (lf 116556286525524)) (node (node (lf 14161240211) (lf 828755801064947750) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 819740903416971292) (lf 1130488178260787212)) (node (lf 4228112407) (lf 53332287348821) (lf 810731501582188568) (lf 1103473178505953306)) (node (lf 8633913990596238000266) (lf 62129856897103) (lf 1008905279020646452) (lf 137999849914406))) (node (node (node (lf 1269899) (lf 12348293128) (lf 1269899) (lf 1269899)) (lf 9076653869361651925142) (lf 3277089) (lf 983126)) (node (lf 819742003801809030) (lf 12027664488512300269574) (lf 98965375615028) (lf 134699570364428)) (node (lf 2617548835) (lf 51683154083914) (lf 83570937479192) (lf 137999715434528)) (node (lf 1062946280693858444) (lf 2007267) (lf 12214730806) (lf 138000118349866)))) (node (node (node (node (lf 548883) (lf 1103503966308384816) (lf 548883) (lf 548883)) (lf 16040452263) (lf 2056411) (lf 119859653066816)) (node (node (lf 647215) (lf 765688905285763084) (lf 647215) (lf 647215)) (lf 1126004372998078618) (lf 3350935) (lf 134700509380616)) (node (lf 85231410240267290920763402) (lf 13758980237) (lf 116557561659476) (lf 16442245140)) (node (lf 10847144912193109417990) (lf 7181475939) (lf 864776898415689756) (lf 138004682096672))) (node (node (node (lf 1089541) (lf 134702925643838) (lf 1089541) (lf 1089541)) (lf 12282405043) (lf 3350935) (lf 116556286312532)) (node (node (lf 3288473609) (lf 101165136347158) (lf 3288473609) (lf 3288473609)) (lf 7084410014100092207262) (lf 3285391) (lf 16844881928)) (node (lf 15944663597068) (lf 14295916739) (lf 1106022) (lf 138001058545686)) (node (lf 58827026571307) (lf 9224444023324234498250) (lf 119858310889516) (lf 1103503965503078436))) (node (node (node (lf 1368199) (lf 134705073340486) (lf 1368199) (lf 1368199)) (lf 34638307680295) (lf 3326223) (lf 1053965465221333078)) (node (node (lf 46732801187861) (lf 101166210400294) (lf 46732801187861) (lf 46732801187861)) (lf 140750441873584) (lf 10470121500) (lf 1130493675819008012)) (node (lf 14966579355) (lf 53332287348761) (lf 7822284261949826400280) (lf 138001058578458)) (node (lf 26941055131661) (lf 16040935598) (lf 128654940913716) (lf 1130514568285077542))) (node (node (node (lf 42333143965709) (lf 693631310173995020) (lf 42333143965709) (lf 42333143965709)) (lf 12416639157) (lf 3162407) (lf 14630649946)) (node (lf 13745439023113) (lf 58829174317131) (lf 954863185889493046) (lf 1130534357749841932)) (node (lf 11208532131) (lf 1126021967331868874) (lf 1008889887468552216) (lf 134701985955872)) (node (lf 4228259887) (lf 2056371) (lf 105565599039546) (lf 1130514568553513002)))) (node (node (node (node (lf 1204357) (lf 134702926594110) (lf 1204357) (lf 1204357)) (lf 62126769446957) (lf 2105589) (lf 1053947873974894656)) (node (node (lf 1433745) (lf 693636807732150292) (lf 1433745) (lf 1433745)) (lf 35738356244535) (lf 3162439) (lf 134701180551176)) (node (lf 102814874558611) (lf 7449731147) (lf 9329115222) (lf 16442392596)) (node (lf 11879637157) (lf 6778798148) (lf 85768752889884) (lf 1130496975964553252))) (node (node (node (lf 4630585349) (lf 134702925807678) (lf 4630585349) (lf 4630585349)) (lf 12550856883) (lf 3260681) (lf 1008922872280514644)) (node (node (lf 1450129) (lf 738675003700281370) (lf 1450129) (lf 1450129)) (lf 864796144030826654) (lf 9329115143) (lf 138002265882632)) (node (lf 1302559) (lf 16376307922) (lf 983051) (lf 1130514567211335702)) (node (lf 90068884478223274941366282) (lf 15906726093) (lf 11543707692) (lf 1130496976098770982))) (node (node (node (lf 1188963496369373188) (lf 134703731114058) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 65425170161703) (lf 3277079) (lf 8053882966)) (node (node (lf 84022336846697872777953286) (lf 1071957877524906022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5033746499) (lf 94567328825388) (lf 1103478675124649996)) (node (lf 999903581552459926) (lf 66526426865689) (lf 8265096191712208519192) (lf 134700509741082)) (node (lf 97318390292645) (lf 925806) (lf 102266795671606) (lf 1130525563401519142))) (node (node (node (lf 81000834017446539126980612) (lf 765688905285664780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115288703129) (lf 3309863) (lf 123153356292192)) (node (lf 48929945346057) (lf 99740291179273090748661770) (lf 1053942377691824182) (lf 16844587028)) (node (lf 1351717) (lf 53332690034775) (lf 10201530392) (lf 134702925594656)) (node (lf 7449468971) (lf 2007253) (lf 12483067962) (lf 1103512761998884906)))) (node (node (node (node (lf 1335431) (lf 16845832262) (lf 1335431) (lf 1335431)) (lf 11216124835161333678096) (lf 3162371) (lf 116561923440716)) (node (node (lf 1433735) (lf 792718200033984532) (lf 1433735) (lf 1433735)) (lf 34638576148527) (lf 3162443) (lf 138000118136840)) (node (lf 8043618172539944263818) (lf 1843405) (lf 1053962168632688730) (lf 134700240994326)) (node (lf 1450151) (lf 65428391780391) (lf 7084387488397454164012) (lf 1103486373316771876))) (node (node (node (lf 4630683653) (lf 16442245188) (lf 4630683653) (lf 4630683653)) (lf 3557179428) (lf 3244301) (lf 14227898452)) (node (node (lf 3422724115) (lf 828755800259641370) (lf 3422724115) (lf 3422724115)) (lf 35738289045536) (lf 83572212662296) (lf 134706147213320)) (node (lf 6375612447) (lf 52232641470535) (lf 774702704563159064) (lf 134700509429786)) (node (lf 129205167022243) (lf 1957999) (lf 954862082821095476) (lf 138001058676774))) (node (node (node (lf 221195) (lf 1103512765488545886) (lf 221195) (lf 221195)) (lf 135802505339063) (lf 3244315) (lf 835670)) (node (lf 100615985504407) (lf 11953868503918561476612) (lf 11543085063) (lf 1130507969470382092)) (node (lf 87046200935750735069642768) (lf 1794139) (lf 116558433779736) (lf 1130525562596212762)) (node (lf 792728653582860428) (lf 974899) (lf 12214632502) (lf 134702523826218))) (node (node (node (lf 95118293049477) (lf 76970511728652) (lf 95118293049477) (lf 95118293049477)) (lf 34638576115739) (lf 3309867) (lf 983142)) (node (lf 12349284502) (lf 129207314768067) (lf 1053944576715079738) (lf 138000118136852)) (node (lf 12148056227) (lf 123160269373598) (lf 774704905868115996) (lf 16442245152)) (node (lf 11879702699) (lf 8121147447) (lf 102262635364410) (lf 1103486374122078256))))) (node (node (node (node (node (lf 548869) (lf 138000521019440) (lf 548869) (lf 548869)) (lf 12819226795) (lf 8121139288) (lf 116561118134336)) (node (node (lf 7527046280383705464964) (lf 6051225687487578062860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 32438948806682) (lf 3309873) (lf 16441835528)) (node (lf 32437539397651) (lf 1679437) (lf 112159515148364) (lf 134702925594644)) (node (lf 1368103) (lf 17248821471) (lf 8633895967397272535068) (lf 16845045792))) (node (node (node (lf 1597587) (lf 138003608961118) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 3285391) (lf 116555078352980)) (node (node (lf 2214731789) (lf 101166210138132) (lf 2214731789) (lf 2214731789)) (lf 11732412989545260630046) (lf 3277151) (lf 134702925594632)) (node (lf 18143888236557) (lf 5839167571) (lf 123154631426144) (lf 1103478675795738646)) (node (lf 1515697) (lf 61030076604459) (lf 94566053756972) (lf 1103492970386636836))) (node (node (node (lf 319495) (lf 134703730999366) (lf 319495) (lf 319495)) (lf 134152566751396) (lf 3244303) (lf 14228062292)) (node (node (lf 29139004497941) (lf 828759099599880230) (lf 29139004497941) (lf 29139004497941)) (lf 1153027620231119024) (lf 837755301926486044) (lf 134699569905676)) (node (lf 6375858207) (lf 66526426882133) (lf 819738703118647320) (lf 1130494776270176282)) (node (lf 8633913991695749628042) (lf 61030076833871) (lf 98964100268084) (lf 134701315047462))) (node (node (node (lf 1400971) (lf 101166210138120) (lf 1400971) (lf 1400971)) (lf 9076626847213796245654) (lf 3326241) (lf 1053962166686498906)) (node (lf 819742003734659206) (lf 12027736546106338197510) (lf 837769595577647158) (lf 1103503963892465676)) (node (lf 2885984291) (lf 51683154083866) (lf 10201251864) (lf 134701314785312)) (node (lf 1433647) (lf 2007251) (lf 12214796342) (lf 134701583482922)))) (node (node (node (node (lf 548899) (lf 1130525564072607792) (lf 548899) (lf 548899)) (lf 16040583343) (lf 2056379) (lf 105561170149440)) (node (node (lf 81605370723245044590002182) (lf 855760899175350284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1126004372998013082) (lf 3178821) (lf 137999044263944)) (node (lf 85232590831888008332066826) (lf 129756131049612) (lf 119856096297046) (lf 16844898324)) (node (lf 88859811120685952352403462) (lf 7181492323) (lf 7822338307344378200092) (lf 1103473179177041956))) (node (node (node (lf 872488965) (lf 134702925660222) (lf 872488965) (lf 872488965)) (lf 12550840499) (lf 3178761) (lf 14227783764)) (node (node (lf 3288604689) (lf 828753600967917590) (lf 3288604689) (lf 3288604689)) (lf 864796144299327662) (lf 3252619) (lf 16442245128)) (node (lf 1286298) (lf 14295916691) (lf 835595) (lf 1103486372377247766)) (node (lf 58827831877675) (lf 9224444023324234498218) (lf 1008900882584829996) (lf 1130525563267301412))) (node (node (node (lf 9739988966106397196292) (lf 138003608223814) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 34638307680279) (lf 3195157) (lf 123152819290198)) (node (node (lf 83418980732527781374738436) (lf 909828290939273254) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1597507) (lf 810742500255236140) (lf 1130494775330652172)) (node (lf 12819095703) (lf 66526426882073) (lf 864774697110732824) (lf 1130507970409906202)) (node (lf 24741897609229) (lf 16040935598) (lf 12080513076) (lf 134701315194918))) (node (node (node (lf 42334217805837) (lf 76967961591820) (lf 42334217805837) (lf 42334217805837)) (lf 12953526455) (lf 3211559) (lf 14630715482)) (node (lf 48929945346069) (lf 58829979623499) (lf 100064886964278) (lf 137998775795732)) (node (lf 11476967587) (lf 1126021967331803290) (lf 1053925882802782232) (lf 138000520839200)) (node (lf 7449485359) (lf 1859763) (lf 12482953274) (lf 134701583630378)))) (node (node (node (node (lf 1335429) (lf 138001461477438) (lf 1335429) (lf 1335429)) (lf 62126769446929) (lf 2007277) (lf 128655746220096)) (node (node (lf 1302667) (lf 101165136265236) (lf 1302667) (lf 1302667)) (lf 35738356244527) (lf 3227975) (lf 137999715434504)) (node (lf 120409073868947) (lf 6375989319) (lf 704523) (lf 138003608223764)) (node (lf 12416508069) (lf 6778798116) (lf 85769960849436) (lf 1103478676735262756))) (node (node (node (lf 1409392645) (lf 1103503967247908926) (lf 1409392645) (lf 1409392645)) (lf 12550824099) (lf 3293449) (lf 1008922872817385556)) (node (node (lf 1204243) (lf 765696601867157530) (lf 1204243) (lf 1204243)) (lf 860289795624386718) (lf 774702708119928856) (lf 16442392584)) (node (lf 2214846491) (lf 1999061) (lf 1138808) (lf 137998776336406)) (node (lf 90068884532267569981440010) (lf 15906726061) (lf 864790092555223092) (lf 1103478676869480486))) (node (node (node (lf 1188963496839159814) (lf 1130525565817438282) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 65425170161687) (lf 3293463) (lf 819286)) (node (node (lf 84023517438318590189256710) (lf 8781505954281794551846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14161633475) (lf 981879286095626284) (lf 1130500272888872972)) (node (lf 53328528777241) (lf 66526963769369) (lf 954846690597830680) (lf 137999044624410)) (node (lf 97318390292621) (lf 7584202800) (lf 105565330604086) (lf 1103512761730449446))) (node (node (node (lf 81000834017453136398098442) (lf 792710503452540940) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 12416622745) (lf 3162411) (lf 15033368672)) (node (lf 18143619751945) (lf 99740291233317385788735498) (lf 100064887242806) (lf 134701180551188)) (node (lf 55528894341157) (lf 12913153249393756454942) (lf 7822194192156302082076) (lf 138001460477984)) (node (lf 4228243495) (lf 2007221) (lf 1053944574500454458) (lf 1130534359763107882)))) (node (node (node (node (lf 1597575) (lf 134703731900490) (lf 1597575) (lf 1597575)) (lf 12953460911) (lf 3187075) (lf 112158239932492)) (node (node (lf 1433759) (lf 909811792090447892) (lf 1433759) (lf 1433759)) (lf 34638576148511) (lf 3195211) (lf 134701985955848)) (node (lf 8043618171440365453450) (lf 1679505) (lf 1053962168901124186) (lf 137998775877654)) (node (lf 1515687) (lf 61029808136231) (lf 102266124582956) (lf 1130507971080994852))) (node (node (node (lf 4630814725) (lf 134703730999364) (lf 4630814725) (lf 4630814725)) (lf 3557179412) (lf 3260685) (lf 116556286443604)) (node (node (lf 5570207763) (lf 101166210138144) (lf 5570207763) (lf 5570207763)) (lf 4362584112) (lf 83572212826136) (lf 138004682096648)) (node (lf 2080595991) (lf 65427317907527) (lf 8264916047727113371672) (lf 137999044313114)) (node (lf 6862972516324592599178) (lf 62129856929895) (lf 8265096207105371308084) (lf 1103486373450989606))) (node (node (node (lf 352267) (lf 1130534363252768862) (lf 352267) (lf 352267)) (lf 101717107859607) (lf 3178785) (lf 128650914381910)) (node (lf 6715326495144419672198) (lf 11953940561512599404548) (lf 11543863340) (lf 134699570200588)) (node (lf 87046201075363972919820304) (lf 52232909905947) (lf 1008889885857857560) (lf 1103512760925143066)) (node (lf 1062946280693907620) (lf 64877763379250) (lf 1053942375477198902) (lf 138001058709546))) (node (node (node (lf 112711552835717) (lf 76971719688204) (lf 112711552835717) (lf 112711552835717)) (lf 34638576050203) (lf 3178801) (lf 15704457322)) (node (lf 1253526) (lf 981896882577490058) (lf 102263910498362) (lf 134701985955860)) (node (lf 12148121765) (lf 123160269373598) (lf 7527082315773431414812) (lf 16844898336)) (node (lf 11879702695) (lf 7986798647) (lf 12483166266) (lf 1130507971886301232))))))
set_option maxRecDepth 524288 in
private def p17153 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x82c208840f044616a237cc749027e1c92111c20b00c6057c083813502a6053c0a585ab00be07d411187990e421d0c3b287af015e0c6c37c892701e21a5a37cc1250df1088e083820b00c6057c2d581f500be053c0a9813504461dbc394880f063624843504927808a249a490c045006602ac078891f809e109e0478427085d088e083820b00c6057c2d581670296053c0a981350826077c0e5819f044524363968827008a0c6c047422380c61034205872d008a088c48b88208b57067c3ef422383ea017c206840b062a0e9c2d581b508f2108c222808f015e1cfc1b0878882bf103c2058920820f104c207840b02be243403181070446082c48f81df124305c40e3491f844620ac487c40f058a09641574223921e1f6448680630446103c48f8813040224c449082b3058a0274050492182be24340eb87f703e2017c023840f02a6217c47d808f088e1094238890904962482498c78d01561afa490c921055d247e08387b30fb20594486806302be0724209840f0816084c0ef8207038e0094491876100ba247c47880af0f19247e20782070816243403181c7003a088c47d80a102a6217a478c1eb008e103c0478901088e0ae421282af08e2092c0c44107921a057c0e4840f03b2076c3fb881300be07a4083813502a6053c42f873b0f1a23ec02280af011e111c212847111e21f64480890592120ae412582ae91e3041c09a890d02be07643fb805f03b6204c0f4815310be23ec0a7873b008a1e34057808f0886107c23f81c90432103c15c88f1055d041e486815f03b610442078107041616a615b82b304b20b32083c78d121a057c0ed88130d7e02b40ec87f70fb205a40238905024618d43b080410446018c04281e900be072420785a9055e0ae410c847f083e0c3420e8477108a21640d9803505a6041c00842b1856211b2482c78d0d7e24340af893104161f640ed8813081e16a415782b9123d16a6486815f03b6204c0ec87f702d207a412585a9120924ce258846c926324340af81db125b1044207891b856e246c159490d921a025c498490d8dda057c495878d014e016c209892d0fee078c4988153029e052c42f873b0ec2049c48680f10d7d243602288fb121a23dc04781f1032a1f62498c15f125608042078921056524be259845a925b1bb40af892b0f1a029c486820100b60724207840d081607540e387b3004a00a401c89230ec2049c0388439083e116449682b302a6053c182885f0e7621640608361021d24b60af89211257104c207840b03c2079403382071249088e0af8413081e102c0488093012a0acc11180b303c224a60f2892582de071a47cc4b10929057e0af882a91ef030402289248c6b103c2068065023902761f683eb00960134133809c82bf24443fb840f0f1a057c40982c5055e092c12d82590e761f64022816903e206840c487b30d7e11b401980ab01e2150e20f842f009d057e48887f702be072c3d981cd0dda010403181e90c6a103c206878d121a1afc47b81230106024c47c811d0496096c12c87610e761f6406081690a8523de02180af121a07a402f88f702a6053c0a5885f0e761d8447d80f1124f0304047892588861114223841f0846109422f845b08a60574087837501ad23de20782b70566096c12c82b90e761f6407888f69247052c47a463582be24443fb840f012a026410582010fb2204c0e581cd0f661bb40208083024618d415782b90f1a1afc48fc8f701ee1c6247bc0af121a011c0ad8463084a10cc02b463592221fdc100881304161f640b481e70496096c39d86bf0f1a16a6023818908da107c21780ad121a150c0788003009d150e02380f101aa062426fc455095a11ca26ec0d5009e1144158c4b1085d06c623084b3089d057e48789110fee017c207840b09ba137c2cf85b3036216a415882b9123e0804409815f0f190ac620782af0562103c48887f70b520acc10582af121e0fb41f5873b04ce23dc13885b50c6a150a2d4c153029e217c39d85a910a5247e48f8921858a20aa48fc2b912221fdc207859f081616cc0d884dd121e017c409891f02a6217c3c688fb015e240248fc40f123b104415b891b84de0b322d4c3410b512446207840b00ce244248bc30d060123de48b80b7018223da48cc0690609245e022840f055e0acc12581e70416036c3ec891588ae05a40c4842b08e9244e23a808f0856112a481c40f081a240a488c2070385243e3c6890d826a103c206813702721d8439d890b80ca240a484c1690311241e1c1885e920b0ac439d490381860482480c21911ff023c23f84278962110a0afc40f081a02bc10c847f090a107c213844308ca023c47d885f06fe0e140af812311fa04743b048fd824a1c6247dc31710a50276207809b013a0ada47cc40f0126025415b48f78ec223d6207840d00ca0482479c3f9080923c612c882a8563096c41542af8562027c15748ef8816083c1e9422d87ee08b2203c34b080d08b6116824491db081c0df41c1840a0702148c40f052123ae256845491d3102c20785fa85ff01a417f4387870e1062473c6b506c21aea1b2c2ef06c923960b881be8c9f0c84050463587f60d3c20340c5818a046a315c62b0c6a0d1c327462b86960d4431548e387fa101a470c32d065e00aa1e1c3c10786023a46fc21507b10a0e1148295050523760b882050325) (q (ReplayFast.packedGroup 6 0x1fa43b58027059e0c641cf80af0272248c2ef856f01a60bac24b85a912c1126e205840d00d2103c15b8153060a00a40e3846f8fd21fcc1cf83410cb110ae207840b0fda1f3403382070386071c0e4802502c6240c3c1892304de02bc09c875b056e01740a988f10636215a211c22302f6041c47587bd03de20741cf849b0ccd05ee02f825b020e23ac0f7822302f61c8c3b4828104a30c643e4417b91d611340d2805f04b6041c0f7842303961c8423781390f4a0c64128413f91d61134083813f074e10ac486817b062a018447581ef04a204e421181cb08dd2416205861688df06943b2442382d2011c20781b508ee11e420f842308fe11bc48282189223103c13c8271055d09460b4804703de103c20588f1011e072c223842508e224241258251055e09cc11e85cc827f10ac4868107062a018447581ef027e24443b5869d027224840d28794827f2434209813f034a077a09fc92b00c60724215817b020e0c5403088eb081e102c10381c7004a058c491813f089a23c209fc139027e1cfa215c90d02f6041c18a806104b623ac207840b08561c9403382070386071c0e4802502c61c7c49180af0e3604dc478442b8826102c0d583a7034a1c840ef842a921b088c12d89029093072c366417b844605ec3de45ad8062013a0bdc107044623ac12d817b0f6a0e9c209840b034a077c3c8842b839616ca140c139034a1a6c490879082f71c8c18a806103de103c2058067040e070c0e3802502f6248c3c88747027e1da4490869a84b7088c12d8280878f1f341cf8848850310ac0a78927020e23ac0f78223081a102c2d4890d05020f1c3e6806912c616b41df89170d9e0c043e281cd00760c1c10d893b00e92596259843a91ff23fc10d45ad844616b447549638152245c36745ad8816245c49586cf039a16ca1e3c1070446053c493842b0502254c48685a9020e0e7c0b4804711d607bc207884912c6042c0da847708f2107c211847f08de242412582af0572086405489548217041c1cf88eb081e10341e3891712561b842d6859f0152042c4784963820e0e7c47581cd12ab245c3704281829e249c2158223020e0a044a9c747128f0e7c3ab4281820e24340a7822305020e9c4a3891d0fa90a06083890d074e10ac1ce839b12a60d8c1ef828111d1254e206840b0cd5251e206840b12a92436215810704461ed41cf87e88cf70104041466780be011c0b48949036a11bc25984788bef2434238449b8816126c0d7867a8b2b04dc093808f00e6160e22184b10871096e207840b00ce081c0e1825b125515e62bc858302ee165224dc40f0bf110ae1118953020e23ac0f7842b1256244424d86d30f6a1fa405483190d3a16c6017893100a6062c217800f083e1254173449b885624ac111810711d607bc24d85f7039a16c22fbc9530d9e1b843428949063224c224dc0af01521b22215c223029e249c475810704b616a44b1891703de10b4215844d815e02b4349442d862a0c64424442b92a6103c206840b08561f243ab884912920e9c23885f70cce1094085895e885710b44a48475126210ac35a8499128d10b6207840d08161d1c3e683a705aa17dc33382e70216126c047842d089924c62368475083e10ac21784991261258e111825b12a6041c47581ef0f6a1fa434e8319015a245c3f682d505ce125424c841f085610bc23a8053000a062a4b0c42512bf111c047425b80c6053c207840b040e070c15b81d904b606a24aec08f0886111c20f8425085e125c498c93100a5256e257849692b3081c3ef495788ea12a424c4953808e01243e44951831625360b181c6929305a40c5494785aa0b9a48bc063081a102c48b48eb91d61a8448dc0ab0edd240e208840f07da0fac13382cd055d23ae083894304461ee40fc88eb026a053c0a5874b00ba251a475c8eb00c6088c3dc810712a2246c3ed894d120625224a6c16903f2011c4a9894c92ab0d843354953924e1d2c4a181f9008e11c42128447011e050c48e880e92371044207820712352546207840b00ba017c3a587db129f23d4103894b804a071a4a4c94303f2251e3fd81a51291240e031890291d7041c4a182230f7207e4023840f12561b5c488805b0fb623ac4a3894f1296023c15b809912071dbc09b81390e96240c394494f82d207e40238447084a11c44a6c18b073e201a4a3c9470dad23ae11187b9125624443ed81690dae041c4a181f9008e092c0c48471084a111c475894b80b604d44a548eb8f7224ac48887db02d207e4023824b031211c421284470dae016c4a188eb1297023c4a3c0a70edd250e18c880691d723ac493874b026e1dba493c06512052476206838291d71ca409c876e8447103c1058223026a24741594223820e250c111820b0822103c49382cd055e0acc125826102a6052c3fd805f11d61cb2493c1f500be082c207819704b20abc15b82b902a6053c4a38949124e1b2436086cd12421a124a4c76f0f321a844908728924f017c0e680a9124d251e18d89458632213a4a1c223125624442d5494188a6035249fc04f0006035249ec071043224ee21d84b3090124e649a808e926f12bc229493588a62436257844691d71a9402281ef015a1dcc3a6890d01e2030422488eb01a9088e0cc8222890f10ac2434931800e0b9a493c1ef1202011402487328b53017402f87488447) (ReplayFast.packedGroup 6 0x7543b24923826a025c021840d081e03c406a815b016e2492377c923020a005c0a586130086104438f8731015607dc37782cb121a0aec282893b8c261c7c0a587310576053439c8927026a103c48081c904561c940d785ec926f0f3c39d45438a86110a377c613029a1ce4493814b0e6207dc38f80ab026a010c04f8935011e110c258842f0dde00c407b804e926b017c02d87251257075c3604927862e1cca491c14b0086094c2ef8777015603c4027842f0962114449149258246047a491c14b0eee03c40a68839026a010c38480b901ae0d04418490d8ffe094c394428784020a1a478c5e30bd51e66205840f0f321f6c0338924909321243b041d582de0752424c27f0fed124e2578492902f07f43da41d780c6102c20781d70385094620582510fb2080e10183ce8b07160c0474787888a023a39bc0ab0ed11b6605d80b90e8e184c39146b98fb609fc3ff46b180ce11f232cc123024e076c36c41d58816103c03381d5038916ce076865884df09bc0ad40f581ea16ca356c043014a01c4028825b08790d9e06080d486530ca41ba83668367017c0d9447d8816103c23e467b808602ac09c815b01aa24dc231465981ee1c7a0edc0630162076c33d447d82e208140e3442988fa0044254842881eb03d438f80fb0d1503d607a80f30d2516ce39b878701e21ae226cc40f058a0aba113c74f0c261cc20afc6130e990476113823e802f1034205840f002e16cc35684d90d62184c32c87ff0e6201143bb8139023a027c0a68839102e1f840e3815f005205bc3e083050f3e07ac41980610626212240bc40b102e239e1e7883a902f0c6c40b411d8c2619643988777027201143ff84d9081a102c2078121023a0094013813311ce1f84478842b1076205c18a8903860a20ca40bc1e900be02bc0478445102e12cc23c819f036a05a43e048f188160f2c10888eb833e205a473c6130e6204e4206840b081e08ac0e381d90102079c104879f060220ec4198061062a212649086a88ccf071c3f046598c26104432c866705961d0a333c4d907da0fac209826904ca06440af819703be199a32cc4d907da0fac20986670bc609a4132819102be19622f1c2b90bc623a23a1c40b081e1d0a358c6ad0b66104416586b08e87178c2f544d98826102c033806303c21362358c6b10e7d1be6023840b081e24240c4894d0e911ac62d9874b0d5a1d3c20582bb0c2d1ab62d984768cb3065c0ef45b3802e19642d883ed07d6102c20785b304420abc159814f034e0674133465991d20fb41f586590e9e199c11085e3034e1ab2333c40b0b65178e20585e3052a185a2f1c40b0bc519660d386130816196411085b28cb3102c30b83ed07d60994474840b102e0a542f14017802e23a22e6c817032e066c3cf81cb0ffd12864aa883284570194205840f04550a1e0a582b6845707140e18025013e23d200bc5cd0526199c143822b0452005c3098658802f0724206840b081e1d2403381c50386005c014816f02e202540f381fd04120c143a187470e961d843ad81d1008e062403083150d8a11d404384a9060e128417a82d30ea51ab60ce82628ccf199c35681a50e991ab63a181cb0e96069c3a646678526102c33382950c2e1ab420881a705951ab620882c88ccf184c1498658858f068c163465987da0fac20585e304ca067c13445cd87c60fb420582850452089c2f185cd04da0912309c149124d177e01887088b63083c2d6c2010075113e22784b3086115be3a483a70eb514a6473868e895707a40f587b488ef23bc01d446f862e1f22215c40b07a508f6113823c884b12c423b428185022124369442381e2013a20fc40d08160c044aa8307005e01ca1e4c0ed01a90a060e881cd0f2909be231825b895e10ca0bdc0470b5904fe207840b00b2017402f87470f6a052c4a740db808a023c49a80da821702dc060826e807700ec111813f0f9a041c475825b1206042c3da805f0f920c6439181ef05021da201dc25b0446240c0d2803a821701a4207840d081615ba01dc13f020e23ac0f7803b0f521e942118319073e1a5c3d28047122e16c4366403b820e23ac12d813f0792011c0f7822302ca00ec35a83c7015a00cc0c5846d083e10bc02780f10f0500ee0b2810711d6096c1e4822302f61034205806900760e7c4aa830500b60744013810b1246254a01dc8eb08460594023810703de062c236841f085e00ec3588033009e03c43bf4423815a02a448b86848077041c18c846d083e10e403488eb081a102c49889170d0a0c04356805b03a200ec18380748793011c0f787210d161ccc0b280ad06320e7c498818a84df248c3a3417b84460fac475813f081e09bc15783ed04b6099c0bd8107081e102c21183c90fda1f3403382070386071c15981c902c61e0c09a8153029602bc42b875b0636017447843c9808a103c157824b020e07bc206840b00d210ac10383050f6a1fa40138319073e248c3098529031a1be42388425088e12ac0478217079110ae205840d00d2103c1598153060a00a40e3846f0f69108e207840d081610aa137c13f04b6103c206840b084609bc215c7350e4a01a42b7426f884604fc12d88eb0446041c207840d081610ac034826f0f6a15be103849b838e00a4182426f87da0fac137826712b2126a137c40b081a01a402281ef122209bc24d8207060a))) (q (q (ReplayFast.packedGroup 6 0x43208fc40f0572047c12582af052e10ce12980d901a20554078840d0bbe0dec1c280d90e9e02ac09a804300a210cc257846308c20572255c09f012e102c207816302d2199a230c1250e11015e23184af086603c4055804300ad1176206845b096611840ae838506f50a5e15c840f023e092c15780d90f820a5409780d90e8e103c2c58187824a1bea08fc0f10156036409a8043023e05b43a3805d06ce114422a84b1095a10bc2248187011e0a5c3c884238066013a14bc0ab0126025c021804f005a00bc36781db01061ee40ec84aa84a300bc14b418788de1f540a987c1057609443dc416d82da03c405580d9026a027c205800b03f20f4c3b0416d826a0a6c0b680f10156010c1b38451096210bc0c386d7005e013a14dc0f1015607ac0054187808603c409a836708a212c421780ab013e102c0c3800b009e07e401983d303590a5e0938070835b1fdc0ea87b2830f03c409a80ab03e2002a08fc11f01b204c40b6c04301e204d40b6836708a212c421780f1015604d404f80430816002c02781eb03e207e4019879903ae13720b6c0f10156036409a809f001607ac0f8874b03ae1d2208fc0d90262048c07880ab01a204d4021874700ba03041b3845508a612b4257844908ba0434087811f122e1f3208fc05d026a0fb41f583610faa054c13487c10bc60a5c178808e81b3027c04b840d07da0fac205840f0c26052c0a6818709be05b40d682690e6e1f043ea8769092a1bbc3da822b038e07240128029023e0c1409187cd00c20a6c15d894f0f7203640eb84ad0d9e10fc038429b81e219ec36c86fa835b1ac414d84f9084606b227cc05f00b60184369843b922e1fb20d6c6b102da137c0a58135008606b43f0876b015603c427c808f088e10ec2578003128113e6358809f081607ec26ec3cf0fed10ee26f86b10ed603c40558542835b137c30984f9087605b426f814b026a010c0d680030bbe03540f98938835b10ec0b684df026a025c021840d081e06b408f80b709b910ee052843a8b6707cc0f487fe835b052c09a809f0086102c0d6843b0a86023c0f981f511cd150e02185428877041400b809f081602ac36489170f521e0a0d6c123020a005c09a8043014a1ab40d6891e85371ac40b684df029a052c09a804310721e243f980ab00be07cc14d808f0886111c25884af08be114c49182bb104e066c407429b829a027c205884f06320f3c42f416d89be061c0a6814b026a027c04d8097081a102c125816d0faa20e43c486b10fe6209c02f81f3032e1ebc490829b0b66215a14dc311109d05b626f8187029604d404f809700861034205840f02da1cdc3e0876901e211bc24a86ef0f6a08ac0e381c9004a00a408f830502461f34030829b096610ec03886cf03ae1ee415d81ed12010a6e2228461011e0a6c0ad46ef830e125423784df0ed203c40a587c10e6e04d4021805f03e6247a24ac0310df505b60b68423863610ac47d416d89be052c021816d092a12c421786ef00661e9421187768f4b1bbc019816d092a12c421786b109be010c3d2876b084702ac211493583f61fda3d2c16d092e12bc22381350086017c0f987a5011e02ac226819b0edd1ea61d38795879e1e32377c16d092e12bc223814b026a010c3d481970dde1e7c3b2805f03e61e523d4c16d092e12bc22386b1029604d43ef819900be1e7c3d2c04303e61dcc3cac0ab011d064e15d821c82db137c0b681930332025c021840d08161ea418287a5059e0d0417246ef8d621f7c0cb87948327052c125816d0dde1ac40c985aa8ddf027c04d8097081a102c2d988328327017c26f813503e624840cf877282db1ac426f8105002e052c09a806102da0e9c3f0876b03f61f7c0cb89210f2905b612586ef013e026c205819307a605b43d946ef80c21ac426f814b026a027c20583d310761e343fb81f31241137e0c38105002e184c39186b10e4a137c12586ef0e6a0e9c215873a8ddf027c04d8097081a102c2d9c3050052064a26fc613029a1ce4493814b0e62061c39186b10e4a07cc38f80ab026a010c02f808f089212b424582a505761cb40cd87288857027c2154187829a052c3098135013e010c37784df0e3e1cc439c80ab03ee249c0c38935011e111c257847109d3027c04b840b081e24240c4894d0e49061e309814b09be1cc40fb871f01561bbc1f683eb030e09a40828017008610441658729057613a449d44df89be16cc37ac0ab089a1dba2d9c6ef0c2604d44aa81f7001613e62d980f10de9115e04f80970816103c4848189129a1daa005c04308ae12a423a81890016001426e44df8dde053409a809f012e010c205840f12aa07dc26f84f90f1203c422b84a908ea24240c4894d0fe5115e021843708ae24fa26fc95503ee1bbc09a809f008602ac05286c903ae1bd43b580ed0172242426f80d489f325540fb86ef026a027c021840b09f212b422484730312002404783d312b30c6c47d44f992aa07dc377861302960fb41f5818704d2041400b8135013e010c205895901b213e41e785e50f1a0efc1e185f78bee06324acc6ef0c26052c1f683eb030e09a44a749558dde184c0a583ed07d6061c134814d008610342ef8777107202ac078804f086a12b406c85da929f10342ed40d988ca115409a80970086103420780f101aa036405b8375023e048c0ae49258ed6) (ReplayFast.packedGroup 6 0x5560aa8411029e0b2c04f8097081a102c207816302ca12ac0e387990ed61fb4128c2bb06c218320aac31b026a010c02e808f088e12bc2388411029e0b2c0ed8189073e092c418825102aa1e0c1b0808284a3055415d82510105055602e831b081a18340aa825186c220220b6c4110002053c165831b01b204d404f80970816103c3a3874f0e7e1d2c3a482bb038e14140b1815482af1044000814f01360b2c18d80d9026a017c0b687470e9e1cfc3a581690576055204dc31b0216036409a809700861034205809b002e1d1c0ab85a90ade023c182844712a61d5c16784af092e0b9a0abc0d9026a027c04b80430816103c0e381d702c61b1402d894703b5026e18d810b000204d404f809b012e010c205840f00ba023c2218447096212bc217847102da055c3b4876b124a071c0c3802508ae03a412580e282af0c6c0858135008601740478447095e125c0b6829b089212b42538443096210bc21c809f012e102c20782a502ae0d843f681c303ae072412886e282af042c09a83770fd2036404f840d03ae0754098859302ae049c0c386cc854b0c6c0858135008601740478447095e125c0b6829b089212b425384450966127c000814f081a103c15287c10f9a0d8416a82f70be60de4334838f04fa0cfc19e83de854b0c6c09a804300ba023c22384af08e2027c04b840b081e0e7c4a8840d0fda0d84334429b813e025c021840d0816103c1828029059e071c3da821d0fd105b618d810b026a010c02e808f089212b42458447095e11c424b8443096210e4000814f012e1034205816d06020c1418382cf122e0a6c15e82a50dc2049c20f42bd80ba1f143678035024e01ca152c04305430e7c4a4429b80861da43bf821d873e0b9a0b6c135081a102c10e816d10650876206840b081e09fc2f982a70bf60d841af83a50f9a04fe12a824d07bd03d6206840b081e03d43bb410b8002053c06880d9013e1034205840f015602b4052873f0eee1e243c6876f0d92075c48b876b01eb1e0c13f83a706c217c2000c0d10002036409a809f00861c6c391873900ba03d4493813f0e4a10ac39d81f90216076c05680a512561ca20edc913031504fe000809f081624dc000872303e2034439c892701b21c6c206840b027e1cd40b6c361074e19aa09fc0d90e36017409a80970086103420583050e660b3c1cf82e7092e12bc223808f01561c7a068c00102a2054c398871f01a21cb415d81a70e51034600081510e4603d40a9873103ee027c021840b01a2062c1e9873b02170e7c39940f5813e025c205840f02c605a40e3872481a3010c000815102a61cc406c871b0e461c7c05580d100ba07dc1f683eb04d204d404f8411081611d423684a90962112c23f80f5121a0b2c10e8743078624da07ac1510002036438d872302a61cc40fb813508ea12a423884af0912110407a872504fe0a8a07ac0d902a21c6c02e871f0156027c04b840b081e070c0eb81c904a21b02068c05d03ee04d404f8097081a102c20784e908ea11c425484af0896122404782a104fe1c940e38029060a1cd418a893680030004085813f01a2094c07a81f701b204d404f80970df211c425784890549034606880010eed05560fc8043015a023c2218447096212bc23f8471043a062c1df890481a3000406c873f01a2027c2058773058a1e541de803a827f000406c813f02da055439f416d82a61dda0aac09f000204fc3c482b90216102c06881550956010c0ed818b08ea12a424c829b10660c4c0b6429b812e1034205830510620b3c1a0831705d5076e04f840b07a620ec1cf883082db017409a80430896023c05682bc82ab07e447340d18216000404f840b081e0abc12580d103f21e5209fc10b0002036407a873e823f069c41340f584a607dc068c0d1026a010c07a836708aa12b42398456821700043b44083881a103c4a782950be5015e206860c8003047c0aa800100ae020c12584d90f79020e02b811f02aa00040a987d508de042c09f80d90e8e03c40558135013e010c20583670cf6115409384ad0d9e11240eb808f0f6a07d41e787d880af11dc0aa400180ae076c07880ab026a010c0ad812302da114422a84b1095a10bc23f844908e6013c0168001000a00bc01a8803026a024c04f8097081607ac10c821d011e062c0e483c501060f3c376416d826a02ac078815b02c21044207816d04960abc0ed82cd02a6036402184230eba0a6c06b80b90de1108e0a981350182049406b8717053710341ba89110ad5076e0b6824b02a603c405580d9026a010c26c874d104e03040ed879b030e10bc258845101ae0d0440e41db81b21d3402e80f1015604d404b804303aa19643ef815b11ee07c4232808f095a0c4c18b843f083e20820c3c0430845055608f80f10156036409a804302aa061c14d84330e9e1ffc06083670cf61144091812709621b74217805103b600cc3cf4433826a05540c380f1015607dc005418782aa036408f80f10e8e03040c3867a852f09fc150415581a203640aa84330e8e1f040c3829688bb096c241429788ba1b3c06c8747023e03c40558135013e025c205840f02b60a5c232829d04fe12b43da84850386075c0e482190f71117606c874700ba047c07880ab026a027c04b840b081e049c0ad829708ca09fc25687b5087e070c0e4802f00e10a5e060805d08ba)) (q (ReplayFast.packedGroup 6 0x103c13f82a301ea02940aa40f583e62564060c043011e110c258842f01e9007e05a801f060901ce0d3882a80530004207802900e61ac43f487e104160adc159824b04c20ae4392876b01820d0417581090bdd01ce228802900ee25640a1805d00e604fc0f3820703fa20c43e087ff073e02b414d413f80e6042c206840b00d2103c24d4077820e20ea039c4510fee1ed40fc8456805311444ac814300ba010c09f81e700521ac40ff87e50fb600d4056842c8053042c034840d081604fc182802903ce103c03981fd038a01dc181c91708c101de0e484510816042c1af895902860174021840f011e110c258842f01ea245c03b82a38bf617e41df85fe80ef0174021808f088612c421c840b00d210341808307021209f403b841f0d9e0e7c0b540f580860cf4422407388a21fdc03980a501e904fe085845112b2050c02e804304a204fc3588367011e0cfc3f2425180d20004205840f0146029407a81c7003a028209fc4510526026c205840d021601a44ac814300ba010c207808f088612c421c813f093601ca0dbc02f00e901ce228895900ba050c149809b0086023c22184b10872102c206810b00d2103c3f487b5073e17e408480f5005e108c039413f80d20174206840b081e1fdc0e181c7039200a40b783030f660c1c186803300ea1bb2085c36102160e741b081b70fda042c0f3845112b2050c02e804304fe04fc0ff8809015a023c22484ad0916094209fc45106c221640db87ed0216079c4ac814300ba010c23d83610f9a102c207827f0bf60e941af8143089212b4245813f054d06de08581e708a20d844ac814300ba010c10381fd10662024056808f089212b424581b704a311bc15141b788a2256402e81430216079c021836103fa2024056809908fa1f3442c820710660d7c13e83c702d7023c22384af08e2076c0c6816b04aa0f7a085c45106c221641af8959028601740008043081e10cc3f681f5021620cc15b824b08ee023c2228447089212cc25784ad08f2114c238848b04a206da085c7ed081e09fc2818501014202d4085447b811e11de055878288df0aec3c1443388a20d8442c89590286017423b80ad014a20240eb86e2873b16c4419439b873a0e6c1ef425184c210cc1288782836f07d4000840f0f9a06dc41982b7049611ba0dbc7cd02d207d40a1805d04fe06dc15383a5027d11de021840b081e019c23e81c70f9a058c0fc83c703b511be021890888db096c23d4463858a209a230c0ad014a1b5a22bc14300ba010c07a87e9014a00bc18b842c88a3102c1e5410b90121fb414984110826103c059878305961b8c0f081cd02150f3e02880e901c1007e00f80a0878b103c033840b0412071c014840d0609065e20580d984120f4a000c40b013e03640cb80a500021b1448b83cf0789110613f85f28877217c1a0873a8853103439287f3068219220cac9170dd1044641c86dd06c2044207ac7f30da60d8421d4001832e02b405580010ede03d4487877281eb065c05580a50d92245c3c180f505a61dea07ac1970156029436489170f060004358876b08561e341d380ad0ede022c06c85a90eee03d413f878902a21c7c0608429032a1d92214c0430066059c21481b6887f09fc205840f074e17ea219c73906c21cd2216c08f088612c4217805288470c1c1804197800206740cb43c580021ac406c83c3802e15bc3b042f7874e0bda1bbc40d06c2164a1b3c1f312690cfe22184b1085e010c19ec03500a50af64878826832f065c000819f0ff5065e21581968537010c4ae425784fe17b20cbc0d900020a6c11186b10eee1dac39f827f053600043588413081e1dcc0cb876503be072c2cf424f84ae093c1ef429b8002027c20583cf04460a6c15d88ea85370004205809f079e088c20882cb05360af435880d101b216a409a8043081a104c207833f067a1d843fb8849021617a42f581e112020bc448b8858867b036400086b10b5204d4021833c867f036400086b10b5204d4021883b067b240420583c10c2d0af610a8905042a103c2f680010d6206bc2d5429b88220004205809f079e088c165829b057a1862175c0f10cf50af635882bb0b9a1f8214dc0010d62102c04f83cf0446034420882cb01b2104c30c82bb05361d3c0358127026207842bd429b857620ec14d83150632128214dc0d900021ac42d48135008623fa128c0f106cd05b62168853062221620abc443011d044648b883282170aec13f859c81a316cc0f687e08003102c04f83d30001000e18b8830800300040a780030137026c0fc81fb0f81026e3ec81f71075000e0858001029e034406c8135013e025c021840b081e026c3b0878d1076217c47d805d011e110c258842f00061fdc0e3816f0f6600cc029400381b21d8402e8135008623ec04784450966116c04b840d081609fc47e810d0222000c1b0885906020c1c2ca8155922e1bb204dc10b0002053c06880d901361f5441c875d02aa1fcc13f894502aa1fcc0b480d90eba017409a809700861034205808f088a111c25984af08f2125c0db83a710ae0c1442782cf0439055606c875d00ba04d404f809700861034205840f038e00a40b1830510ae0c540ed839f109d026e0858001029e04d4021840d08220c6c04d82cb02ae05b402e808f088e12bc24b829b02aa1da43e087cd04a21ee2152c2bb0c19) (ReplayFast.packedGroup 6 0x43b08747043e02d41cf806703fa14b4050401b881a103c00d421f80060f0a00fc003002e00043b0801f0add05561a0865c82270554089421d80861cec38c81970fb106de0a2873b0e6a06761d38724832f094c1e441558fee0e7c3da41138f6a1c9412985e08037019431a81210036044c05041438062047e076804e822702c4099409d91f210ba039c00300021034205840f0e9e1f84032894b0241001e0a281470e72184c3ae4003800602ac056876f000e000c0558300800f000c0568007013a0d7c04e8001000e000c05680a500e602ac051840d0816044c36e807700c6245c41983a70a3a028410f82c10c15044e0038107013b000c056891b033a000c052824d00e606dc00382a704f901ce0ca86f500070274001803b11de000a014c2bb0bd1000e0398001081a00a40018111870620e2014c11f0051015e0418056805301cc04e8007000200a44ac80c101ea0c6448e884e81eb104403b82cb0f1a0aec02b40c19286204a014c07301821fa418b802902861fca060c3c5022101ce04e8073007601cc04e821c80e7001c0cb8073020e20c2039c1970182055402e80430226027403986b101a2023c22284b3093e110c2588439000e1034205822300ee0cf44198069122e03d436e4223823e065e03986b10fbe1fa403986b10fc2027400380010822065c04182cb00ad065e358840d04be0e0c21440c182d601ce03980c1023e20c2060c073106201cc3e4807302aa017402184510136023c0898007032e03044298443096211fc206840b0cd60efc0c9877e832f044c04e8007081a104416582a50ed50306033808f088612c423f840b081e0bac0ed824b02c6020c0e281c9043101ce003845102aa0174021809b011e112425684a7018201cc15040c188a2055404d8007081a088c02e80c082ab050409b877682270274089803b11de044e04e8807013a044c00383770d620d82089c40b02aa02743ff814100ba010c085808f088a12cc22d809d0ffe0504003805d032e1ae408980bb0e010dde20687b90446204a1b0c40d081e1ae42f9435f820e1ffa19fc38f0751027604e81ff009a001c000840d016a1494050433d85aa0bda08fc007020f10342078440813b047c207820100020acc162809d000e1034205833d016a007c0ca80a10f9a041c033851f074e1ed219ec11f081e080400082b3058a207408f840f0402000415982c5013a001c2068195020e0e7c28d8303816a0282180c0010402103c15982c50ee50bae2fb808e857b07c4484411f823e001c0ca883100ee1f04153c40d0445047e0038001081a047c1c1819512b2217c18c827c823f001c000840d081e047c05a85f30a461494050827f102d047e0a0805d0086065404d811f011d0a8e0938376823f001c206827d0446047a150c7d506f20ce43e8411f800e10342078441023d0a6e259849e850301a4180427d881a102c42986690cd60efc33642518086023c22184b1085e014c00281da849b1ed409f86ce84470e7c334421d841e00044964203881a102c48c41e784a6075e1d385d2836f1fdc09f86ec835b0aec2f541958816080a0b5c40b02ab08341e9414380d21034205800106fe0c74180400780e6001a08fc447095e11c422184b1085e1fdc033847d0fb20a4c04d80010086102c20781ad03fa05940c381c7031203a400e80250496094c06f873a822300a40cb87e880530c44014410b83da07dc3dc4073881a00041c14029832e1fb2003c451005201cc4278111023e001c41c810b10be050c0fa831900ba010c0b4839f03b5001e08f805d028209fc003411f814a0652003c85f03ea102c206884f063201a4021808f088612c421c8007101e245c07a86e8800f217c427831903ea010c0478443096210bc22384af092e11c40ce885f03ea213c18c80010086103c3ea8169073e063c27d82e70496094c003873900a203a4072411188a200a442f8073109e0c64034805d0fe611f43ea81f9073e055408888390282047a0aac0290fe601cc056825103fa203a08fc29b109d01ce0148073015a047c407413f83fa075a039c02910ae01cc09f883882871f5415e8222827f1144014803b0002103c10084630565044602e80010086102c207806708fa081c3ea81c7056e07e40b1824b031211d4254844b011e042e09b878880e71144014885f00e61ac421f87f280e700a43ea845110be0c5402e8141008607ec0478449095a122c1b18073054e23a412a824d07460f7a039c05d028207ec13e839b02d500a62288001021600a4039813f02860294088820b003e088a0a1c02908a2042c039813f00ee07d4034895902860174021840d0816023c22184b10872055411187ff01ea04420aac10b00e600040ff801e827f09fc09f81ff0356245c207841303c2167c0cc819f05021fea09fc04d08161034034800106020c7c05040f5839a108c0db40738052042c22880f500e604fc052811104020c0a09fc451021600a407a807300d210342058305059e079c4ac814300ba010c0478447095e125c2d6845100ee010c418821d0f8101ce0d5829304fe0844205840f054601ca07ac10b000203d400f830281eb00a422880f5027e05544ac805d028601dc0fa8043011e111c2578471054200ec3e04155807620c209fc10b0002007e034840d0816007a07ac4510816042c014814300ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c0228061081a18d4091815b08ca12b4224808f06260e0c35d4009800200240cd86a48013000435480030c260fb41f58269020a005c3098001081a1a6c35a86930d16011c0fb80610276094c0ca86bf062a0e9c34e822b03aa04fc0e486970d0a029c01c800905de176a001c0010d1e002c47580028017104400582cb00061ac4207801b10121e0c3f682bb04ad006e001800b08220b2c35880010d4205ac039400b80021aa400086b5003e000c35880010d7e10fc34e40038076006c003809b013e025c2088003059600a4000840b081e03041b981510016070c03b869303920fb41f5826900ae0d8c085814100ba034415d80af0e860bc406d83a301b21c8c12785d681b71f6406cc047120103461f683eb04d2015c1b1840f0f7224342eb85e306ca175402b81090b1202042ec400b87da0fac13484110596042c205840f01a203643b4876b0f1a1c7c129800a81b3015c0a0805d057602bc3a182f1033a01140478449095a122c06c83a70f6a094c2eb40d982821f643fb8253052d0346205840f02261ae447840c18006000406086a08137000c206809b0706030620880030596000420686930a520a9204dc0010d41020e023818a80ef019c209840b081e24a40e140738002102c20786bf0d3a1a4c1d3827f035900a620580d9085610341c1841100060b2c000840d081e1a7435086930a5209fc0144003800600ee000868e8007006c001800780021ad2001c01f01360fb41f5800304d2001c0ea813f02620174000840d08161a6c34586bf0d261a5c342804704a60c5401c8127014e161c2ca82ef0b09001e1f683eb000609a400f80068007000c0a880010a521aec34981070d3a04fc09882a30d09007e215800280370004354400b84fe075a003c0010d3a09fc0034003881e000c205806703fa071c00e83028013160c03a40078002102c207869b0d16079c35f4003800606541e18001081a102c20786a90d6a1afc13f83a70be2247429440038d3a000600380090002103c10582b704b20acc2088003059a0004003820b0035000e00380090002103c10582b704b2000c3a640098012001c01d88ef000d0026003800300020fb41f5840f04020acc15b82c502be099a003c00300021034205840f000e1d3c0328121004e240c0018007002e00243e086b10fc20e9c0b580768013000c0038227001204e43bb4009803e001c3ff8003044e1034000870901da1bd40bd842f0962110c0f580610086023c1898110800f007c0018001081a020c004804d0d6201cc0b580070816103403480030002103c0aa840b081a01a4000840f001603040018001008610343a5871b0b521d840568319011e111c257849704060b3c172834107061d72005c0030002010c309874b0b521d840568319011e110c258842f0406009c3a98035079d002620680030002001c00f810b0006002440387570f9202b4309800a8013007c041840b081a01a4000840f0012030609080270609002608584510006010c3b0874b0e8e254c18c80ad04a224c4004818a8107000c00b845101061ac410f8613036e114404186b1043e1034000801f0dea184c1b3804301821cd438987ed006203b402f8543011e25641c188568183114404186b1043e1034000801f0dea184c1b3804300c203040478313062a241a060c003002e1ac40ce8043088612c421780c1074e050c37e40c1888612c4217804302861c62041c00300021034003801f08a2026c06886f50c26036c228809b003e034430983ed07d609a4001801702da020c060831505e203d2041c22b00c2103420780650002048405b86f50c26010c0478443088e12c4257842f08a608740c78083092a1c8c08f86fa81070184021808f088e12bc2388443096211fc21c81c90006005c10d8901077e020c0ed818d05de00140b2825300ea1c840ec86c0831f010c3948701032e1ee20b6c40d081e01940008121016e184c0b6818e81a3000c00087610e961d6c3a38061062a03440568043011e110c258842f015a000c378817b01ee1cfa0cec19d0e75044e40487db074e204a005c73300161c3a06dc7cd0e6a1c4c005c25301da002a068c40d000f0e0c00340738b6603443ed401f8006005c000840d0816103c0ca801f0e9e01dc0328121004e01cc1d3890280e7007c03981fd0fc1007e0ca800101b61ac40ff801b003d036e0018001081a102c20780db022601a40aac3050eae009c090411381b6065404d8001081a0fb41f581130c26006c134838302a9063e021873b0fee1f640a28253122a08720aac1fd081a103c0328001024202dc3098003002e010c003815502da1fa43e687350e2605a412980ed01aa115425684730bca0efc0c7416d881a103c0328001024202dc3098003002e010c0308315074e1ed437e872501da094c06a8455095a112404780ab0ed505560018007081a103c0328001024202dc30980430fee217c10e805f12b211542568449049a023a089c0030ead036e000840d0706065404d80030002010c206840b000e036c0348305004e0b3c47a876112a60c64173852f092e12bc223808f014a245c36240db87d6065404d8003002e00041f6816d0446184c00d826903fa044c02f80db074e0f1c42b81550e69036e206840f00ca000409080b70c26000c003873b08761f6412980db049b02ac3c642238006) (ReplayFast.packedGroup 6 0x25e066809682e316640668644823305c4102811884df0d2c2a9426986a21742126c15101c105a60578168843b011c1374075876e087201cc03900e900460238010847f00cc13441ff806e07fa0c9c0af0325067618a819c831b05340c641c1829a0702086c205021900161cf8004847b082405040d382ee034a073c0cb01cd08a607b803103e1066e168819a802f040c00b422781660222112c1cb001504c610483ab079900160028130844318fc16d861e827f05c409f421d8372077a0fec349069a0d3c31b41cf844a0f7a093c39f024d05a6095816883830da4039416983a201c2008c05f02d2004203ac1d100e906260b28188828b051424041ad87ba08fa0c6c36906fd003e16a818c800b003c002821c830b055421840f385a207f2078c86901e6218a076c0ed01e203dc44b40ed914603b44564131835a020a093c1f9010502360cb808d010504061c6839481a70e5c036c3db080901661c58394800300040318067044205fc0ee402382fe0302000c503000214da009c3ff049900060098001004601641458127098a13cc03684ed09de031e1fd822680db106c1fa806d09e20424031806700ca22f444581af00de13d40e084ea80b3018c0328131099a016406384ed00da13c4084832909dd031e02c80c711c60d2c28440c780da0ff4063810901a5031e03683fd018e034e203850e818f0ca428c405986a2238c1a8840307f613ba011c4d10046073c269402389a2004c010810100da135c03284b70516130408480d31155004e01080590026008c0c284d104e6133c13c84b70452031c26980cb047d031e145806d09ae09cc2678279096e019426080c702122254069c0d309a9073e1fe8403068e13520c2c22100c6019c0ee817504e610141fe823d09c1049e1fe8404812f089411f40138026008e273827904e612ec27182250516131c063823e80270a2c1398013098613240bb823c802709e4009827303920084031802300ca049c04b8275039e220c44280eb0972061425e8177110d025e0938099012e018c13f82b70511073e0e681cf025622e40d088b484eb018c032886d039a073c44e81a11131049e033829704ea049c09488a084eb0a5c031806710ea049444640018132025c03482b7000101b6034806500d9039e19383490665016627f80590516132c084852109ee08a4034806501ce039428a8373064a0cac2868285097e09d427280cd047d0a1620080d306920d0a02cc06300ca016409884ca80db0cac072405980b201b4031806700ca09e413984bf09ca031c4368899039e226a036c06300ce019413c81a104e612fc27280c710da22740e6889a80b313dc1148285053a0a7c13c84db00c6019c15084bf09b612d415c806900c601640338065034205fc0f084e5076e0ee406385310a0e21b444f889d00da0bb448042a18442077214bc06300ce019444488b70256226a146c22905190a3e1c6839685130a244528129111d0a3608482848517018c03281308043008404b80e085130494093887a84fb011c0b2814284df07dc0a3895e84d305940bc426782de044a12fc215057d096603382070141095e1988051089e033a087c1e902ce072c08742518292030c070424f82960a2410382ac82430a24090424d87160f7a124c38b072d091e0598322848b08bc14842438656035a08fc22f023d02060408132845706e41484227868e100a111c1b90235087e0dc808e843b065c101c09d00a507fe095807083fb00d40cb809d00a107d60a480c300ad07c615d813b007506fe05681f102d206fa0f3c42f00a5007e1c9801e83b705940c382b10311037e0a880de83b30ed407a41d7814a00bc02841d583ea257a022c1530089071e168818e838b053c02580448387083c1e841bf839a00bc0df414180a60ac40a041c1876a10620dfc10f08da01420dbc46d00a5016e054803903a2016a0dac957032d016e02d893c835b0124498419383da064a0cec06105ed014e021805280ab010c02a4051808601420c4c047031101d602d8074821f017c0da405d80ba043a0cdc04905d1065e02482e680e3016c038419580c20bd20c7c04905c9063603082f282af12c40ab41438962050a0c5c4b1093905ee24684a482db12a4235416b895a128a0afc4ad08c90046259801082ab12cc2484145896611a2008c4210021050e20e8010807702ac021803a8283011c15e4029826e00a209fc0670381048603388ec810f018c043411f87ee091a08dc40b075d046603381c68227019c0df411180ce070a086c06711c9042e03381c4820f103c14640f588160eca073c40d06dd0396206837081c710341b640df8096037a070c04b01cd021603180848113018c04440db8096038206cc3f5066d035e1fa833481ab102c1d840d188160eb2062c3f7048903061fb8248813f0fdc121409b881e0a3a047c40f051501de03280c480e7019408d405780ca0462027c04d11b9011610780a0807709bc027402980ba02ec092810c803f0e44015401b8096038a00bc04b01c9002e0f680af05760862004c3b703c1001e25884588007016c05481d1007201c2000c0030012001c00084110d521a840f682cb00c2184c00086a1089a1a2c3498045028a0aec34480b901d6002c0a686bb0626023c2218447096212bc22f845302c2035406b824b06ea015a005c0010c26)) (q (ReplayFast.packedGroup 6 0x4e0e380350025077603181dc83e707dc0f988c483c710042f3405d826e0172007c311001d00be017836c839b0ce41af404d809a0d320a4c149121501c60e6807081930c9c06441db8cfa1a041df867e838b03d406881b384120f420d7c1af06a20d142d341af85d6169202ec0f700b902ee05d8256831f080c0c74187876e06e40f140dd81ba08d413a417b83fa05ec1aa83570c450616186828082f707f432881fd06a618b20b6c16d0ada156c1a2856482db05b4172855482db0d44137416b88360b220a7c2e901f903fe0a9838081a70edc0dc80f481970bec0ec405b8256016a044c30d011102c643e80b101962202058c86101a602c443981eb01fe00120a5c05f008600cc0e5816700a610bc21b8425090e043c0d980bd04320a641e08156817b07a405e410982da10da065c0cb10ee21e443780ff077a0694430887110fe03ec0c38437090e04240e1887a825302ac07d805082130f540c940ff815a2182074c14f01c1034e43b80cb834e21e205fc13b03da055a05ec1cb043502c60cf8878813b177430882950be9020e34f82bb0d4d01d6302858d019a16da037c2f506c101b6148814b011d0196032834706a21442032c5090696142a025c1af00d2018c033806500de224c44482ef021213f2000c04b0001015e1e880d48097019c0328244805b039402b80e2803b06e403a81e301620212001c003054a0cc400e80cb0aca1584010c06d072900761fb85c707ee0d542a2400382e6000a006c16503d6020a001c0e901fe040c13880210006067c0d281a7003a0032009c09d00a900360598013007a0032009c6ab0ef21f0c400883d015607ac002822910860714416400d866200b4357877d100a1e8c3e38055015607ac0b281db085e10c412b893302aa003405f80bd0106004c170402d866202cc168802d060e0c3416e824f091e015447c818f0d6500b601680550d221a6434a869f02ca049c05786bd038a1a9c191813b05760e140ad835902f6119a016c43502d60d641c28322803b040c00181a7034a067c13880ff004203a4059801d0efa1de43b687670d221d8c198803d015a07ac0b2812703b601543c58435038a05ac3ba835b04aa101200ec0b30246008402583e507d20f9c09280d3060e0c3416c8129029207d4061801d005600b412780550d561acc3578185031e23e4247424f885e10c447c8155030a20f40c7883e830b0cc41a182dd05a6211a094c7510d1a1d5401e8343030a0152069c0b3082e089c04281c903be00b412887510e8a1d040b280d300aa1a32069c42f086e23e424380d3031e1d6409881270ebd034e40287550016093c417400381d2040c138836b0062015421a816b0862259409980ff034a069c00182510251000e20b81e507ea0fdc001833106b616042c880d30aed000e3d086df000620021b5c133082e0fdc3488683034a069c095869503ca1a7c2bc81d111e615f2152c3f50c5a23cc313428386aa15820ffc29505060afc0d582a482f3084c0ff4145815a07a40b38033039608640a2817880b70aec0f6805a819f0dac0c340b9817204e406742ad881e0ab414843498cb615c41a4863e800b0c64002436d814a014a094c1290e7a04ac361412982520494363412786320b440934071805e01c2039c35d00e50dae22e821886cf07dc0ab42d585aa0c440cb4057829a015a06dc0c301b50d9611880c486c7100c1ed839685eb0bd429f83510a750d862d285af06a6150217ac35706aa168a179c2f505e509ae135822c83ff0e340ff8396848f0c341234335808610b202ec03101760494055805d066a01421afc317038d0d3603382050141063e18882d5031d070606181c084af00c412b434385a20cc416e434191a2094c46d427d815a014a111c31902ca049a0f3c03304fa079a0ffc27902ea06ac0ef4169876e088a054c03702d100e60548038836b029c0ff4127873e06d4093433384660312064c0c906650c3e0318069061d0cf6032806901c90cd6497843081e30cd430d40ed81da03c4432433780ca019c14840db8292036a117c22f01890b5e16b82fe86070c0c2da43358c020a542f343038cfe06bc3004231846208cc01542f786060bda194c2b908090bde17b860486070c0c1a3830306aa153a18ac2c10c5d0c16182834706aa159a182c55d069e18ba181c603069e1532180c6450ae60d2433142f78c120d242a842f585ea0d1c1aa853c85eb16841a7853a85e716942d383490a810ba6128812e856b025404982b48403080415a409f85d2027a178c5b50c36097c34041cf871a073a147c3bf051d0bb61a582690b790bae1a583510b410ba60be818300550b9e1a5862e851f0a3c1eb81cb04f10b961aa83470abd09e61c683a883770eec20c417384f2040a00ec01d02e606ec0504215880606c61fe83f90bc1057611b82390055033e06781b102b9074e10a81d2859f0cc420442c5842a0f5a161c17704910b061fd8404857b10141fd864885730fe41fd865c856f08d4154808e85670d2c31442b1856a023a120c3470ca5074e16181d30256090214bc2970c610ab61b583f2854f0d1c2e2404180820212152c21303bd0a261448670854708d4155808e8543023c0a58072853f238406b429d868e0d44325429786961892144c3450ca90a16066811c84ff0d1c32641ad835a101213ac2ab04c9) (ReplayFast.packedGroup 6 0x22c0ab40a38116240204cc0ed01fa15d2047c2bd0cdd006610183bf0031022e29a840507f6145a044c06700d2026402b40878e061c1420c408583c61992023c04706cd00ae06c82c1000200ac0fa81e90c5e040419881ac80fb00042e7406381660222030c03304aa05aa028c17703a5011620c83e9011d00f6056810f006606da018c07d03c1006606280c0800f22fc0188019119e232c0038313027a018403188d0806300c400388cd06722342018c08b10ce229c465803d0032233c003831302fa014421788f9038e2332003c019119e001c18888cc800f021446a8045119204ec46888d30032233c03088a7000e219c01880ab010e07cc0fe814d117604940514085810a232a043c043084e04a2042c045119207ec09d88d10032233c030806390ce017e02180ab084e01c2022c8d111a6006446788a7000e054c12c88c5119600f419882d310ce040c02180ab00e210bc218825b0316055416e83091122018c02288d500be067409b813906ba22ec45781490186099406f405d832602fc23f403781ca0dea00cc03711220c3445380871176021400c82ff10ce0d7402e88be810b00dc4488007010a048c45f88d1010e02d445d40878f7a1eec00380371122021c46988bf10ce02ac06d4087861a0da40a68179030a006404383b7070e0dfa01bc8d1114e01ac01b88bf014e04ac08f88d3017622ec4658331024222bc05c83850319048609981c0817722fc453812b0175047e43380a501b723444538867006205f4028842f11f2232c0e688cc8177234405ac8a710ce02ac051c0bb119501c601a812880530a9408f400781662244433817d03ae22fc06d843502be10c44b2842f000e05f443388bf0166224405a88c701460254453812b015206d40ad80711182072415d88c504ce05bc464827b024200a445d417d90ce22fc07b88a681b704dc09c88bb115e040c06d417986d20bfa02fc05f03a905d602480610622257a0b5c1eb031105661df8178829f0ca40ed414b8cfe0c0c19f867c828b0c9406b412f846a087a08fc5cb04d2170208ac62105b6191a075c3b501d5044e03381dc8213045414840cd8012068c0c340c5853a0312063c1b90529008601082c10cad008606c80010212008408980c7035a033430e40c78b72031c2dd41138afe09d42c7410981b2008416d831481e30e4414340ef815a052a00ec13506f900560dc801d002a006412180ef07de0a8411540ef85fe034a075c2fb03890326144863a818b09fc31940c18cbe19cc1a28640813f19c42cb81590c1d006e0d785ae80030004116801a809714c426584ff09b6141c0258520805719841a38642800309b40d88681000203040d8801b03b600ac15780f10796027c0bf88c3039208ec06281a7033e236446b886b042e00cc0848052818b000411d86150c1e09e40d388d9028a21aa060c02b000203040bf83b70362180430d81ff0bcd03060158001013f06c407882f08057006c0d2811e804701fc015401b845e0314011814f018208cc00d8001055e08f404f88a901920c142ba80ef116103260cc8244813b06c42f34023813a0a9c011809d01d6032400081b103b616d434082c50c350326060818302fa08fc14f80c881d7030411e8175036219e41cc8249044103261da81d90226034204ec22f004608f40608175013a03ac2ba409d800208f40608175013a06c406482f305ee097c18040c98cca191c064859a813b0274078830506c5027e0d880f080cb090410a402d80ca143429383450a290006000827302050006139826f07ee008c06283ed00020c7420d81ba800309cc13780c1030609ac11780c5025e000404f82ab046208cc1f8802d04ae07e414980ed02d5095e0ba80eb81d60852016c2fd005907e620d82c681d707e412480ea813f027c06b416b8a7215a42a3828d0a9504be0b5812f04ad09be139826b055608f40b680ed04dd03561e880d4850f0be40ec42778cee19bc1ba866484130ed4104412f850e04ba137c26f0ae9091612280ed0a9108fe03482f904ed0426084823e84130f4408d41138412044a06ac11b01aa01a400f429f87de03120f4c63d068e195a0f1c3fb03c501c60528070829707a40a5418f806a063a05dc0f9017502fe05780be803b0edc00e41f9853e0d22067c0ad019d00160fc800485570ccc00d429580da0ac213bc2770529027e13983f1065e0cb404f41b183621012153c277045d0a9617685bf06a20a9a14ec35105650906152835104810a5e14e829685070a0c0ef42a9812a0c8a152c2e70c710a0e02081e081d703ac1418624853f0a7c313834f0ab10a7e1aa83470ac5099615482ab014103961c0814d01c9041e11a8265020d0a660a980a081d70d3c1a38556817303ac05c424f849e0a7a0fec24f03f90a5612783648463093c118415d849e057212cc24f04b1011612780448143093c0504281849e193a015c24f0055099606d826482d3007c0b4417982f20f5a13ac2cf0359007e127801e813f093c04f422385a2088a137c2b90805095e20d82cc84ab24cc217827c84a30d7417f424f849e14ac12782c10a25093e4798532848b0d04459423d81ae0fc4062421b837a0a4203bc32b00ed086616d830a82db05ec0b642038c5619d433183450c8900260dc800883fb019c11e41f7815a010c0f78319123d07d62e483470b85))) (q (q (ReplayFast.packedGroup 6 0xca433f400f865216d2005c3290ba1000e205800b01a60b5c06981b900050036187824e8007000c156400b80060fca003c145039d00161c98025037a08dc04580cb0541000e0018007000a1eac420800b01b61f3a005c84b0446070c42d4005802e000c003800b00660044007842f11f224cc00c8087001a20143db880105a20012006c00d00261f0c16882d5039a065c3e587d3063201a407687d68023001c0018017001600cc0088067033e003c21788f90ee202ac07d881b103203cc0e68319104a03b44144011802210bc007c27d001d004610588f9003200443f187e7039a0b543f887eb02a601a401a40198f461e8416882d5039a065c3d387ad063201a407687b0802323e4021808702ce0044402880105a2066c05c833b016e1c9c13080e8802300f41d0802b0cf9002e00b8003000e021c1f283f5082e0fdc01981c3001605b40bd802d019200a402a842f11f200740d4827103620b0c00d81e503be02cc12382070532034400c8010803b067c081400b800e000c0e183210016054c12c841707ca046c015841707ca046c04381df03b620443d887f5039616d200bc0070006070c35e803f033e1a8a009c087100a00343e3400f810e04a43b6400582ca0232001c003000a002e20a8388800b000c1fa800b000a1aac35b80c904820452002c00700660aa41e88013048e003c029842f11f2007400881fb000a00bc0cf882480270f9c003803305520f4407180fd002602b4029842f11f2053c0084013810e202c406802b04ed002e0038087082e002c0f281df0166091c07e83e100060f2c00380870042004c00b80ad006e2042009c04d0232013c0cf80dd020d002e18384150006001c04383e3082e002c02281b30066004c01d869e8027021c1fa803910022014405880d10220c6419c817b002500e60568053085e10c447c8965003a00440f6802f0f5a02b401c86e701ca091c07e813e805f051c18d80c080170f9400184170016071412380eb07420c1c0038087008e0124104811b041a00bc405880d01be09da017c3f5005e1a543d587930d9605ec0df878e805f00bc341803d0da1012604381b310221ec401786ea808f00cc1f28417077a046c0868037007e07bc002403f8d561abc34a82230d3100160078053085e096c47c801d000a21343e3831b017500160218319000a029c0a387d2806f021c40088050f2e088c3db400f810e02b405286d48017000c04383cb0016003c102810b02c6008400b80ad1002201440881270f6d005e1e580070066014c21788f90022076c015884b000a1f3a008c85110b6210c0e6885c801f0f2c0438211032206c4008814a8017044418f80030796001c0058087014204d40198021001e202c00b881080430f2c35b80170d79003e0568053085e23e400e800f0f421e8c3d581cd0f590076416882f106a073441b400f815a07b4060800f0fce0c5c3f8400f815a014c21b848701de0f5405e400b882e0244044800b061e0c8a005c3e9066e021c08983e7067a0c7414580210095000e0038033007e011c001831d007602b4029842f086210d421b825b031625940af848700b602b41838087082a0b2c01c803703da002c3be86c7061a1e04007817506ba007201bc3e70db60c3401b400b81f602b41fa83f702760aec00581f102c2181c0918351013e05dc2db403b810e0c74183800700661aac34886a70d5e1a54057808303da04ec017804905a21a0c18686b3062205d402e80b50146256c249829b05aa0b7c14781948007001c01f80030075016e3d1879d0ec604ec0c980fb018a0f52023c7ab0d6e20d44258785015a07b409d8053018210dc18c8311090e216c42a822502621fba001c0030f561adc41a878503da0aec02d822901ee033c03086e48007021c20a82cb00660fd402380030d561a4419880830c0d011e043841505960fd43d0879d0ec60cc415d8606800702b40018087082a0b2c02f87790efa0cec16887710e3a067c0a880470ecd017e0568053086e121c218896501f20fd405480630662017c30382bb105d018e41686df03e2002c030c1230392089a02fc003067602b41fa82d10662181c15d872f102a05440cf87bf008f018405f824b016e038201dc0330dee1c2c38687070de61a1c38a81ed02760aec07d805f019e00ec18881c903a2048c3888063016100fe04380071002201434f880b0eda1ff43cb82d1015601c409d842f11f224cc3fc819f0f6e0594046804705c6000c37f403380661aac01f8694805f0fd4043841700d6074401c81e5087a096c01786b700de006c351827100c903f61f28417038903b61078153006b0a0407f4007834a001c40c401187ca105c027811b03b5001e35180110332001c04387f9015a20a4002881a802f00ac0ed4011810e06641f083e90ff21a8c003881b015a00d40f582d104fa10bc218882311f2073441281c304c6205400b81310fba05040088253016e0934395401790461a8c01a80870ff202b440f8311031e030409a833b002e1caa019c03500661e82043c087034e040a072c85d0fa6001442640c9852e0322043c1a7065215d43b88415082e1a8c07b808681bf0fd412040db833e208a045c2370435011e045804680bb022c02e405f8116017a062c08b03ed03060458334817f022c0f340bb8116087205cc08b028502d60458786814f) (ReplayFast.packedGroup 4 0x340dc812f076e00b40358003045a004403f8079002a0a0c10980168023001c0068003046a08ac00280c3007900160dc82b7076e0352001c007001a08d411581b9056e0edc0448003004e01140178007076e0224006812f00f60992001c1b9005a000c00280f10045000e0168235037204bc12e83b70006007c03c81a7050500360168007001a00040058043002500360dc83b7011200441f7823901ea00c404d80cd001a024c03c8073008e0572018c2b5019a00361db800d002900460dc83b7018e087c036809504020a0c0068008800f004401c8006802308d401a40078062004404e8001007e001c0054035807e00c400880350356053c13c4035805a0a8c148807701ad00c60148011007e00dc02c8159077200d2017c25100ad00b6014802d029e0f52016c02d005206e401783b707aa0f641de8213006205a2023c2fd011d011608b808e8087006c04b809c80830004005401580820052006c00500fe0032017c2390211005e149823505220afc0828017005e04b201fc3290cf100f6194809880770ca42ba40398652021201bc3290cf900d6194811480670ca40b8402f865201d2016c3290a6d00ae194861a80530ca4340402586521882010c3290c010076194866480370ca43234019865217f200bc3290b19004e194859a8023)) (q (ReplayFast.packedGroup 2 0x39c0b9803a8003000403e8005000e0004019811d00060062000c02b000e006c000804100260a140104001800e004c0008003007e002c028800e800f001c00d8025026601ac10c803e800f0204002c0290056237c0074003800e000c0048187034200f40038003030e003411a822b018606040024003800e) (ReplayFast.packedGroup 0 0x1b20104000801b003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17153 : (runProg 6 (evenMask 217) (s17153,get4 s17153 0) p17153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h100 h103 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s17153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6502 u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u71 Z1163 71),(R u57 Z3034 57),(R (R (R Z5586 u63 63) u124 124) u127 127)⟩,⟨⟨Z293,(R Z6900 u74 74),Z293,Z293⟩,Z1464,Z3546,(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127)⟩,⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R Z1921 u103 103),(R (R Z4418 u63 63) u127 127),(R Z6128 u74 74)⟩,⟨(R u84 Z902 84),(R (R (R Z2452 u103 103) u107 107) u127 127),Z4942,(R Z6326 u80 80)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6548 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1219 84),Z3319,(R (R (R Z5752 u63 63) u124 124) u127 127)⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z7070 u74 74) u80 80),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,Z1574,Z3668,(R Z5988 u68 68)⟩,⟨Z651,(R u104 (R u100 Z2074 100) 104),(R Z4644 u124 124),Z6180⟩,⟨(R u84 Z1007 84),Z2719,(R Z5268 u107 107),(R Z6370 u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6614 u98 98) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3378,(R Z5784 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z7491 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z4056,Z6036⟩,⟨(R u7 Z719 7),Z2207,(R Z4782 u124 124),Z6238⟩,⟨Z1072,Z2828,(R Z5380 u124 124),Z6416⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6713 u68 68) u74 74),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1384,Z3470,(R (R (R Z5813 u63 63) u107 107) u127 127)⟩,⟨(R Z541 u107 107),(R Z1736 u36 36),Z4256,(R Z6076 u99 99)⟩,⟨Z783,Z2310,(R (R Z4870 u107 107) u114 114),Z6292⟩,⟨(R Z1126 u94 94),(R u121 Z2949 121),(R (R (R Z5502 u63 63) u115 115) u127 127),Z6460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6512,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1171 71),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5623 u107 107) u124 124)⟩,⟨⟨Z297,Z6920,Z297,Z297⟩,Z1487,Z3609,(R (R Z5960 u68 68) u74 74)⟩,⟨Z609,Z1931,(R Z4556 u107 107),(R Z6136 u74 74)⟩,⟨(R Z938 u20 20),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z4965 u63 63) u127 127),(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6566 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1248 57),Z3325,(R Z5757 u107 107)⟩,⟨⟨(R u7 Z337 7),(R (R Z7128 u28 28) u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1590,Z3756,(R Z5996 u68 68)⟩,⟨Z657,(R u57 Z2095 57),(R Z4695 u115 115),Z6192⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z5284 u63 63) u107 107) u127 127),Z6380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6632 u99 99),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1340 u74 74) u94 94),Z3386,(R (R (R Z5795 u63 63) u107 107) u127 127)⟩,⟨⟨Z453,(R Z7588 u28 28),Z453,Z453⟩,(R (R Z1655 u80 80) u94 94),(R Z4100 u114 114),(R Z6044 u80 80)⟩,⟨(R u71 Z742 71),Z2246,(R (R Z4812 u63 63) u127 127),Z6248⟩,⟨Z1076,Z2848,(R (R (R Z5389 u63 63) u107 107) u127 127),(R Z6424 u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1393,Z3489,(R (R (R Z5831 u63 63) u115 115) u127 127)⟩,⟨Z546,(R Z1789 u36 36),Z4319,Z6092⟩,⟨(R u1 Z823 1),Z2336,(R Z4881 u124 124),(R Z6300 u80 80)⟩,⟨(R u7 Z1132 7),(R u121 Z2953 121),Z5513,(R Z6468 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6530,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1177,(R u126 Z3195 126),(R (R (R Z5642 u63 63) u114 114) u127 127)⟩,⟨⟨(R u71 Z318 71),(R Z6961 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1498 u94 94),Z3633,(R (R Z5970 u68 68) u80 80)⟩,⟨Z623,(R u7 Z1990 7),(R Z4596 u107 107),(R Z6146 u74 74)⟩,⟨(R u84 Z948 84),(R u121 Z2550 121),(R Z5015 u114 114),Z6352⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6576 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1270 121),Z3352,(R Z5768 u114 114)⟩,⟨⟨(R u71 Z363 71),(R Z7248 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1602 u127 127),Z3866,(R (R Z6004 u68 68) u99 99)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z2151,(R Z4716 u124 124),Z6200⟩,⟨Z1038,Z2769,(R (R (R Z5306 u63 63) u115 115) u127 127),Z6398⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6650 u99 99),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1355,Z3422,(R (R Z5800 u107 107) u124 124)⟩,⟨⟨Z493,(R (R Z7593 u28 28) u108 108),Z493,Z493⟩,(R u1 Z1663 1),Z4196,Z6054⟩,⟨(R u71 Z749 71),Z2254,(R Z4836 u124 124),(R Z6262 u98 98)⟩,⟨Z1088,(R (R (R (R Z2876 u103 103) u115 115) u120 120) u127 127),(R (R (R Z5417 u63 63) u124 124) u127 127),(R Z6436 u108 108)⟩⟩,⟨⟨⟨Z268,(R Z6887 u74 74),Z268,Z268⟩,(R u84 Z1428 84),Z3501,(R (R Z5841 u114 114) u124 124)⟩,⟨Z551,Z1885,Z4340,(R Z6108 u74 74)⟩,⟨(R u65 Z849 65),(R Z2346 u110 110),(R (R Z4896 u115 115) u124 124),(R (R Z6310 u28 28) u80 80)⟩,⟨(R u7 Z1141 7),(R u121 Z2963 121),Z5562,Z6482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6538 u28 28) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u20 20),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z5651 u63 63) u120 120) u127 127)⟩,⟨⟨(R u71 Z325 71),(R Z7054 u74 74),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1556,Z3649,(R Z5978 u68 68)⟩,⟨Z646,(R u7 Z1996 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R Z6168 u74 74)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z5054 u120 120) u124 124),Z6360⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6592,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1280 121),Z3372,(R (R Z5773 u63 63) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z7296 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1606,Z3988,(R (R Z6016 u68 68) u108 108)⟩,⟨(R u7 Z710 7),Z2194,(R Z4749 u124 124),Z6224⟩,⟨Z1058,(R u126 Z2818 126),Z5363,Z6408⟩⟩,⟨⟨⟨Z194,Z6672,Z194,Z194⟩,Z1372,Z3441,(R (R Z5807 u107 107) u115 115)⟩,⟨⟨Z518,Z7704,Z518,Z518⟩,(R (R Z1706 u98 98) u99 99),Z4240,(R Z6064 u28 28)⟩,⟨Z774,(R Z2264 u36 36),(R Z4863 u115 115),Z6270⟩,⟨Z1108,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z5463 u63 63) u127 127),Z6448⟩⟩,⟨⟨⟨Z285,(R (R Z6891 u28 28) u74 74),Z285,Z285⟩,(R u84 Z1437 84),Z3519,(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127)⟩,⟨Z561,Z1903,(R (R Z4367 u63 63) u127 127),(R Z6116 u74 74)⟩,⟨(R Z885 u20 20),(R Z2427 u63 63),(R Z4932 u115 115),(R (R Z6318 u80 80) u98 98)⟩,⟨(R u7 Z1148 7),(R u57 Z3020 57),(R (R (R Z5580 u63 63) u115 115) u127 127),(R Z6494 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6504 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1165 71),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5608 u107 107)⟩,⟨⟨Z294,Z6901,Z294,Z294⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z3547,(R Z5954 u68 68)⟩,⟨(R (R (R (R Z598 u68 68) u74 74) u80 80) u108 108),Z1922,(R (R Z4420 u63 63) u127 127),(R (R Z6130 u28 28) u74 74)⟩,⟨(R u84 Z904 84),(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z4947 u115 115),(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z6554 u28 28) u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1222,Z3320,(R Z5754 u107 107)⟩,⟨⟨Z334,(R (R (R Z7072 u28 28) u74 74) u80 80),Z334,Z334⟩,(R Z1577 u63 63),Z3729,(R (R Z5990 u28 28) u68 68)⟩,⟨Z652,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R Z4646 u63 63) u127 127),Z6184⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2731,Z5270,(R Z6374 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6626 u98 98),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1336 u94 94),Z3382,(R (R Z5785 u63 63) u127 127)⟩,⟨⟨(R u65 Z424 65),Z7538,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z4060,Z6038⟩,⟨(R u7 Z720 7),(R Z2212 u171 171),(R (R Z4783 u63 63) u127 127),Z6240⟩,⟨Z1073,Z2829,(R (R Z5381 u63 63) u127 127),(R Z6418 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6754 u28 28) u68 68),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1389,Z3471,(R (R (R Z5814 u107 107) u120 120) u124 124)⟩,⟨(R Z543 u107 107),Z1782,Z4260,Z6080⟩,⟨Z811,Z2313,(R (R Z4871 u107 107) u115 115),(R Z6294 u80 80)⟩,⟨(R Z1127 u94 94),(R u121 Z2950 121),(R (R Z5505 u63 63) u127 127),(R Z6462 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6518 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1172 71),(R u126 (R u121 Z3155 121) 126),Z5628⟩,⟨⟨(R u7 Z305 7),(R Z6922 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1495 u94 94),Z3610,(R Z5964 u68 68)⟩,⟨Z615,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z4564,(R (R Z6138 u74 74) u98 98)⟩,⟨(R Z940 u20 20),(R u57 Z2509 57),(R (R Z4978 u63 63) u127 127),(R Z6346 u80 80)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6568 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1253 57),Z3326,(R (R Z5758 u107 107) u120 120)⟩,⟨⟨(R u7 Z339 7),(R Z7178 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1591,Z3821,(R (R Z5998 u68 68) u98 98)⟩,⟨Z663,(R u121 Z2115 121),(R (R Z4702 u115 115) u124 124),(R Z6194 u28 28)⟩,⟨Z1023,Z2761,Z5288,(R Z6386 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z6638 u99 99) u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1341,Z3388,(R (R Z5796 u107 107) u114 114)⟩,⟨⟨Z456,(R (R Z7589 u28 28) u98 98),Z456,Z456⟩,(R (R Z1656 u80 80) u94 94),(R Z4116 u124 124),Z6046⟩,⟨(R u71 Z745 71),Z2248,(R Z4824 u124 124),Z6252⟩,⟨Z1077,(R (R (R (R Z2872 u103 103) u115 115) u120 120) u127 127),(R Z5401 u124 124),Z6426⟩⟩,⟨⟨⟨Z247,(R Z6855 u68 68),Z247,Z247⟩,Z1421,Z3495,(R (R Z5834 u63 63) u127 127)⟩,⟨Z547,Z1791,Z4328,Z6098⟩,⟨(R u1 Z827 1),Z2339,(R (R Z4882 u63 63) u127 127),(R Z6304 u80 80)⟩,⟨(R u7 Z1135 7),(R u121 Z2954 121),Z5517,Z6470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6532,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1182,(R u126 Z3197 126),(R Z5643 u115 115)⟩,⟨⟨(R u71 Z320 71),Z6976,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,Z3635,(R (R Z5972 u68 68) u80 80)⟩,⟨Z625,(R u7 Z1992 7),(R (R Z4602 u107 107) u115 115),(R Z6148 u74 74)⟩,⟨(R Z969 u115 115),(R u121 Z2551 121),(R (R Z5035 u63 63) u127 127),Z6354⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6580,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1271 121),Z3353,Z5770⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z7253 u28 28) u108 108),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R Z1603 u127 127),Z3868,(R Z6006 u68 68)⟩,⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z4730 u63 63) u124 124) u127 127),(R Z6208 u99 99)⟩,⟨Z1044,Z2770,(R (R Z5309 u63 63) u127 127),Z6400⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6652 u99 99),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1358,Z3425,(R (R (R Z5801 u63 63) u107 107) u127 127)⟩,⟨⟨Z503,(R Z7594 u28 28),Z503,Z503⟩,(R u1 Z1666 1),Z4216,Z6056⟩,⟨(R u71 Z751 71),Z2255,(R Z4859 u107 107),(R Z6264 u98 98)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2877 u103 103) u115 115) u127 127),Z5427,Z6438⟩⟩,⟨⟨⟨Z269,(R Z6888 u74 74),Z269,Z269⟩,(R u84 Z1431 84),Z3503,(R Z5848 u124 124)⟩,⟨Z553,Z1893,Z4344,(R (R Z6110 u74 74) u80 80)⟩,⟨Z859,Z2401,(R (R Z4901 u120 120) u124 124),(R (R Z6312 u28 28) u80 80)⟩,⟨(R u7 Z1143 7),(R u121 Z2964 121),(R (R Z5565 u63 63) u127 127),Z6484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6542 u28 28) u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1205 u20 20),(R u126 Z3306 126),(R (R (R Z5652 u63 63) u124 124) u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z7056 u74 74),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1558,Z3651,(R Z5980 u68 68)⟩,⟨Z647,(R u7 Z1997 7),(R Z4632 u115 115),Z6172⟩,⟨(R u84 Z1001 84),Z2626,(R (R (R Z5056 u63 63) u124 124) u127 127),(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6600,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1288,Z3373,(R (R Z5777 u114 114) u124 124)⟩,⟨⟨(R u1 Z392 1),(R Z7322 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1614,Z3996,(R Z6020 u68 68)⟩,⟨(R u7 Z713 7),Z2198,Z4774,Z6232⟩,⟨Z1060,(R (R Z2821 u114 114) u120 120),(R Z5364 u107 107),(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6698 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1373,Z3443,(R (R (R Z5809 u107 107) u115 115) u124 124)⟩,⟨⟨Z519,(R (R Z7737 u28 28) u108 108),Z519,Z519⟩,Z1729,(R Z4248 u124 124),Z6066⟩,⟨Z779,(R Z2266 u36 36),(R Z4866 u124 124),Z6272⟩,⟨Z1114,(R u57 Z2939 57),(R (R Z5487 u63 63) u127 127),Z6452⟩⟩,⟨⟨⟨Z289,(R Z6892 u74 74),Z289,Z289⟩,Z1447,Z3521,(R (R (R Z5865 u63 63) u115 115) u127 127)⟩,⟨Z564,Z1905,(R Z4402 u115 115),(R Z6120 u74 74)⟩,⟨(R u84 Z891 84),(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z4934 u120 120),(R (R Z6320 u80 80) u98 98)⟩,⟨(R u7 Z1149 7),(R u57 Z3021 57),(R (R Z5583 u63 63) u127 127),(R Z6496 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6506 u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5615 u124 124)⟩,⟨⟨Z295,(R Z6917 u80 80),Z295,Z295⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z3548,(R Z5956 u68 68)⟩,⟨Z599,(R Z1923 u103 103),(R (R Z4467 u63 63) u127 127),(R (R Z6132 u28 28) u74 74)⟩,⟨(R Z915 u114 114),Z2454,Z4958,(R (R Z6334 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6558 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1239 57),Z3322,(R (R Z5755 u107 107) u114 114)⟩,⟨⟨(R u7 Z335 7),(R (R Z7073 u74 74) u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1578 u63 63),Z3732,(R (R Z5992 u28 28) u68 68)⟩,⟨Z653,Z2083,(R (R Z4648 u63 63) u127 127),Z6188⟩,⟨(R u116 (R u84 Z1011 84) 116),Z2732,(R Z5275 u124 124),(R Z6376 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6628 u98 98),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1337 u74 74) u94 94),Z3384,(R (R Z5786 u120 120) u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z7568 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,Z4064,Z6040⟩,⟨(R u7 Z722 7),Z2243,(R Z4790 u107 107),Z6242⟩,⟨Z1074,Z2831,(R Z5383 u107 107),(R Z6420 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1390,Z3472,(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127)⟩,⟨(R Z544 u107 107),(R Z1787 u36 36),(R Z4308 u124 124),(R Z6086 u108 108)⟩,⟨(R u1 Z814 1),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4874 u107 107) u124 124),(R Z6296 u80 80)⟩,⟨(R Z1128 u94 94),(R u121 Z2951 121),(R (R (R Z5507 u63 63) u120 120) u127 127),(R Z6464 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6522,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1174 71),(R u126 (R u121 Z3156 121) 126),(R (R Z5631 u63 63) u127 127)⟩,⟨⟨(R u7 Z316 7),(R Z6934 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1496 u94 94),Z3613,(R Z5966 u68 68)⟩,⟨Z620,(R u104 Z1954 104),(R Z4584 u124 124),(R (R Z6142 u74 74) u99 99)⟩,⟨(R Z942 u20 20),(R u57 Z2512 57),(R Z4989 u124 124),(R Z6348 u80 80)⟩⟩,⟨⟨⟨Z35,(R Z6570 u98 98),Z35,Z35⟩,(R u121 Z1265 121),Z3328,(R (R Z5759 u107 107) u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R Z7192 u28 28) u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1600,Z3823,(R (R Z6000 u68 68) u98 98)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u121 Z2117 121),(R (R (R Z4706 u63 63) u115 115) u127 127),(R Z6196 u28 28)⟩,⟨Z1027,Z2766,(R (R Z5291 u63 63) u127 127),Z6390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6642 u99 99),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1352,Z3390,(R Z5798 u107 107)⟩,⟨⟨Z459,(R (R Z7590 u28 28) u99 99),Z459,Z459⟩,(R (R Z1658 u80 80) u94 94),(R (R Z4120 u63 63) u127 127),Z6048⟩,⟨(R u71 Z746 71),Z2249,Z4828,(R Z6256 u28 28)⟩,⟨Z1079,(R (R (R Z2874 u103 103) u115 115) u120 120),(R (R Z5414 u63 63) u127 127),Z6428⟩⟩,⟨⟨⟨Z262,(R Z6885 u74 74),Z262,Z262⟩,(R u84 Z1422 84),Z3498,(R (R (R Z5836 u63 63) u120 120) u127 127)⟩,⟨Z548,Z1874,Z4332,Z6100⟩,⟨(R u65 Z840 65),(R Z2342 u110 110),(R Z4887 u124 124),(R Z6306 u80 80)⟩,⟨(R u7 Z1137 7),(R u121 Z2960 121),(R (R Z5520 u63 63) u127 127),Z6472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6534 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1197,(R u126 Z3200 126),(R Z5648 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z7037 u74 74),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1554,Z3642,(R Z5974 u68 68)⟩,⟨Z631,(R u7 Z1993 7),(R (R Z4616 u107 107) u124 124),(R (R Z6154 u74 74) u108 108)⟩,⟨(R u84 Z997 84),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z5042 u114 114) u115 115),Z6356⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6586 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1274 121),Z3355,(R Z5771 u120 120)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z7293 u80 80),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R Z1604 u127 127),(R Z3966 u124 124),(R Z6008 u68 68)⟩,⟨Z705,(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z4731 u63 63) u124 124) u127 127),Z6212⟩,⟨Z1046,(R u126 Z2806 126),(R (R (R Z5312 u63 63) u124 124) u127 127),Z6404⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6658 u108 108),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1359,Z3427,(R (R (R Z5805 u107 107) u114 114) u124 124)⟩,⟨⟨Z514,(R Z7596 u28 28),Z514,Z514⟩,(R u1 Z1672 1),(R Z4220 u107 107),Z6058⟩,⟨(R Z754 u80 80),Z2258,Z4861,(R Z6266 u99 99)⟩,⟨Z1103,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z5430 u63 63) u127 127),Z6440⟩⟩,⟨⟨⟨Z270,(R Z6889 u74 74),Z270,Z270⟩,Z1432,Z3505,(R (R Z5850 u120 120) u124 124)⟩,⟨Z555,Z1894,Z4356,(R (R Z6112 u74 74) u80 80)⟩,⟨Z864,Z2402,(R (R (R Z4903 u63 63) u124 124) u127 127),(R Z6314 u80 80)⟩,⟨(R u7 Z1145 7),(R u126 (R u121 Z2997 121) 126),(R (R (R Z5576 u63 63) u114 114) u127 127),Z6490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6544 u28 28) u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1207 u20 20),Z3317,(R (R Z5716 u63 63) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z7057 u74 74),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1564,Z3661,(R Z5984 u68 68)⟩,⟨Z649,(R u104 (R u100 Z2067 100) 104),Z4634,(R Z6174 u80 80)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2631,Z5222,Z6366⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6602 u98 98) u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3375,(R (R (R Z5778 u63 63) u114 114) u127 127)⟩,⟨⟨(R u1 Z395 1),(R Z7333 u28 28),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z4028 u114 114),(R Z6026 u68 68)⟩,⟨(R u7 Z714 7),Z2200,(R Z4775 u107 107),(R Z6234 u80 80)⟩,⟨Z1067,Z2825,(R Z5373 u107 107),(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6706,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1374,Z3445,(R (R (R (R Z5810 u63 63) u107 107) u115 115) u127 127)⟩,⟨Z525,(R Z1734 u36 36),(R (R Z4249 u63 63) u127 127),Z6068⟩,⟨Z780,Z2295,(R (R Z4867 u63 63) u127 127),Z6284⟩,⟨(R Z1123 u94 94),(R u57 Z2941 57),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z6454 u28 28)⟩⟩,⟨⟨⟨Z290,(R (R Z6894 u74 74) u99 99),Z290,Z290⟩,Z1459,Z3524,(R (R (R (R Z5868 u63 63) u115 115) u124 124) u127 127)⟩,⟨(R (R (R Z593 u68 68) u74 74) u80 80),Z1914,Z4408,(R Z6124 u74 74)⟩,⟨(R u84 Z892 84),(R (R Z2449 u103 103) u107 107),(R Z4935 u124 124),(R (R Z6322 u80 80) u99 99)⟩,⟨(R u71 Z1158 71),(R u57 Z3022 57),(R (R Z5584 u120 120) u124 124),Z6498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6508 u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5616 u63 63) u127 127)⟩,⟨⟨Z296,Z6918,Z296,Z296⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z3550,(R (R Z5958 u68 68) u74 74)⟩,⟨Z605,Z1924,(R Z4548 u124 124),(R Z6134 u74 74)⟩,⟨Z917,(R u104 Z2488 104),Z4962,(R (R Z6336 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6560 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z3324,(R (R Z5756 u107 107) u115 115)⟩,⟨⟨(R u7 Z336 7),(R (R Z7097 u28 28) u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1579 u63 63),Z3754,(R Z5994 u68 68)⟩,⟨Z654,(R u57 Z2086 57),(R Z4668 u124 124),Z6190⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2735,(R (R Z5283 u107 107) u124 124),Z6378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6630 u99 99),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1339 u74 74) u94 94),Z3385,(R (R (R Z5788 u63 63) u124 124) u127 127)⟩,⟨⟨Z452,(R Z7578 u28 28),Z452,Z452⟩,(R Z1654 u94 94),Z4068,(R Z6042 u80 80)⟩,⟨(R u7 Z725 7),Z2245,(R Z4811 u124 124),Z6244⟩,⟨Z1075,Z2837,(R (R Z5388 u107 107) u124 124),(R Z6422 u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6808 u28 28) u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1391,Z3475,(R Z5828 u115 115)⟩,⟨(R Z545 u107 107),(R Z1788 u36 36),Z4316,Z6090⟩,⟨(R u1 Z817 1),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z4875 u63 63) u107 107) u127 127),(R Z6298 u80 80)⟩,⟨Z1129,(R u121 Z2952 121),(R (R (R Z5508 u63 63) u124 124) u127 127),(R Z6466 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6524,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1175 71),(R u126 (R u121 Z3157 121) 126),(R (R Z5641 u114 114) u124 124)⟩,⟨⟨(R u7 Z317 7),(R Z6937 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1497 u94 94),Z3632,(R Z5968 u68 68)⟩,⟨Z621,(R (R Z1975 u98 98) u110 110),(R Z4592 u107 107),(R (R Z6144 u74 74) u99 99)⟩,⟨Z943,(R u57 Z2518 57),Z5002,Z6350⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6574 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1268 121),Z3351,(R (R (R Z5760 u63 63) u107 107) u127 127)⟩,⟨⟨(R u7 Z342 7),(R Z7217 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1601 u127 127),Z3854,(R (R Z6002 u68 68) u99 99)⟩,⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R u121 Z2119 121),(R (R (R Z4707 u63 63) u115 115) u127 127),Z6198⟩,⟨Z1032,Z2767,(R Z5296 u124 124),Z6392⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6644 u99 99),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1353,Z3413,(R (R Z5799 u107 107) u120 120)⟩,⟨⟨Z462,(R Z7591 u28 28),Z462,Z462⟩,Z1659,Z4192,Z6052⟩,⟨(R u71 Z748 71),Z2252,(R Z4829 u107 107),Z6260⟩,⟨Z1082,(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z5416 u63 63) u120 120) u127 127),(R Z6434 u108 108)⟩⟩,⟨⟨⟨Z267,(R (R Z6886 u74 74) u80 80),Z267,Z267⟩,(R u84 Z1425 84),Z3500,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩,⟨Z550,Z1879,(R Z4336 u107 107),(R Z6104 u74 74)⟩,⟨(R u65 Z843 65),(R Z2345 u110 110),(R Z4894 u115 115),(R Z6308 u80 80)⟩,⟨(R u7 Z1139 7),(R u121 Z2962 121),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z6478 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6536 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1202,(R u126 Z3204 126),(R (R Z5649 u63 63) u127 127)⟩,⟨⟨(R u71 Z324 71),(R (R Z7043 u28 28) u74 74),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1555,Z3645,(R Z5976 u68 68)⟩,⟨Z644,(R u7 Z1995 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z6160 u74 74)⟩,⟨(R u84 Z998 84),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z5045 u114 114) u124 124),Z6358⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6590,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1279 121),Z3357,(R Z5772 u124 124)⟩,⟨⟨Z387,(R Z7295 u80 80),Z387,Z387⟩,(R Z1605 u127 127),Z3984,(R (R Z6014 u68 68) u108 108)⟩,⟨(R u7 Z707 7),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R (R (R Z4732 u63 63) u124 124) u127 127),(R Z6220 u108 108)⟩,⟨Z1049,(R u126 Z2807 126),(R Z5350 u124 124),Z6406⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z6664,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1360,Z3428,(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127)⟩,⟨⟨Z515,Z7604,Z515,Z515⟩,(R u65 Z1703 65),Z4224,Z6060⟩,⟨Z771,Z2261,(R Z4862 u114 114),(R Z6268 u99 99)⟩,⟨Z1105,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5442 u63 63) u127 127),Z6446⟩⟩,⟨⟨⟨Z271,(R Z6890 u74 74),Z271,Z271⟩,(R u84 Z1434 84),Z3517,(R (R (R Z5852 u63 63) u124 124) u127 127)⟩,⟨Z557,Z1897,(R Z4364 u124 124),(R Z6114 u74 74)⟩,⟨Z882,(R Z2425 u63 63),Z4927,(R Z6316 u80 80)⟩,⟨(R u7 Z1146 7),(R u126 (R u121 Z2998 121) 126),(R Z5577 u115 115),Z6492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6546 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1213 84),Z3318,(R (R Z5745 u115 115) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z7062 u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1565,Z3663,(R Z5986 u68 68)⟩,⟨Z650,(R u104 (R u100 Z2069 100) 104),Z4636,(R Z6176 u80 80)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2632,(R (R Z5234 u63 63) u127 127),Z6368⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6606 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3376,(R (R Z5781 u115 115) u124 124)⟩,⟨⟨(R u1 Z396 1),(R (R Z7413 u28 28) u80 80),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z4044 u124 124),(R Z6028 u68 68)⟩,⟨(R u7 Z716 7),Z2206,Z4777,(R Z6236 u80 80)⟩,⟨Z1070,Z2826,Z5375,Z6414⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6708,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1375,Z3469,(R (R Z5812 u107 107) u124 124)⟩,⟨Z540,(R Z1735 u36 36),(R (R Z4252 u63 63) u127 127),(R Z6070 u98 98)⟩,⟨Z782,Z2308,(R Z4869 u107 107),Z6290⟩,⟨(R Z1124 u94 94),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5499 u115 115),(R Z6456 u28 28)⟩⟩,⟨⟨⟨Z292,(R (R Z6897 u74 74) u108 108),Z292,Z292⟩,Z1461,Z3545,(R (R (R Z5871 u63 63) u124 124) u127 127)⟩,⟨(R (R (R (R Z594 u68 68) u74 74) u80 80) u108 108),(R Z1919 u103 103),(R Z4416 u124 124),(R Z6126 u74 74)⟩,⟨(R u84 Z901 84),(R (R Z2451 u103 103) u127 127),Z4941,(R (R Z6324 u80 80) u99 99)⟩,⟨(R u71 Z1161 71),(R u57 Z3033 57),(R (R (R Z5585 u63 63) u120 120) u127 127),Z6500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17153 ok17153)
