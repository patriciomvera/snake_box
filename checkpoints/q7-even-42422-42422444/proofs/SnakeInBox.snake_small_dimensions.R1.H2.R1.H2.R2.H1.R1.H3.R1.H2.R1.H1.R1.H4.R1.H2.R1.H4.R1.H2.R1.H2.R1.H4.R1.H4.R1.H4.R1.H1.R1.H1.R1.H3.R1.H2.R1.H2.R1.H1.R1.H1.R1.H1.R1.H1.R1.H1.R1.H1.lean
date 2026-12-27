import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40510 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 765688907164893196) (lf 90117)) (node (lf 10773348927599370608674) (lf 123159664394326) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026937276964839556) (lf 125351439925306) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 876645) (lf 1130534358689366042) (lf 876645) (lf 876645))) (node (node (lf 1269899) (lf 85769020735499) (lf 7674701299961603538964) (lf 1269899)) (node (lf 95669055742090) (lf 8412679153700431380508) (lf 95669055742090) (lf 95669055742090)) (node (lf 990906280989720716) (lf 1117019159478976584) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007269) (lf 134701583482922) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 828759099465662500) (lf 10134659219)) (node (lf 1482805) (lf 1026915281496997932) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 123153758945376) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 134706147213382) (lf 3547567) (lf 3547567))) (node (node (lf 981870491076804746) (lf 12080627764) (lf 936853188446388286) (lf 981870491076804746)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 138001058463756) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 882806691161735176) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3473779) (lf 8781505939988143390732) (lf 1204359)) (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 918839884214009920) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324327) (lf 134705744511008) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7526974222789667537028) (lf 864791188308672523) (lf 101165136855062) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 810742495758942252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1117004865827848268) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 1103496269726875696) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 9329049706) (lf 8781415882289246978086) (lf 10182836931262867980292)) (node (lf 65425170161687) (lf 8264961099116549947444) (lf 65425170161687) (lf 65425170161687)) (node (lf 16644833492) (lf 136347495825514) (lf 16644833492) (lf 16644833492)) (node (lf 3244303) (lf 1130534363923857512) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 14227767354) (lf 114361558089808) (lf 846763051944411276)) (node (lf 35738356162593) (lf 963870383332311094) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004452) (lf 1103473178103300116) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408193) (lf 8560172030501967134728) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 6051225691885624573972) (lf 2483134469)) (node (lf 11208532105) (lf 8043555121041219354652) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385855918090) (lf 9150593972437638709312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584210993) (lf 1103492970386636836) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302667) (lf 1008911876090232843) (lf 882806692369694746) (lf 1302667)) (node (lf 16040452263) (lf 94565516656684) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199888) (lf 981902374967394390) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056381) (lf 16443179102) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 117658213859356) (lf 8560172046994641551398) (lf 1237015)) (node (lf 9076653869361651925158) (lf 963869283820683316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 1103478674856214536) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7674521149379438624776) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 12885770304) (lf 8560226103384309628990) (lf 6375858207)) (node (lf 4765294659) (lf 105557948629050) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1130534358286712852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490121) (lf 7010429357724455305228) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 14362001419) (lf 828752501322055700) (lf 1122439)) (node (lf 15637815433) (lf 918820090991296540) (lf 15637815433) (lf 15637815433)) (node (lf 5436448837) (lf 112157702848584) (lf 5436448837) (lf 5436448837)) (node (lf 2056437) (lf 134701315047462) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 981902375571374166) (lf 127555697704992) (lf 3288473609)) (node (lf 106114751766673) (lf 9150503889449974857772) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1008926170412744794) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 134703328313412) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 32437673631771) (lf 126455380754476) (lf 8781695107665167712298) (lf 32437673631771)) (node (lf 34638576115755) (lf 100060390441014) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 1103509461182251016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7674584199774221926408) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 125358016593996) (lf 1044949469739335760) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 112158642372666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 1130531059885998102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424599) (lf 693631313126834188) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 828759097855049740) (lf 155659)) (node (lf 11611185315) (lf 123159932829786) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 126451354222650) (lf 56630687899719) (lf 56630687899719)) (node (lf 925773) (lf 138000118136864) (lf 925773) (lf 925773))) (node (node (lf 42334217805837) (lf 981879286095626284) (lf 909808493555925012) (lf 42334217805837)) (node (lf 26941055131685) (lf 9150566931048665137180) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 136347495825480) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 138000118562858) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 125353654616164) (lf 101166076182564) (lf 10403111059)) (node (lf 169328347742228) (lf 1035922480751755308) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104419007622332438) (lf 1035953267077333092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 138002266046538) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 112162400469046) (lf 107764488126532) (lf 18143888236557)) (node (lf 11732696719620923932702) (lf 1035927976699035702) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15369789635) (lf 137998105100300) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 101164197330952) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3408249) (lf 936825693676290060) (lf 1335435)) (node (lf 161631833481250) (lf 15301853284) (lf 161631833481250) (lf 161631833481250)) (node (lf 12101532530700077023300) (lf 954868681635692608) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13503521126143666995278) (lf 1103475378200330276) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 139275) (lf 100064014286859) (lf 882787995034877974) (lf 139275)) (node (lf 792728653582860428) (lf 7084369473998944649260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1008922871877861460) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161192) (lf 1103509463866605616) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670547) (lf 9329164394) (lf 882806693175001126) (lf 117108525670547)) (node (lf 101717107957911) (lf 1116991671687921716) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 1103458883646619656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 6493884492663606050824) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 868410) (lf 130854232637534) (lf 8117414155484147122316)) (node (lf 106115691421873) (lf 1008906380545622070) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 1130500273425743892) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1071931485487415304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 10469212171) (lf 7010456383720266088468) (lf 4630814725)) (node (lf 15637815463) (lf 774704905331245084) (lf 15637815463) (lf 15637815463)) (node (lf 120410282221763) (lf 9150611986836148224064) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161873) (lf 134701181026340) (lf 7584161873) (lf 7584161873))) (node (node (lf 1433735) (lf 105560632983563) (lf 1044936278955327514) (lf 1433735)) (node (lf 62126769446957) (lf 864785693971841068) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 134706147819630) (lf 2007261) (lf 2007261))) (node (node (lf 1252047979033059346) (lf 126454307012636) (lf 1071947978161831974) (lf 1252047979033059346)) (node (lf 9076653868811560468630) (lf 1026919678201331764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1103486371437723656) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 101164196823048) (lf 3490077) (lf 3490077))) (node (node (lf 104464276209814) (lf 13690830920) (lf 107758448328772) (lf 104464276209814)) (node (lf 14161584323) (lf 1008911876090232890) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 1130493676490096662) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260747) (lf 7674512144379207122956) (lf 3260747) (lf 3260747)))) (node (node (node (lf 145136608681988) (lf 15033171979) (lf 765693305211404308) (lf 145136608681988)) (node (lf 1044931881714614408) (lf 85770363158556) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 981902372551442504) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 1130517866820010022) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 117654858416139) (lf 936856480001851424) (lf 5436219409)) (node (lf 3959857203) (lf 8265105209906579554348) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 1035947768177016922) (lf 186922681647172) (lf 186922681647172)) (node (lf 3219847) (lf 134703328510020) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 100067638165556) (lf 936849889374634032) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 1008906378532044854) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 747672309632122888) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 136353133035596) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 117655261069370) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835916005) (lf 1130494776270176282) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440987) (lf 738667307118886924) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3162479) (lf 101164465569804) (lf 548883)) (node (lf 125906229436579) (lf 136354072559706) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504854519879) (lf 8456585274) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 630829) (lf 138001460477984) (lf 630829) (lf 630829))) (node (node (lf 81000834017453136398098442) (lf 94566456066059) (lf 8781695095570539806740) (lf 81000834017453136398098442)) (node (lf 3020251173) (lf 1035913683316555804) (lf 3020251173) (lf 3020251173)) (node (lf 7449731147) (lf 981896877409255500) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 134702523875376) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 126453166194790) (lf 8781505953182282924068) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1116987273641852972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 1117018059967430756) (lf 15101255893) (lf 15101255893)) (node (lf 3178765) (lf 138002668699728) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635340) (lf 125356540198966) (lf 1044942878038360132) (lf 1279039888305635340)) (node (lf 106115691372703) (lf 8043699250522946633782) (lf 106115691372703) (lf 106115691372703)) (node (lf 1035953273856082082) (lf 137998105296908) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 855758700689211400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3506553) (lf 8781559983183671934988) (lf 1597603)) (node (lf 12282290339) (lf 15436071014) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 963875880487796800) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 134702523777060) (lf 16040902862) (lf 16040902862))) (node (node (lf 647179) (lf 119855827861562) (lf 738675003700281370) (lf 647179)) (node (lf 11879702699) (lf 819749697295401004) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1035944470044786772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130793) (lf 138001461477438) (lf 16712130793) (lf 16712130793))) (node (node (lf 117110136348821) (lf 94568469331996) (lf 101166210596902) (lf 117110136348821)) (node (lf 101717107859607) (lf 9150449850652492824628) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1130488177992351752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 828743704423596040) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 12885491776) (lf 882809986878046270) (lf 2214846487)) (node (lf 141300197695665) (lf 1035927976967716918) (lf 141300197695665) (lf 141300197695665)) (node (lf 65428391780391) (lf 1103489670777962516) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162439) (lf 5534689831825006821388) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 8559982885914686996500) (lf 13221568645)) (node (lf 12416589989) (lf 810733702350274588) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300426) (lf 1035933475868033088) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13577312605488242360368) (lf 1130534359360454692) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1695919) (lf 9329049672) (lf 93463186325536) (lf 1695919)) (node (lf 1369155863667154988) (lf 1035922479140896812) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6107619411) (lf 1035945569556414550) (lf 6107619411) (lf 6107619411)) (node (lf 69826975227967) (lf 134702925660222) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 118209782145171) (lf 10470015004) (lf 792726997603581994) (lf 118209782145171)) (node (lf 12953526455) (lf 1035926877456089140) (lf 12953526455) (lf 12953526455)) (node (lf 8265136760400524181660) (lf 134699301781512) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244321) (lf 936823494652723208) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 15301640264) (lf 936856480941473860) (lf 53330676293661)) (node (lf 1017928978064244931) (lf 105560632983610) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 134702523662358) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 6272568601973985820684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9731907717) (lf 1106032) (lf 882806691967041556) (lf 9731907717)) (node (lf 1400875) (lf 864776898818342940) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 119855223881800) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1130531060959739942) (lf 2056419) (lf 2056419))) (node (node (lf 11879456905) (lf 1035947770391609434) (lf 6308806688) (lf 11879456905)) (node (lf 3959840803) (lf 8486484153190006341676) (lf 3959840803) (lf 3959840803)) (node (lf 14295916741) (lf 119855224012890) (lf 14295916741) (lf 14295916741)) (node (lf 3285391) (lf 134703730999366) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897477251082) (lf 117659824472116) (lf 882802288686039088) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 100063074795574) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457250336) (lf 1103472078054785036) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 6494019600652427411464) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 123159530176596) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1035947767908483130) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093924) (lf 138001058578458) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244383) (lf 76970511826956) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1044936278015803404) (lf 1204357)) (node (lf 12148056197) (lf 15033253984) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 981890277923422272) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 16844898336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112710479093893) (lf 981883684142137396) (lf 855785094336987158) (lf 112710479093893)) (node (lf 103915728511147) (lf 1116978477548781596) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1026932872743518284) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 1130511270421233712) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122323) (lf 126452897923174) (lf 936838887815823396) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 7084369478396991160372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354475983060) (lf 126452293779558) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293453) (lf 134705744511070) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 12214845494) (lf 12348801094) (lf 103914386186389)) (node (lf 105565935485086) (lf 8043744286519220420662) (lf 105565935485086) (lf 105565935485086)) (node (lf 128108474425541) (lf 1130488178797658132) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244351) (lf 8781505937789120135176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7010438369321756573716) (lf 1409359877)) (node (lf 15503646887) (lf 16643981424) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 8412697187890150195264) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 1103489671851704356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 7516667915) (lf 84667093221402) (lf 1187975)) (node (lf 11745452199) (lf 94562832302124) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 116556689129556) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812360888) (lf 16845832262) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954862087519248530) (lf 105563585773596) (lf 8560145025396877279270) (lf 954862087519248530)) (node (lf 100617327796375) (lf 1116991671688036404) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 1130493675550572552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 666607517949919240) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 119859653066816) (lf 104459913445438) (lf 4228112411)) (node (lf 1153027620231151792) (lf 1116992771199942710) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777123) (lf 1130517865612050452) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 6124985642184786214924) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 12886040640) (lf 855765297221861396) (lf 11074183301)) (node (lf 15637880997) (lf 819740901202378780) (lf 15637880997) (lf 15637880997)) (node (lf 44535388921925) (lf 1116998268758130752) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 112157702848523) (lf 12348604448) (lf 2214731789)) (node (lf 11879702701) (lf 8265060173910305767468) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 117656200757334) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 138001460740158) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963870385950048390) (lf 116559775957036) (lf 1044936280029069354) (lf 963870385950048390)) (node (lf 136902151184565) (lf 1116991671688364084) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1103496267042521096) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 6493992579054663139336) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919820304) (lf 1032264) (lf 114355518177350) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 119852807815226) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 137998776188950) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424597) (lf 6125012663782550487052) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 810733698323546123) (lf 101165002637332) (lf 221195)) (node (lf 10994736881380184383498) (lf 1035913683047874588) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 990906280989769924) (lf 125351842578504) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 119856096591962) (lf 1071984262045827104) (lf 1204243)) (node (lf 12148170899) (lf 8412724198492798189612) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 1035951067114553440) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 16442441798) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 126455917625396) (lf 1044931877553094704) (lf 120407194820755)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1130496974353940492) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309873) (lf 7231916385199915925512) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 14227996756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 119855223881786) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 828753600296828940) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 7453250294686092181516) (lf 155653)) (node (lf 10773348923200854310916) (lf 125358687682646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 125351842578490) (lf 56629748359235) (lf 56629748359235)) (node (lf 876621) (lf 134701180551200) (lf 876621) (lf 876621))) (node (node (lf 1400971) (lf 94561892663307) (lf 855765299369590804) (lf 1400971)) (node (lf 94569476931722) (lf 963856089681149980) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 126452293746760) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 138000118366250) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 125351439925259) (lf 792723699068698660) (lf 10403094675)) (node (lf 169328347856932) (lf 1035922479409578028) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 1035953265735155812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 138004682096710) (lf 3383707) (lf 3383707))) (node (node (lf 981871590588432522) (lf 12214288438) (lf 104465953439806) (lf 981871590588432522)) (node (lf 69823216705591) (lf 8486367065097252634678) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 1130507969470382092) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 101164197134344) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3506547) (lf 882782497476739084) (lf 1335431)) (node (lf 125906229436549) (lf 15301689444) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 9150503900445091135552) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 138004279394336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 1035927979182309430) (lf 1044936278686892054) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 810742498443296812) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 1117004865827897420) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 1130517867491098672) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 136347495776267) (lf 828759099599880230) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 819754095341912116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8456634474) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 5460866824533992112136) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 14630469690) (lf 1044949475108126800) (lf 990878240020267148)) (node (lf 175926223028272) (lf 963870384271835190) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003056068993060733092) (lf 1130494775867523092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440961) (lf 936823494653034504) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 6125012668180596998164) (lf 4630618117)) (node (lf 15637733541) (lf 8412490002516081475612) (lf 15637733541) (lf 15637733541)) (node (lf 99740291233317385788735498) (lf 1008911878103760960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 1130514568150859812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433739) (lf 1035933476740448320) (lf 101165405093914) (lf 1433739)) (node (lf 16040583343) (lf 94566456180780) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1008923971389489238) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 16845832286) (lf 2105589) (lf 2105589))) (node (node (lf 47832446984211) (lf 119857237147676) (lf 909818389160575014) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 9150566944242804670516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1130500272620437512) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 675614717204676616) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 12885819456) (lf 1044939574134685758) (lf 10671579287)) (node (lf 5033730115) (lf 954868679756480570) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1130488178931875862) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 7231790286609372577804) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 14362435670) (lf 828753600833699860) (lf 1237127)) (node (lf 15637880969) (lf 981870486714007580) (lf 15637880969) (lf 15637880969)) (node (lf 44535388872717) (lf 1117004865827602504) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 137999849930790) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 1008923970718318603) (lf 130854232637472) (lf 5435957257)) (node (lf 12953460881) (lf 954857686116761644) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1008926170815397978) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 138001863196740) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 11543593004) (lf 855785096081817648) (lf 32437539397651)) (node (lf 34638576050203) (lf 954863182198292534) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130531058946473992) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 6272640657369000624136) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 126457528238156) (lf 8781695128555888640080) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 116555749425210) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 1130534358420930582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 7453178237092054122508) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3309929) (lf 792710504929165324) (lf 286731)) (node (lf 12148056227) (lf 125358956118106) (lf 12148056227) (lf 12148056227)) (node (lf 12027664488512367419458) (lf 126452293746746) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 925741) (lf 138000520839200) (lf 925741) (lf 925741))) (node (node (lf 80999653353768227677749252) (lf 94567328989228) (lf 936830091722801172) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 981870489130188828) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 8456634440) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 1103509463463952426) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 936849888569327652) (lf 12013723795)) (node (lf 101716973740181) (lf 94565517049900) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134423) (lf 125351842627684) (lf 14430134423) (lf 14430134423)) (node (lf 3260681) (lf 1103509465611436106) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 116560447045686) (lf 909834889216999492) (lf 15944730714125)) (node (lf 11732696719620923899934) (lf 100063074910262) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15369789603) (lf 1130514566540247052) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 1044936277747367944) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1044912086343794700) (lf 1597579)) (node (lf 161635054706722) (lf 15435907174) (lf 161635054706722) (lf 161635054706722)) (node (lf 12101532526851584983048) (lf 9150539929242110165056) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13503584177088541573198) (lf 1130496975964553252) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 253969) (lf 105557411708939) (lf 7674728322658879438870) (lf 253969)) (node (lf 846773498580123788) (lf 7527091331768779194412) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62128917192781) (lf 1008922872280514644) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161192) (lf 1130531061630828592) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136283283) (lf 136347495825419) (lf 101166210400294) (lf 117110136283283)) (node (lf 105015777091751) (lf 98964502691892) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1130480481410842632) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 828739306377019400) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651824268) (lf 917562) (lf 1071984267011932264) (lf 990895282651824268)) (node (lf 106115691389105) (lf 1026920777712959542) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 134702523645972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 936823495592640520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 693635711173345300) (lf 9463472261)) (node (lf 12416508041) (lf 6715425576528734748700) (lf 12416508041) (lf 12416508041)) (node (lf 120410416439491) (lf 1026926276613275712) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584161841) (lf 137999715909668) (lf 7584161841) (lf 7584161841))) (node (node (lf 1695879) (lf 1116998270033264704) (lf 909811792090808346) (lf 1695879)) (node (lf 62125695672337) (lf 864785694911365164) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 1026938369899003990) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 138004682702958) (lf 2007229) (lf 2007229))) (node (node (lf 1252047979033116695) (lf 10469851164) (lf 8560226090190170095654) (lf 1252047979033116695)) (node (lf 106115288719541) (lf 1026919678603984948) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1130507969201946632) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 882780298318970888) (lf 3522845) (lf 3522845))) (node (node (lf 35736342749213) (lf 14227767368) (lf 1044942872669372484) (lf 35736342749213)) (node (lf 15235326147) (lf 1026926274868150330) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 1130494776001740822) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293515) (lf 666609716973174796) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188989885118226436) (lf 15033524320) (lf 828759098391920660) (lf 1188989885118226436)) (node (lf 1044936279761125512) (lf 8043645193033766928412) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301387) (lf 1008923970718318664) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 134701315244070) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 117656200593419) (lf 1044942872669356064) (lf 9731940489)) (node (lf 3557187619) (lf 963864885371519020) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 1035947768579670106) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227907) (lf 138001863393348) (lf 3227907) (lf 3227907))) (node (node (lf 50031738707987) (lf 12080070708) (lf 1044936280431722544) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 1026920777309962294) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 1130485979237498892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 7453232278088559411208) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 13691240524) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 117656200593466) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 1130496975293464602) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 747674506507845644) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 909828289194442764) (lf 548899)) (node (lf 12148121765) (lf 14630764634) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504854511682) (lf 8456634426) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 134703328296992) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 918833289358835764) (lf 101165136347158) (lf 95118293082253)) (node (lf 26941055082509) (lf 1035913683719208988) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8412724216084984234060) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 138001058758704) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 126451354222603) (lf 882795691616272420) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 94566456623148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 125352782200932) (lf 16711868629) (lf 16711868629)) (node (lf 3195149) (lf 1103509466014089296) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 126456051843126) (lf 1071964475802632260) (lf 1279038238836817932)) (node (lf 864796144030826654) (lf 918834386655871030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 1103509461450686476) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7674701293364533772296) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 1071933684510867468) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 917610) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 963875880890449984) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902830) (lf 138001058660388) (lf 16040902830) (lf 16040902830))) (node (node (lf 647199) (lf 119856096297018) (lf 747682203089240090) (lf 647199)) (node (lf 11879702695) (lf 819749697698054188) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 1035944470984310868) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018089) (lf 134703329247300) (lf 17249018089) (lf 17249018089))) (node (node (lf 117110136283269) (lf 98966515908636) (lf 1044936279760633894) (lf 117110136283269)) (node (lf 135802102669479) (lf 918833285130944564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241098) (lf 134699301470216) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227927) (lf 7010429355525432049672) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 112163071557696) (lf 8560172060188781084734) (lf 4228128799)) (node (lf 869299194305118384) (lf 1035927977370370102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 1130511268542185492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 5682263784414951669772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 475147) (lf 738671705165398036) (lf 10000375941)) (node (lf 11879620745) (lf 9150395794262824747036) (lf 11879620745) (lf 11879620745)) (node (lf 981896882577490058) (lf 105560633327680) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 1130496976098770982) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 136348770959432) (lf 96761721258016) (lf 7600842271574581133446)) (node (lf 1369155862660481040) (lf 94565114118188) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430150867) (lf 1035945570495938646) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 138001460543550) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782210711) (lf 98967589650476) (lf 855785095679164458) (lf 118209782210711)) (node (lf 136902151184567) (lf 1035926877858742324) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 137997836664840) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 74773099184136) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293649) (lf 868424) (lf 8560226106682844512324) (lf 53330676293649)) (node (lf 1613893) (lf 1116998268757737530) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 138001058545686) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 828744804203675660) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 917515) (lf 101165002440724) (lf 79174032212100)) (node (lf 58827831877675) (lf 963856087936204828) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 123153758814280) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1103512761730449446) (lf 2056403) (lf 2056403))) (node (node (lf 14026940553) (lf 119856096428122) (lf 127550328717344) (lf 14026940553)) (node (lf 3959840787) (lf 981879283881033772) (lf 3959840787) (lf 3959840787)) (node (lf 14295916693) (lf 119855224062042) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 138002265882694) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 119858847760436) (lf 7674728336952530599984) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 1116992771199549494) (lf 12685058221) (lf 12685058221)) (node (lf 193520556703776) (lf 1130493675819008012) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 828755799051681800) (lf 3211569) (lf 3211569))) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 119853881704506) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960523) (lf 1130507970409906202) (lf 7449960523) (lf 7449960523)) (node (lf 3277151) (lf 909804095509102604) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1071957875780075532) (lf 1335429)) (node (lf 15369412773) (lf 15033303136) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 1008911876090298432) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574823) (lf 138002265882656) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552835717) (lf 98965375500340) (lf 882806692101259286) (lf 112711552835717)) (node (lf 97318390292621) (lf 85770363551772) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1035940071595622476) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 134701986136112) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 126452293746699) (lf 1071946878650204196) (lf 29139004465157)) (node (lf 1499191) (lf 819754093060210740) (lf 1499191) (lf 1499191)) (node (lf 15034138836) (lf 1117019159479058534) (lf 15034138836) (lf 15034138836)) (node (lf 3326221) (lf 138004279394398) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 12885426234) (lf 127555697705030) (lf 103914386186381)) (node (lf 864796144030826654) (lf 8265105215404137693238) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 137998641659924) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 882780298453483528) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 675621312663830548) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1032304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 981890278997311552) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 1130511269615927332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 136348770959418) (lf 909811792090497050) (lf 1302673)) (node (lf 12819226795) (lf 981879282807029804) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 116556689178708) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 138002266783818) (lf 2056411) (lf 2056411))) (node (node (lf 954862087049461892) (lf 10469572636) (lf 8781505954281794551846) (lf 954862087049461892)) (node (lf 105015642742935) (lf 918833287546896436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 1103473177297993736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162395) (lf 828744803935240200) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 123158187999296) (lf 1044939574134489150) (lf 6375596059)) (node (lf 1153027620231119024) (lf 100064014712886) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608643239) (lf 137998642167828) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 6272559594774731063308) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 589835) (lf 81368558338068) (lf 13221666949)) (node (lf 15637717129) (lf 819740901605031964) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 105561572900928) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 112158642372619) (lf 111063023042592) (lf 3288473613)) (node (lf 12953460911) (lf 8412634126500250615852) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 1117010363386036310) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 1103509464806129726) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870386419851398) (lf 117659287601196) (lf 909820588183830570) (lf 963870386419851398)) (node (lf 16711622837) (lf 98964503134260) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 1130517864806744072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 828752500516749320) (lf 3309861) (lf 3309861))) (node (node (lf 10625756967207516225552) (lf 116561923440716) (lf 1044949469739221062) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 8456306746) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 1130514567211335702) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490133) (lf 6272586616372495335436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 810733704162213916) (lf 1044936278552674324) (lf 352267)) (node (lf 10994736881380117200906) (lf 85769423749148) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 936861435992506508) (lf 1117018059967332424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 123152416636939) (lf 828753601907441700) (lf 1543675923)) (node (lf 12282388643) (lf 1008900882047959084) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1035951068054077536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 16845094982) (lf 3449251) (lf 3449251))) (node (node (lf 711654513434574986) (lf 12080463924) (lf 8781695110963702595632) (lf 711654513434574986)) (node (lf 35738356244535) (lf 7896071254737473241142) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1103478675124649996) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 792708305905909768) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 123152416636986) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 58830516477995) (lf 1130517866014703642) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 747674508655378444) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 765688908775505932) (lf 286725)) (node (lf 10773348927598900822020) (lf 14362214486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 125352782102586) (lf 47834058006599) (lf 47834058006599)) (node (lf 876589) (lf 137999715434528) (lf 876589) (lf 876589))) (node (node (lf 1663115) (lf 864785690750451723) (lf 8560145015501272629268) (lf 1663115)) (node (lf 95668988559498) (lf 8265123215508996046876) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 7517061192) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 1130514568553513002) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 125353654567012) (lf 855785095276511268) (lf 12013707411)) (node (lf 169328347856916) (lf 1035922479812231212) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672326) (lf 1035953266137808996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 1103496271471706186) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 105565330604086) (lf 1044939579503476798) (lf 1286173)) (node (lf 69823216705567) (lf 864791191127326774) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913024035) (lf 1130511268005314572) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 909828288926007304) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3252619) (lf 8560172032700990390284) (lf 1597575)) (node (lf 8412526040113556504708) (lf 15301738596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8043735284817523802176) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 138004682096672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980976582794) (lf 100062672109579) (lf 1071957876451164182) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 810742499382820908) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 112158642667596) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 134701986332720) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645553156114) (lf 136348770959466) (lf 792724798580326438) (lf 10182981059645553156114)) (node (lf 11437512784544503578646) (lf 98963160514612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 136347898544234) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 6051162634893771505672) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651873428) (lf 15033172026) (lf 1071971072872398928) (lf 990895282651873428)) (node (lf 175926223028256) (lf 8486484158687564480566) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 1130496974890811412) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506497) (lf 74773099495432) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 6493947549655459119124) (lf 2483200005)) (node (lf 12416589991) (lf 8486276978811053899804) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 1026926275271098432) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 1103496268921569316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695883) (lf 105560230330379) (lf 936849887898239002) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8412580083304722071596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329751184) (lf 1008923971792142422) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105565) (lf 134705745166440) (lf 2105565) (lf 2105565))) (node (node (lf 1252030385236402194) (lf 123155772080156) (lf 936839987327451174) (lf 1252030385236402194)) (node (lf 9076626847213796245654) (lf 1008905280094470196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 134702523547656) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 693629111553441800) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 136352327729216) (lf 8781695118660283990078) (lf 12819095707)) (node (lf 5033746499) (lf 963875879145439290) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996386) (lf 137998775877654) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3195211) (lf 666609715362562060) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 14630469643) (lf 747678906701889556) (lf 1368199)) (node (lf 828759099600830600) (lf 85769423634460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436448781) (lf 1035944469373550664) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 1130514568285077542) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 1026938372113596502) (lf 1044939574134423584) (lf 3288604689)) (node (lf 864788446912544912) (lf 954857686519414828) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8043744303020015894674) (lf 1008926171754922074) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3187075) (lf 1103496271069052996) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 11543642156) (lf 882806693846089776) (lf 50029725442067)) (node (lf 1414164371814629418) (lf 963870381587251254) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424395685918) (lf 1130534357481406472) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 828753600028393480) (lf 3309863) (lf 3309863))) (node (node (lf 2886000675) (lf 13691076684) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943859833552900) (lf 116556688949306) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 137999044313114) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 693631314737446924) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 855785093665898508) (lf 548875)) (node (lf 15369281699) (lf 14630600794) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106405347394) (lf 7517061178) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 827469) (lf 16443179040) (lf 827469) (lf 827469))) (node (node (lf 81000833945388945089052676) (lf 94567329038380) (lf 1071938082557181972) (lf 81000833945388945089052676)) (node (lf 3288703019) (lf 8486529180390187106332) (lf 3288703019) (lf 3288703019)) (node (lf 5302214727) (lf 8412670172889455689804) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1130531061228175402) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 125352782102539) (lf 1071957877390688292) (lf 14161207443)) (node (lf 99517816152213) (lf 1116987273641803820) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 1117018059967381604) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 1130531063375659082) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 117659958689846) (lf 936856486981271620) (lf 18143888187405)) (node (lf 11732696719070832541726) (lf 100064014434358) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15504007363) (lf 1103496267310956556) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 1071957875511640072) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3449251) (lf 7674755338759085572108) (lf 1335443)) (node (lf 161635054829607) (lf 15435956326) (lf 161635054829607) (lf 161635054829607)) (node (lf 12101532530700077023240) (lf 954868682575216704) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13503584177088541540430) (lf 1103478676735262756) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 647185) (lf 112155286781963) (lf 936831191234428950) (lf 647185)) (node (lf 846771849111306380) (lf 8412535047308448284716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 1026937270790029396) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 1130534360165761072) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339626117) (lf 136348770959472) (lf 909828290939273254) (lf 99516339626117)) (node (lf 105015777091735) (lf 864790089333997620) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 1130484879457419272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 5534689829625983565832) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 16643981370) (lf 882809985267433534) (lf 1302559)) (node (lf 141300197744817) (lf 1026920778115612726) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 138001058529300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 8560226073697495678984) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 7453178241490100633620) (lf 10000343173)) (node (lf 15637880999) (lf 810733698726395932) (lf 15637880999) (lf 15637880999)) (node (lf 8043708269824413548682) (lf 1035933474525855808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7583965233) (lf 1103509463061299236) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433759) (lf 105561572507659) (lf 101166075904032) (lf 1433759)) (node (lf 62126769446929) (lf 963864884029227052) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 1026938370301657174) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 1103489673596534846) (lf 1810621) (lf 1810621))) (node (node (lf 10256777044239291965458) (lf 10469900316) (lf 8781695105466144456742) (lf 10256777044239291965458)) (node (lf 12416639157) (lf 9150611980239078457396) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1103489669972656136) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 74771488571400) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293663) (lf 14630469704) (lf 1071964470836248644) (lf 53330676293663)) (node (lf 14161633475) (lf 1035933474257109050) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 1130496975025029142) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342667) (lf 8559955859918876213260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188989885118226436) (lf 15301959780) (lf 7010555462912068419604) (lf 1188989885118226436)) (node (lf 1044936280432230536) (lf 864776897476165660) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912724082829) (lf 117656200593480) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 137999850127398) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 111055641034784) (lf 11879456909)) (node (lf 3557187603) (lf 963864886713696300) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 1035947769519194202) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 1103509465208782916) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 105565196386356) (lf 1071957878195994672) (lf 85231410240267290920763402)) (node (lf 12953559221) (lf 1035927976698921014) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 1130488178260787212) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 7674593206973476683784) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1008926169741606970) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016103) (lf 1130500273828397082) (lf 16712016103) (lf 16712016103)) (node (lf 3539291) (lf 101164465258508) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 9518817198302440800260) (lf 3285391) (lf 936849886958714892) (lf 9518817198302440800260)) (node (lf 11611185285) (lf 125359358771296) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 136347898544186) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929895) (lf 138001863180320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 954862082686615563) (lf 1044917583901622294) (lf 112710479126669)) (node (lf 3288703013) (lf 1035913684658733084) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 1008918473831350348) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 126453166243942) (lf 7674728330355460833316) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1116987274044571692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 126451354255462) (lf 16711950551) (lf 16711950551)) (node (lf 3244301) (lf 1130531063778312272) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305586188) (lf 12214681654) (lf 111063023042630) (lf 1279039888305586188)) (node (lf 105565935550638) (lf 9150503894947532996662) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047258149) (lf 1130534357749841932) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 855758702299824136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8781695091172493295628) (lf 1089541)) (node (lf 12282355879) (lf 16643981418) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 963875881829974080) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 1103486373316771876) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1216014782356914186) (lf 126452897726522) (lf 101165404782618) (lf 1216014782356914186)) (node (lf 12819243183) (lf 819749698637578284) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 116555749605460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018041) (lf 138001864130628) (lf 17249018041) (lf 17249018041))) (node (node (lf 810733704834072708) (lf 100066027552796) (lf 1071957877524906022) (lf 810733704834072708)) (node (lf 135802102669463) (lf 1035926877187407924) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020867820241050) (lf 137997836353544) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3277079) (lf 666607516339306504) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 116561118134336) (lf 909831583300108350) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1035927978309894198) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798918) (lf 137998641971220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 666609712812425228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 1138746) (lf 747678904554356756) (lf 11074117765)) (node (lf 15637815461) (lf 819740897981153308) (lf 15637815461) (lf 15637815461)) (node (lf 981897982089117834) (lf 1116998268758081600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 112157300195339) (lf 104465953177632) (lf 1187857)) (node (lf 11216124835161333661712) (lf 94565516771372) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698586323) (lf 117655261233238) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 1130514569895690302) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 819742003734659206) (lf 11543314476) (lf 101166478835754) (lf 819742003734659206)) (node (lf 16711622839) (lf 98963563561012) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 1103492968507588616) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178789) (lf 1044909887320227848) (lf 3178789) (lf 3178789))) (node (node (lf 10625612834976808796176) (lf 917576) (lf 8781695121958818873412) (lf 10625612834976808796176)) (node (lf 46734143692867) (lf 105561572507706) (lf 46734143692867) (lf 46734143692867)) (node (lf 66527500755045) (lf 1130507970141470742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 7453160222693544607756) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 1138814) (lf 909828289731313684) (lf 1138699)) (node (lf 10994520700901422022666) (lf 981870486714122268) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301325) (lf 1035953265466703944) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 119855828156506) (lf 130849266253856) (lf 14027202705)) (node (lf 12282405043) (lf 9150566939844758159404) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 1026943867457142880) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 134704133701702) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 123157382692916) (lf 909823886718713904) (lf 120407194837147)) (node (lf 12685058205) (lf 100064014319670) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 1130494775330652172) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 8781415865796572561416) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 119854284357690) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960491) (lf 1130511268944838682) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 828752500785184780) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7453340366678639755276) (lf 1597573)) (node (lf 15369281669) (lf 136354475212896) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 105561572573248) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897103) (lf 138002668584992) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552966797) (lf 98963563118603) (lf 101165136658454) (lf 112711552966797)) (node (lf 103915460059301) (lf 1116978477548830748) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 1035940071998275660) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 138000521019440) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 126453166358630) (lf 828755801064947750) (lf 46732801187861)) (node (lf 30239992635415) (lf 7527091336166825705524) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644751572) (lf 126452293828710) (lf 16644751572) (lf 16644751572)) (node (lf 3162383) (lf 138004682096734) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 589882) (lf 130854232637510) (lf 103914386137229)) (node (lf 105015575691422) (lf 8486466144289054965814) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108474179749) (lf 1103472078591655956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 675621314274443284) (lf 4630585349)) (node (lf 11879637157) (lf 16644030584) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 9150566950839874437184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211049) (lf 134701180829732) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433745) (lf 8456192011) (lf 1044919782924877850) (lf 1433745)) (node (lf 16040452267) (lf 1026915279751823404) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751244) (lf 8486484176279750525014) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105595) (lf 134704134553680) (lf 2105595) (lf 2105595))) (node (node (lf 7822230220957683957892) (lf 112160655638556) (lf 882796791127900198) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 8412670159695316156468) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 1130494775062216712) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7231799291609604079624) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 125357211287616) (lf 1071961172301365310) (lf 4228112407)) (node (lf 1153027620096901296) (lf 100064014762038) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805726957799) (lf 1103509461987557396) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408201) (lf 6493920523659648335884) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 1138760) (lf 909808493555613716) (lf 13221798021)) (node (lf 12416589961) (lf 819740902544556060) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1116998269160849472) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 1103489671985922086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 116555346771979) (lf 114361557975072) (lf 5435957261)) (node (lf 12953460909) (lf 918828889097732140) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 117656200806486) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 1130531062570352702) (lf 17249018049) (lf 17249018049))) (node (node (lf 7896026205551422750854) (lf 123156845821996) (lf 1044928579018211370) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 1116991672091082804) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451407) (lf 134699301978120) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516209168) (lf 117661435084876) (lf 1071984262045827142) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 981896874993221690) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 1130517865746268182) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 828747003226963980) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 918820090991050763) (lf 1071957876316946452) (lf 614411)) (node (lf 783720904639398026) (lf 8265096193911231774748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989769868) (lf 126450951569480) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056518695862450) (lf 1130507971483648042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 123152819290123) (lf 828755800930730020) (lf 1812111379)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 123152819372128) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 134705744511046) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 12080513076) (lf 882809992917844030) (lf 8043492070650799079562)) (node (lf 35738356244511) (lf 8043645207327418089526) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7674638242969750470664) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338083) (lf 14228111444) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026937276495052932) (lf 123152819290170) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 137999044821018) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3490145) (lf 828755799320117260) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3506535) (lf 8781415867995595816972) (lf 548869)) (node (lf 10773348927599370608644) (lf 14362329174) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630151028807) (lf 126450951569466) (lf 56630151028807) (lf 56630151028807)) (node (lf 925797) (lf 137999849668640) (lf 925797) (lf 925797))) (node (node (lf 1155085) (lf 918828891312324652) (lf 8781505944386189901844) (lf 1155085)) (node (lf 1417261) (lf 8486484144393913319452) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8456585288) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 1130517867088445482) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 125351842578443) (lf 882806693040783396) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9150620983040286703660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672278) (lf 9150621013826612281444) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 1130517869235929162) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 12214403126) (lf 1071961177267748926) (lf 18143888236565)) (node (lf 11732417495893935570974) (lf 9150449851752004452406) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504023779) (lf 134699570216972) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 936849886690279432) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3375481) (lf 909804095509413900) (lf 1204363)) (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 954868681233039424) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438291535) (lf 1130494776941264932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046286980775231620) (lf 1116992772475125814) (lf 8560145016600784257046) (lf 7527046286980775231620)) (node (lf 846773498580123812) (lf 819749694074175532) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 8265123246295321624660) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 138000521216048) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 8456585227) (lf 855785095410728998) (lf 99516339626131)) (node (lf 101717107957927) (lf 98963563167796) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 136347898544240) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 6272523563778688778248) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651873420) (lf 15301640250) (lf 127555697705054) (lf 990895282651873420)) (node (lf 175926222913568) (lf 981884782781349942) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099005867796758692) (lf 1103478675661520916) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522881) (lf 1044909887320539144) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 828747003763834900) (lf 4630683653)) (node (lf 11879637129) (lf 774704904928591900) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 1026926275673751616) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 1130517866685792292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 105562445267008) (lf 101165405290522) (lf 1302663)) (node (lf 1450033) (lf 864785693569187884) (lf 1450033) (lf 1450033)) (node (lf 123159329734800) (lf 1008923972731666518) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105533) (lf 138004280049768) (lf 2105533) (lf 2105533))) (node (node (lf 1252047977422446610) (lf 125354795368476) (lf 1044926379994955814) (lf 1252047977422446610)) (node (lf 9076653869361651826838) (lf 9150593965840568942644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 138001058430984) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 828747002958528520) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 12885934144) (lf 936856480001867844) (lf 12819095703)) (node (lf 13624713411) (lf 981890277923356730) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1103472078725873686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244363) (lf 7453151215494289850380) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 14630871130) (lf 747678908312502292) (lf 1122313)) (node (lf 1044936280432230564) (lf 1116978477548388380) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5167947789) (lf 116555749425224) (lf 5167947789) (lf 5167947789)) (node (lf 2007219) (lf 1103496269055787046) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1035945568885194763) (lf 107756837699616) (lf 5436088337)) (node (lf 3691421747) (lf 8043744281021662281772) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1026940568922259546) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1130517868833275972) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 136350985551916) (lf 101166881488944) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 981884780365168694) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 1103463281961631756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 7231871349203642138632) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 13691125836) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 981902372551442490) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282160193960349040712) (lf 1130493676758532122) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391835) (lf 8781343810401557757964) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 882806691430170636) (lf 286739)) (node (lf 125905692565667) (lf 14630649946) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504451858498) (lf 136347495776314) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 827437) (lf 16845832224) (lf 827437) (lf 827437))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 1044916484390502420) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 1026906484464451612) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8043744298613848326220) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 1130534359763107882) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 126450951569419) (lf 8560145024297365651492) (lf 12013756563)) (node (lf 101716973625493) (lf 94566456573996) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254360342678) (lf 125352782151780) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326217) (lf 1130534361910591562) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635348) (lf 123157516910646) (lf 107764488323140) (lf 1279039888305635348)) (node (lf 106115691372719) (lf 7896125297933001785398) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 1130517865075179532) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7231979435594699227144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3473785) (lf 909804096851623948) (lf 1597587)) (node (lf 1324114369164140578) (lf 136354877866086) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12101532530700077006856) (lf 8412679173491640680512) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13503584176538450182222) (lf 1130500274499485732) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 253963) (lf 117653516009483) (lf 909809594409762838) (lf 253963)) (node (lf 846773498580074636) (lf 8486322023603420708908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750363153) (lf 1035944469642133588) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924200) (lf 134702926594110) (lf 25233924200) (lf 25233924200))) (node (node (lf 117108525670533) (lf 8456634379) (lf 936849888703545382) (lf 117108525670533)) (node (lf 135802505339063) (lf 864790091615698996) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 1130485978969063432) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 5682263782215928414216) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 1032250) (lf 7674728344649111994430) (lf 2214846491)) (node (lf 106115557171377) (lf 1026920779055136822) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 1130507970007253012) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 8781695088973470040072) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 12080734260) (lf 693635712783958036) (lf 11074084997)) (node (lf 15637733513) (lf 8043591149838238384156) (lf 15637733513) (lf 15637733513)) (node (lf 927853687049044106) (lf 1035933474928508992) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 1130531060825522212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695903) (lf 126453166161992) (lf 101166210138144) (lf 1695903)) (node (lf 1369129474381414416) (lf 1026915279751938092) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704933443) (lf 1035945569153761366) (lf 5704933443) (lf 5704933443)) (node (lf 1153058959936684220) (lf 1130511271360757822) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 100615985488019) (lf 136349911810076) (lf 828759099868315690) (lf 100615985488019)) (node (lf 136901614297269) (lf 1026919679543509044) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 909801896485847048) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732817) (lf 15033172040) (lf 8560199085085080240196) (lf 35736342732817)) (node (lf 15235375299) (lf 105560230330426) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 1130500273559961622) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 8781316788803793485836) (lf 3178833) (lf 3178833)))) (node (node (node (lf 145140366835721) (lf 1106026) (lf 855785094202769428) (lf 145140366835721)) (node (lf 1044936280432214152) (lf 9150449837458353291292) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 112713566560397) (lf 1008926169741606984) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1103509463195516966) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1035947767908483083) (lf 114354578571296) (lf 14026940557)) (node (lf 3959873587) (lf 8412697176895033917484) (lf 3959873587) (lf 3959873587)) (node (lf 186922681532436) (lf 119854284488794) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260675) (lf 1130534361507938372) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 12080185396) (lf 8560145030894435418160) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 100062672142390) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818464) (lf 137998104789004) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309867) (lf 8781397851398063046664) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 1026940568519524410) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016101) (lf 134702523695130) (lf 16712016101) (lf 16712016101)) (node (lf 3162463) (lf 855760899175350284) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 101164465766412) (lf 1138821)) (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 918839882200711232) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574827) (lf 16442245152) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552868493) (lf 963869282075574283) (lf 828753600967917590) (lf 112711552868493)) (node (lf 97318390292645) (lf 85769424027676) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1026932872340865100) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1103489672657010736) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465171) (lf 1117019160754192486) (lf 909817289648947236) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 819754092120686644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 1117019159479009382) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 1130534362313244752) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 12214730806) (lf 114361557975110) (lf 86322065875085)) (node (lf 105565935550622) (lf 954863185017077814) (lf 105565935550622) (lf 105565935550622)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8560145008904202862600) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3219847) (lf 828744804740546580) (lf 872488965)) (node (lf 15503581351) (lf 1032298) (lf 15503581351) (lf 15503581351)) (node (lf 58829174300739) (lf 8265123235300205346880) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040706222) (lf 1130507971080994852) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187979) (lf 7114014731) (lf 855768595756744730) (lf 1187979)) (node (lf 16040468655) (lf 864785690750566444) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 1117009263874359380) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712016057) (lf 16443179078) (lf 16712016057) (lf 16712016057))) (node (node (lf 954848892909928580) (lf 10469457948) (lf 855775193363628070) (lf 954848892909928580)) (node (lf 105015642841239) (lf 98963563282484) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820175514) (lf 1103472077786349576) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293463) (lf 7453151213295266594824) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 117660629778496) (lf 936853181466984510) (lf 2080595991)) (node (lf 1153027620231151800) (lf 100063075188790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798886) (lf 1130514567077117972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 6051198665889813790732) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 101165002129428) (lf 13221601413)) (node (lf 12416491657) (lf 7084369465202851627036) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 105561572851776) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 134702523793446) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 112159515033676) (lf 107764488110112) (lf 1140957193)) (node (lf 1369155863667154960) (lf 1116987273641525292) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 14295916739) (lf 1117010363385987158) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 1130517868430622782) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963857191810515078) (lf 112161729380396) (lf 936849888971980842) (lf 963857191810515078)) (node (lf 12953526453) (lf 98964503085108) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 1130514566271811592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 6272631650169745866760) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884652048) (lf 16643981384) (lf 1044946171204288582) (lf 10625756950164884652048)) (node (lf 46734412161093) (lf 112155286896698) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 1130511268676403222) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 6051225687487578062860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 774704900767711243) (lf 936849887495585812) (lf 106507)) (node (lf 10994736873683535806474) (lf 1008892084880998428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121509793800333) (lf 125351439925320) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1103478677137915946) (lf 1859795) (lf 1859795))) (node (node (lf 936845489248239752) (lf 119855223881739) (lf 1044949469739221024) (lf 936845489248239752)) (node (lf 12148170915) (lf 981879285223211052) (lf 12148170915) (lf 12148170915)) (node (lf 14832803989) (lf 1035951066711900256) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 138002668585030) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603027) (lf 125356405981236) (lf 936845484885590064) (lf 120407060603027)) (node (lf 12684992669) (lf 864791188845625398) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 1103475376589717516) (lf 17248821457) (lf 17248821457)) (node (lf 3260721) (lf 828759097586614280) (lf 3260721) (lf 3260721))) (node (node (lf 15235113123) (lf 14227947604) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 1117012562409111610) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7181262891) (lf 137999044624410) (lf 7181262891) (lf 7181262891)) (node (lf 3342687) (lf 738667309400621068) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 8560145011103226118156) (lf 1138823)) (node (lf 125906229502117) (lf 15033417824) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 16845094944) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 98964502642699) (lf 936849887629803542) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 85770363600924) (lf 95119232770189) (lf 95119232770189)) (node (lf 130855844045002) (lf 112157703094348) (lf 130855844045002) (lf 130855844045002)) (node (lf 16712130743) (lf 1130514568956166192) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122309) (lf 7517061131) (lf 765703200816054310) (lf 46732801122309)) (node (lf 34638307581975) (lf 8043600170231632674868) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833494) (lf 1117019159881777254) (lf 16644833494) (lf 16644833494)) (node (lf 3211535) (lf 1103512766159634536) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 13690830906) (lf 936859785516154954) (lf 121506572181645)) (node (lf 1581121) (lf 963870382929657910) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004484) (lf 1130493676355878932) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375425) (lf 882780300064096264) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 693635708623208468) (lf 1409392645)) (node (lf 12416508069) (lf 7895981168451274506268) (lf 12416508069) (lf 12416508069)) (node (lf 99740291179273090748661770) (lf 981890280339488832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211025) (lf 137999715713060) (lf 7584211025) (lf 7584211025))) (node (node (lf 1695889) (lf 963875879145439243) (lf 828753601236353050) (lf 1695889)) (node (lf 12819226791) (lf 94565114003500) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 981902373625217110) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056413) (lf 138002669437008) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248516) (lf 116558702215196) (lf 7674728331454972461094) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 9150539922645040398388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 1130496974085505032) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 675614715594063880) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 126456722931776) (lf 936853182406590526) (lf 6375596055)) (node (lf 1597507) (lf 1116992771602710582) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1130531059751780372) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457353) (lf 828743704692031500) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7231862348606289805445) (lf 14227767307) (lf 1044916484389994516) (lf 7231862348606289805445)) (node (lf 15637881009) (lf 864776894657544220) (lf 15637881009) (lf 15637881009)) (node (lf 5167996941) (lf 963882476215304264) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 1130511269750145062) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 116556688949259) (lf 12348801056) (lf 2214731785)) (node (lf 11879686289) (lf 918828889500385324) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 8412724223781565628506) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 1130534361105285182) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 125355869110316) (lf 1071950177185087530) (lf 1269787)) (node (lf 1116998273120780468) (lf 864791188308705334) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825364451359) (lf 137997836861448) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 738665110377365512) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 123158993305676) (lf 8560226109981379395658) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1008918473160097850) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 137998776385558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359063) (lf 7010456379322219577356) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 981870490002604060) (lf 855765297758978068) (lf 1155211)) (node (lf 783720904639398026) (lf 9150539909450900865052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 126451354222664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 123153758814219) (lf 765702101304426532) (lf 1812127763)) (node (lf 819754100241744018) (lf 1026915280557473836) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641470535) (lf 123153758896224) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 138004279394374) (lf 3514795) (lf 3514795))) (node (node (lf 981871590655615114) (lf 136351522422836) (lf 104465953243198) (lf 981871590655615114)) (node (lf 69823350956091) (lf 8265006136212335362102) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 134702523580428) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 855785093397463048) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 119861129461846) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 123153758814266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 925803) (lf 1130531060154433562) (lf 925803) (lf 925803)) (node (lf 3514795) (lf 7010528436916257636364) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p40510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4afc0e381c51e3a378c700928d258703fc05a92c18e3a1c7c39086e50dd21bb43a6873d0e66075c0b78553028d4afe03d839d07320cac1cf8e7503ca4aca95ec1c5250d4aa61cb8ae91d1e01ec05e80c3057e0ad473a8ead03ca0a241458e511b2a015404f818525520e541cf8e252566095c6b252b582020552959c0e5254a07543a687510dca1bb438e875d0e1202d4115806f080e3c0a954cae91d1e0e5c15a8ead0512394415f8e7503ca0c6c1968de304ae3594712928f84521d74372870501c24a948f89269800601a28f8c145162b08a457ac735102a1d8a573c145154b01a4520c72f147f20d4382459f8e9e15fe41b872a872f15fc2cf8a3f072a0e5c35d857f15ee167c51f8399057e0e549538ae91d1e19d433483791bc60d1494783550d262bd436b91f523e1167e35d86730cd2071c78e859f1bc528fe1cf8ae91d1e4a9c03d92b32569167e781850f0a062b9a2bfca41072a0e5c5748e8f147e4aa41cc82bf072a2c3c56192a70b3e49a433a86691bc60d149478355069a134458a8aa50d1a47c4174857f104e20f440e52a98ce619a40e38f1d1bc64aa47814a4194824aee1d58eca94830e7c5748e8f254e01ec52052b1873a4aae1a883bca553143c2818aec95d3020c9544a3f9e3a01ec955839f15d2018c51f92a7251a4ac41ce831b067639d40f282290ec21bb439080b501aa389406c80e71b2a3c5c03f92a101a6380424c85251e1d4ae60258072a5634a3435d80c301a20ad49508ead1c024a7c292929901b64ac478752b788da1142955d2ab15d14ac62288f1708da3652574cae91e394a3e95880f901fe4a3a95ac39d06a23b2a959c2b514833ab45208e24a5630e541cc831b057e053473a92af8e6e07941148aeb8dea1d92574c55b0b3e49a433986690a1e18045754a3f8d821afc35e86bb0ce619a405d80c1019e071c0e28f1d1c0238942ad85570a4a4a5c78784510a1e28fc57481a708da15e2406c83910194ab63b280b50dea1c92955c39707294a8635d92a0a5530aec14052a79c4a4a960d686bb035e06c47008de325470204950523983ca08a240cc3971bc5167e40c8395162203242cf80c3019a0ad415d8ead1d1e01ec91c8f1d0d7606fc0dd8de31c024a860848182a4730e7c78e928d253e03846b2923900e54a7e167929d816a1dc494dc8350e394a6607482cf0ee21b9438e80b5090e3c0a520c0e50f930b3c3b886e50e3a02d4378d28d1e39167e40c8b11072a1b0435e86bb0ce219841ce80c1019e06b40e381c51e3a378c70080ff0de23c3c22a83c70b3e169412c874184aa0ef2378ce011c4a4a5c94680790d821afc35d8525148205bc0d381a50e7a1d0402980a30dd21bc422b871f0f9210f405a83c301ce3bbc2398f16a52f06140c381891b82365494ac053013d4a362498f028193031c064839c962302ec568c0bd0739206656886bd0cd219842f783550d711bf637e881895a32b44588928ca52702f40789291877a0e6291cc6710cc2013c02885a496230de42e891f9162617441bc91f90bfe2c3a583d1f50d512b465838b1115aa3c8433886690bb22b4491c85c696233c842ee85e525222c12583cad725222c1c79085db16214a4633886690472171a947d2871c014a36586928b8bfe2c42944c21b24514a1e35d92858102060a8fcc68923f14a0e1958eca872f0cb47654395872e03341ca5251858618ec3c5c0cf07311c06380878a907749443c641f383e207cc33e46ff8fb61ab437f88308e071a2493b870310754a061b3865b0a5149fe04a8480a4fb1a2c2ee86a8a4f7059c0c752798fb60ba437f8783060949de34486d8a4eb0c14939c8290eff20e43bf526d8d0a49b237dc82b0df61e8c1d147038e06209c3565271899613aa937c69708121412936c2f5062549ae08a8304a4d32bfc2ff8afca4cf196c18252658d121ab2931c1ed006549860e8856ea4bf1c0c3cf525d8fb213aa92dc4cd0a51496634a86d8a4af1c0c3cf83a48f0f20f43c352558fae20e43fc47818f020e9437d87a2a4a720ec928c83d0ef9493e1738304903f207c32e47d9905a1f623f5c7eb0ffe1e52926c7d50fcb20f43f2524b8df61e2419252498a92069a923c5050faa1f7e41e87dea48b48fc33e52438e8e49064168780a47f00b40178590a47b07dc15e827ea4770dc436752398bb208e45685237857209fa3fdc54b07de11e2263c56d105620b43fd44bd897a02fc26352358d02167a919c69507020c8a918c4cb09d148be00c802f07f148b615d827ea4570c340828134a4531a141ab836d0621489e0808134a44b0b4c911c75d106a1dc2910c36f0d9d487e3db921d902a1cd290dc0c5019600ca0f6c1eb03da19f290cc30f0269139608384e4a42f151c23e5215890a12d2909c06100e51fbe41a87eea423040409b520f8a8e1202906c8350f9d482e6ab85251abd4826342821b0b4d481604283c72409481e03080f300e5481623484990899480e1118211006548062a783770d9d47fe2a786ce84fb07bc13e51fd8a8e1b3a8fdc67b0cda070c0e283428a5b157429684910da915fe2bf865ca3f31aac8fbc6d723eb209c8f9c83d107547c634686aca3df04440be51ed8d1e1ab28f5c4d709b200ca551caa30c0a086c5aa4aa3842e086c55151e98c3202d28f3c2ef06f60d928f2c1ef057208ea214c4090851) (ReplayFast.packedGroup 6 0x4aac05a52a1835e06c46f692a11b9d4cde0f287210dda1d8411585b31d394cc69988d7ca66b0144039533380ee06b405a933181b2382a997c4951d394cae2fc83c50a4a110a955d2ab264e37b40dd8ea6a64f020495052ab9b9e06fc7534397857e0e5c0d692aaa5e32c149938b0aa5a728b451d862114650e5e17092d3072e4bc2993c62116254bc615f86c10d7a4c9c1de839507320c6c19d81c51d2601ec6c0828b01b63b0c6e98497016a1c74372877105a61914978824f1d8d4c9e03d823f0656092c1ca839f264e4cb49958d6f1ae64b5c695532d9c1638bc96b8d42a65701ec145932981b64a7a993c497264b125477d52d3872e4b8457482bf05c239ec19592d307394c8e3998144a64303e407f92bd1bd54c7e07f9308a63b01a4001814485ab0b5405a531b8bf23aea98cc08b059e1c4c3b9c8370ee54c56042849901a54a465b88ab304e62eda1cbc397047e0e5c15f807f25e60b8436086bd252206b40e381c5077a0e5418d82411ba64c547495317a61a02d298ad2fb25e14c2698480b4a6272094399531198b6314c3108c4ea61f140c6e9530d8e664c2e4128720a5e3351c0708df125e203fc984c723260f48740a25291857e1b0435e929085ab1c9416a93058dea1de2981d3011bfa06fc6e15301836e06ec6ef52ff800e103297ec5f91bb54bee03c807b1bd54be607480e11ab50e5e15f86c10d7a0e5c1cc839d06560ef297bcdeb036e3732961c8350e5d0e5e36082bf00fe4bcc15382e1017606b40e381c525a601ec1cb8e2f1b92379c7028e4b01ca125c9618d9f80fe06140c3809f00a6367a1cbc2e1057e01fc97992d300f606b41cb8e0b1d4e125c96b8d4304963a4a96bc03b01be4a6e03480b515e74a6c382439785c20afc03f92f3072e4b4c0f181c5035a033c36082a700ca19c4334828915e60cac11d824d0b892bce96b807f0d7603940748af31c3a4adc70d52f58a06053296bc07b25ae1dc4372871d25e33b0c24b80b4a5af01fc35d82d30c8e3afc57992b71d754b4e0e281ad1cf237ac7448e0900f2125c07280b50e3a1b943b88e7b06560e541cf824d05ae19147464af380f61aec24885f915e609dc3b586e90e3e02d40728de50a4a387a1cbc02d257a00c400d86c1057e01fc97982a705c21af435d823104660e54588839d073e027c06781ad038e061422a83bd049609341cb92d31b9e37246e18ddb1bbe0a242fc852515e54b4e96b85f925a62c3c585861b16054b4e2fc84910d764b4c1448de71c96393c292864519dd4b4e7058ded1a863a9c06f92d2872f0e5c6e652e98d821af405d92909c7738ec69c84191c7d4b5e03d8e9f1c86386c784828901ca125c94f43979c1239e46f58e891d0a039403c80ff092e149496b42e18d820e5c974807f05c21bc415f92f1054e4bce0f78284a5e31bc476592bb87564a9e19583948de34a9c37852a586360e7c9775223a4460b3a378ce750de23ab4952839725d20a6c747807b1e3a4a3405a87210dda1d8491c831b25754a961cb86f11d5a389406f8d65251e071c95292bba5760e52952c6750cd209741a2528f856a0b741cc46f185c2394473a81e125d201fc1cb82870d820b1c15382bb050a00b495e8e0100f21bc43e480e51c491f2605a929f0e420e7c37683950ec20c6c11442e1a5d20e5c143829f05423a3c756807b05c206b478e8e25251a039405a87210dda1d843e48e75253e4a0e91c8819873e0c6c1ca47c985c206b49748397053e3a3c03d82a11d5a3c749468e2501ca02d438e86e50ee20a1c167839f25060e52170d2e9072e0a84756829f1d1e01ec143928f030a4b1c70082e1057e0e741cc833b073e378c12081b71aca03843e442e19c4a4ba41cb82a11d5a4bc46b280e1053e3a3c73a81e5251e06149638e0100aa0b8403f80a100f60a1c9528819072a0e7c16792990ee23c5c372847308da1b8c3b48eef1e1e09d401e83c302c6005251fca3f0eb94bae0db8144a51f389494792f11ac94a3e9748397053e3a3c97582bf1cea07941508ead00f620641ca839f25652066974839705423ab414f8e8f03ca0c6c9478818a5e3095c76552ef859e488c11452ed906a1d72975d2e9072e0a84955c6c10d7a0e749558398a5d3365471280d900ee4ba40e381c51e3a378c7008189251a4a9496152e9872e4b8415a92bb07314b9e41b873ca5c31b0415582af01060aec97142e1872e1b0405b80bb017a0e6417092e105564b9615792e383d20a12970c397017602f41cc82e11d5a0e7c05f80b7050e1aec04b80ef08a23c5c7128f0f254a01f494c52df88ae11bc2368f031dde3c5c1e0841525b63c7296ec8350f614b6e24381bb016a1c7439086e50dda1f3c3da84b10aa6102a96cc8370e3d4b5e0b7873d0dd24b5638f80b4872f0e5c76552d380f64b0a968c74d03ad4b0607f92c0a5271b0435e9292a59f0e64069839f09064b360ea92cb816a4b2694d874ca58f1aec962c08102fd4a5e94b818900fe365295fc39d056a0ef2064c6750cd2018c032834501910e5e5748e8f1c4a0e5c75683ab072a0c6c1958e7503ca094412e82291ca235943ae803b01be4aa6372870500d10e5e5748e8f072e0a24728828b1b2a015403f92a90d76389495282571aca4afc0c2809f01762c440bf831b065a0cac7008de31cea03fc8f8c1e523e14afe07292a500f6)) (q (ReplayFast.packedGroup 6 0x4c9c0b0933d270a4df497d82e10b6607940548ef32702188c13b87690ed61b9437487710ebe48e418d8395073e0b44167864701b63bdc95b8d888c470b842d980a90d76188c30a862127164adc9708d8915ee2b0c06d9388a71702a435d8ef719e6304c074938982d21f229c0c2e10b6616b477f80a905120a2c71f8d8904b64adc77b92f90916191c9c0862104e6304a9c0c1e50d7633bc606938102d21b9405a87710e420b5c376839f0ec20e549c3c31b24714cf60e3932702c20e5c170933d270b37a49bfc5b31bed4cf6170937d0bf205841cb937f1cda1aec99e53838e3a1da413b827903c605a471380b504b6038469e537f85c24df40e3932725f602a4146937ea7031c743b480b502d209ea9bfc1e50bf209dc3b4876b0dca1ba43b8875f24720c6c1ca839f0c820b429bec16105c20e5c729937b8b663a0a9bcc61b0c2a33c29bbc0ef26e7015404f5365a6ca0b2a99ac08305760a0499a92e100c64dc60258072a6df01ec0f292a126ab09dc3af9343906e1daa985d30b0ec148960728e1a82c302a40b0828d24494ce699c8d14a44b4d540b0807b072e19a433885cf038e4c9c17080a9244a37a40f292a10eba1d7c37286e90ee21dac13b85f91bf24adc6fd80e90c8e4d22912c6c102c209c49b782a7042e4d5403d83970cd219c42e782e101521aec912937126e64d0c323864526d239a477b8f1503ca4a8424a825b0ebe4be437487c90ed605a413b93758c2e33b29a1c07f038e4c9c35d93671a2a33ac6048d1d01264d9404e862525f211440689342a6e701ec35d8f0726be3994074864703ca1f24675816918114896360816104e24dbc153821726aa01ec1cb86690ce2173c0e3932705c202a407792b726be4dc473281e525421d7c374876b04ee09d49b9936726ca48929b9c6bb0c8a185c7868ced04b605a46ab80e10f914dc62fc8d150c0e340a912ce651aae4a840709224a6df0e5c33486710b9e2a1c170535582c20e5c33486710b9e071c99382e101524b849b7935500f635d46b68d6f254203940d792aca6df12546c4935585162a1e5818b090c2e4bc20b0c3970cd219c42e781c7264e0b8405486bb02c24cd47298e831a7e125407093551af200dc9b0841d08323a1c73f92051d0a35e46f592fb0d821afc35d81a71c1206249b68a91086a2a1a9b6c1af03124dae05a808d26b71c7441a8710a6ab4d540b08397266a34fc741807f26b6107420c8e871cfe03bc239805701454d560b08397266a34fc74181c7264e1b0435f92e1054e085c03f935b00aa107420c8e871cfe03bc2398401014213e40d2533581060aec140935525c10586031816101060aec140828525c2006c039c0eb00e505861cb86690ce2173c0e3932705c202a497d8e531bd63a0c24a933501e64d940b0936695e3036c14982d2859701fc025809e82c31b0435d86451d1a096c1538e2b03c208ac3b086ed0e424da40b08a910c2e2a520b0c16102ce02d41658af0a6d3302c30b8c06a6cf1aec6758c0902ce2a4a9b2c06300e64d8e36086bf009601340d4533585c23a0c24a81c7264e4bec1cb86690ce2173c03180a90d763a1c074864719d6302463f9343082a02f499a8e7ea6c300dc37a806d04561c1400986e50f62103295bc499256d4d7e248935d892a3bca37cc7bb016a1be439346f58eba1d9437286f50e0a1ee497f535b872e4d5433486710b9e071c99382e10152394c7418d3f092a03849a9935b01a24adc74283c5081a1ec43dc86e50dea1c143b2806d000a08aa9adc1c7264e37ac97d839d063608b4744876103764d6637693578e4202d29aac07f038e0aec140839d053e0cb41325353a5f21aec97d8deb1d063a1c69f84950c8e33ac604816926a302d438e87210dca1bb438287b525ff4bfc036534f904a1ed29a6c2bb1cf54d0e0e3932707320e741cf831b05ae1dc4372871d0eba02d41169342a6971d943fa87b8a6933454604827305a54d1e68a8c09016a09cc3929345a60a0b4a9a1c1691bd14cb611592ab83be0a12950c1e5045502a695592a101aa02a403192b926594ade03f86bb256d02a695080a9265b350c974c0df1c1502a61cb82e1255602a497492a101aa3a4c0258e551cf2079403f932f0d8219c4334866104c6095c2e38eab1c5e168415385ad014608ac3b086ed10264cb47518643160a18a499cc27318114cb6239846d1d323a7c2cb85f91a0502a66e792a101aa02ac05492ab05c24cbc1cb8e55019a033c0e28ea71bda382c07f80e701be3a8c6a19341265a095c75585ad26714d0636086bd0cea19a41a2933f877a0e5299cc04b00fe1b0471781e104561d7c3b286e90dea1b9c3dc933900620efc1428015054e012405184731d314ce635d84551d3e3a74999c3c50a06104a950d2ab00fe0b8499783971caa4a8406681ad038a37b403c80b50e421bb43b08e93265a3aac2d6822b03be07941428e78a5434aac03f83971caa0b8499c92a126654cf62928cf10c3633ba974c07f05760a0414f8399073a0a141a8801b00464ba40398264a67716cc206533980f201ec6f68e79250e0aec99bc02d05094cce99780b50e421bb43b0933106360e7474982bb1cf2079411585ad1d564cb612c826326594cc6114923903be39e415d8284a54301fc9508e0aa5570b8499783971caa4b846be8ae900ee39e499893372666) (q (ReplayFast.packedGroup 6 0xdc03447c981060aec1408285050e077c3e453418d7611449be8457006e023299cd23926f608b297bc0b5253b4c2c91c5225904a1d82786c1451b992a1e149828b1c551bb63a88623904a1c2218ec5f91cc90b3605a930d029905861cb82e10ce219a405481610c460b347328dcb2706173c7319341244a394c18e8e068dcb140c736431d80f612540d8929d1ce219142d59346859b05841cb9341059a188c0b082e101520e5c3388669063a09642e386e51e1a19142d68a2c8dcb095c12c81fb0d760de43768e4f0dca2a1c9708213256e3bfc68e891319d630245a9862515ee0ba40b492f1860620ec1b35283907a1e3277fc6470c8a3c52372ce4f244a1bb4372864526d209cc7464e4f8b5a16cc77f46e59a3a244c99c86251a7e37349c98e08863b0b3431180a9072e0b8436086710cd20c742e386e51c86393c91286450b5a0a9c7159339150d1b9633886610b4209a436086e5244a0a9c94186450c2a3a341448a86a5070214978828905263a0c6bc8e8d0b6603ac0258d050146165c2378e7ea44b021435d82bb050a00c422a80cf1a9f0e641a8839c8dcb07841688f0d1a9e08ac322875d0dca1dc491282d29a9f0a1c1448ae91d090c76131862305c202a41cb86710cd2173c18e8e431c7e34e437684950b66353c7238647083a31fa6a7cd391c7e1aec95b92051ae638ec9b0431d85c202a4311839703c20c746ab82d101c21da601d822b25521d7218ec2e1059a0c7430a862114750c7605486ed03c20e5c33486710b9e0c7411546ed81c2036c97c92b71a550c763ae86e50ee21c4404280a90d761ba437692b70932481469584511a9e01dc149804306391bb617080a91ab6191c1699349050e2ba469f46e98eba1b9438285b1807601a218ec457011d0b361cb80a902c2188c18e82cd0cd219d41ca834505c219c42e785b10ed24a0a2d8c3970cd219c417080a90c460c741ca831b0cea05841a282cd0b9e01ec0f292390ebe1ba43b582770ed24c449c582c91dfe16cc68a42cd85c24d341668e851cca020c15d8281050a0e6414381df1c3606b40e280e50b610b361ca831b05c21aec3388669010a173c9ae80d1057611547298e83005e12542d992bd189a243c11692f70ec21bb43908813016a0b34314535d8d76021433986690732033c22a850f00620a149c68e52a69b1aec6ed8dcd010a0aec14283990062033c22a431d8c4605841cb86bb063a4d346ed8dcd010a4e5a9a6c31d0c460584054839705c21aec338866926ba02142e7934d1ca64e5e15d828500624d0422a83512723033c1ce534d8cea19a49cb8345269a4e429cbc35127220aec74185b314554e4635d80850ce619a41ce80cf08aa143c0188285271b3a0c74485b30a06333a9aece851cca020c15d8281050a0a1c01681df1c364af407281b10b6337e403c935d0f910c761cb8161268201ec0b080a9072e0b8433886690ed2171c941938d271616c40d880e5063a125477f537d8d7602142288d8908da3bda941ce710c8a398c2d58d148ed301ec0b082e1072e1da46e58e07253a125473147698152098c64e825900f6058417083970ed20a246e49283036238fc24a831c993b03940708d348c4702a41cb82e10c464df464e85f92722039407085b104c634d29c8c2e1193a17e49c8937d0c46124403e80a9072e0c740d8876905124a0a988cc4d2622186c62b52838b620964702476983ca09dc3b4876b0dca1ba43b8875f25060b3a2d8c6710cd2171c9c58e22863b07943e480b505121c7439086e50dda1dc43b092a1247216c42d6831b063a0e541cf835d06ae0b5c30d8b571a4a0c0c95cd2730d5532769c8937d0c460b84248807d0152327457492b91c1206c405a87210dda1d849c98d3f04c6095c7468e2b0b5a4e560f0822aa72706c405a87210dda1d8438e86e50e0a4b5c715806904b2001474685ad04554ae657480d501c2036c69f8d7900c24ae264ed39126fa0b84248807d01521b041438c9d054e096412b8e8d1a7e19140708af70362382264ed2e100fe0a1c9c8937d0c460b84248807d01520e5c35d86710cd20aec142802d03be4af49c987c901ca03846f28d3504c6171c71186450b5a33ac9b38d15086a027464e5393836206dc6f25391a6fa188c170849100fa058405483972722373404182bb05020a14143802d03be371495e80e51b8606bc3e4539180fa1b0413885f903ca4e3413182591a5e372415380e105124dbc13b8b0f0c364e3e3b5877305a54e3633886690b8e37849c5c6450b5a34529bec39702c24d0299ec2891ae5188e1cb86231cb14cd601c80688c470e5c3118e06a4eb49d4355462385c20e5c05481610c46394c2fc8dcb092201f494e8e710c8a28ca94ec1b104c6096469e92d71c4d188e6e5849100fa020c15d8281050a0a1c0168209257a389c6f481b72682381c07292d71a7a2bdc13186451ce105861cb933502c10b4673285b31de505860b081c7264e0b84054839725f64df499e938505a2399473184952706188c30a862125394e2641b8712a53b1aec6798c1304e605a457bd29d05a5188e1cb80a927060b8473185ab1ce2188c57b538381d2036c9c0ce69256e35d257bc2e1072e1aec731849501522bdc16987710dca4e0c6774af78512389c12c8e588c47191c30d8e69256e4b846ba828b161d0b461708397038e) (ReplayFast.packedGroup 6 0x2a4319816081532cbc11c93a50cc219c411e82490b4218cc17093a7015224a40ff8d030c36342a395c1211be11ca634985590db104861c293a5050e2ba409082f30f1a20f43be86bb1a9e06b40e28de51bd64bec6fe93491a6228dc4ca8a0d069a15744bd92d712510e16090838505e61e3441e879f0e523a5439582511c6e0e8c9db472b870a3ac2394c121070a37cc9938dd5050e1f2c73e872b05e61e3441e877d05120a2c6c193a91b5e03ec394892985d20c0a090c38505e61e3441e877d05de04844944bb99d6208fc1228e3705123a52090c31b165e0a1c3e58e7d00f63ac40908289051e3a546c1825d1a962ee406781ad1db2384496b848f09261224948d37d1da92ee607693271baa020435d8183004200bc70881b125ae120c0698455056e2d5e76a84911dbd1f2e04087ca82433ac404082871c6e0c0c12b82511a963a540908d83051639f40f48282824303849d593271baa4ea46d780fb266a4d340904b2fa74a2c8e0e2839c92530bbc18d838505e61e3441e877d050e37cc57483951bd637c41ab83ab1bda0a24181897a870b4ebc1c247cb85060a0401680cd250d0e165ab837905e61e3441e88270efa0a1c36086750cd21af43e5892906fe2c8c1c28081264e0d0c5c283b505b60a0473d4385850e37ac1c28083165d24a65ab8379050e24a439593271bd60e14597c1df05052c8e330867116460d441aa834d18ae315459786890d560c0c2e881fb0b424ed2591c6610ce22eec5c2939906ba0c0c5dc81fb03fe1a243558bab0ba216823e5cb5706f219d433482f10f950bce33a866905e60de45ab836b05e20bbc3e5c2e9070a4c9c395837f0f962c8c11f939906922e12591d3270d8219d433486bd06860edc5c247cb8cea19a43e5939924520d0c59147cb8d82198433a8b2f170a0d341884385850e1aec6f5808305060a0400d803103d207bc05e80d105620af422a8de71bd237b47008df9052608a403e84911ada1d9405187f508ae1c943e5843f078637d42398dfb01d2191c05a83851a452d5e143929127622d5c1bf93b91be24d2411f825904a234c46f48dff1bda038491c828b0eca1d746b687f5106a01fc02a870d0ee20b5c3278dfb01de028c2398df5084a4eee01e806ca773379c1448ded1be24ede330867104be16849da8b85175607fc9cc53b586a20d3459781ff18892d5e1bc86610ce22eec9da8de7051237b49db825f069a2d5a9dbc6c10cc219d4338866906820c441248b5796ae16840ff8d0ea76b37c412883511bda315c1648d22a7634a441bc86c10d7a0e0c1bd8c57276237c49d9c25107714ec633086750ce2379c914828916ae37b40ff8d0f0b42097c6f85291a5224ebe1c193a78c16348a948d32706c20de433a86690e560dfc9d381fb252208fc1a48b8527320d745dc83030d124eb2948d327050e19d43349290a74f4c9c14386750cd24e9c948c3430c164a429d3c675274e0d349148b84a74f4c9c39586c10cc219c435e93a716462e141ae8bb90d124ebc0ff8bab0b42097c1dc53af86064eb63c287a910661ab29d3c6610cea19c4334834906a209342d0860f18891cae33086750ce219a45dd8343069208fc12685a10c1e343a179c6c10cc219d4334836706d20bcc17782e90e522eec5ab834d06260c443959383264e0d0a395c6750cd237cc9d293a70732071c1a29251047a0e5a394c72b0e5202a46988df12693097412b8ded0512379a394c2871be6352c9a48d83264e375470881b1275236bc0a2872f0e6a20d440a87290ec6048491c80451cb6090471b5349851e0a2c71b82531d291cae9a48df31c22037c395532783864c9a395d3ab050e01a43828707106a20dc3ae872b2472396c0908d83051e0a2c71b823d1d29048604086bb275236bc090818502fe060405d8019013d4ea604086bb27514eae04086bb006e00e46c18daf2753040c0cb8180a69301ec9d280a9274e0e6406781ad038e370c6fe8de501be05143978735106a20543828723016a124c2478489269237e29d3cdf127330d441ab8b2281534e940e2939901520e629d2c2c316a30ad40b040a9838a4c9c9c186c10cc219d433480a905b60eac1ce8313068a08e45aa863316a24ac630d82e08153071436086bd01520b0c9585399838a4c9c33a8669058e05841618d4f073a4e641a253a385de0e0c1b3539d85864e6e24d8636a69b1cac41b8706a67f37ac2fc8df8a52702ec949520ba41634c297cd34d058e1b0435e933f15d24d349cd82c702c20b0c06486750cd20c6c1a281c707320e7c99392fb273a035405680db01d24e8c31b80c5093a126c97c8e691b1e37ec7888f071dee48e402580a3078a14943b284570fea1f2c21e53a39af23a1c03f93a18936034a9ced327059e1dd4412876125f64e74116939f8b5218ca9cecde90c6e120c94f81bb1cd94e6e16381610d821af41de9250a73308e431953219d123a0c99092f5837e4bd29cbc3c5002949461ca823924a14e4e2498e62a71b071c196839ca71703ac165538382064af294ac0bb01824a529bdd37b270635a40c38d6ca70706340c48d98a6f7366c6f2818b1add4d369a693618586353c9aec0cf0c6d4cf603181c726794d361638160a67b0cb40aa52f185d24bc2983d3070e461d8c05a8627045d4b6613b80b525b21daa543ca87267a35e29a4d37d268f)))) (q (q (ReplayFast.packedGroup 6 0xe0c46653b9a64e37140e28dd50742377ca0581ad019a4a7c14387cb1b9a09cc9dc8bd4a82718dc6f15411a64e50446b580371bbe502c6e280df035a0334a07929aa5534aa438e5411a64e377ca058dc501be06b4066940f016a1c7441a870527524cd46cb540f80f601dc6e6940d853635aaa05c4931bb150160e2831f2756384406f80690e0a1c1c41a88370e3a1cbc3899404a81306140c05405838a3b640d694051b5e03ec0a385031da5501e24780b4a80b071470880df1db206b406780c10d764ea40818d83030201dc0c280b5091e122424993411da9500e74a831f1b9d500615a8b228e7f4c4c39f476f8fea1dba9ffc1c706814b8e7178e7901064b8a9fec32d26914fe69fc8e00852f07a414b53fb81a213129fcc3631d1d4fde22a8e9e8f5f20943d753f583d20aaa9f9c2b11ca51eee3ce87ba853701fc14d8280a7e30adc31b535ba6b602d2906c0b5096e483438e53ef81be381a9f6c0fd01f637a49938dcaa7d739e41b18e94a7d3020c9e253e7a78e0e9a6c0c18503124dcc6c0429781060a5c14153e58dda07529f1c6710cd2172a9f0c0d7011601ac9efc6230e294f7607f8144a7b713442a98528a7b307149ebc2b507314f5603d8274a7a707141a453d1a50e040c0d553cf86fe0e8a9e6c4731e214f2e41f878f90721e3a9e4c0df036207540a293130ea11c6e3e9879d0e351c663fa8718a6e701fc07682a126e54f1e41587a2a78b07bc15c8284a78725ec9e0c9f7023a252a9dfc7f50de54ee699380cf0c6e4ede6ef86d31bc54ed620e93a7816a2bce579806aa6c3006402581ab03014d261d583948d571a243555257907e1f9e41c87e68f1b495c3c6482b905a20aa928c72501691f5e6f993271ba91cae9938df08c4f20e43eb417f85d20c12054c6bb015249449b093a70c4e4c9c3958e951baa384407281b102fe03340678ed9269239f4142803103d2115471b8ed500fa123c57b92d71d62352c31b82631dbe191476e5349a69218dc76f5349892e4ee20bfd3270e56375470881b11d2a4e9c36086bf0d76060c0bf802d005e040c0d593491cfa4ed49db8edf2772120c24893bd88aa3b529dcc07b01ca02d457b871f1d62191441b8edd0ed6093413b81e51cb54ede7088dd50d7e19a435e86730c6e126c76b8ed90af23b4c287856b0a06330a9dace7d274e1aec06884551daa4ed41608e5b03fe4dba9dace951cfa01ec0728edf058a124457b93559d6219141268edca6934c9c6ea81b101ca1aec3e58285053e027406882bd1c6e114476f8ed500fa124457b92d71d6219146a592f384c63b72958c1bf1db12eee1428e7c8e574c9c36086bd17761cac9d386c10cea19a41a48343046a4bcc11f8351054e4eba5ddd3a70d8219d4334839f275e2eec1a48343046a4bcc9584627a6c237cc313935517770e7c5dd934918214d5635e86c124a24d846f986270e570ee49d846278c4e49446f693611be602a433a8669063608d46f4834106a24d5415e8e011bca0e843958c56a75f2afc587837f158d4d566f592fb03ca4d5491c4627a6c2494405486c10d7a4ebc1dc8626a75f37cc9d386c10d7a4bcc9d793b5157e2c3c1bf8ac706a20ed29dac6c127694ebe6f986c1275e4ed6153823f1be14ec65dd8bcea75f4ec455f53a78d82020c03f82ab1115189e3138de4a73348e411492ab1bd5189e9b08de924a237b46f980a903660e840728bcf118a315c167929f07061dd424188250ec208b431b86271c014d8692893a502c24d849ae8398a6c349440b086c10d7a4d841de52b1847e0a9a928c0a90cea19a49cc93a5274e49449938b2f038a353c1cc834505ba08e4585863325622c0a928c0a9273249441ca83ab1be1494605493a727324e9433086690d7a494416e83ab15d22c2c6f593af049208e435c8dff1606176458653af9bd24dbc2d4861b0c661bc2928c0a927324e9433086750ce219a41cc81c724a20d14128825f06aa37fc2d08a23146a177c5195251a74a0e646fe81ad0182379411e824724a24bcc6f38d3105c24bec24b92d6a74f4e649d286610cea19c43348b0f05ba348c1ca8399038a071c9da93b706894e664d486610cea19c433493991be64ebc16e8bbb274e0dfc69193b506824ede11e8249047237fc2d08d190ba6343a9dac6610ce2094412f83551bfe168469285df1a1d4e9e4d493991be64ebc16e8bbb05b219d433493b504720d0412f93a71bfd4ed631993111c014ebe9cc8df31352198433a86710cd22c3c1bf8383158e2ac41a88b0b068208f412482391bfe168458185d315f94e664d486750cd24c9c9cc824506924ebc5dd82dd27632c3c1c18ab097772eec1bd838318ad2eee5dd837f17094ebe33886612732094412f85a1264e19d43348245069238dc76e93a7275e16545d553af93520b1c17793af06cd4e9e338866104a2097c2d093a7048a19a46228c530ba6172c62653af8746497e92f878ca74f0b741ae8b0b15fa177c5865399a64e26a433a866906864e6416e8b0f274e2ac29ccc6750cd20d0c4d49399170a315c9d3c3831d614e6633a8669068626a4758837f06f62eea9a4c38116dd28de11e83408f3f49cc181472b8da637f2054c0a913510e1613d876d104a1d84179d2a103ff16a43184121838e0d12054c6750cd20bcc3c6883d0efa0e149d281210e564c9c59783450472) (q (ReplayFast.packedGroup 6 0x36523bcc0bb018235f474c94051d451c4e0d680df03aa06140ed94230d7a1c4c18d83950d8236041de8143017603046cc807901fe0624a1081470eea1de496088250fea364472587090e4a0154050806900de02d401e84a3279a3baa6cccde71bfa4b040a380f901f6366402c9218a847360406f8143035a033406085b10e0a1c2441a88250e5e1d443ba81db03aa50846f682cf050e0a241408deaa84306140d680ff030e06240a392c11d4e36446dd82cf050e4a52960c6bb0aa615645094d818e260c6c06f8143035a4d246f88ec301fe360471985b10e0a20d439781470a063ae26c0c1431be201e406f81ad019e03046c081d525821d4c05a88150912123c249871726823aea1c3c363070d506e3118774a8330e7c9f6831b072a50425ddc0cd0182077c0f28bbaa82305040a181c8a80b11cc05053ef81be01ba9f6c0df028606b43898de900f24f7439a88150e464fb405a52ff806e4bfa9f6d3931cd94c8e2d4863aa5ff06240454e3b9d1e0a5c7284da381be2b9a450c63b1d591c4e06f9418871714947364143835a033c06680c10d7619d43349327038a22841c581430e260d249f78e5b1cda381c71f941b1ca61f2c1428287005a00c40c08455030a399403e8da30742505472a9411053620546ba87170115368e71f93ef03aa4f243a993ed102a368c38b93a9011635d2389c38b264e033c06693e90e26238c71d92fe91c71afc33486bd0ce601ec03b807d1c1235e47428e83256e140c28785791d0e15ac47152ffa7d2050c1c581ad25fe382406f80b50e4250144128003264550169f48e0901be4aa297fd2ff02860e2c0d6940500064c2297fc0d725fd50160d6940525fe4a6aa0fcd6f2752366a97fc15f0152033c06680df01c638746b792b725fe386aa02c1ad01ae4a6a3d8d35b01151c4e9f48143071607140d68ed91c3e3a2406f807b0e2602d438e8721106a20943a68733280a0e8476182451d4d1c4e06780cd1df6125431b8f1c82870e2c45081ad019e033406380c10d760c6c3898e6d1c3e4fa406f8e891d8601ec11f8e4b0076078c96b80690e0a20d43d886e3283e3c2422a8efb00620efc1e3823b002a3bac2d481430832103aa0fc48d1df522ae2fc8f088e2722840e281ad019e033406086bb11564fbc72d8e07272638fca0d8e530f960a14143802d0062060422a81851cca01f496a88370e26022c6ba829b1caa50761d0929ea837228471f939327de06b403d929a9c7f00dc01c8d752752368a455c0cf019a22ac71dc4970c6e4a32455ce3b007622ac3d888350e0a4fa471f8e09281f037c0344e3f91561ed44128721035a019c03d8e3f016a037c64e82451c154bfe2fc94169c7722ac3da88250e4206b4a07823f25fe381403d8e3aa81f22ac3da88250e424fa40d68e7b00f638fe7078e3b81be02d2711c3a105ad22ae18d838b019e033406380c10d7622ac7118e3b03ce08fc11d8ebb048616a422a8ec71d720efc20f840c9c77033c06080670d76390c22a8e3f077e0f1c2818e3b08154bfe9f48e7b047e38aa711c38b11564fa406780c10d76388c73d8e851d06093422a85031d1a0efc97f4e2380f622ac1c581ad019e030435d92d71c1e386c12684551c4638641df850325ff107c20548aba7d2057c05481ad00fa22ac2fc8e091cf608fc96b8e2a91570c6c1c588ab25fe16a49998e3f047e3ae29dcce51047e3b2a97fc0cf019a031c11d863b03ce3942455c07d071606b406780cd115618ec03e85a926664b5c70c48aba5ae38921c5c8a102be02a499381ad1b9637146ef93e901be502c6e6807b016a1c743908835104a1c143da838b06364bfc6ed85f91156378a97fc0cf019a031c06086bb08aa376401883bf078e08ec6eb85a91bc31064206438ba64e377ca0581c51baa22846e593e91b9a371406f81ad00f602d439188150f361c8441287b50e3a20d438288ab1bc61b4c1c583a11ba609146e748ab819e033431d88ab0b5237646f0841f25fd47a62b584b69157033c06685bf0c75228699381ad019a22ac8f48dc51bbe037ca0588a1281e02d439088250ec20334060923904524aac6e648a1a64e07148f48dd51b8a037c45586750cd2089c1a4815f01521b0435e83b91b9e0e8445093b8a3d3019c8f4941b01be3274705541b915650660d68ae6a3e30334060923904524aac7044ae7a63a1fd43b28229001e001457351e9915606b406680c123e247a498e87f50eca48e411492ab1d114c763868737263947c645581ad019a037c06b8d6f27520a6c6cd8e0901f647c28f4c8ab035a033c06691e9102a1c8c3b18229045a002c2d480b50c76502624b928ca3d350244559327038a19d433482270692057c05481ad019e0334a0c9411283622a431b8bbd1c4a18548f4930ba61608b2a0dc0cf019a1b4ca0b54198ea61cd4a0488ab264e071433a8669044e0d2406780cd0d762e9ca0a86d3280a505e31b8e24a81322ac99381c50cea19a41138349035a030435d93ab1c223b6406f80690e0a1c243858835104a20543978751282205140a58ba701f21564a0454158d762e9c1bf8b66a8231d4c39a81ad01821aec0a2814b01f2154ca04c181030a075aa02c1ad01821aec0a281d501f25022455d40511554b2605a92c903b522ae0af80a9038a4c9c36086bd1b8a375406f94110772500c1d093b91156) (ReplayFast.packedGroup 6 0x11049f48bb91dbe39f432282891dba090c71b4bb98592033c066863708824fa40a18bb9179e4ec49fc823926212ee616480cf019a18dc22093e917722f5430b8e8f05124ee25dcc0cf019a18dc0a1844127d24fe413986451d1a093473d42d58d7a1b0422080cf019a18dc1cb83b927d20b545dc8c5b17a2314c1398e8f1cfa4a463698e8897734fa41d08bb91cf90b5622093e9019e033431b83970d7a1b041dc8143035a1afc16a83a1252237cc0438189034e0aac52442d5a5f60b5462d8bd118a618949fc8edea523033c1d08edf2822122c2488495252150460a1844127d24bec0d68af6a6bf4d7c781848d1e1d4dfe38e80b4a6774adc76a52ff800a01b294bc3a106c62ada220c0cf019a18dc220528da5f637ac90cc1e5255937862498df69777033406081df03ca48625bec36317d918762498ed288832df430e81c7028606b406680c1088239d47008e251dbe3c749468079016a1c7441a87050eaa2eec74782850502077c0f482871ca200ec956806d040616a42c985d71d963c8435b85f09777050c7008079035a4a3405a871f106e1dac39e80cf0176030435d836303ca09d4143929702da05c400880030a4a3c3c22884551e06115c1e3936d1dde365420c92b725b63c5a220cb7d0c3a071c0a184411cda3b646fe8bbb1d120d8c9928bbb1d1207940a18dfd00f206b406780c10d7602d438f8721106e20943b587b504f617e478484551df60efc1e385b31bc23baa5ddc1431bfa01e40d680cf019a030435d82850062077c22a8f0909224ab42d98efa88832df430e81c7035a1b0435d86bd092e4bfc1dc844126fe01e405a8721104a1ed499d8bbb1c0e396c7328e550da65042959c3a1187d2eee95986bd0d82071c1dc80cd01821aec0ef81e117760a1497186d31c123a14a08c3a10a4a30fa959c497035a01e405a8721104a1d8435e86c1038e0ee495682290b660c6c76986d328224acc70d85250e5d504636992b30742504439752b380f2125c35d8c3f256650462928e9ea6ff1af4360861d038e0ee424b8143035a03340608de91be637946f68deb0da60e8414288cd03be4aca220c6bd0d8218740e392ff0772125c0a181ad00f611046f48df31bca37b40f283a125654bfe24b8b7d028606b406780c10d764bfc0548de926fe4bec99f80b508aa1c849c28df7077e0f1c4128df50f6a37829bfc143035a033406082850536077c6b6807726fe4ab297fc49716fa18740e381ad019a031c0608079016a1c843918825102a1ed43b087f308824cec97f8e071c22386c70486d30a4a0a142b3802d23e213f418d8158a5ff125c5be81ad00f202d439088250f6a110499d8723102a1fcc38e88350e0a1c4430e81c7019a0304a0986d328221494742828105360a1c97f8d8aa82701e406680c11cfa0a0414d828725fe360aa08cb7d035a033c05d85630ad215aca0884c51d0d50460a180cd0d821afc35d829b052e069c54581890b6235caa06c5f30885501635d8e7d1d0a1b4c2928ceca677033c06680c10d76115401883bf078e0a1473f8e5327da3a0a220c49716fa06b403c80b50e4220943b087b50e3e20dc3e2876b0e3a20d4388861d038e033c06086bb0ce219a4220845108aa173c22b83bf26760f1c25092b7280a5034a058d8903124d02a06c0791cbe35d401e81890119502e2d992a0a80b381c70c8e1527db16cc6f0533b8182033c35d861d038e125c0d68079016a1c7c41b876b0f8a110422a83bf0e4220943da93ed1c0e387470c841d26754fb630e86bd0d7e15e406086bb019e071c24b81ad00f202d438f88370ed61f1439188150f36110422884570e3a20d43e7871127da1b4c1b1838918162ffc0e8856b268216cc73453ed9dae3b4c2b5841d0961110603c8497279a396c5dd8ed50a4a17e422053cd8da60d8c2fa8c108ef31aec3bc8e1096fb18740e38143019a1aec06f80e101ae038c6f28e111c3e38947058d6f1c3a0a6c95b8e090ef3386c1b185f90a4a2fca30ec61d028606b40668dc31b96377c03c877928162df46e68d991bc64f3495680e101ae50346e753cd8b663762956d2ad04552df630e80cf019a504c30e8dcb1bbe502c3bc81431b8601e40d68b7d1bb614942fc8dc501be02d438f88370ed61f14220c2770c2211025bec1431b8601e40d680cf01821aec22a8dd9077e0f1c2d98dd7083210343da88250e4202d406f8dc48ef3033406081df03ca0a146e6461d96fa1de430e8e10a58317e473e52b381c202d438e8721106a20943b8876105ae08ac30a85a92621366606780cd0c6d1de630e81431bca1de406780cd1c1e0eac6cc9416a4330a147044d998c2605823bcc7790c3a0e5418d81ad23e21d943fa873727b91c6604587190ec936060f28363050e09d25bec37928211de630e8e068e5f1aeca0a837b07022fe2389c6bb16fa30fc1c18bc68c3b5064a08861d0e264fb418d93491cb11c4ea0880cf019a18dc0b0461d81be360438987510ea6209440a87090e661d84391877700d206b400181470c3a3a9c2818e9c8c3b00dc0028001006a037c0d680cf019a366416b80b50456061430e863725651c4e6c080df035a076c0ea81850e261cbc39a8835102a1c143b887230ec601a401a8001000a00dc01e8d991d4e15ac3bc4d99835a033c05d80cd01820b3c16b80b504560a1c30e809f0c6e))) (q (ReplayFast.packedGroup 6 0xd8c9db8e83282a3bcaa0bc0ef055d505604182bd050a00c435d849d08a9504e2d492aca76f0d8c0b4936d8926149403c86bb276e128424d93f71d0a3824220808508a2037c01b845726d94fde24d93b9857a18da9dbc4930a4a01e435f86bb051a021424e845108aa115c01883bf078e120404392db08820af414252db80f22bce071841d25b50a3670d8e851e0e037c04182bd050a10740f48e4302c702d401d8af282870334067814302c6035c071828d1ada37ec95b863727714cee78e85031bc54cbe33986690a1e1aec73e8dcd1d123a3c28186d319814cae6c892b71e214c466ca92b71e2d1de676c8ed71b06149499d44419d1235e47438525256e3a12146c16301c2037c2208e0b051a4aec707428d82c6037c06b8d6f01c6387495b844127d238246cc8e250ef2387a0b1c14302c60a346fb4eab9bc63b7c07f836302e5375e3698a129b3f1c9c05a427986c617e45e782789ae7377c2928dda8c332094375428d8c320a34220814303924aec0b18eb8914318dca048efa8c3311049f481631d06071c6cc8efb1da60d8c78186d3135d058e0a1844127d24bec0d68eab02c6367c05a41638d76058c30c8bf317f24c446cc814303920b8440cc61717e91866755814308824fa497d81ad016a20640b2861882c7058c755814308824fa497d81ad1bae02d49888d73051a050c22093e925f606b438f88370e7a05bc07f88a11ba9375e0b18eab028611049f492fb035a02d440cc721104a1ccc38e88350e9a4c441468441028606b40e492bb1c1e375c0ea881927b9375e98880cf01821aec6ef85251bb6115494c83c71bad4c466b98eab1b32050c22093e925f606b40e38ed91cfa3b7c05a871f106e1f14988932b1da94c460a1844127d24bec75581ad1ae602d406780c10d7638ae22a9299078e3b3a0b1c1630c3318640e3828d08824aec755814327d24bec0d680b50e4220943998dd3028e140c7614619830a35cc7558d99051a050c22093e925f606b476f8e11030e062405a8daf1b061c7c9b99295106e38dc14386e70ed618626b9ceab028611049f492fb035a02d46b98d9e9b774bec35d8dbb17f205cc07f93b69b774fe41b18dcd1d121b4c28185669b3f36640a180cf01821aec9dc845525320f1c6fa4d739b3e050c22093e925f63aac0d68d99016a1c8c40a87f31ae63a3c7438e091b763a24369856b0ac535ce6b9814308824fa497d8eab035a02d438f88370ed61cf4146836302da003c13a828727ed385627c85209b77367c0a1844127d24bec75581ad016a1c7441a87cf019e030435d8e871c12107474485250ad63a142588db388ae11426b9c14308824fa497d8eab035a02d438f88370ed61cf405d80c1030a36ec6b9937b1b0a0d8c9978173001e03f413a8db3050e015c04f4d859c12061c6d24d739b7606146cf814308824fa497d8eab035a02d438f88370ed61cf414680bb018238ac1b1931102e638540078d8504ea0a1c04f8d73083a363a715c1851b3e050c22093e925f63aac0d680b50e3a20d4382828d1d0e382420e81891af24dcc7159411807601aa6ddcd9f0d7e1af42bc8dbaa81b115c2584e158312382470281e3051e09d26ddc28d1b32050c6cf8167262206141bc81c91c2a061c0c4940d1b7237046dd856b0da62ffaa06c28d08821b0433086750202361409a82450621361622093e91d56050c97d81ad00b6014c9978d849c2b11049f48d9906f23aac0a192fb035a033c06086bb1c4a382470f932f0ef238541e38454a62308f42204d9f828611049f492fb1d5606b46cc80b50e3e20dc3e293112772367c7478e85078a3a24292940c9b3f366498893b9028611049f492fb1d5606b405a871f106e1dac1b18d9f04ea0a1ca084d9f828611049f492fb1d5606b405a871d106a1c1414680051b3e107c03654119b324c449dc836308820a349fbcd73083e367e12282491d8d35ce0a1844127d24bec75581ad016a1c7c41b873d0e3a20d4382828d017608f40368003006e00ec0b68e051b3e35ca9dec5031bb54ee622093e902864ec6054933f1c014d562fc844295171aec369852515154c4606780c10d76114423492b708ae4c42997d29901694c46755814308824fa497d81ad016a4a646fa8d85006e4db470a52998e3a20d4382920d807a10640364eab9b3212542498f1c98af15ac9064bd1a5763b0a450d2bb1ba510fe31187d0851b0a3406780cd087e4cbc31b8eac887f0a344508e9c84f309e4308843e979f0d8c008801302e610ec13d48a1828611049f492fb051a06b405a8721104a1ed406780c10d762f3c755841f114210341df83c527ed228606780cd0b5216ac4504bcf851a11041268e929773140c3698bea851b033c066863705190b5620f9350851b0b54712814308820b541cb93e91c220a342fa8e08851b4bec0548e09035a0d8c60886d3051a1dac41b871f264a02d2146c28d04f1187e28182cc8c3311049f48e7d02864bec06780c10d7600ec0f1801504ee0efc2fc93bc85ab110406780cd0c6e0e5c16a861907424d5476f46198882033c0668637072e1af436083b905aa2ee49f4814325f606b435d861f0c32380474793f9252e2f1c5e782ab253e4a6421c8f17256e3c3a30cc14308824fa497d81ad0c31187e0a1844127d24bec0d68edf0c334a7c30c861f18ad2ee606780cd0c6e) (q (ReplayFast.packedGroup 6 0x3849d34091870a021435d87b101a21154018844105620a0c048929981c2038c906d433256e3a8a048c28702da19a435d83850ce2173c0428455078e1144a0481bb00f202d438e88350e0a34643698a9b09424adca238079016a1c7441a8711010a1aec228845702ce02449a08d751afa16cca1e4a9b8d7e120404e944915353466781920d1ddd11061c280850d761ec40688455077e114422b816d1d063a3c96d8d1901ae11023d8c38502da50240dd80790d7650fc3d893e91d0602d496f9205253239fa96fd3e91d0e1074a048079037602d439287f5102e1c7441a87cf1d1e1b4c31785ab1d1a092473c86471a46180c259462fa5be18baa1fc0850286035407080d701c61104142802301a61264751829b1b1d1ec60b686690d760e1433885cf010a50240dd8079016a1c7441a87110f621b4c68c8281050a00c422a8453093250fca24c167288f304460594458c2a304aa21c037011d50fe22b8287016a1c7441a87110cd219c42e78091286e027454dca9f1536185454a54379b1e35d46c4841d0b664d4268cc6d302da502403c81bb016a1c943fa88170cd219c42e78e831ca616cc68c92df8bfe18b23d8c08500f21aec7478281050a0a1c01881e908a6394422b92df0076023c6ca43858a4a1ec4a1b8525287e3a140b68384a88313f40ad543f82da502403c81bb0f6214941588e9f01c2030c9e28f0f05763b5436982d1287b02d439287f5102e190431647b182da1494a0481bb00f21ec405a8ee781be386a3d8c16d0a4a1ec474281bb02861c8441287330ec250ec76a839d063648e47738e64a8771c8c40a879b1e1e06ec1b186d3071250ec74f83a11c3550ee9e68f0f2873304433886691826092430a85c518154f3678786710cd24f323d8c16d0a4a3c3ca0481bb00f21ec407080d71d3e0a6c6c55437a74a3b529e6c5cf05a2302a5f0c56b17fd1ec604193c5050a39940ef82d125590e169e68f0e82db01e435d87b102da0e14042849d282a115477d8e89078e3bac01e841917c23c4495b8d9101ae508c15b82c11d4e39b414581e504ea01b4311876c97c301e407184870c6e0b0c76c81b9274d0e160b687b100f23c245f0849b286e0adc16082c3057a3a9c7368ed91d1203840f281b9287210e41c2543989364bfaa1bd39b17c1509e070848d05a92f860b68f0900f23c44071848517c2034416082c3057a39b476c8e8903ca06e497f5301890a0f1472fc41d08192f860b68f091e223bec72f8ed917c2509c9805431a4724e7c37a4be1883a05b478483c5090a50c45f0543587563b0aa18cf09090a038c03c86f89dcf0cec9ee8d729cbf05b477d841d078a12140718079037202d439088250f6a2f869cf840c82c70a140f481631c9505b603c86bb037614940b680c301a20adc16082c3057a2f847738e7d1da63b5474a845108d2115407083bf03fe397a773cbe1094205b415e82c1056e0344061852503761ec403c86bb2862114495b846908aa0efca0b94330c6216a472f8e631dce3a7272fc49326b2397aa19c0e101ae35f272fc7b50ec2103420c92a11cbd505e0dd807908823a0c73f80d7006e124ca0b5431857a0b0415b80d11d0a3a7c73280e11dcd4ede07084930b5e0b52773c1e50c6216a411592ad0ec215744128c130eda1e6413a82c907112f860b682c1056e03440618525037601e435d8be1276e114422a8457077e0f1c0ff8ee6a82f10649d34ee7837601e4a0b8ea31dee3b9c0708493285f10649a85417837601e4071848925b6486473153b79e0e3994071848926d7079497fc1ff25592f860b682bd03764daa0b6d39b02d92bce04182850046505a0b6d42315e64edc29281bb0f6201e46b98f0701fe038c24480b50e3a1c7c41a88370e0a1f3c39e876b02da18dc78380e3018a02fc779841d25fe2f8413a53b7a7364edaa16cd8b05564a5e1459296a82f1b040418281050a034c0f49416a76f1ec457994230c6e01e42928f0701c606ec24480b50e4220943da871f106e1dac39e871d106a1f3c38280630286031405f8ef3083a4bfc13a8be102da03e4008939788164db627e815697c3061435f828717c2027c052805708f12f8678384890d7e11f46c5808917c2155c2584af38a4a06ec03c8af3282a4dae9b68e8295e73c1c244828d1de51ec60b4816702d64dac3d88af305864e5c76c4af39bbe050c9cb8ed9073a0e6418d839f2792387a3d8c16702d201e49db8af3094250b415b82c3057a1de473e861d1d2a035c01b828b0f6150a601280d295e74edc03c86bf0d7650a4042849d08a2115422b83bf078e1204043942d05861de45798ed2a85b508ca14542b85124be2a14d3b70a4a4dac0b58167028635cc76a82c3073a0e6418d839f2792386a9b5c16b02d24dac9cb8ed90586509e9c68ec2a84b3c4403c8485284a4bdc74454259e22121403c808305021f2416e8ea6a72f01e41b18e8901060af4a0a82851e12077c0f48e4b00764e5ca0cd39b1e214e5e0718485016a1c7c41b86e7272e3bea9b5d3b726d63b4c1619424a6d74edc292816702d201e435d84932832128424d939d0ef23b5406b8037010a114422b936aa83314949db86bf0d765064042849d08a2115422b83bf078e1204043942505864b6c3bc54258a4a5064a11c49d0c6d506676a82c3283150861618636a8334e3475d53b78a4a) (ReplayFast.packedGroup 6 0x304c3108c0c916b1e6c78e8efb092a02d438e88350e4220943da8761116a1c7c41b876b0f9e050c15993411e222d4472f85ab04923c6a5a8c0850d760efc009845304f6115ca1c8617096522d678e8efb092a050c33886691cda173c0f285b3045e22d4208831b063e13f40ad8dde858b05b40488f1d04f23bec24a808500f23a249e28e6d0b662f441628ed903722d425e8c0911d1209e4070943f05623a9a5a8c79b26a23bea3cdc6bb1df6106420e8eeb240a3c4213cc09104f2037c70f47798c3630321c4ce6d1e3a19c43348efb0b9e16cc603429b85620a6a13cc0911e1209e41c48ed8886739b45e88396871305b40488161070b050c15a943507310b1603c814301064f1415d8e6d050a0e740ef831b04521d943fa8725016a0a560d78e1e84f305b40488f1d092201e40dc80b50e3e20dc39e876b0f8a0a549f482791d110a560b680911e3a124403c81b9016a1c7c41b876b1cda0a5474485f906c6079413d4295812205b478e849100f206e405a82c51d4e19040418af7050e0a0c0f482951c950b16041871f106e1b9c38e88350e22024403c82b105360a041428d91050e077c01b9443011610cc0b28014812305b40a1838501220b141c4879b01be035c0718779057e3b7c1cb479b812205b41c282c507121ec40429409037601e435d80b50e3a1c843928835104a1fd438887cf0f6a205c3cd83971d2a3b4c2208ed716a21de2317c28b0c5d11062208647071a18aa3cdc16d281201e40dd8091070a0b141c487b1016a1c8441287b50e3a20d43e7814305664d043cd8db302864d0435f86bd286630445f0838d810a1aec20e8eef0c2a0e32777c41d010a1aec777479b82860acc9a080790376059c3cd8db39dae4aec75f479b856602d438e88350e9a050ca1480b50e3a20d43e78721104a1ed404286bb083a18fc1c6c4b70966154c22b840b077e114a1c4c1bb00f20d8c1c682b32532021435d838d01a211541e383bf056609c4a0486c1016a36cc38e87210e461c943698835104a20543fa87cf0f6a1e6c40b920d07123bfc95b82ab15864e34316931105923a72988c62d081a0b2420c8e98871b01940428143071a035407080d701c6034c98884990da63a8c9ac80e30286021403280d501a6126477b80e11d4616ac1248f14a6b319c43348c0b264309242e2438d84e21aeca0486c1016a1c743908723106a209440a87cf0f6a1e6c1c68db30da60e249068eff256e48141558c1315860b2474c8bdb08323a7277fcea318263bfc1268ebea41b304435d80852812304c30a86471d3a1074777ce5f08220efc2a9940d08a536cea0480b50e4220943da871d106a1f3c3888f031d5a36cc2208c130c9e3b2c1268f209b67021435d93111e2e2d4614584990c5f36cca21438d871a1b4ca1c438d82864d04a0480b50e4620543cd8721104a1ed438e88350f9e1c140328f031e2e110420e838d063618bc2d4823b03ce5044728462f883a4d42162c091070a05b431782c516a2038406b80e30ef20ad49064b5182da0e14048862f058a021435d80d108aa0f1c1df9409037601e405a8721104a1ed45a8816d0f623b4c72d93ed1d9d0b1604286bb01a211541e383bf0cd219c42e78271281206ec03c837906c60b1477780b501ae038c9be93110da6302c2d993809ddf19a433885cf282e1c8441287b50cd219c42e794091cea3c0c77793210832156c205462f870a050c31780df01c2038c9068edfa6823872317c09102da4d643178edf281201e40dd87b1016a1c8441287612816058472d4edf82c23b4a317c16d281201e40dd809126b21ec405a8721104a1d843da871d106a1f3c33483850ce2173c0a186bf0d7a4d04a1794330c5e302c60886151dbe2f8670c857917c13b7e20e85b323d2381a317c079037602d40b3862f1dbd50ce0a184411da60e641d58eb8a85f50bc77b462f8e3a20d43a681430c5e50a6a14856b1c313b7e0a18e5b1dbe0e62317c7250fea205c2d9862ea683021435d9340a85f050c7348ed703ca16cc1ce831b045d50a67698399073e076470c535982da19a41c286710b9e02440dd807906c64d64a0bc6d3288d4e36a228c10a6cf0f1c0768480a6b34d6406b80e326214d6673a81e50cd21aec33885cf010a502405a871d0e3e1c8441a8837104a1c143e7876b0f6a09d49ac8ead1a320a2c1e38d9508de114a9acc6bb1e060214a0481432642110478b9341893203d4a14845488831074220532198164b6e2d78f2104be3b2a220c0850d76156c2ab840b09620efc22b845281230e140b69409037601e40a1809108824fa47418e7d057e0e74a1f831b0676373454dc0ff0c3d11060b680910f620e140429409037601e435d84411536034415d82b108aa3b4c72d8e95078e16cc070942f1d9d2a6e220816d01221ec41c2943f15353b7e1d58e5895371aec04282850062114c22b845509320a0414386690ce2173ca0481bb00f202d438e88350e221f3ca21943708de027454d85571dbe4d9c25a8e690b663bda76fc6170c364da40b38a908f630b8476f444181220e140b69409037601e473e87b1287e4d6422047b19d060e1404286bb01a2114422a8457077e0f1c96d941688831ccc0a1839d06364c846e6938d1cf502461c2808502da50240dd80790d761ec40688455078e02449f482b31d0639fc73c803d0832))))) (q (q (q (ReplayFast.packedGroup 6 0x338e281814697b31c8441287b502c60acca1748f397b23b4c0b193e911e62f6404886bb1e06338c744836325bf2fcc40c8bf899c74fa435d86d317f20d8c7414bd982c62f640dc8ce297b32f6476c816300f202d438f88370e7a1c7441a870517b2107404892df06c64c2e0b9800300d94b7e9f48e8897b323cc0b18bd919c709147584cbf997e10443108cc097b3107404886bb17b2128496f816291e7058c9f480910d76127447a88f319c33b4c74194471de523d60dc81bb1db123ce03c80b5093a058c1598385a73e1c8441287b50e3e20dc39e93011cbe505c76a41638286058c1c2848311e24fc415a82e12812124478893411e1123c6243943c870b058c15a814307320eac06480910d7623d41c288f11cd203d49a093f101a63994170808311e617e472948f182c60ad40a1839907563ae41c288f502c60ad40a183990756032404886bb0ce219a49f882e10b9e16cc75f88f101ea034a1c2c8f502c60ad404886bf0d761af42508579070a381c736856b19ca338431b8ce30c2e0b821c2c295056a0de41c286370f6123d614a8163056a050c1cc83ab11ea3ae21c2d3f30942050c15a839d06361afc35e857926160e129f9c143056a0e641d58e0ea61701e404886bb0ad633946708621258123d647a816305c20ad40a18399075639640a18163056a0e7418d80790b664b0247ac14302c60ad41cc83ab093623d475f52c1a61602d247ac163052a0ad40a18399075623d475c429583760a5247ac163056a050c1cc83ab1cb2058c03c8143056a0e7418d80b50e4220943da876111ea397c009822e91eb0ad49cf416391ea02440b193f11b123b4a955c6bb01064b044794d898f62396c35d86710cd24aaa0b1c16311ea3b5c72d80910d7619c4334849b1da6173ca2487b091eb024447a93f328123c7424a8d88a7e7120c9f852ab8b9e512247ac1630122050c35d92ab27e251147368e691cea1b4c07a8bf911ea23e4069836327e551160dc807925564fc4a2280b4a8970624545544581221aec33886690b9e3624a2294498b6633a4676861719d5511638f88370ed6024403c86bb17c20d8c0f2920d17e54aae0b194451c7606e403c80b50e4620543f980910d7619c433485cf255650ee7368e750da6159c676840918e14aae0dc8079016a1c84412876101a2031404886bb287616cc5f88ced06c60e0c3698e89255608baa1dc1b900f202d404886bb1e3a3c5c5f084992876511e1b185f717e5511606880cb0372058c03c81430cea19a424e849b1e0e3c4477b83c5016a1c8441287b5273e4ccc20684131bba107c27e8f1504be0d040ad543f906e1f12a1ac08508a12f3e20e943482c7058c5e78ed2a87b122477d4bcf979e058c04893f11b1136066c08cf0a87302d438e88350e0a01b400292ac979f058c769816301222f3c71d4ee38da63c222b3c6d30acd38ee0488d898d7619c43348efb1e06173c3698cf119da360630a8cf2979f06e424180d1018a01e424e8ef31cc602d438e871f106a20dc388873d0ed61f146c0843d000e2f3c741829b05023624143808e9b0302fc062807908ae116422d8ee31b120a6c02b8e831b02028a0b1c09100f21aec3388669090e10740b193f10b9e38ec76c8e5b0f6206ec2d980b519da33a438e87210c2e20d441287cf0f6a12dc2ac94349c77058c2438079037238ec05a54379ca60a6c6ba4bd986c62f629bcc6d319d938ee243841d27e21c8441287b50e3e20dc3e2871d106a1f3c38280910d762df471d808508a2115422b83bf09664de472f4e3b883a121c04880791c76397c16885b3088639b4703861523d12df625086bd0d7e15e404886bb1e3a38945f0856b16f950d62058411077e0f149ac82d11e1d058e20e8487012201e435d86710cd2058c76c8e5b037650d43d885cf0b6602d46768ce90e3a1c8430b8835104a1f3c3da84b70ab21042a1ac0d1090e01e424e8ed528671be4a17d39f260136166c1829b1cf9058e20e848700f206e4a1780b50e3e20dc39e943309fa058c0658091028636120b1c079037202d439188150fe61c7c41b873d01a20314048815f1b764cec0b182850a06077c5a88dcaa8671c8441287b50e3a20d4382841d090e4fb2a17c1b9090e01e405a849d01a2121c38f8721106e209439e87b5282e4e7c72f5429819636160ab81b901a2031403c802d01f20404142817302de0d8c6c254178372024403c8011078a05cc1b18278a82302d49868146a81b02d438e8721106a209438287b527db38ec205538d82be06bc9818e1127030cec1ce4edf856a3b7a9acc6bb180f021422a47798ef2301a9a9c0671cf2394c2d99352a65b4da4604532b80ca0acc06953119b1e0a6c74352999d1e0a6c6ca520d8c0a09d277fc42309613bae15986369c77001c0364db385a248625f0c721104a1d847478083278a39d40a18e3b056207841428229004600b418d831f02aa378a5e8c2c10c6d22d618f8ae6858b0b147798e83090a4fdc77b42c5891a121c74293f71e0d0a367318e8301060af499642799d0a4fdc146416d863e0b32048c16d012209e477d82c5116a1e6c76c829508673c74219849500f207945a8c5b325591e6e45a807903720d8c3cd48b581ae038c995479b9e3a1e6c35d8efb092a021405a871d106a1c4445a8ea726a22d4478892b7093218bc6c84b518c8e) (q (ReplayFast.packedGroup 6 0x19a435e8e691dae07940dc8363253a4ab414485af1c8e3c5412c8341076a1cbc5e341ff812201e435d8b7d09364fdc73e81b9016a07fc38f8419106e39fc39e87c5240a505c31b8279017a3a6621e845709812df6219828d1cd23a1c76b8083057a0a1414081b911e3077c143929c8867058c219816108660a340b1939d1d4510ce0b18e9d02c63a540dc8079086602d438f88370f8a024495d93e91cf248343cd443382c63a540dc8079016a1c7c41b873d1d3a058c74a81b9051a3a8c048807927ee39e49f5843302e605c420c80f901fa061474c8da900b613e409b428d91e20a321c2c363063e2d9a146c163051a05841c28b7d1da53ae61bf82d696fb3ae45be529d80f202d439088250ec2024494f822906361cba75cc28d070a024477d8f0319c31aec32386d319e52df60b183851d390a361c28143051a0b0c1ce8b7d06563ae25bec1631d3a050c161839d063601e47318efb03761f2405a929d1d050a361c280910d760a349f48bd1093a3382146c8f5070a2df403c828d1cb64ee49b58e7c851b01e41c280b50e3e20dc39e8b7d012218c4146836302e6003ca098e62851b0e145be86310b5201e405a8721104a1d841464b7d80f2034447a80b50e4220943b0939f1cc64a84146438582c6024435d86710cd20e145be83970de2173c96f8ceb1caa16cc971d37519d14b7e3238ceaa57719a433885cf0d763a5472a8ead1d4e4a4636985b319d90e161c2942116fb23d420e807911e702d438e88350e0a01ba219c07902c602d439088250f6a1c7c41b873d04e202440a186bb27d622c40b980f9002203fc205936d1b9d07fe03c8e5303fe50e21c2c16308660e141cb88f50122058c21993e9070a0e5c5be841d00f21aec05a871d0e3e20d441b87050e7a23cc94883630f62191c2fa8ceea523024403c930a96fb1aec9f592df1d5923ce35d8e7d1cf23a3c323929119e50e1621980d102862df424e843301a2050c1c2839d06360cac19d841d00f202d439088250f6a1ccc9878ec311e64ef26e9cea70a06373a450c7bb081510ce20e8163012219c433484330b9e374c0dc87b119d6191c4508e9499d71aec6798cef0c4233aa450ce55114216cc37a4dd382c610cc0b084331ba609c420e92e3257639b2971c27101224aec72d8cbf1ce94aee03c80b50e3e20dc39e871d106a1c14048815f287201b42d980030f624fe40b9520d9d2a32fc7564dd38d82058c06880c502be128420e8433241a0a0414281e9055e00c403c80b50e3a20d438287cf1ba6127c20e86bb08a6115c23784b30c8e3462906c6690ce2173c9a98e8e9ba739549718ead03c22d42219c0d1083a058c0a18433037623d47368ea707320e741cf831b1ba650c47444dd381a20314142828117b3077c14392ee886710cc0a180d1070a0e7418d849d00f202d439088250ec223cc91c8e6491e701e4a194433870a058c03c80d1018a10740a18399073e10cc1408287016a1c844128761253e22860a180d1073a0c6c06293311ca90e1624e80d100f20e1405a44339ca64e7ca1c41638286058c15984330906228447884830566124c788934127e24d7a219c1630566050c5be81630566050c21988f3073a0c6c19d8079016a1c8441287331ba523ce21988f302c60acc9f480650122050c955863717b23bec90688f897b33b5c3d880f526822f64069520d8d76483247cc6bb1d1e39f474386d301ea23e406952ab9d062f847698eeb9df632fe35d83630da62fe25f0cf031537126c77b443382c60acc9f4814317c20e7418d8a9b27e210ca54dcbe102c6050c159839d06760c6c47993e9197e10ce1708eeb153610ca775cbe102c6050c159839d067623cc9f4809100f237746e693411bb602d49aa943f0e3d2a6e03c8a9a997f01e424d8e2b153637725f0c8f302c60acc9f4809100f2050c65f8637016a1c7c41b87c51dd650f403c8163056623cc65f8637016a019404881430d762f84906c36317f222cc36980d301ea3c5a65fc079197e02d476c871f106e1f1447993dd1c57126c7884cbf91e6058c15993e9012201e40a18cbf016a1c7c41b87c51c563bae73e8ed70f624d049aa8ed49c5701e405a871f106e1dac39e80910d762f841b18bf302e6003c9064be191e6058c15993e90122050c35d8be11d0e1b4c9a08cf10be63a1265fc6bb093a126c7838ed7288e3a1a479c1630566050c4798b7d83724e32479c8f302c6050c159839d06760c6c95d8cbe91e723cc5be8efa97b34aac76a4b7d80f223cc05a8eeb16fa3b4a479c8f300f238ac5ec80b51db250f638f88370f8a4f760b193e90f37024403c8f1d1d121e6c9aa8f089c5723cc0b193e9012201e435d8eeb016a1c7c41b87c516fa39f43d893551daa02147154b7d8e4620543f9816327d2024435d8b7d0da62fe42b183630ad63822775c8f317b33bac0b148f382c623cc95d8bd91d71374e9ee8dd8997f01e405a8721104a1ccc9ee8dd297b323cc0b1814305660e7419d8379271a4aec9f48bd905c232fc2195355878a4d52987c40b00220f140a68dda886710cc7444cbf883a024403c86690ce6143c05a8721104a1ed498786bb197d2f66479816325763b0c479816302860acc1bc938d00f22f6405a542f8d762fe45f6855917cd2f6624e88f302c6050c159839d06760de49c68721104a1ccc5ec8ddb01fe) (ReplayFast.packedGroup 6 0x4fc43cd82b70122031424e86f90c5e0c74389479b81ae038c988471380fa120c15b8091016a1c8441287b502e237ec715939f264e4ccc6ee46f98122050c35d8df70ace3a0a317c09102861aec6fc8e850acf4cdc0c1431d837a07046ef93271bf905c69cf816380fa1be4980409182c6037c0708e0b0122058c06f93f28123058c070809102e2159c18e920d1d4d0c762b381430122058c07080d701c605c418e86bb0ce219a431782b326821c4c3d88ed51da617e41248edd0b8a16ac6744713828602440b180e101ae038c0b8831d0c5e0acc9a085670d760d8c5f98713197e22aa389c09102e218bc35d86610ce219a435e823d048a09242d08f210b8a1ae45f78bf10baa2fda317c5670122058c07080d701c605c418e862f1b061ec495b8ed50bf2396c3d886bb0ce219a42e78ed30b6633a2317c14302c6035435d80910ace0d8c45988b101c605c4138862f01a62fe45f986750ce219a42e78bf10c4239d478185af1e420b6c12f8341086518be35d8bf917e619c433492ab0b9e2fc431092db1ce9159e0b180e125d2050c048816301c2035c0718171063a19c433492991b0a159c03293e905663a249a088f92556092474685c50b5650122b3c16301ae50dc0b89299012205c433886690b9e38ec2d986bb1c4d0c767518ed71e2e4c4465f8f1082e305c424d93f102c609d607092e882e3058c07180d701c202447518ed726220d8c0b882451d7d05c615b86bb0ce219a49cf8bf10b96097c75f416382c609d40b0827502e2120ca10428d87422f1a13ac17104ea187476c427584ea18bc77d42758122058c1468171090609d418e85670c5e0d8c38982710d821aec9be92b705160aac55d471382e2123c779462f8ace0c7413a817109263b640b88493091a058c048836304e21b0435d8f09256e0aac6c8828b1575159e1468ef702e20a342498f10863b058c18e8e9c88671cbc389431d82e2058c2498ea684eb05c413a9409264a3c7213cc3a10e2509d60b881ff1d06124c74441ff89064ee20b8c16302e205840b882c3051a050c1ce81ff27360c6c03c8e6906762f446ee8a9b1c5603fc0db861e83ff07fc0a1817105860e7418d828d00f248e43b287f50e4a02d40dd941883ff10cc146817105864e740a1839d06360e641cf8e8701064f14574828517b239a20b8c433051a024403c88f5016a1c7c41b873d0ed609e418e81ff1da623d403c86bb06c622cc0b981710ace003c07e818504ea0a1c14582891dd620620ffc31d04f20a3447a8079086602d438f88370f8a1c7441a871101221aec0ff8ed70f624d5476a8085256e12643178d8283ff0c7413c828d11ea01e421981ff27d202d438f88370f8a1dac39e80910d760d8c459817302e2003c07e818504ea0a1c14582890ace206465f879a903337046ca8e5100b22bca2b3c6bb17f22fcc40c8f16863b07fc9f48e7b1d0607fc9f48e7d04f23a3c47a8079016a1c8c40a87f30e3e20dc3e2873d00ca02440af8143063a36ec3cd94410acd0c769f48331265d09e614688f500f210cc0ff80b50e3e20dc3b5873d058209e418e8ed7093618ec2d485bf1da60b5476e431d85820a3404880790d760d8c459817302e2003c07e818504ea0a1c1458289273636e46c78e4717a2016405f809e84f30b049f48e87093618ec2d485bf1d060b5474641ff91ea10cc03c81ff016a1c7438f8721106a20dc41287710e7a1dac3b0827911e23b4c048828d04e24aac47a80790d760d8c5f98173001e09d4145937d16fa0c7473a4b7d91ea01e4048836302e603e435d88b117f2050c91c92a1063634640aa8eaa91e309e476982791cc609e447a807903fe02d438e88350ee210cc04886bb16fa23c47818d811a331aec310861b1d722fca5bec27903fe10cc0b180910d821aec35e8e8f1df61b4c1dc92b31c1123c604180b50e3a20d43b892c1255a0c6c0ef872f05060a1c1674279851a23d403c81ff016a1c8441287610e3e20dc3b5873d0e3a20d43828433012209e44788b7d06c6396ca0587b096fb19a433885cf012201e435d8bf317f222cc0b9817117e2003c07e81850c4209d46e08d19050e0a2c02d8d9515e703bc04f48f18cd207fc33885cf11ea10cc04880790d7623c472d8e7d0f62020c2d98ce9255a33b40ef861705060a1c57b48f1812207fc33486710b9e23d403c80b50e4620543f986bb287602440b1828d03fe09e433486710b9e23d403c80b50e4220943b0814311e22df457980bd0cd219c42e780910d7635d42d98e27a5c633aa6bac091051a09e403c80b50e3e20dc3e2871d106a1c1435d8d19240a3c3c1e28e9896fb1aec74793390b662fc41c18cec91e3024414681ff04f219a433885cf11ea01e405a871f106e1f1421980c501a212645be828511e20a025bece8f0f3616cca0242798cd219c42e786bb1cd2512478b41ff851a23d403c81ff153609e45be8d7526d6396a6bac079016a1c7c41b876b0e7a0a3454d843301221aec1b188b302e605c4007818504ea0a1c145828925fe35d25bec28d11ea01e413c81ff15364dac7344279851a23d40ff8a9b27723a0a0ffc1ff04f210cc04880790d7602d438f88370e7a1dac5be8e5b06c622cc0b98171001e061413a828705160a246bacd7526ee389a5bec721104a1d8424d82f284f3058c219828d012201e436086bb0cea))) (q (ReplayFast.packedGroup 6 0xc7c91c45bf8d7602040a181830206114699a8da482e302440a186bb018a120c24d8a9b063a11440c1810302e23bcc6da807d00724a6a0b8c38d01a2031435d814308a2060c01682850206024418e849b02e218cc2d485bf197a3c547438f071d4601eca13417181a2031435d814308a2060c0168285020603e49938091063a126c54d84830c5e01ec05a871d106a1c1437c8171266a36da37cca9b266a36e20b8c48301220c7424d8a9b01a205c2228c091063a126c54d848301a237e46fd81711bed0e3604880a902861aec37c838d1be61f5c3d8808103064eac017845100f617e476a84551da6120c24c8a9b1dae3b6420e81bf274d11461c6879b056239f21c6c6f902861afc35d88f1071a4fa41598bd917c22d44250808508a211549b3932a871b23c404881430d760e3439a808508aa37dc01781828e6b0e3437c88f1028619d43348cc1264e2f641a487348ec7378c7478e75037a0c7c9578d188e6b0ac435d80810286060c07c9327012202a418e891912363a0c77d8e651bb60794369831f028a1cd440a8763177a1854117491b8d7602040a1818301f24c9c04880a900fa12442fc8e531b9a0c7c0a28735102a1c8c05a80df1c112466048831d0d7602040a1818301f24c9c7478f1d1a3201eca048735102a1c8c5e780b4871b19a437c86710b9e23c404881430d760c741c6808508aa00bc1df83c7250e37d47008dfd270a106424a86d3081a246c3da88250e4202d406b8a9b256e35b21c6c6690df219c42e788f1012202a40a186750ce64d7c1c68919264e2f641a4850f05622df403d8bef0bf20b447848ddb0da62fe25f7c6bb0102050c0c180f9264e024418e8de3267639d418f82cd179f037c71249198cd219c42e78091028637ec7008de91bfa2d4407a86d30b66020c158891901a50e3637c935f01220c7447880a902861aec33a866901c62fbc040932703062f641a480f905622df41c6807b016a1c8441287b50e662f3c68c850325f92fbe071935f012238046f48df90b66058a5ecc6c10d7e1aec5ec4b5181224ec2478c8f116a2034406586f927d22f8499386bb018a050c0c1802d17de19c433493209aeb37349e48e0897c3024405481431bf638049a0933e96a3024447880d1018a02a40a186bb16a22f846fb8183005a0a1474185f91de64d0477b4b518cd21be433885cf11e2034404881430ce62d449a08f171bf639a478885b3264e1b4c6ee850f17f3140c6694b5181220c7437c80d1018a02a40a186bb0cea19a45a8932703060d2401680f9050a35d406f8b7d1c4a17e470d4b7d8cd219c42e78e8917ce2df25a8c48301a2031404880a91c0237a46fc933f00fa0a6c1428d6d03be035c5a848f181a2032c06286f902861aec338866911e236046609327030600b45fc4d81812223c418e80e30906034406281430d7633049938183005a03e41428e831cc6376403d831f261135d62418091015218bc03d80b50e4220943998d190bf2399424f8dda9a33378c24f8e748c5f120c06880c50c5e394c6e6807d063e02d49868f0c998302446fb4cbd883a038c24180d1018a058c3178db700f600e49d348f18cd21be4478932702da032c35d80c50286060c016867101a22fe69908bee97ef06f46f18ddb0e2717e46e6449f863e05120b6d3270cea19a41a486710b9e034406286bb0286060c016828501f200bc20e80e30942120c04880a90ce60c7424f850f08a6115c1c6816d265e01ec05a871d106a1f3c25984b10ad61c4c30a8e248e271aec676855919790e36048831d0cd219c42e78f1d1d1239b46ef807b0b66079418f9307176905b620e80e3012202a43898be700f602d438e8721106a20943e787b509620e342a98de302da39d25f3ce8f0b66394a389c6690ce2173c0718b7d00f61c4a5bece8f1ca63734579c6d3063e2ed2478c0910152380447893e90bea37aa478c0911c021aec33886690b9e37a42d98dfd26f222c60488e011bd216cc33486710b9e038c2508483063a127c6fe86d312361c4e05a871d0e4220d441287cf0f6a3bba37cc09102861b0435f86bb056e1f1454d86f91be63b5c04092c7030600840818af301221f5c6f993ab0906127476a8ed91da60f1445846f9856e18dc38987c5153602440a186bb0cd219cc0628483093a0c7437c88f11bf638ac7839327030601f45f38ddc8df3024418e8483018a1f1454d82b70df201ec05a871d106a1c145be48f181220c7424e8483018a1c4c3e28a9b056e050c35d86690ce623c43178df91e1201ec99381831bb62f9e28780f90a0633045f3838305992fbe33a8669047609141a148f181220c7424187c515360adc0b847138f8a2a6c15b809102861b0435f86bb0e2637cc76b8081258e060c010810315e602443eb8df3275602a4241849d1daa3b644788ed297b3020496381830042040c579c8f901a51c4e15b87c515361c4c31b4a9b81be038c70e471381220c7424e8483018a1c4c03d87c5056e050c35d80b50e3a1c8441a88250e0a1ccc5be8af31bf638ac9938183153637725bec09102861aec6fb818302064cd46da4af38122050c35d81711bf23c2499381831bb62a6e07c8ce28c3f0c7c30f47138f8a1c4a47cc0ed035523c621d88b1883a140c455c06b0816206696e87048f8b126c9f8479b8122050c35d8df31cfa159e04085668e27) (q (ReplayFast.packedGroup 6 0x2ac0b6809102860afc03640ab82da1154048c171012205b40b0816d0586508a048c09102e205b40b0816d02860b0c036c399073a0e7c18d86bb0102050c0c180f9258e0614993806d01564f240df8e1e815737140da8dde812305c403680ab02da02440a18de91bda09d40418ae905760a141438399073a077c9524275812237e40b6814316a237ac161839d063648e43b286370c661fd424d85a90f7237ec9808df680db05b4179806d04ea0a7c1cb427585e609d403684b5028605b4228806c84eb05b40a180df01c63b7c13a406d85e605c40b6806d02c10bce0b680910152050c35d82f327d20afc1cc839d073e0c6c19d849f15363b9c1c68081258e060c13a818501f21f146ba85f905c1127e0b682f302860afc1ce832b07321b0435e849f077a12d635d80810286060c07c92c7030a05b49c182bf073a0cec18d8399073e4fa40328bd91aea02fc241807b259e02d46cd80392551127e0b682f308ab050c228c2bf073a0cac0488df085e705b433a866905e60e34993827508834f64a0083ab06890e3606f80911bc90bce0b8816d02c20bcc241942102d90bce0b682f3274a1aec0408143030603e401692c7030a4c9c0b68399073a0a141cf831b1aea01ec05a871d0e4220d4412874d0e6607540a28dc485e705c40488ded1bf237a4179848f1bf90bce0488df900fa05b40a180b50f921c845a88deb104a0b0c3b09387073905c60b68091028619d433482b507320e741d5872b068905b604881430d760e340b68df31d2a1f5c0409327030609d401780f902e23b5422a84531da60344241849d0932115c3cd87b11db201ec0df862f016905c6048816d0fae4ac41c6816d012237cc35d80810286060c0818daf04ea4cd438288350e3a01f405a848f1db105b61c6809102e205b403293e9053e0c7435d80850122050c334867305e63c0c74e8df71d060384993818300f600bc22a84530906126422b80b51dee3bec287871d0c8e3384369883519ba1f3c2a984b485e71aec04281430cd219cc22082f3258e060c13a802f01f2040c22a84530906126422b850f08a2127c31780b50df301ec6e688e31d1118be38e8721106a20943e787330c5e37746718f108c5f10742dfc6470965127e7478dc11e2e01ec01c93b488a3061404880a91d4e373c6e98da91cf23ab475186d3177200e403d841d04e64f84576809d1af90bce0488ded1b864bec70080e1092a02d438e87210e4a20d441287f50f9e1ed440b82f326b20efc1e38df50832102c2818dfc888302440a193271bda4bec70080e1092a02d438e87210e4a20d441287f50f9e1ed440b82f326b200bc1df83c71bea10649cb42f38122380424a8ded01c212646fd8dfd0882338214fc49d17a105b6048831d071a02440b68e9d1bee398c070932717c105b61c6817100da1aec04281430cea19a4339829f264e060c1a4802f08aa05b424c8ddd1cd23c5c788850f063e1b4c2818ba2853f01b40488e011bda37a49c2849501c24a3414f9359078e37d420c94390dea0b56005822a853f02447008495270a37a435d86690ce2173c24c862f1bf622c4477406d8122050c24e941526b200bc1e392871bea37b46fb8de91bd600f420c80e100da1c1441a875d05e505c604880a902e20a7c9f48b51264e2fdc0b8829f27d22d4435d80810286060c081838d04ea0b546db8e85007201ec95480b528123c2216ac171053e4fa45a886bb0102050c0c18103071a09d403e82d5093e02d216ac09101524fa438e88350e0a0b542fc845085ab1c7441a8705266a370214fc091063a0e3416a8cc104ea4c9c39a8171071a0b5466093270cea19a41a485bf053e127e24784911e390a7e3e5807d0d7602040a1818301f209d499380b50e3a1c8441a88250e0a1ccc68c849f053e38fc034429f80fa02d439088250ec21c7441a87710e220a1c04880a905a64a7c30a872f255a08b421a800503c20c7c0478dc9053e35aa24fcdcf093e39522dfc6bb0102050c0c180f9264e246c3b142d582e20e3404880a905aa4fa45a8932704ea2fdc5a886bb0102050c0c180f9264e4d7c04880a90b7e01f405a8721104a1ccc37286f90bf24cec0a346f999c63a22372c7131bc516fe7428ddb1e1201ec281941085ab024418e8171071a0b54040932704ea1aec0a1818301f24d7c47380b50e42209439986e502e20e3416a932711ce1aec0408143030603e433a8669069209d49af85bf0df21f2c143891891cf19cc334850f0ce2173c03e8f0f1bb63c24168850311cd246633486710b9e2fbc94f8af70b664da41bd92c08df33a7ca018dcf1ba601f416645bf85aa4c9c13a935f0b7e2df448c807b1b650b569af80911c0237e46f4831d0b6601f40488ded01c24ab416a81e11bfe379c12c8df08c5f020c04880d1050a077c18e92ac82e305c45e8862f071a05c45de82750c6e0af437c8e531c7e39b403d939325351be61c68171177a4c9c13a8637057a2f3c31886f903ca01ec2d494132542123c3b28ddf0fea0c7c98e4be1916a37625e7c8b51b992ef60488df901224ee4478cdeb0bee02a239ace650df322d46ed462f81220c722dfc3c5091a01f435d80810286060c07c9327016a1c7438f8721106a20dc41287050dce1ccc3b085bf0c5e1b966e586e5028d18be35d80810286060c08180f9264e079400a80391b2e) (ReplayFast.packedGroup 6 0x3c746ca8525031229aa162c06d1aca34d41628d5e853f3ab40558ea6851b012c075921283ff020c36092e5050102ae35d85251bad008e05582bd01060a041438091037201e40118e9f1c360e8407281ff253d008e04880ab057a4d743608083057a0a0414281e9055e077c011828703fe1af436083b9037201e435f86bb051a0e1407580d3093615e41798e691c0e0a7c73642f380f206e41798721104a1d849cf822a870b01b469a8c9d28390a3603686bf0d761af46a18e0b1d4e03ac29280d3093615e4751856b186e2fb41bf8ce481570244055806d1aae1b0435e83b91c360a34075804b00da484c6ab428d9d0a3a7c360942c815702ac35e86c101220ee414683850096481a1c2c6c10d7e0aac0d3838506c6114422a85251c3e4a5c6c844558d762f1c55d83a1051635ba228c6bb1c1635f475381890a4a298a1c2c6bb1cf235e47048e8903120e842928a6a851b01b435d8d3f1a8634d49058363051909d636086750cd21af41a083b5086502ae055806126e209d2179c2f31d46387478880e5280d0bce24280b501d2039c70542d181d64d9214fc3a10a4a15ac61b42758d7a1b0404883b90d7e11f40d386c105561afc35d86bd0af209d41b1829f0a4a298c5ee8bed178e2aec04481d11add09d635e86bf0af239e46bc8e091d123a1c22d83a10ad6307a055c06d1a7e0d8c13a40918122030406680bb019e06b40558df900fa0b449d88e01052e0a6c14084911bce35b4143804105e60c7406c8de485e7115c22d84c11bf50b4606793f0858b512c695429f9b22387c788818908b6298213ac6bd0d7e15e403686bb2416357c6ad8d350ad62fb2055c0ab00da0e22055c0910156033c9f88f0f05a219a433885cf0d821afc35d8f090da64f34676836302ce3a1454a829b034d02ae3348091019e4fc436086750d7a0b1412e8341076e05c42194091812201b414f4091812209c41798d85052e38dc0208e5b01562d5c3d88ed500f2020c158828503be3b4c1e285b304ea375407f80150dce20dc3d993331db109d60368d4b0122020c158827505090bce33a8669070a0d2405586710b9e0bcc7328ddb1e1e0b445798f0885e7024404182b1050202ac162866904c20e1433a834905e6115425a42f38cd219c42e786bb05e639d47318e6d1ce214942d58ba485e719cc334850f0d760bcc5d28b991c9e4cec78142f38a4a3c7472782f2870b02ac048808305620a1413a82c58cd219c42e7806d0d7634f46b28d5324164a446af40ab8122020c1588285053601b435f86750cd219cc3e2847d015637f46fb8df31bf234c46f48dfb1ada09d422d83491b86143c18f8503171d02ae04886bf05361f1423e808305620a14138806d0d7619a433980ab1a963b5476b8d851db23b4c13a845b0a4a37542878503191d02ae03c80ab0f8a024404182b105020a1c142829b052e09c4162838504ea11447328ddb1de63c1c6c58f09063e03fc28180dd059911463348675069201e414d87c501060ac414281df05020a1c14b845101fe127c29284b585ba10ca24fcf111df6392c6c883c50082116c06e808f002a186438a44518d7e11f435d8d731bba35ac22d8bdd19220e0c5c8438580da0e146ab4275805a008c33a866904e90e160368d5b1a7234ac020845b01ba0c769ad808e81230244055c8f5063a37ca048c06d012202ac9d88385071219d4334834906c611447328ddb1e1e0c7c7718b7488a30d8c33a866906921aec228849f17e61b942fc831f1ce9127e22884558a4a35cc18f8e6c88a30d8c35d8b6716de14941c6c5f91e390e261c48d4a871729541c08a5e870b02ac33a866901220d2473e8e851ca6373418f8e8f0ce219a474185cf17ce0bce2f98bb0815702ac4788df88157024405586750cd20d2497d82f3070a0e2612e8eb0870b4fc43e283630ce619a428784830d7e1af42bc83891ae60e1407f8e651de63c241c5861e87131aec5b3942f1cda0c7c6ef4385890614946b98e6d1c3e38ac07f831f01ce4c22179c6750cd20d2403686bb1a7a34bc6a5920b070902ae33a8669069239f47428e531b9a0c7c6e686bb0cd219cc741850f1d12140c2928b98812302ac04893b105e60e2476a8ed31b12149476c43898cd219c42e78363071239947798f0f0b664cb21c4c363071a17e460886d307110e3633486710b9e3c0c78e852504c20e3213ac27502a90e3635d8363197e2fc473a85af1e410bce03686bb1a96355c6b283630bf2482c5f9427584ba0d02048c7c504ea37ec6f280e701224fc213ad3f10f8a02ac048827507160bcc70f80e71c550e2e78380e71c350bce1b186bb0a4a268a13aced701ce38420b6c06d1a6a039c6ad40ab80da34fc12e8e7a8123120c3e292fb00da02d4048816d015609d414fcd3104ba37c213ac483016a1c84412876100da09d46a58e5b1da6098495085af1db909d618d806d0866482c12e8ebb02e3149476140ab890602d439088250ec2031415b80ab273237a2055c483016a1c8441287610cea19a405583412472396c7328e6d0a4a10ca055c483016a1c8441287610e3e20dc39e806d01560d8c0b8825d045234f20b8c00f03ca05cc1c58e6482db1af436083b7056e097c0a1d3e30c6502ae036825d1a95024639188150fe61c7c41b873d090639f47428deb1d0e3a2470485250ad6158427e942880db)))) (q (q (ReplayFast.packedGroup 6 0x62c82e414381ca0e8416740c98ee61daa05ac1b9070e48e43b088250f3102ae1dd86c70765024601186750cd2024499384408123008c15a8091073a033c9a486bb0ce219a405a80ab19e20e24130863719de171c13c82e0815702d40548023012202aa05ac02301224d246f8802301224d2415a839d0712033c35d86710cd202d4130863704e902d601180aba69205c2048c023056a19d433480ab068a071c1cc809105ba2ba2048c183004602ac05a809101520ad435d86710cd2094c13081430b8e0b84064852519e233ac13cc61b19d103267368e891b22392c78d828f0b5a4dba05ac6690cea0d141688023038e4a3a048c6bf00460ad4334867501560d140e383990d7a02446f28dfd1bd64ec46b687c508fa37ec2bc856b08b62f7c13982dd15b1024601182b50cd219d40558345038e0e6404880c5016a38242fc86370de102d636086bf034e1aec05a852510fe22cc0c48d7904e60b7444440b5818a18dc1c6409180460a540c180f10cd219d40558345038e032415a807d01a6120c13c8e1f1c1235bc29285f90de21f140488e1d1c3202d422d83c50e4e10f414dc79d0f9909e60118183056a19a433a80ab068a071c18d86bb0ce209e4130814304eb171c1708ceb0c2e09d213cc2b5052a0e642928e6d071a36443e280d92849060e1c480ab84ba0c6c055806d0d76482c50640ab8306008c9fe930300fa02ac14b829b15d20a1c12e806d1a6234d49058d391a5603fc020818901b2022c0b78711106a1cea055c023056a0eac1cc80c127fa4c0c12e806d1a7a34fc2fc80ab1ac9060e01193fd00da0974697416da47209cc911407381b648e414587188047008c0b6838900e602ec228802280e70bcc03080810d821afc35d92c70306040c03981aa83ff01dc06d82930082022a0b6c02302da07fc0368d570496399412b8e4303c23b549938ddb063e08a43ae88350ee219d433483491d3e057c05486c10d7a0ee470d80e507422d7c1678273050e1f2c74241ff84f2092c131825700fa057c0ff87d71cb6384474a8edd1c6e06c407281e1058a4a1c06680cf1db2187495685a90b5a18ec3d842c583c201f40af80a901f2040c6d78045058a4ab411584370c5d0b162d78ed283ff1af436083b9264e19d4334834904f201f40af80a9086610e421d84350be606f430f80cd017607fc7058e071c0a0c7c5dd91f10eca1fd439286f3016a036ca0f80fb090907fe0de932703fe4ea430c80e5074202d494f871d050e20d4165874d030a07520ffc2c503fe19841d08a87253d19866be8e2f1cf20a3c020831c8c3f17cc04086bb030603e4081861f1c0e38146cd831f03c20114114862f802a4efc3b2461f8d7602040c18103258e06140de93270c3203941d092cc8c3339546d48e2f2806078458a84b48be74c9c6e28dcf1b9206cc07283a1253e0a1c14487cb1b9909e603e815f01524c9c040806d0d8219d433486bd1a96350c69781bd0772327469a85f307421f2c9e2828706924a7c21c82788be701f4993806d1a8632746978d35037a0e842f98d2d01f6357c24780b50e3a1c8441a88250e9a1ccc0ed8145028e0c6c2a984328be701b469f8d430d824ea469582ab051617dc9d744b581f605120b6c06d02da09141238d46871b0e347444485808a00521c4c06d1a8d05b6036838900464c9c33a8669069205b222ad31b1d9505b60b680f108a3484c179c04d01021b0435f86bb26c105b60af80a9264e020403686bb1a7a355c69a8d2f00fa06cc18f80ab1aca12442fc8d3f0f960a5c14d82871a7234ac06c8041063a10d45d386d31abd02ae03e806d056e1f146ad816d090a02d439088250ec202ac11781df03ca0a1469f40ab856e4e7a011c06d004602ac698824b1be102ae011806d05e6008c9f486c108a21154055824b04820a9c75d83630d763a4c761852515760a2471940ab88aa0d8c228802327d201b424f80ab047e351a055c06d1a861b0435d8d39054e02aa24fc06d2415115601193e900da34fc1258e7a88a3008c123806d048a351a179cd4b04963ac2162c0e501b235f2048c0911c3a03746b7409181ce03646c740238122008c6f986bd0d820ee46f48df11bda37940728df900fa06cc6fe8de1016a1c7441a87cf0ee20e840368d31058a388c1798e0104c619146ff42f3893618dc31882bd0b524a32162cdfd1bca03940368d311bf202a435f86bb0d7a37ec2bc856b186e10d490a864f04c637fa011c09100463b541628e5b00f223d476c848f0a4a3ac40368d4b0cc219c412b82f3070a3b3c2d293f71c6e3a540368d4b0d821aec73e82a705122bbc2cb92f2870b014490342f39d2a01b46a582571c6e078476b80e9255a16a417982bd0c650bce74a80e91c6e01b46a58e7d05122bdc32792f2858b01b46a58ed90a4a0b141318eb0858b1ec474a86710cd2171c76e864519d50a7e149932884eb185467640ab85122aea011c6bd0d8202441dc802301563a7c70d83a11e1201b46ab80611e1e1b0435f86bb0da630fc5ea816714e24d8c03981a681570244011829f0d7a1b0404883b9004602ac146806d0d76359469a920b1abe0e843698c3e81571af436083b90d7e069c05586c10d7e069c16286bd077219d43348e251c3e1494545827508664dec1a4804d02020d3409a40ab87420bcc0558d91031217cc53642f38d76) (q (ReplayFast.packedGroup 6 0x1b341de4d95a09206347ef4d8f830e06247e0465994820512329c0570145141632986590a0936260fa81f70cf9361603d92509b07307c1bb80a09b0307843714d7d89220f142d984129aeb03fca084d7383824d5a6b7c1c502f535b634886d69ad7481429a84f50aea14826b2d019007e41ea027c04f2425358e2f185df18fd357e2ec85dd0baa31e240fc05d103d116622d84591f85356e5be91ec9aaf495c2944015853600526a9c03708b602326a7c5250879352e02c813a9a8f1b6c3674d438fb61c5269fd3df011534f604182bb01a534e607d80ff1f6534d608792849a630a2c0f293d49a5f01740194d2d8b1a1a8c33e40c9859e03249ea4d2b83c60a2413b4d19892a16ac2064cef83624c5c0a54ced85ea0dd41894ceb838a0aec1c94ce981da028a672c54f013a06aa670c2b507393306394856f8ade32fe39e8844997b0b741de4c9d84260c42648c6dd0d9d323e2a286ce987f136c29a413f820605ea09cc13f003204e261bc0ef0985100604e82ae87ef0fdc00e8400983f03bc0514bf98cf216925fbc4cb0c4e13a25f9c4d509f52fc61bf836897df087c18b4be787de13ea5f0c6a50a1d2f7e1b6821b06312f76173838106492f661b686ce862b0bd418a4bd587de16925e8c791248205fa5e7c6270ab22ef63fc856c9777162c0194bb980f201f45ab84cd24ba1fa25d8c2bb07312e665cc8304974f04bc27d4ba58b1616240194b998cae1ab25c8c4d50a652e3e34086ce96fb4f1c1d2491382620c5a0c9c11d0325243e48985ff121d0dae174836a96eb07a413f4b6f85ba0ed25b3c07900ee06460e8819096bf20ac3564b57899a14aa591c2bb16450b563dc934f15d60b549ab4b5180fa12443b046f38b6e1c9c3794b2580ae028258ac3c5083e2b623cec5030f3a487c0a64af3a5861c42577c03d01c210940354aed8a9206aa56cc40d103201aa55dc04b01412a6e24d8634952b070c084817a951702fc05e86368c87190c2d58628950f043c0bd4a6d83860552531c3a103660b12530c4db0a7a14ca52fc17b258a04442994a558512078c3f14a3f8f521824258491b85461b3a48cc54d0d9d23d615a82e491e30dd418848ef827615340d348e78116184404648e38cd617ca459c2f5062122c624487609113018c0e380d2875f0ebc367487f806e108c231806b27be023241ec2b705c920e61d58392906f035c9a3483581a212fa416c54b0d9d1f060f182770f82080a375c1d70e261baa412c137027e041418848238782102a410c1d7011a4e243a7481f87960ff240ec03703120b1240dc22b0026103240bc72d0e29205637681d69023118c046480f86061dfc3d083a2854b0a94367480b81de067c23a80a090131d849684805858618e239fc02d04491c7e0a3873f02dd18ae38f862a900707b411247ff80d61ff651f92388fef1a1433f835e8feb071c14a47f38c0e257a3f1d38f04ed1f86311806e8fb7188c03447d7835e061c01c82c48fa703bc23980a28f9b1d5c1d243cb87960f2433e47c983761d823e1c06914821ae23e0c7590ed91efe39e856c868f036c02082930f7d0cfe19f866f068d1efe03b931880e701dc039429f80ee0a7a18ec07706391ed603e942682c712340b147b183624b5a3d6c0e31dfd1ea624491e88f4f01f49aa479d891e4cca25ac1b109691e6e0d881468f3306c46d14797890e397a3c4c0772885023e03b808e84ef01ec13b416f80f205ba0b9c07902e5022e03b808a887b01f421e408d80ee023213dc07b04f5110e03e84428f0b20b440f4773905a200a3b5c82d0fc11d9641687888e8b20e43a246e7904a1b9a3b1c82510111d6641287588e5b20943964761906a4dfa371c8350dc51d7641a88108eb720d43e147578f521e9a3a9c7a90f2d1d2e3d487848e931ea43a5473d8ffe1ff239dc7ff0fc51cd63ff87da8e671ffc3e0472f8ffe1d22395c81b101d1c9e40d88048e4b206c3df46f1907a1bc2391c79d0fed1c863ce87d28e3f1fd440b471d8fea202a38cc7f50eb51c4e40a87528e1320dc3d646f7906e1d5a32ec8230cb91bce410865c8de3207432e40158dee0052377c6f300291bae37780148dcf1bac00a46e38dc60052162c0df05891b960d780e10072061c16246b981fe4baa330d3a51a9d18be041923c8c3f020c91b461d810648b230cc05924551136042844c814f01fc05340a380fe028a2d0c6810b410c563428314862f1a1418b444f810a113a229c08508a508ee032823a850b020c142427f810609fa140c083050109f6041827c8507020c14145358d7614d229bc6bb0a6d14e635d85388a671aec299415580c605520adc06302b50576031815c814301fc050409f80fe027a052c07f01490566031815882af018c0ab45a78d02169a2d1c6810b45169634085a489f71a0c27d43138d0a0c4a18cc68506310c4634283108be719fc35c453b810247ba0bec08102f905ee040817a830302040c044858d7614ea048c4310121114603291e4888301b46af443b80da355a21bc06d1aa510ce0368d42877701b469f43b380da34e21c6c06d1a5d0e1e0368d2c85e701b469542e180da34c2168c06d1a950b2e0368d62858b4f94034429580c64ad213cc6e10d9d09d638488250eea0b3c30582d683474f0459241a183461b340d0418386e60a9a0b8c1710312061c7e341719fe6) (ReplayFast.packedGroup 6 0x85c2d052ab842e0aba954ca270c0228d2952c1d1031d4a763008ccca53318042ff8c46a52f280c934c6071409499e16f82ae9e2f17fc3008a8e9e070e0c9d193cb0dad3bfe5a9862116b53bae93384ea96ab34843038d0c96932d545a485ff16952d56303860116a93b7e0728f169d0b036477f4e378d223b7a3dbc0e30f6d1e760df879c8c871254321416381c6058a641c4a11905386e0208eea8197107c0654d638d06386a2eac5d51ac5204606e881090ff037443f47a981ce1ea2711c0e51c451e9e24687a69c0300fc7814df98a9e3a126fbc1c71c6d37ae1c092589b0703bc6c14a6d821229b25efc35717bd1e2606b87889bd301e403e8df91bee01ec6f593e91bd2505470086710cd249a2220c6bb030200bc96280cf180e0714011402580c210dc01284409bcb0dcc6f2480b80a6202a948c05504494a3e2d986f4a51b01e403d836aa4d316cc2e7890ea4bb5034000800d1155495e33c85caa49719ec1a240a581de0292924c289028548f624e8ad9857a18d237acad90de948de0f2822ea0b30dec0e89058a45b016409e4c9f9932327c3048607192d327e64c8d0b0c1a327a64cc5ff0c06180464c4ae395c6182c65a4d5f8d2e1a343498d1e9a0f17842ed85e51a0d320e20e8f10990331f46418615190d31f630d861718f931ee2e985e10bbe320263acc7b1abe31d269fc0371a7d2aee0758abaa457013490852238a7a488626a8534a42b0374245831ca41b163c0194b078d122c1c36a461f83de187a69fc0d71a7e01a2905c1110a624a12723c3731c8d18ce0f3823a8c6318c40688632840b078411482050dee1d7a8f8c057013d47be0289212a3d316cc11551e58a9e06aa78bc18d1e2d1d6638a8759040543a62a584faa16f199432f850e90e310547d5486f90e217fc437505d899a13a2824c6270ff215ca7fec039281d3bfe01f8efe8df71bec3574fef83620394a084d85a7aa1dbc6c24fe1863633aa7a0c6811c3120560d880df00722052790c3a70ae61cf43d247198e32080a78ec1bf19c53c6e2f785189e2f0a4c0454f15837e0512788cf11084610948ed4f11a38e109c8e54f0f884a3b82162c1b105893c36273851a9e1306c4783c0df1029127e2ba849e8fb71f6c3a84f03831a03640464eff831a208240bc03f01b2205a77dd2351def19dc27d4ef38a42147c74fc54b09a613ea470cf4b1ea210547a6449f8aee1b3a1c6c4151e81032e20d8e9e804b032c063806300c2009401086730cd21aec1c69359250e143c281849f11c13bbe18f8798902b20540344eeb8526023a39cc58724691c8e2b087230e710ec60da81d6875f0ec41d74ee783c208a2771c27323cd3b7e30d85b49dbb186c1c08d6c9db319ec337850e9daf03843b094110e0a49a276ac29315ed3b4e34792b9249d3b3ea1583ba9d77024421d4eb9a75a05fa756d0e7083a43a2755c8290efe493a751c6a90de2209a74fc4171f393a762c385a09d3304dc728c6851ca11cce39988308b9b1dfc18445c98b9a19ac2e44e95806e4a6a749c41923193a3e00684129d1b45541459166902f063440b4e899d1242e40c58ff09d1306340c38fe0923711dc48d4be789a6152c5f34e878d121b52677c31f19dd3a1604e84809d0707849564e7f878a10f26bac1b71ae9222e44586ae902f023440b81229cfb39e47c14ad98026001456c4e79883a108c8c44e758d3e0d4c6f3480f85ce203a738c379069139b61178af5029939a68cc85b32351399636c87bf8f7e2112731c38124b2397e1d18e5b8eae211a672c37719c939563bf83049ca7048c9a680689ca30dd48ff4e4f8a861b3a723c21f1c872fe41884e3f8b0e172a3dbc70b0f6e10749f646f58dea08aa0fcc6770cf607e271dc10f020a069271bc2bf270138ce0df92509c5f137438fc3cf0cf903fe0db80ff030e1c7a5becb7d0d5d38ae0cc813e9617327c3088b0a9c4f180c4f34e25897615e270fc49d079e113a70ec977128e04744f94e1b89a61a9433e4e198dbe4882708c6550cae36ea705c5490af1382626d850e9c0f0d746f34e05834e069402980a29bff15dc9074dfd85f204ac18b4dfb86ee02741554df587020e926f9c057014d37c67b29129083244aa6f6c69b1bcf1b742f94de39bc622326f2c07f0106087c1564de380fe020c16e8de184260aa26efc213063137761b683109bb70a4c7fe447b9bb611ea40ec1af1039376e06280b70989369606280b7010a01fc6d2465d8cba1cd42744dd98a9e11f246bc61111ad375e82b904703123efa445c8290efe05fa443c88b110d37569d683049117180c4454dd3842e0aa26e7c37100fe02049244dcda0a606247db4dcb870647e26e4c8290efe24a26e2c085010214da6e1c5d10b41235e30288d69b8313342754db5810a020429f8db49b7713ac6dcc3051b6f1d2c3ee48ef80fe009c00b808111de06826dac4d50a7136ce03f8083055936be49285ff125936a62dc867c9b1f0dcc6c74b15891a2c52490c4db0909223644689210c16222a446c5ff0c0a2232484c2dd0555241648286070c022482482c9050bfe24226c7c21305591c066c78700864b1a3c1924d8f9b1e41640c58fee9b2b492c42047019b2a42da192c3250d5a1c044194bd98d0a2f626d2c4c508f9368e042808109b614e26cdc027018205523c2c785108132f61b78cbc9b2f))) (q (ReplayFast.packedGroup 6 0x45cc20c9176a8c705d429a5203a406515ca3154378d46513c33e4b87a86e2e1aa32c2b30b8d518e093831296c30dfc5b05461868a043433e545f817a02ec1cc545d8836109c7c1545b8d4a4bbaa2cc1270065515e17b82f9006551361ba83ed2899513e17d944e8fa7015c3e95455865219f2a29c50d0a1619f2a28c0bd017e18eaa27c2fd006547de34491f6a89b04c4a2350a1a2623e24850879921bd2e1e5e98383170d512e2538572a7970dfc36c93cb06d1511e6fe831705ee00caa22c1310631510e35284df05fa19f2a20c4d10ab649baa1ec09d1bb12d961bf838116c950ee1bd89ae93ff27fc504855b1401284e50994398aa6281a5e1cbc307062de2a1bc38106fe2dca5f0c15317c1310661e8557188150ce64584a7194950c63b28840a85f1a7ca154d478a92351aa16c105020e19f2a15c2fd068150a62a7847ea84f150c299542585d20b9c5b4541f8206069aa0ec093034d334e3458cd2a8330ddc04e9405842e0ab2855c027280942a635085c69e7b42ac79e841d2151505e05e80bb07355056136804f04cd504e2eb8d1a82831a4c0a0540fa77a1aa2a05c6df17b150269fc8310a80f0e041d15405802e04ec9d552db8c2a4b6aa01c2430689355e1ac83b68dab1a4c2ad84d11aae1b52906c4bb0972034a738c6a10cfa2e4e2c6920c8a0f163c5c941418fbe47cc268855b0a0e1b640a08e70a7fb0fa427d53f98416086401953f789ba16349bf4d2d89ba34b29f9c60518894fc638d84b099eb1d6c3884af995f233d28f2c34f27e133ee04c91e499f333e467d8d008adf15bc36c4c5386ba314a9f8c13106252bfe9cc85ff0c0a180457f53ed9bd6494c18149ff8aae15644ff53eb803600b409d53e7893a0f3460353e5834a069c9f1c053027547de8fb86aca7c304340ac44c3819e130a9eec4dd0cf92f3e5e79230a79b17cc34e851a8353015c0d453c58bde381a67dc61519f52e4e11985ca95572aac308860315612aae5c9860515552b9600d803107f12b8e57185ff0c0a2b929dfc54f003a02641f993469957301c23e4ca9995617fc65453bd8d121a3c3458bb4a76b17fc51c53b382ae0cfa9d8c58b041a16929d7c5cb0b8a08dc31b53ada7660eda59ac5e516694eae040807f03514cc6a1a93310a1d4d1e9a3847ea6d70ac413f528b8c5e19f2589c3c7089d2c3e3448dd495bf2c3c3028b1295bb2b7430186050bfe2b7a586cb0d0c0a4a2a56dcadb26d53a1e30285ff156537b62ac87bf1d0d196e264865b1bd9397e72f86d6a4d74c741c08e5e962717fc5894b078ab22c1a6f6d26b09f5348e2f685f298a717b46f64b0f9a46182c5874ac798a6182c5634b0b878e114a56ecb0b0c12182c56e4b0d9a42182c5865273a4e60c229d4c1550a1d4e7e8e891d908323eaa9ccca230c1e258a9cbc60f158d4e4e1c08728a71f1a8c2c7867ca71b014c076809ea70b152c9c25387a42609ba9c2c09907e212029c0c58b041a16829bfc6a10cf93a0e0728e82a6fb0174355c05909f5131e26386aa901f0e04407527f8a9e49fa9bdc3db09d14de602e83fc8f0307443c053778cbe198c2e253758a063f2a6dccdb909dd1c7638e87b8a6e3156436a469985ce1a643784bbb8b4e16841f98bbaa6df1a8c1a24db7899636dc927536d8b0e4c36351930c8f3f1e7c8f64c97810e065257cc60515f12b860e889748e3f0d542f9430385ce0c0a1e6c3cd0e3d2b6e301860515c1183656d8c970c1e183456e4c9795fa184464b536b961a18446504adb8c0618043028adaa6d3047464a4c8d8c0618046465367858e0a9a986c2390b953256708930c8f030e043c04c93992633d43068c949927180c3008c92a6cb19ac91a53638932113a3e6c7cd108d4d8610b82a68f3f0b9c3cf535f8bfe2372481c91f0c0e240a5dcc11d17714d763008906a6b71264262535583a228529a9d21304d149c61b792708b9b1734356534d825200ca9a4d2f323f149ce93986ae8bbf177c2f18a7aa68f301c24c8480a68307444a5533f8c0e314a5d3c54b07e22e9a5afc7910d122d7a99dc36f19214ce699b86010bfe31e299bcc850c0e31da99ac3811ab54cce6458d1d0bae344a998c0cf02a94cbe016802f050a0344603530f819a033c987532d838a0e62994c02f003a04ea6a3c67f1a8d4c9626e8032a6434f9c356531d8d2a0e0436b531b822a057c0d45319879e301a751c5810d163a8a3f5c7eb16ad4c5e0bf92730d554c4624e82bd261f0a140188c06a61b1ab4985c8290efe189c7754db79b6e13aa3c0c781249d4ac62f792b08e7317a439c53078d6e3d22955c2dd25554bf6348861b0da932d697e8cb4a6071a6c2e24c4d98a6186c62652ffa0fa191c83b52fd8c3632ba63fc6170c4231fa67cc6170c4233e2658c6170c4232c297dc11d12a14bce30b862116a517362e68828a5df137c33e52eb89be05445f052e9823a24e2972d1f31bd54b8e32f86ce8dff1bfc27752df8c0217fc6014c918cfe324241dc36b107624a2659c61519654b6e20485b4a5af160431085fc97d30dfc5f44cc18ab20dfc0e88cc0a4e30b741574c7d98fa3212824c11d03a2412493852d18bd61682967c6010bfe3332966c05d09013aae75591eca58f08842d24d6d8c3635b25fec5ff17f94aee08e894499b717fc66d52b5842e1692959c37f25e14ac610b85a6a55f) (q (ReplayFast.packedGroup 6 0x6bc0da8b3328ea413a0a3c0d92a2602240439489028e05bc01b839f0ad21bb40ec416f8a223ce428b84f114e63cd42818f2d28ea3cbc9118d6b15ae29d20a3d513010e522428880890ad2051ca3a8b3302de03641cf81d90e9a250406c8077080a1d820b7d4751e6a40ec01b8f08828f0364a898089073e15a40a381af03b21d3c9c4816f11ce3cd20b7c39f01b202242b49513028e06bc0ec874f271250fc9738acd24463ce490284931e6e0f14292844302de000c302808a959b0e7c06c80890ad22b340a34ad78a4a3cda566c1af03b21d3c9c488e7806e239a0a3c0d900ee0e7c2b4904b209e06d424992cb03b102260a3951709f202240c4818d073e15142b484f115ae413c0da8acc966706d40d8903c95af06140e292c50a662b3e2348c62959b00dc06c8386828f13e428880d92a2602240c28189031a0e7c2b48f351e5e51d40e28f2d03623ce4249850303b61d443a693130fde051c2b080f902fb148c0be4ab98b3a53ba170d41b059d022627c818d03120364a898087073e15a40448f2f0e0200dc0d9838681131444a3a9517011206341708185073e15142788ab9159a05ec0c0853308d25462566c0d900ee15a400c802f01f20fec2348a5f035a076c3a8874d262641cc3b08405091a124c0a390ae957315140c2951705c202ac1f78ab92a32297a55cc0f5075f126426042e1aa2606140c482e10a8a1a0c1d7856901b2544c04484f9157206341cf8acd15ae06cc5678f35006e0e1a567c0d900ee2ccc79c8493159d2cce0d980d900ee107c847849325912b5e799907f083e4212566c51128ea13e403b8569049a2b34841906d1e6641fc81c81b50926140c76b4acd959a2b5c2498f39207a3bbc8334ad781b201dc567c1b325912b3679a903b1dde419255cc189031a0e7c8278f2f209606d4249841f20a2097c822829f04b241021c3c7db03b50b8622082e0811313e40c695130dbe15143418511070e145c70c8bd901120fbc550caa10c16181c5674aa198f218046424089831a2b3456b808917ae5354599408981122ae4a6a8aa0959b317c0448accaa3302ec06784c098c712645894ad795ae022463155178dbe52e2a87c0192a1d54561778366aa271b7c2a291ef01e615e2a88c07b00f23f6a064c1e305120322219c0fb0865543e01783faaa1b00c4017950c886706c40c6803f0866076aa86c2ff07954a7e03d8289253d542e53c85e1152554262c385e90b4151d60849474aa0f01349135505809a04eaa81c15b02b202eca80c019242553fe16a840d29fb003400992aca9f715644dbc9b703a22502a7cc9c7143e07444a846298c16181431452d18b0e4b42a7bc28d04c953d629e8534a9e704040ac54f1838e056aa77c05d0449238e1ad821b29de0c4436388e30b4153be33c85a0a9db16342e54ced826233b2a75ca6d0a1d1e163c286d8a3cb0bd48f254e9a37645e4815861d05164572a73c3910155210e3938842a9c70db4a7154e598a60d742f78e7508a2099a936c34b24d9538e1a588b283230bbc0c8837b0e864a0c1b354e180ba51ba61bc46d186d49562d985ad2335365634a8d9524b113a692a84e88b7f03a42df54df891a0f1420554dd81fa06bc0b744b59c022bcc25a54dba99a1e82910c53f244153661b886831231535e070806aa12b1adc84a54d58d1a3ae2587c2e9161d534e1bd94c8a9a3461c2d9917ea99f1a9c28f54cd8f1e5322a65c16727b5532617483668ddb1bb403554c782be4e8aa62c41923a5530e33c866b06891bc617486f0a9833d942d98f82a97f0bbc1bd8322a97b3bdc2d254bb9b120a12955c36f25553b7e01f8edea8530274a1453bb8dbe382a70dc0db1c354d2e29e8c3e9afb16cc6be934b045922ae0d8946c8f6f108c9dd479b8f6e107490e879b0022000c4554d7580f235d2a5cc5450af152de02d922f026d52d61bb8d46a967085c74e54b1809a484aa57c213055d32761b98c9ca95b04740bf54ab86e61b3aa54c05b07f1490e921817e9947111c2994ca1994634843048ca0994717fc3018ca2a94f155c92c54a580ae016c0d054a38102528603f81a6a93f01fc042847ea93b05441a2549b868608fc1a45499891e149473f545ba89e516aa4bc32f0cf95256040807f0341524e1f79234a92316241f69234a91f19e43358342a91b4b9c383548b8b8619f2a44c37115d9521e1bf8982a89b0fd4a265485976207140d354838b16083c2d054818356069c0818d4aa8f7016c09d547185fa4a128bbd17718b94f7626e83d0818f020494280c70065485602192149abf1a949ee4cd39abe334a901c2232405167e1ba81ab034e049ca3d44338b3e048a179c43328e20bcaa3fc3ef090110a62508428a8fb0fb426b84faa5df1a84977547b810200ca8a7c6c70355376e8a78ddb21f951be042946ea8f30e041bf8aa69d9f0dfc1b343b38866008c76783b2a8ef19b42e553d18d9e4f440d344c38176130aa3ac1c302ad458e8b1900d05264412a39c05d246951c657492f905160eea408c0431021009601281a70356020495e81032706016c011946f878e00caa36c0fb028d0aee15d82849d9f2ba476752bd806200b435d9285257a033ca35d359004551a627d85110cda19ec26c91eb03ce519e1a28341038e055a901c37524052f7634a8bdca2ef30541bd8bbea2e70dfc1d24f7d9efa) (ReplayFast.packedGroup 6 0x3efa2f3c5ab1f863dac20b8d190e3a179a3d3c3c50f4e1f1c9a78d19082e107c7e183851e45204e03d92188ef73eec6758fb28ec706d47e5462d8c5a1d76074841d17ad18b6791862984ae3efa208c64701d2104416985ab090e18b440986288c5b191c074841105a616ac20d87630c1e179a208c5ab0836191c07484870eea1dc43bd934f0eba1c84208862d096e15647e545bf9f7a03a420e8bd71f7216fc321c23f1f7d16fe7de8c4b1f9a107424380e91f6e00ec03587050e1e1d7439086430c0616fa625c0e9083a2f5c7dc8c35849a3efa5e5cbcb1f69302e0848bd19f6606ec7e54bcb835e29b47d94bb5a3d23f125d7c2631f7d1f8e32387e2970716cc1e0849508252e065e894c896db16f46d4409386ee024c0d54b6b92a6183c70e47778eee375a565cb8318160dec5da4ac3975e312c1bd8c04956f2adc5c0838317952ade1c0837f16d52ad65c1838106fe2db2554cab515522adc1c18aca956b51e455a837b15851f8e07487e2938f2664a1d89c6959b18cc1374999959a26625e4cb8722ed2dfe5bf83831791075606f81d494df30ac537811d166129ce53989fc92a72564498811d12a52fae2a1946297d33c5c4a54be59e3e3bf42d98e6e827b014c09e4b6980ae1a043418b68972f016c09e4b69878e41125b0c1c502251c6e38d85ad0b5e3c0238dce730b563982259c71b09650046008840a959b521c4c24a73a5f62602496c37f07022da2492c0f3296124761c08b60922f2e5c5f2837b185924565f58ba306f630d2469c41d082a3e82468c01b00620ff2467c1d124f5226e269937e912704c44494393920a0e4c4464899847209b21c9c3930ba2226446885d92966233a44cc3930ba217742f294b31229224e1ba854d275521ee10d92d0886b01fc0418d8e82e3226443d8893113610d4042807f010205c446990bb031a3f8a469c08500fe02040b8904c9197152c1f7949e91772b346f5401f9b6a007c03f802b004e005c01481370276150c2cf4863810a01fc23e485d8d8a1b1ca51484f80fe020c36382ac87270e4c03f80831b1e22321c9c3931b5e1744484807f004e005c040885d11de0684363811502761c7c6da851310b221d442a884f10ce2144431817f0ab64b943be48a78ba2107c788485d802e009c09a807f0102212c539841f10b9223e6e6904083173fa4858818b20a50e4e48e88a70726031406180830ba2232c73a82dd124a245c45d8635125a223c13986151eea457c12385af2241232e4828393114e17444658917125a176c46948cb818602dc03f80830e3e1b1ca0282e49187062c7f548a787262414451c5d126d90e4e48285d10726161c957888c8c77030c05b82e4872702dc0618393123a24241724393920a247445380c3018201fc95583930c76228c46148a780fe020c2e8888d25564abc10b825d0cd60ab436385f3018603041c980290476229c46588bb122e0dec5f44dd39d1a4042539ce8914e524764828dd31119244679389111e4a0a24794491185160a3c7ac463b8186031431d802904763d8c96d48a38186031431d8915123a228c488861707023e627b1c5af1ec5374e03f80831ba53dbe33792569ed73edc2cb8fc29ec7030c0628639018600a411d80851ed6020c7b18f6f0b5624427b1cf630bf23dba9b3c18903ad4cae27c83fc9ee31a8c7b8490980fe020c446836f12113dc611c8f578b9619e41a04f279e4e3d5c1498f7092172494300890aa5b73ea42d68f689def152c1f78ef717a9425684a9092a58f0fd496352cb855a03b405052c98b16083c5ea42ed86e6084c153411785da045c18252b986fe536c8b9528f9ac2420c7895247a7be1e22918c41d1c79488e4b4898b023a24d2857c5cf0be1423e33f86830a39420e20e8efca0cf038c0708ea0a0cb4cac2e3505b81f6052282ac68f25720c0a828ca290c0e28ea40cc81929bd0ebe23680ef075d413e3038e1ca097358412c8d44a08b11bc1ff4a4388e62c92509ca490c0e290a4f6c23b04c91ede07187b6928325c44a0811d13d927fe4ff8a13143d410e3518348a07b44cc851831f23092dbe1ae8b6ea0770dec8f383a304e24d9a48cc68306ee246281cd42d00653f6608a888a9e8703842d84f3980a6029a79acf351e6f28543038a1a9e6b161c50d85eb0c164abc4ae4f2fa8b600ca38fc69f0e3d3cb62ed92da85d70bac18243b38d820a9c1d941d98ad607621a3c3a1068d0b8617085b08117063401f80d9011618447004df580aa307a62fd46b078e008a3edd2310996491a3bbcc5f0eee1f6a6b5c103020e14d2631c54d09f522ce1a688b298bf06343ed4c51831a061c7ec4be9a2fe16bc8934bcd8d42141ca768032970731445e6838317052f5e24a928e9667035c0354ad7857a0a12566ce5b1be929d66198be919b929ce5398fc491cf239c7dc4a73a0b6062482548e7a086062482a47db9fda061c7ee4777831642d23acc04105261d6470d472d86da0c3c1de408989f20222376c7130eed10ce0168134880b182c4a641dda85a04d20b7c371034d051e6c4827e81130364a898089028e00fc2738569073e10cc0b785110dbe15140ee87510e9e1cb49c48123011a03e422b8579080a54640ab4405873e03640ee874d00ee3d0c79f81b509261d820b7c569073e03640a3803f01121f6c0ee41478dbe15142bc8511028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359c0aa81570f360ca42858fbb16da2b623cdc07b0042002c0aa8fcb06363c9c0da92f6845f08bc7e647718982151c262449189fa055a16bc0f50f350b3645a8fb880433f146c780211f9509ee3b88fcc8193096c791402184f63ee47e28021004e002c16b80c901aa050c6718fc91f7a1e6c1598fcf092216ac1248fcc81933f1407c80c91f620b5c97a931304f63ee40df8503059a34bc7dd82b910710b5e13d8fb901923ec40df8fc50a060c6c7928fbd1f7e338c125823f0f3a3c8c7db803b00d61c3c16b93a70f7616a4747479d849a092c7e6841f1e4509ee5da8fbd1f8a1e9c7e785b304f603247d8800b15ea124418d879c84f73f140648fb101f20ac415a8fbb1f820c7c13d92f48f4f2ed47de82b70f4e20e6016807b1fd11e9e5da8fbd056e1e9c41c4c0b8b66204a5dacce315eb03247d881bf1f8a140c01688130b663f3c41c807b15ae3eea41cc0c91f6206fc7e2850301f25042409c2d529fa104a3cec31f10723f022ddc005253512467e280c91f6203e40108027001603540a180d31f9212647e5879d1f8d0d8e7368fb885af11447dd807b274d0a6e0358005045109ee57a923682e73c947dc410d863e08a2064cfc5021a05cc7e782c11f7209ec15e8fbb03ca0adc7de822b0b5e3f341618fc11f7e04247d9836319c609647db8491019109ee08681731f9e04247d982c31f820af47dd8363056e3ef46718c0b01a201e407c802f0ebe4894973904126ad05ce0b9875f021a0a6c7de82b31f720ac47dd81e5176905ce0848fb3021a0a6c7de82b51f820ac47dd836305663ee40f28c0b01a203e4017934325ce09ec0b985f91fd50a6e7e2829b1f7204247d9810d057e3f0415c8fbb06c6338c6058079092a494498282d709230e847da42d799c6032416b8f6a8537338c7e58497181604247d9807926ae4d3c9288aeb00163f142d991e92582004c18d841309fa056a0ddc523180d04360dd8fc7053604240868443805e3c5a0ddc1bb1f9e009c010800b0536034c06a85bb1f7204247d9802d09223f142d98fb5035e204c7f441bb804e0084005829b01a603542dd8fb902123ecc086802f005a3f2c0dd8f171f8e123c1428fbb2646204a14dcfc50b763ee48228d751f76120c0848fb300f2414c7e7849d1f963f1c0dd8525078a367c14d85f70885414e24181091f663f2c2d981bb102541162dd8109021a050c3d38fc909321214822904d9f323c8a822cfb302863f2424c8fc71f9614947e78fb501ca3ef482282610b9141167dc94491f8941060b9848d1fd7148c6038fc69e2f301c22785410a691e9e0108027001603540a180d309363f222ddc71d1f8a359c6b4810d021600b411d85c11f9e04247d98f171cda3c8c2dd802d028603847e48fbd093209247e38fcb1f9a14943d38fe9850a3eea2ddce6d0b763c8a78bcd671ad20434085802d047617047e78021004e002c0698fe91e463c5c0798fc89fd3009c010800b01a60354086810b005a08ec08485bb1f653dae7e68e2384863eda2ddcd671ad217047e784950b5201e4005815b0d4219f42dd8fcd083e2f2c9a84daf829a487ca6f4da9883a36bc79145c18b82522a6bac02d0509315e0da8c569a7306fc7e5479b856e4e82390c3a1253d09f603d828915ed002e0058fc4835b1c84258414381ce3ed2005c27d1f72050c7e48fb501ce002c791841d090e1bd42d98fcf019e0334991400b82863f240058fb11f6a039c24381c31f6601e40d69357244a4d3c05d879b24260c6c02895031f8613f45ebc4151045002e9ba800a8f3709f47dc80bb009e388a005c1431f923ed4073848700163f040e28d751f65002e0a18fc91f6a121c073879b1e4609f47dc800b0b5e36a20a1cd391f7a050c5eb8f229a7302ec13e8fb91a723f340a18f23019a0e14909804f1ed6006c01a8fb703c23dd4115875f0dee080c143828904fe3eea7bac5af1f89388e7738fb69a73050c3b8cbaf1e45050e7e281431f8207147d980791f6a037c7e581c71f6234e47ba8fcd035a124c2818f1d1dae48747de870b0b623fa20a1cfeb1f623ed406f81c31f6601e47e58f751f9a06b47df8fc509261d843b8825f1f7a050c3058e229fd709f47dc8eef1f693fa612a8fb69eeb3dd47ccc0df1f693dd67ac827d1f7206b47e285af083e53fa7b1c2971f753d667e58f2789263f12671c0e51f6909f67df824b04fa3c9c9618fc5035a071c0e28fb11a72338c7e54f278e0a3c9c7ac8fcd0492090c7de8f431f6d3d6617080e100de107c7e24f29849a3ee2793ce6d1e4509f613e8fb485c33c947de427d9e4a03347de8f231f820e8406f86431f6e0b84143828904fa3eea792c2451f7d0b5e32282d68bcf3f0c1e085e69e2f091c1278fbd08223f32736c24b1f7d08be12f8fbe801706f418f800b26ae0b34912800f045d002e004800b1cd93c467d88f0186763f02746c1551f61057627e850302b93a260da8fb498af122462b483990723efa739c6291f6d39be0c2817a9baf06cc3b04d2f80f64d5a1e5c3cb1a5d37367df83311f6136be20d8da9975e3f3222cc48701d202fc24e8fcb1f8e01f47da81b50ad61d843e78459082a47bc7e14459890e12c48f7845882bb05747d84d8f89263f2a68ccb830b661ee4575939499d7038c0354c4b9f7a2f5e12e8fbe8f8f03a432784b685a70a24169471d8662) (ReplayFast.packedGroup 6 0x3ec40598d390193020c7de800d1f62001c06a815d1e461d849ab929b1dae1c14912800500de08ac2048fc4816700347d8800701aa0574791807b00f202bc7dd8fb31fc22b9a041c013001a3ec400380d502ba3c8c7da81b115ce3efc18d83ab00ca01ec03c877a80cb00347d880071f6a06c407a8fc901aa057479187610e0a01bc20e8fc4802700347d8800701aa05747918fc1037a0b34170800701aa0574791800d1f623f040de82cd002600347d88fc1037a0574791800701aa01943b0870501063f0c059803500763edc05cc1e7000e02f405c815d1e46008411d85a928de3f1c1218fc50f6a3f32059c00d1f623f040de815d1e46001c06a80652535020e0ae8f23007a001c06a815d00d23c8a032cfc11f6a057479180791f660004010800b1cde298a009c00d1f623f040de800701aa02e40ae8f2300420c6c0098fb900ca01ec03e80091f763f1c0f780831f8653847db8145148216c2041c0650012000418d800d1f6206f400380d502ba3c8c0418fbd01ea3f24211865900d5020e03280791f66002418d800d1f620574791802100163ed41d08e6f2791019618d800d1f6206f400380d50ec24d5c3a6931300ca00347d881bd000e0574791802100163f2407a8fb51f7a1ae41d08fb31cde0752032c15d000e128479280f6802700347d88fc1037a001c06a815d116a3c8a006cfc5000e00347da80f51f92019427e80d502ba3c8c20e84870ec64972006cfc501663ee403284fd01061c1496e92ed001a050c064822b0026103a0a1c15d01ee001a006c0830e0a02cc7dc806509fa0574791841d1f9203240068fca810702cc7dc806509fa3f2c2498e89000e03540ae8f23102603247e4841d010502ce010800b0e3a0552041d40d000205ca006c49325ba001c06a8413001a3a243b040658042002c0ab40639d123f2a003cfc50042002c00380b30105001e010800b000e0c6c7468d3903bd001e0328fb900c63f24064815d1e46050c11692ed0e0a1d9c3dd81df19c600840058069000e104c27e81571a723ec20efc0210016020e041849103bd03262d980c883bf363c0318fc9028601947dc8ce31026302c064c5af0ed23f3a041c0631f92050c0328fb902ba3c8c67180830b5203247e787691b1e09f2064c14300ca3ee47d88ce3092a4dd46054083828601947dc815d1e46338c0418fcf0b66125448785bb2559020e0318fc9028601947dc815d1e461da42d7890f276e3f2a031c14300ca3ee40ae8f2319c6002c3ae80c9083a121c7e786f50b52077c7dd8083057a034c0318fb11a721e9c47941df80ca3ee40ae8f2302861d747e780c903be3f0416182291a723ec4444808117a108a603d848702ba3c8c20e814319c623ca0efc0651f72079403d848702ba3c8c20e814319c6008400581df26ae503491284fd04520c7c0ab8fb083bf121c0ae8f23083a050c0328fb90042002c0de8fb103be08a43b392ed0e0a535c003815709fa22820efc1bd1f620c6c5e5406582860b1c0ae8f2300ca0b047e781df1f9216fc7e241df80ca0ae47dd82c11f9e050c671815d1e4630d47e686450c863edc52a82d30bf21dd47e38623159e2bbc7e1406580ca002c0ef8fc9262a3f1c7e28fcb03be3f240a1815d1e460084005829b083e3f343b48fcf0672338c0ae8f2316a21c1412185b11f6d0a6e246807d03be3f24032814319c60574791829b1f9a3a249d3803b1c450ce619c81bf1d190a6e0a1815d1e46002c1c980d309363f3c2d58e890f69077e032814302ba3c8c0058c351f9a0e4c21380d305363f142088fcf03be127411d8fcb1f8e0c6c19c8dcd0a0636bca6f80030f761c3c0b9429b9f9a3f142d4815d1e46109c0a1864f08223f3c24e8fcb1f8e4c049a787d10f523ed20a1c1431f7908be3b88e19098905ce20e8cea828708bc0b98f7502ba3c8c0a180651f323ee47e2841f1f7e09447db81e1007601ac38292ed0455050e0b981431f9e0574791904d1f8a125413ec41f0de9050e1c9815d1e46002c16b82b71f92034c0a1849d1f8a3f1c98087b915d62c5401d8fb7047a3ee49508f6282bb312c0ae8fc901e62ebc7e683931f6a01840058fc504fa0a6c7e7849b01a60b0415e82c31f723eec7e092a1244a1dd49248e7285373f140ae8fc9175e3f343228629070a179a13ec0f3175e3f341c98061001616bc2d58fb91f9e0b049d0415d86c62ebc7e6815d1f8a09ee243841b0b5e1f1c3e8934f244a206a0aecfb50ad63f2a064cfc51f7203247db827d1f9e1d74208827a8193050c2418021001618b47e7849d1f8e3f2c03e83c51b523a24a7f92510ec24d5c2d78aeb0e0a4d3c7e6840b02ba0c6c14d80c884fb12747e38fcb1b5201f40a1848308b23c8c01d8e89274d077e7e7849d1f8e3f2c6d483c500fa077c0a184830042002c11381e703de3edc7dd82891d1209f492893571b0a193c3b7934f1a56102c20685fb02ba140427f85030de63ec41b08f00867306fc0e08f1083e307c419c823a8ed33f341178fbd1f7e1e6c1268fb904b203cc7918fb7017a126c3b447a7a47a01f47e34769a6461da23cec15702aa142c28694548ed3078467187688f373efc7e68f291f9a08bc7de8fbf04c609647918fb700763ed4671849b004213142b48fcb1e4e06d43cd8fb11dde1ec47838fc100f206146b78fb28f37126c010800b1ad2)) (q (ReplayFast.packedGroup 6 0xdbc1bb94f916e626bc3c0836f06e60ddc0c8832109b61b343b881d103a6073451b828706de0dcc1bb8191064226bc174878109fa24d45bcc78f0f421d4c42387910eca49045ee931d060a0e8ca3686411b991dc6174852309fa263c3b881b5187e057ca6987910ea649043b28847060a2f7498e84970e452dce1b7837306ee064419089af0f02136c36683a50f421e3c51bcd39299126be1b9896906de0dcc1bb8191064228dc4d78980946f0dcc51b897e962f02e4511478186de0dcc3c0896c935f1a5436686ad105230fc3c794c68f030dbc1b9837703220c8426d86cd0f0226ba51bc69d1b5126be366837706de2b0c4e2869d1c11260e9218a36914317bc95747818f02295c9b48b788f031a3c3568eb9105222843c78d3927450c863668ac313360c844b589af164e260c4d28781126d0c861ca851506be0c8458b8b6316e62cae5938c94864325ac09c82e7164e40dc837832107022cac60a4b27926e04744d04a6597c6299408e8b268ee30dec17787711bd5388e5d68601176d37369a287368323144c0c84a23944628944c4c601146506461bb86cd131206426d7c607146506461b9836f06be064240bc0fb102d06461b7839506ee14440c8808321aa35d66c28a238c0e17fc5114d3d84924fa415449b38d9a0ddc4c4c6a51a79064636683771586136c28786cd187e057c1b783770a2235d427c83ef0a26363c3528395136626244f5893d13d2267c4ef933520b206340c8410d83c21dd40864d7589b60ddc1b986cd09f636a43358d749b531b341bb8d3c9b3f0ddc1b986cb0d824b1c0ee4d95924a0a342404d8f8c12180c5194d859436270c0e8894c9aeb4b1c6b581349ad307ec9594d67830e45ca6abc3d303bd1c0e1bf87029a9f07145434d3d9c122b0e54a8c3e956f2adc5614d3982be14d2695c37f2991349e33786670cea19eca5d45df8bbe2a3a595cdd51655347e1c1872897fb06bc5fe45b78d2216da41cc5d31071052e0d8814a9a0f1a4c9b848d38836234a44dc68311352dbe1b78b6e99e719dca3b4cf1891a39fa5ebc48717ad0ce6350833899d703d441e4ce38a964ff2179d2e105e5328e29e8ca2966700dc5994c37893230da669c49d277132960c394dc986b1a9c61a4b918a7e2e42644c0772a21238e2f788e298f719a43388c758b9618c2521c0ef148531a62a2946898970bf4a3040258d82009261ac68919a530b617d938e983b31a4638855918dd1c8e391946c959b2b341364c0b80b2498a5fec0d926cd2fee1bb936a97df015c1e3846f07f52f4606d8ed49797071469e43ad87520eb43674b75857a2dd25dfc66d24952ed673e9196975f04bc0948b92970f4d044e04b7ba2e64f1c9324b6d83a23c8258ac5591cc92c2e2f783f695eb0fbca4892350cee162c6318ba726992bc63b2832295df15649c98cbf24c1131e31f84c695cf0dc43b74ad783d22b5a572c5571cc92b66349837f279e396c36c4a63822a339252ac68123f9103e106840e94830dbc16e9360946f04740c74a0d99e6059c54f49f593ea346c3108d2093eb185c30d8d16938f347c69386151a4926662a0844907d611fa489c07701ae3a52479c49b098922d606b803700ee06fe0df849325351dd63af922527121dd470d860915e10cee0e3833b052922c630093968b6f160431085b6914330b408e8a709087163c14248398afa4bf44218e368d7313e435c481b80f64b623dcc05b26551ed62c3937e8f631aec72747a9844e0b1c133413b80b613e4917813a860f0ba418347a78bde39d23cdc265057f0afc11d477b86ea47923b8cd95107e211c3bf878f0eae05fc8b980ff1d9d170e6e492648b8308e42e185c103e60bfa3b7c2e307791da60d881d68ec709f42c8923f003604d23aec6dd06da355a38ed2770deb20fc3c787e725011bce1ba8d468d73016c99483fc8cb3021c1458dda8c9f00b40188ae517760ff2187c30f1a95190e2f6871e8c5b2524314c9f5023a25e22fdc37b070630722f3c48f1a9d17560d38053034916fe08393248b772e9410f85a48b630dcc10f94468a5f014c05045018c0617fc65244ff8d0a515ca35867c89232d945bd4459970e2efa005c00b1a0e11642f185dd1a0911666838d110b26341ca09441180620a0a207cba50b451036181925326390eae1f890e886c71b14240436186da538c02c926c86970ddc0d243398b1a1712170c68905c233ca18fc37317dd0b8634485ff19e10b361b9821311650ae61b682f529c60d2c51b83b4853717fc506427d805e007409a42758d9a0eda139c66d0cf60d0a116c27308124552114c6df06e20eda0e1c1c32545077e08e927909dd075634294aa833f4e941cc417386ea244a0aecbfd17f505160728af6828703bc04f40f78cf219ac1a040c98d9a377418c810500a6067c050854b026d02e610b92d0816711bc585409381ca4d5a041c999138e0e041c1899a80cb06341a340638d8a453a010c46d183e00749b1401381ce22c2006c36d24d9002e63a85d518f63222003c05728dd000e7ac80630026020c7dc800b00ca3ef40068fb1000e03540ae8f23253600d4001803d00764c247e18fb7063602e2005c0070042002c03d807d00f23eec7e38fb303de35bc30e92850a5e024a041c00701aa020c7de80b3073e09d400380d502ba3c8c034806300020322059c013001a) (q (ReplayFast.packedGroup 6 0x2682190c9a503a226ac2f685130272417c4ce8305895a192c5b642eb86e625ac1b9836f12da0dcc0b48439032a1b1c1754125824a42d435b90bc85d7190c4ba82e182ce07444b481b986f61e344d74195887206441b980b90a2625cc07fc9a313de282c22c89cc808306e40ca8321008203fc44585e50bba178c170836f189d0b861b780b9188d06e60ca832100820ba407f816903220ddc0bf877d0fca4a0c0dc82eb060a4c5c93a865505c2059c1b5852b0bee33fa182c1950bca0ddc0c880ff064201040dc82eb02fe1df494187e502d23ae432a82e102ce0dac29585f719f90bae0bf874b10661e0c3979265254a1abc2f28a0c83730c8407f804102fe1d2c419819506ee1abc93e85e512920ddc1be41958642010407f819106ee06540dc893b02fe1dfc3d087830e5e1dc44678c7083730dbc4d8419582d20dbc60d832100820ba407f8191032a0bac0b381b885d705a41bb8a7683730b846ea4195864203fc020817f0efa4a0c695816918e501060b4815d06de01044cd418f8b0e367a020c377126e0c8407f81d100820e9c99087a10cae3952020c0410c96063c2e686891825063e32581d108be165417586ad0cae0c143c1872f0e7a063c0ca8b6724c215cc0dc848917a10bae41488310e8a1dfc39e819505d615cc23287588083074422f82870d5e49cc41488310e8a1cf40c7819524c215cc0dc804101b61224232831c8a4f24745ed44af9b120aa21eacdc1249a496a190c16b02d206441b9836f01fe25ac4b9897512da059c952872f0f4a1dc44c041a3824a40fa0b5c37306ee29441b9855c824b0604088855481ff03fc0d1819106ee0dcc092816b149d04961b98169034625d4092836f12da0c844c040ff8d821b341b7837306ee06440b486a7022a03fc09281a3169205c643784d309f651f45f383f5095e05c41ea44af96422c6c58f8b1d06be292c58c81d1094e059c85a90dd09864b120d1c0ff022a06441bb836f0d9a1b040d184af0a4e134c27d947d07ea2164437898507ab134ca278d63174a0f542aacbe12589149e1b781a3136a0dbc1bb81a325d112be0d1836f137a0dbc0d18607138510e61bb80b917d10e962c385a486fb02e42ef43218aae1c0a169d4db0749068e1bb81a3024a0ba408a819106e6250c49d82d3128e0c8449f837d017218b21bec4cd0bba3a8c4a5432197ce0bbe49e860312950b4e1bb86071299068e5118115024a068c08e828705a60bbc0e8836f02d20ddc1b98321017204543148be7064b278c3018a2a86432dec08a927d106220cc39e8757289627ac5f3877885df27444e58be71392180c4e942d38c0e275430381d10bc61abc5be8829106220cc1be87450e7a1d5c5b38573074e128c2578af6834704940b4819106ee28244a281670642287a092c6cd022a049426984fb1356181c30489a707de267a092c37306ee29941b983770bfe068a07fc37701fe24dc1b780ff13360c6c0b489a503a2020c6ad40ff824a0dbc07f82778bfe2702092c36f138603fe177868f09fa0a1c1bd855523da356c1928829104e20cc07d88ab0f1e1f9c3c387570e621cdc8f3951506460e8c9a1857f260a01ec0c380ff03ca03947f782770872149c2ff84cd05a61e7c092455589fa0dec17791ed1ab60c944148833036a03ec455878f0eae4c4c8f3951507461d4403d818701fe03947f7855503ad1c7616183988ddb17fc54c46eb86de4f5c51b45f58bfe180c59d455f968649ec529455d8bfe25ea296c02702690f5633c867702270544089438b8bfe309a1b2c167023a260a183c1cf07150bc630385ff0f810b3e10482150065076e07282cf0dda076a0e7c78114e20e0c52b416b93de04744b941698ad206441bb83730a2a14441838365039e0bc429686890d5a20a44198943127e24dc424893b14ba1e3c313875706ce417408f82e906fe170c5bd93cf02d60f5407281688a5b2a244a78a7f06ce299a178ca53149a1a24356837f106647dc3ab93cf0c8229420e7c365060e14541b9851103220ddc143852d12e625ac4bf837f02ce1c742af855d0d120dfc5bd86ad23ee073c414878f1d9e0da417885f5103514b6296894f023a2c9c190816713dd14b629689fb161e2682296cc95142226b46e082e902ce1f549418ece86cb144428a837306ca26044fe811d192a28f222fc3a50f421e8c3bf882b17310d961bb837312660dcc28a83770a22064449f894306ca2cac533436586ce0d944a74367a4f237021b2d2fb192905a61b3836502d2078c37543078a2214540c8837706e60dbc18389390a2225b422f93691369117e28a8c5c860f0dbc1b98377050e25b44e289390d1226e44da899b02ce133408e84eb0faa1f748f987e50e921d2c29585290a5a49ec0c983070abe117c02080d9063929764a88933064224da4a7c9fb129e04744bf4a3797620aa24d9c0d9011d26be1bd95148f030dfc1bd8a5c8ef324fc53989b513e21dc60e891728e471de4608445987b6077a190cb5f1a5506464d9819106ee0dcc1b783210f0226bc391837b06fe297448b811d192a11645c681df07a60f6c9588ab68e470a1c1b7837306ee363c0c88321135e0ba43c083950d9a2b0c29184fd0d8e2dcc3b885692696298428a857902be0d7c09c94c92132460c837879114e606c43918e85105602b4806926516f211b45ca477196e6) (ReplayFast.packedGroup 6 0x4fcc56246498c92192c7904a37859a2bfa3e4c5e50f9128762ff8c00942304041a24a0d85ba2bfa505cc4b28cd18f6324863d1bd928263058b0089bb13744b949fd820604da37ac383294e155c0b386f493f730742ab855b18d527d61bb89ef813a153c0d349eb85ba53dc93849e386ae0e2a0eac54703a917ee1fe83c7242d149e29385fb16ed247601d8f088bf7149c2fd8bc08a4f149c1bd891d17192736a8784e2938f134c4b949c5875600ca4dcc2d905be034a4d9c0bd05824d4a27fc67b0cf2338c1d584fe935f152c341867d27ce13c423c49ada50a05ba4d2c44502d5268e531924e934320c41a2499f858e10023e6c3770f99099e135899b04cd2676135826700a2266e0789212931751d40d249878cee4c32437c1c503491f963f2893a89c721bc271448b90de122a232c86f08c9138643784e0930b21bc60542cf90de0b3a0c8c86f0321260e4378bae930321bc5e5497f90de2bd22d8c86f0b6116ee43785ba8c9f21bc32745bf90de16fa4bac86f172525ce4378e7089ff21bc27f496f90de4c52003c86f000d0f2e43783ca92db21bca7042d790de0b5a4b5c86f286d24f64378ba4927321bc5e6493790de51ba49ac86f18d1167e437859e91a721bc90148cf90de515a447c86f28992166437920c906321bca27482d90de4fe2415c86f1775034e43780d2806721bc019481b90de47aa3f2c11d12dd0f761ee89c88fc718043038c848fbb2b543028c848fab297c29b47cd813a0ab23e4c60718f217fc63b47c186de0ef2053c0a71be6014c27d47a583a2273a3d1c86f2811103e437840e8f1b21bc09694588f0704040ab4781883244fa3bcc5811e591dc62a4940a87bf0f041ef474b8a8e502a376c6df06e20ef218bc6ed062d1d2609881730cf6318a39acf491f1215ac7c34731883243ba381c53f17e51bb633d84fa8d13471489d85af237910061bb840087c3181c1f0465782620dd463186298cf60c4a2fbd10921f616cc88641a980b606a229dc4d50a7514163b585048b9b17347d694c523b5177e12190ae8b9b320c4698fa68b8f0fbc2a58efa8b2b162c0f385a08ae7153c240418b911e062c0c681871fad15c680c818d21c115961448ff48abf0104157455580ee01f47f1452980f24c7a276d0df202e062486344eb81820e62271d1eb09f513866af8f2e896f17fc68643e38f661c241f1448b8d7619f4232c4e308c90d2e2a4834a88cb1384019445f8916191c25b4459a45a2e5c2d244398bde1c7a199c3330cf90f56652948d1ff907960f287e287170dcc6ef437d99f233f21b5c61f15d20d021b3c49d089d0d9603c87c8860f038424a929a860b02ec06784c4839f0c1c0e78a6885d7155c2a98c6c85c3372435441cb8d0620b20dcd1ed23ea4c72030c061009a40e20d1d1ab24aa44ca0cac94d023a25f20c8d44f292d063e7fd91250516447a0b8c1c702a905ae07a84c482d327d44e3412580f601dc800411f8f9a35b207fc66f0cf2171a020c0ff06ee010408f8a9d008203fc1bb86ed023f05a402080ff143a047c0b881d10082064407f816b1422059c0ca411f81fe01044d640ff82e205ac0c8837706e6144c0e580ff023e04e436381d1024a063c08e81b9133a261c0b381a2837313340e884eb0fba189c3a487f9119e15cc25689aa831f262c38f89f90bde181c4f9412583a20b9c09281b913410496266811d1b75047e07f83770d8e0494289817102d60a1c0c7893f126e252449d84cd06ce047c17087d50fba4a0c34c874b23ce15f42c087c106050b86266905d26f60f4c9588946831f24d438f894d0bde181c4a340ff83220ddc4a18513032227bc0c889cd06e60ddc289813902d604740e5817103a2064482b86b720be03fc182818f17e9072e0c8816906ee144c0b8816b050e072c5428ca717da31bc22c818f19bd072e28989a5039629f495d8366839727c40b384fd099a04741b294ad03961df43c187e525061cbc39a8b570a5234ac0c984ed091e117402189b30aca1fbc388417183220dbc1bb816b008205c461e8a6b178e144c61282e11872116460c42e182e206441b78377008230f42898c25178e29ac0b5818f9aae4ac20b8c04106de05c462c836f00820c840b8c17106de144c1c5836f02e2144c614417186de0ddc0b5899b25d20d9a0b5c37306de25b41b9817102d206440b5818f12f906e60b381b8831f1b1c0c786c70d6e25ac4ba89730e3e0b820c7c69d0be617bc303897682e305a40c8837306ee01041b786cd0d820bac5ac8a5316622d1c0e881710ff215c42568b3882e32ca45298b4302ce2cc45a381d10e8a1e3c3f3855f135e496c08a8b3f02e2063a175c37302d201040c88b43168e155c5ae418f8c0e2d32092c373008204940c7855d16b1063e0b4804106ee0644092843906e60dbc1758bd3187a059c0c78a6f18560f546208c5c831f0dbc020812505d61a8462c86070c123124611818f17cd0c862ff8c5485d710e40c88041024a28444d6816702d228740e88195a57228f2092c32105d610e40ca836f024a0df408e836a86fb0d9c1b5c513136904960ca84390642059c1758169024a3cd492192a4824b10e41758169023a144c4f8851305d610e408e81950642059c0c8837706d607444e58305037204944c5436b8a2627e2190c2eb087205a41bb837306de266c190811d0a26)))) (q (q (ReplayFast.packedGroup 6 0x1144453417384262d0c449830b02e525a64b4864b063e1a3c35488290f1e18044af8ee3134d25a618f868f0d5220a43bf89690c022cf492781151c3a33946464969862e0c7c34786a910661d5c414877f0d4e0d7c94c89690c02299c5a484d30d06010418f86a70606493c0fd8115012e0eac2889213128e0e2487083a70be20b1c3508b6d29760a9a4b4c31f0d1e1aa4414877f0c02327c4d1897692c724944aac4191f150c5e18b8b2092670acc11d488d95c224ca3bccab10c162eda34cc2170a9a1694a5e93b10b1204bc51e461192c6182c51945dd8c16342a108c21b0421176615382af08a253da185c30b193d0c5e56985dd063e1aa418b888d0c2220a44ca877f104e25a44c985810bb22aac2a583ef0cb61bc45b8860b154d1846353851f062e223430886990c0a255234cc54516f20c5c4468ad30bba184418f86a90c0620bc3938a990b021de434c83ef13b91de64be877912e118464bd896327321e7c75581fb022a3bdc30889e48d3320a43bf88270cb61a624eec9dd0ef2279a54ecbd511962a72446c31716f2086c4468add17aa2a7654e8ef696f32bfc18bc6a70a3e0c5c511821715a617742dd8b79171717fc4cb4b798a8a0c7c35488290efe17fc4be82e7145a3a8c301865b07de279a2ddc97b132a3aac08a8ef713ca1824519431794461a9c28f82170a8a0c5c2d8c3ed07ea13e42d8431786e637f42dd8133062d2cd633d8b3488bf0dbca0e40e981d2117a327c0290c9d223e33b8b7883b3039c0ec4211911e224c1084b6f8dba2dba012c6bf004929ae2c48a6a8aab01e42aa44d789ae338a5c4c6c10d7e012c02681aa96fb0a1ca7445b19bca16c232cc2c70cb1193e00d864e96f703946eb4013836a004a5bcc3cf1e2d25fe213908283b306d40ec48d3919625fa2ddcde50b751de634b87788dff234c37f42239c46181c1114b318bd62cc2569cad316412c5e70e86012785251e4a3935513792b4e58b8aff0bd62b4a5bbd191233610548d14b7380b62092447c893111d2db611b82d904c9025e04b926696bf026c02d9346968f014c0268d3d04c9278e16e89e306ae04cc5a34b5d8d4219e42e74b5984260dcc1c58c9d05ee2d4c412809b169b0abc5a682ac96a71f342008b4d85b20a125a3c21303064fa45a64b39962e2d1a185c67b06162ce25a6cc9d0426099414692131bc202f469349db80b60ffa1ecc3db07b2276a5a5c28d055d2d1e43d8afe96870dd4a2244eb818613aa4b9c6bb1b46136c4b94b3f85ea1a8c1a68239068a1a140a88d2d10592cee10c805b06312ce66718b34966f22c44168318966b0bdc45883ab119d2ca622293ae82df1524a44810302dd2c166858cad16522d2a3a4cd992751088e2ff8baa842304c43a48c630446084257acd0b1a0a344c565c62103712ad677f897a955b2b543a2c2a119d11ab6356932110520b1c3a28c97055d2486a75892094ff185c6844a7b8a0e206a53cc2e716e128ae29283d491cf2ad456548c391ce314446190b28bbb1a2c2ee47c98cee29fc49e478d9a9e071409f83128bc71bfc10c820b0bc51bfe1ba88f1063204b446745e386ea1e3446783128bb31764556860115611766302860f17550c7e35383930ba21f242ec800b16722cdc3478a7b29064abc90486790b120f4c18f811511621bfc59a45dd8d1a1a3c5ce45d98f9217442ec85dd2672178c10b8b050b4d178e3ee85dd8f9217742f285e31a0a17642e88a79042e169c1f783248bb31f2453d8b3914562cd43e49339042e17442d383d31676176459b8eab022a339457a4b3b8f922cdc548c2e715212ce63e485e50bba28b2548c11d1b7129ee3ee8a798bba1f2454c4a45948a181454845d994f2176453d4b3791462e242ec8b8a966b31942ec8c668423084440d4b318b0e524a569c58729262b72551c3ed05ee22c24e3c683138d229e14682688197229c0658f9b08423e8a544d45d1f0e107c8cb47c98f9202e454487dd8fba17fc3058ad295132a242f281fb0f92228c551879f176e18145594a8995121f223c3c77d0f0e48ca595c5e50bc62892594c2e70d1e4da46ea8a8f022a339464c4a718d02166c5384b2786ee2e3a590c6a70a392c7e05f82e4963b50b409b4ad580aa01640d54a9995aa2a6258dc26f065609a2582c3ef15eb0c942ee85d915e928ae58d85d91669228e51588a295eb2c1464248a391462bd258dcb530bba2cda58cc61113b928ae4518a2a961f17fc6674b038a922c0a582c60318c12c0e36f923a9147228c3e44b01847238fa459c21b116528ae2ec85ff14552bd651685dd13a92b562ff860b16052b16519860512c92b0e10e820d0065168e6a5947b0b452a762c4858b11612a6668a860516092a262c38dc2950b2a2c4794a7f8252318a53ec93d246929de4a481d1142d29c6278867c8e3b071438e4a6f92a618149e14a6b87d648d2415c5a707d620aa534d23f285907e60fc84e294cf180c4f04a65a47e510a530cd89054d14f629e86ce81470064051476389a6143a0eec76303b917562ea80a302dd0cb6196834494bb1a0c35d84d50cf9295e02684fa94a71a0c40d896a949f2fdc41f4a4d80820ab2196c2f5065a055c0808312916304cc526464b9162192a3e4c7c90bc64ce23e4c7c91449293609580329497182c4af444b8a66328c9dd844b26c528f609480328c97) (q (ReplayFast.packedGroup 6 0xfdc5538aa0889f0d5c0b8812d0a260db418c8825003a377433d844e8aa30a54287444f8d3a0db43ae844f192224842a8417182e21482116c9e7019505c61ab817105b608b44ca89c7043612f44e049c79bba09ac17b823a932b378c4ca85f092732ad444d82f905ee2cda116c4bd045a24e443d83f7171524e625e83570bd612a61fb8ab2845b378c0b88357025a0db455a889b05f20bdc59b801d045a08f412a8938845b0db41ab84bd063213e41d28ab282e314841ab812d09520db418980ab05f205c411644a986ae271c17b830d04ca12a44e38357061a09bc25e85eb267213e45534b3d883244624e3c12b0266378c1ab812d06da0c4494489c7041617c43a0475d95321d72556c6a112ea173a544c6bf0cd219cc95b850f14da069a229d331005e114a4f3c4f9296d277e24f84bc8edf277c3b78419084646da4efd1af1f1e10748d64893a5de137401946f3884610748b84359805e0ff2116c66f0ec504b611689df025a0db41ac88930a362a2437682551bce19a43794893912617d432b412d845a277c1ac89e7025a1bb42a4836d06322ab4a44412d845a04b44ef89e706b208a437685490dba0db43428a890e8a069c0e293d095130d6447886750de5279e11689df0dba0d641b6851b0a9a04c4189867517b1277e116836d06ae147c2a486ed045214740988ced280206924e4c305097a00bc22483af250a069a4d3c54d0a9e0fda116c357045912ae4ea89c90956273a3b7cf91082a3e4a116c9a706da08b454482e30ede2de428f474184da12a615f80aa894f129c50d84a913bd08b64d3822d0a8a1d044f38ddc960b2e4c7b2438d9e7a2c141c64741934e1d04116854506da13e418989e78cea502a3a0c22d134e151428b874104362ebc1b689a7041608b42a286290266378c4f3874109e62eac13682db16792eae36f836d17552ebe00582cb2815289e51c85e1144d2eae11e83bc8e8308b41b686df0e812e969b983bc95672a9c99c438d871a3cfa196c21b15fd08b628f86a7134e0e7c116832c93831e3499c45cd8b9a27024f3c8cf1565129e25384ad13cd18a631484fa973b152c23f4b99973216b42d7919c973344ac2d59134972b468c8c8846320312bd636e8c5315e92e4e895841d225d21c67cf88711f492e3615e827e9717032c99c4b7986da0d645b9c6dd07792db602d8b1c96ab035c06f8fec934f269c28e49fb91c62bfa3c0c78113f52d26240943495c7209418c44ef89de2b8a568ca99060a2b442624b3d8b1a1724a1183d096433d7c7b084151eb927ee5908f6c85d727ec60e82eb18e52c867b384151ed11e063c08423083a44f23c0c78122892c2601c803700052aae7bc84151ef517366408aaa8197032c2e64b05884610648564af58f360ed2570c2f307692b4e11f85ca959710748f145f9a3ba475c2fc915c9513013c909813306311dbe36f876e8f1b2a243c64aa7976a2a9c7498f868beb13e41f485f4932b0db45ef821b132a390a4f1c3ef09791f760f08775045508b628b822d13c61f72564c503233908b62ff822c8f1b3e2c8d1841d233508b6471929d045a1d7215cc4f7192108b64f18c5306b20ae4574836d0f1a4884116894d1476286c4d586f5141d2ad633c858d0b1e2ace4588312845b2dc45d9822d15652ac62ed8a20955731fc6454aa79cf210547c04a9981a24e42533c3110626016490849958b3a2a8c6ee432d932a269c1ab832c94a3016c3dc802f026d0cb619689e316190cb65aa836d141a2c3215cce750d3e0bd4a7186dd06b20db415c839104860cb251eca8916ed16c62d88e46941b391c10f89dd96e60c624e0cc7d190d269e47183590dba0db450683bc932b265462a49a38d360d6c6914995a67e238c6224977a60e3d524b8c93d1062358a4b4cd1d0c162c223e4c8cb07de1f22446cef711960fbc2a5947d268e015427192c9013e02fc0778c070ff51f3620087cd056252ea37fcd2b1ace05fa356c3831ad91a3e77b83ef25920884271462587de1c0a2facb350625140610785a488a3195c44983ed0dfd0e9e70e9056862f4ba44da43039dee2f540dcc12f025224f20b9cdf9126e50f20a2c14502e626520c1c0b9042e17620b9cb8b028b05143088173028a0c7c34786a910661d5c414878f062e01040dc8213030506e618b804102e6051418f868f0d5220cc3ab88290f1e1dfc4bd830303f6060e81d89a882e727040a2c45102e62ce418f868f0d52060c41987570bfe209c8f98287028a28ea0b9c451063e1a3c35488290efe06e40b985ff032a493c4be4195832a27e20b9c31f02e606e40c18317042e17fc28880410d1e1aa4414877f0c060e9c528888d0bea1ab408a8be6874f493c08a8be713cd06e618f817303060e9c59c845104360dd434786a910661d5c41391f310521e3c81d85ff050e304c0a2cdeb03722b2c99a94070c4a06d44878144874f0e9c228c5ff15890e9e353835f03060c7c34786a910661d5c41391f310521dfc0b98317042e02e402085d9058e0e9c4d194070a010e9e2ff8ab5263a2d6a108c2110a410c2e2ff86051591060e2ff89c282e72bfc94c860102e62ce418541738c0205cc27385ff160905ce0b9860113e505ce4b48aff0d1e0c5c18f86a910661d5c94c860102e614440c1430b8bfe2bd20c1cb390d4e17c41098373128e0e9c1638183055e) (ReplayFast.packedGroup 6 0x9a109d33907ee2a9ca8c8550842319ec350850f05f236640aa42018cf6178c6cd850e8257007c10085e32946153c09542018062007c2ec8213040229ac57f4201803e17640188213042227ec1004279871632c465a421384262d4a108c27904220ce428f858d0b610846006801f04f217640a285ed179221ec99c86e1072a08441e380231ca108462f6858d0cae08449ee8518842317b42a7801d005e00ac4e485190ede093c55642078b5a16ac89b4201842217c2002c201000a081a2ecc5f9001a051465045b18bda4c0a21ad01f2382118c8d9412b886a04aa13cc01f0c5218c44d185d9003e16c413c86290c6217b434d866f1676141c471802f150a05cc57f466f8c62153ca4f84790bc6126c2c693ae8c5300341ca82790046007c2d886e11ca109e62d8801f001a02142f18145093a18dc31882c10c5217b434d82788c5300341ca8bc90dc2394433a8c7b05a2096c47845b18b6217e64718c9e8beb2ffc621837b1751176642e85e28b63007c2d88213168614822d8c63110f6183229ec2410f191116222891489ff00740188085091650d2248c6950dae2bc4420444589220e0c5b28bc4871732ec6598cb8865b4b2c1534311922e2f0c1bf838116c509e62c68b2882db09bc499826a8257235c44340918fe62592013c1451619007e013809100e2007c5718213004e0244038801f065a2b8a061cb2b144d007e0138091051a03c4a5780270122007c079828d02560c44189821b018504ae0138091017e0034a0b866f016e01c4467801f0a8a04ac27f947d0c1904ae013809101e60034a0b828d003e145c27c830d01860e940a28a8b0265030e27c860d0a8a37fc2bc4027825610d4006812b072a02dc13c8017004e04dc27c80c3005205b410d83a5088905b609580c5002e009c0068395016e09e409b84f9010a01fc99c8aa7173a1302095c12b02da0e2c10989dd193a19d4506801f0a7a075464f453d904a014c36285770902327a0b6c9fb02d913ae35d853c82db04ac006839515fe086c4ee83a50c620514099cbc902d2461a095c12b0b62288a095c01f0a8a04ac18c8629043617d464f412b89f204cc0958aff043624f42d2401f801a05b42758279003e2144435887510aa212c37a886684f301fc04080830e02212a0b6c74902da2d645068c9e82db1d241c58c9d05ee22c410985f90b6213e427b9339154e3274109867b0bf219e40b682790bb11d263a489fb0a411d26196831906222bfc33c8aa30b491d163d289b08e832d74127833884f309bc1888675001a1a142f682788e5b034458f416d897a05b40b545f981220a342dfc0f1055d137606680bb05c911463038946889f29dc4df444585ca27b21e8cdf70a1d0db612a80aa86c3185453f43578fea143a179c5bf0d4207963a4833882db11141e8412d9a22180469040618c16183c512400d80c20032048c04f2426013418c40618cea1af4048836d06ae48a418982530e5900361ab8091025a13f41b6839f0d0a018418d94e3001a0d8417a86a504a609040558b79068a0de4146921304b624940a888b3059a082c05b80bf01aa1e8c1e5861d167e2014717800b05e605b42fc915d228e47748bc8b7d03c905b62278bd7082a1ecc2e69337268645848a6917b206a05b4698444fa282473c6be91d485e7478c8a591df1afa476a030c0611bc6178c00e8091242602f405d82e3073a02aa030c2f301221a146f1928904362f7c337867905ee01840268b1d07da1692179caff01220db410982dd1695032620a91d481230db4342835701220324a71836105e6373c2a486df0dda08a41c8838f27a21d1442c93ba85e70324048835719da538c290844f1ce903260488357025a0db406486ed05e619d4188823d27762a2475d42f381221dc4064cde305e602441ab836d0bc6084c16e803116860322179caff11c602441ab8aff08a21482116c6850be213742f140c995ea1482048c36d06ae08b433a831104360db41ab80c90dbe08b433a8311174a2b84048822d06da0d5c33a8311025a032428a86710cd20b6c12a942305961714005422d86ae03243a0822d01921b7c1ab812d06da1a1464786a505ea538c1b68a67047a0d12116c0c90dbe0d5c1b683bd05e6032410d822d0eba1d2c1fb475d81920d5c179875d04aa086c3a59339147a5464670475d86da03241ab86df076d0bce06483570e820b74179474186da1b7c1de42f386ae0324116836d0632377433c866f0d0a2db42d28afe845b144409640c986ae0e2406441718d7e1aec0118c5f16910246011843b05e608f404840c9845a238c1ab822d02e22bfc1b6933b042649c404b80c8845b08b4166874088f701fc042847a8e8308b41b688b315fd0cee8ee8acb1f5d08b6290817106ae04b41b68de30bea3bcc095822d0676086c105882d0be21d0416d82e317160c140aa896f0ec619ac9ee433b86da0d5c6f185f5025a134c6ee8a9d0cf20bdc59a93390be20f443a089a5019508b60b883571bc60db42fa8ef3025604cc09684d310f624e455a933907a21114116833b02d60924065433b8d4202ac19d8762845b1a846f184d30e922ab20b8c357025a0db40b894e305ea1a9411685131cea299ca01422d82e20db44598b390be205c4006836d11660b3425e822d1541113e12a8b7882e3113c1ab8171025a144c25e88e30426))) (q (ReplayFast.packedGroup 6 0x7068c28f8b2336469c80c84930382244a46bc35111c21b7c46b48f5a256124c8984639890618e48cd849523552386470851e91e3228c8fc48e3832a29cc30d862c85d718c42e682eb235123861a886dd11af32f457f4655a42647bc52b44e98caa13a2467cbb127ae0aaa459c5e90be509c61bb809d285209c40d39471079921c62808b4c905b4e7c438841d08464722280c58b0a01131e2638b068d4b1aec2a0933a8c4b37e404b812a85530b3c15443438d4a20b21a0c341068609240808625026922c610b8a4127d227aa089c2fd0225223e34f86db0be5223636f8439161917ae2f5936c910f0a3c8a8487b8ab215b465f92fc82df16640b7430b86162b1a43acab113a121ae34f85e916011aae34f85130eb2208411294ef0d55219e1f583f31061215630d8d0e90a324dc23e43158d460c523eac5410fa904ae09584bc909717b47b847b3847200143d98d4b2a0a09aa41cc6dd197920b617e949c904b09f426b41a98a9a04bc0d48c62872350bc9d942f389ae0eac90d40a38dbe1bb41148ae705b60e4417980a281ff1aec11c80ff28ea14d4410c69f0cfe200e33b867b1415050ea3a922081ff08e49b7833f177e050c07f47f58e0613545d3812904e200ca3f9c24f06891ece17e81010f151ec65278d068cbb156441c44cb89961a5c32e47a5a226445420e8b208f47514441e42758d8a09d23c5c23926dd1de602c8224862b0c549b74771a5e625ea3b7c8f905c9044e26f81128ebb026c27143cb8d063dbc1e5402b802e00ac1fe949e8eb300b417d823128cd17662ec82a680df10fc03740998a9e02649664731813a0ddc2a78ce50e62069a3aac0d9104107b60f680328e973e2c28c9018873b4e941ce4749a57e0eda3a0d45111e51cfe2f880ca8e6f04bc67d4731820651ea380cd9905ae508ca1e46ff8cd24b8a379cad504490bce26a82f28147175405192848de346ec2d991388d1718046d7468780b21cfc09a42e985d229e2337c82910661dfc3c787570dfd0cb61968b4c87b327844f983d713a108061ec82008caf0b8c16d890901a518ae90991ef009a1c0a014c01b0051127624e888e872f067c0678395047220141cb8247254e0e22314ca5d135d189602c8b468b8300142e04529856e26ca207c00510050bc60738c56805300a420741b7836e14a2148c29105e1112e3498b1483f313ec02f81f885e7373c2a4844b05e5029605295168c230dc43d845f98d7636d426a896a8beb25ec4458c10865b014c19645e389a21bc22efc6710b4906e6068878a82df19dc0dc8c628147028c0b745d58a920dc42ea4459a85a11622ecd3e904c905be2a4816f135916b616e81608b3f0474708930b0d5110a61e984288b1b15447138a328aa317fc30489e48a33491c41b41db8742076a222c4450a4e102447344ef8d9a0aba25bc1e10eb112ae1499010865b0cb429780bd0509129e54a93d3027d1196743877887bb18ac39b438b958a17fc3084015878a0054678434d8c4a223219cc54528f90c560809466813f015c5a64005813e238c51b8004859b3df43798aaa8587216490b427188ca1124a13409f800a0b3404f414f829e2d84a4d421ba33646444b18b76813f027c586414385860dca05bc0b72425027e006809f059a0512083c4a70955027e57f821b001a09c41a688b305ea0c5447886cd15ba2a7408385a50cee19ac2c4809f067208d41b98343152a14d2083caff043609c41a6831515ba2a7402d82f511e204dc080800d020e1664a47945f11ea4e1a083caff043609c41a6831515ba2a7402d82f511e204dc08383d3022a22cc36088a30d0a19f434386a91052189c277409fa68e014c0a1809f08f202fc98c433985ea23c41a293ff06710dce996853486b703cc132433985ea0d04006831527ae0d14915826486431a343458cc885db0bb4303860f15810bb655e860b180509c60068144825b292c51241278bea24b45bf401f91c23ab42118730800b007c1ad800d028a28e4006801f06b605141c58301025a164c00683950436007c1ad814517920ce431881692222049c14380050eaa4bb419083731ada20fc3c789d70bb6471412f824d05da44ec13885ff1dce479c6074321828a0c82093c145024d0e2e2ff8d2486e70514517433990f604b60068145003e0d6c096800d003e0d6c0a283198c0e12da189ca091a250be69da8a3485e72fac069422d8136017a10cc4f914a1084e350851c8393072442c4211a70205b2105ca8108122a32100c9cb07ba2742099d4b102d9009e57c860f0c0e2bea00fc01f11c604ca00fc00d003e0dcc01341e58d9a120423f830501e625ba099c01f06e62bfa095d35b08fd031e2328534803f031c471801f193a2bfa00fc12b003e031c33a8d46818f031c318800d028a0e5409941278c16259a063c0c70632086c095820103c9031e063812b0402049c00f42018db6268a0f2c00d028a4aa2093c1310a39031e095801f0a921a140f288f10626082c10c812712e6080410885e3018e5282108c02b05e5080600f81e50626049c4788219041621ec09585150a92003412d8201005601fc2cf4201872a08b40a28bc905a1079600f86a104021a8433d821105f20792108c00d025614542f5801f0422178c0a2890a84230844006812b0a2a17ac00f851105ee19e433d86a10e82177c18c821316a6) (q (ReplayFast.packedGroup 6 0x18c487a439799b6335a1a0c5ef0682010428f43418bde02cc1a0434994aa0d060e58520833f02cc0cf8041039629542f78520833f05842c4866b0cf217bc10b8025017202cc340819f1dee152c28f8e190ba20014357882723e6051408a8c35072e0d041f585f48683152c00286d706f20d0412684a7069248845af9226872f0e5c1e683eb8bfe28ea1e6c6210c2e1dc498b8c08872f25ec4458722802b01f400a42c38bfe4f0a158c6cf08ee0aba0cfc5ef0a39058610b8bd50bde02cc340852123fa0486020851c816719c435d86c10172085c95786310b4a048401180b3055e098412f8388824319d433485ad02c2067c1ca839704be0482012c681013a0ac49008671004a4ad2158d4190c721af4672837713de040c040809d0d020ac410783eb133250a41e6930f1a690ac6672837713de040c2e3840105620ddc4f7808119ca040c41583030c721af404e868102ea52ec26d853105863c6a31cc37713de02043368217080218e40ba863d088e26e231ec54f0a6518e6a0c837713de339408185c7a50a02ec067930f287a15dc2e345e7a61e4a1a2e3c4c5287916ce1bf809d0b661e843bf878f02fe4c6ca6445b3a79e0b1c4f7840102be35a22a2cd170bfe346a276c469097a145c1fb44c7a3522b2485243a5874a18c2235c59d07ed11362ac863d098d10de2ac87bf1a0d0f0e1e1845d0bce33d4046443389f251ea1e5c4f107f90e4600d84328193477406491e286db062480c43598be2002c83d434583f61ea219fc69b11650c8e34a83232862496219ec5870bd21a6c56942218f4e2bfa05bc017016d083e110820f00650c2607d8f1485e716cc24a92ac85d701f42469356814b02940d5409f80ba027a16fcf851f1214947a3427384e6105c2128f4c83d307a4002822485a301040b582ae8543036c6974011a5864b74281849300223c7214bc46b0d9d09ee4db8a0084e7439c20f8f4a84e30e541688445086d075636d81d4845b00641ac41c1879a11320a7c0bd1069050e24b8495233104fe97f906a81ff27645188409140d029e14680a5a83e5412051c0a30112147c28d80a50c86212c2f686c501fe029c7b78314814f190c36285ed0d3e1d64410808909f626741e5802f05fa543c0a793d704da50541468385017e32aa052c0a30a3e208404480a5027e146c2a6851f014e195209fc0a50a3e1a7c0518089027e541c026827d134104fe146851f0d3e050c09f86c50d9a17cc130825b055d050e09f851b0a96183209fc51f0a36208427d80512426029e05d945f0721029604480a30a3e1a7c3ac851b0636029405386b9045a04fc0a187f5097a18c455392210b9a42840cb8f8d233a429445a901a827f153448c86b304da09ac16f82a1025628f417540a78a9a1a7c3ac88210cfe318c053837713160cfca61834510de312c0d293d728e22e444b68264814f153435581c0814b0224051851f10421a7c28d813f014e1ae413e822d014a0b3c30c8a10814b146c27b851f04d6099435980a503960a8c9a3422d8d3e1d643bc81c184ca13749eb8390827f1a7c0a1853f067e0d146a78534814f028c28f88210d3e1d6433f851b014a20940e040a395fe327c28f869f0462029c2f986c7027e028c1238241169504fe28d86c50a3e1a7c33f813f025e04a435c803302e60c14138413f813a018a051c2390a3e029c28d869f0be61b1c362867f104a08b410c84f304e604fc05182ce827f08e404b813f025509ce28f869f0be61b1433f8481027f014c09f422d8472147c053851b104a1a7c33f8231267208b410a82cf1036028a116c2390f1a08c428f851b0d3e19fc137816b04e6206c278822c84e7146c05182f28383028c4e240a78472147c34f867f0462093c12482430802029c09c854b04f60c140e08783050e0abc3758e2b04e614d44ff8f89202e13b469f427b846208e412482430802029c10c81390a96147c34f867f09020706029881b027f028c09a40a78a36090c12782310a96029c3ae8914814f08e412482430802209428f869f0cfe08c41f884f1014600ca052c4bd020e27fc8d040a385fa4912044c8d70f4e14741a8813f11ae15a444688a3014e17ac19e830901460a340278253203203cca2890e104f602245bb85cc81470d44053888d1146235c09f8545116217ac19e83092266087418d826d1f160a5c8ac923925da1c140e080a3014a4064599836d043624d21b6c08921c1070634081c129250cf62a289170b1a0cf449283ef051a483a184cc3511460d440fd821d0b3a24d408a836d0d520de4414877f061225ec9a4855d14750cf6340835104ca16345ea81c1875a03da09fc90b11ad029e46b80a7049e09043d383390a39029e46b87a70a3a235c3d3868106a2147c36f88b1014e0dc48ff80a2814f0d4446b8239111a228c053823503820ce411e8639027d0ce62c681b787de169a09fcf8b0636539c8b58783027e038485181b7219107061a887a70472147c11a82490486539c2c6878317aa0fbc42c948f154e0de42e691f713b1029e46b87a70a3a08c446b835112160ce42a288b1111a228c48b821d047a090c40d84e31062171c538833d0dda029c0e049179dee163248ac05f09c5223646b8351121622c4446490b8f4e147a3bac7751dcd23e648e8dd084f745b489a91ab233a09ec8d248038cda200a470c6c51b2d) (ReplayFast.packedGroup 6 0x3d9401b80d702c644a404380ef0a9206142b4815f17fa069c3a783752712023422b813a84d7058c89481d9800247ba0b1c1d901ba035c0b1912e83b30f4c07781850ad2000489894b11eca433c0da81d70ea2188c6f88b3282c724947b2406f81ce01ba0a7c7e11ec90416000845708c614bc7fc40efa19e0004a5881d9020a03bc0068745127503be08280ef0271041600094b11eca04148948185029e44bc0b1887f1ff1058e0b181850002014c0cb90bf00f206bc4ea921301ce3d943db87050e161c4c0eb84a50ec1053e4928f6501be09ac85f814f05421c143ad84bd186e44c4896912b08ae5262150c105225224947b2803d03b201aa0a7c105225224947b2803d030a053a135c105225224947b2803d030a065c0a7cff9029e023438a862303b22cca0a7c00108ae1174261814f12de44b20ecc1051be104f61738787249d0416077851b000247bc08284bd020e44ba082c4fd027a44ac0778e591eca0764897847308d23fe48968105083e44cc290805b0d663a64a3d41d9a256107486791310ad6273a09ec1d901de08b429080011cae396434e94b102790766077851a827b50b42cc859b04d503be077912f027a03bc89784f92252058c273800129623d9401e87b70e0e1c243f183e682c700042118155a9623d9209ec4f908c244a2077c0ef0979041640c8b3281df115c86784e7124a13e47b291291be2037c01e806b0e0e1c241ef912a81db0014044815a81d30404219408f81ba12cc0464013800254048989063000247bc8948047217e061c027828d2426001487d8ff90342007406c83c3225a004c8998261224607fc38888f506c9004e87d91291cae39642cb801302ae056406788031e2d004e02384fd225623d41e0841710461f941f1400180263fe40758f652262433c047912f01d2122400080ef01aa02ec9f787051a6a0d9485f4013a262433c047912f0ad6122407780d500ee004a074c52301d203b485f81051ff206248674105800219ec29180ed0a6a15043669221217e03a40c290cf030e418c0828f39027a0c3417b832c81db03a40c2800101762a1a074d0cf01da3fe4047912f2262122400080ef01aa02ec2b581b502c6449c0aa909703b244a415085610fe24c4c45580e8854344c40f4c5032255076623193f11021058e89881b5011e44bc2b580d503ae44c40da808f225e15ac244874d0fde158c3698a8b226903b6047912f2262122400080d5017603b489190cf0ad606d40b18155224e0e840ec874d0fde0d942b081e9217d0556085833702a9058e047912f2262433c2b580eb01aa425c3b487510c463d9407793ee81d3418c002810508650006047912f226200042b590ce800344c40008ff9219e01dc047912f091203bc06a8013817e004c3e784b108ae116c23183a522590006895913101de023c89780ed2246433c000912d00fa03a489a864705e103a6898912d219e06d40758f65011e44bc05f80bd2646058a000d0cf036a03b4891808f225e122407780d5017e395c00084b10f8e03a422b9133226a0d9c88e8d2f079a4d3c15043679c3e0d9c91e85bd09fd0f3605f83c1074b2c4c89442a181de023c89780ed224603a489a80eb1eca1e5c2d494508003433c0758f65011e44bc07780d5000107a627e947480031f443e786230026000403540ef811e44bc582912b01e203ac20a841b22463fe48679129226601dc0778711002644c2077c05103d2115c22d912d078e03bc1fc84f920c507a670d825b21f503be1e68edf0b3a43ea047c0ef01e63fe47b2883701e6433c0778ff901ea448c06a87050e0e188c9c483a507d6022c8318f65006e01dc8958df111ea107c27c805b16f60a848999127223a023c87d8e1b03fe115c0c28189245e35bc85f408f88d6167422b81e9050e023a1d2c0ef1ff2433c04583a520c5022e383938901150e9689583a5226a02ec47a870525ba0fcc27e913100221e0c84b43f38816208ca6f83bf225244b4234836687d706d489843cd87f61ee422b8e0120c50e960798f6501de3fe401b8077219e03548988497036a4a6a0e8c9f103a224fa1cbcdbf1b7a1b3a0b0c5e902c10d2634091fe868318c48d542e998a62dbc31885ac8587298c445421383f6267a0efc1df056e1c020efc40115ae37ea0dbc2c9101d067e5358ac31055058634f867f0d761ce42c383f310ce19f4245859519e5048634d8212809302cc0128681000a02e410b8049255e169c0db857b0cd60f4c0b0819f008204e409085f3087218c41ca81df13aa0654161907f210a107c20d8f33070a4202161c8e714ea0c4434b84090fb6132c84682e90da62d6a0efc395000a04e40ef82b10586239c2ed85268587421c83f86450b9a107c836825d1e650ac631685db040b1f944e541df82720b0c1ca9091040a421430d861504f2073c4bd81df182108161ca88e7210904860db8120833f1a0405982170092169ca4186cf08ee2d320b0c36f05ba0ac2024c0b30bde01241b78348809317bc05c819f0a8a02cc340834123fa01041cb80490812275a024c19f02c217bc05c85990682085c059868123fa151c090820502d201041cb85450af6164c1e686970ba216d440088070efe1cec024420582c2166410b83a4809300148ce91cd2236098c126835f00923ea48a4831b0f32081432d8508879b17bc0cf80b902d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc6b1858b0082134c10b82f507ea113427d805316991136362832c85eb027c0598d630b12010410b8db312e20d0c22582f504920ce217ac2170bb1027e33c809f256a0bd217dc269064e09ba17acc9f013e0bf417d82f50cf2134c2a5949f08ba3a7c019813527ba27d4224844c813f144404f84f909ea163426b8da51061027e17d8041013d117602084d301360eac02c8b4c88b702ac370444d85fa2f84942444b851a16fc909443f81860db221ec68110ce166c2704437a2ce45fc1d090d8881716249ee43fba55232840128b0c87e72c5c6d58dad0d9d0fae9f081a30cf90f9e05e93fa84e709cc5164383980a178c5a7434d8196097c55343198ba6175c4ea41d1800a0bc20b3c1d11369058630485ff063205842ac860719ce059ca6586d50fce18fc5de43198c0e05841f3844d063217fc6608c450d4a2bfa139c607144107a62ff89f682c30f9c1f5837f070611342ac836d095a09cc0f484370ada1fe43bf87e72996058400683f3030a25eca56817f125204540fd834d2a1232ba1f9c77f12f652b40bf8b0d196e0454150416198aa231c6268c3b02c22e121f5c5590d261ca441f88450efe1e3c39e9261089615bc25683eb07e6001459643f3801a15721f5d4c9030e05fa1f3ccc107d60f9c60b84ad03d230821f3cc5307cd0fae22689e887cf0db4256827303d2326a1f1ccf919ed0d7e002835e87c326ac2ff89a887bf0d5400283cd8a26028a1a9c35307110db61b689d2879715245934273895a21ea101c27304050f2635d85e687870f241e541a38216068a150c8cb054100a60168028876300ec94d43a58d0617e21bac49b29710db62ff89d486cf228c3574365925205fc19bc1fb022a245a196c0490b190ca676180a2861b0b74520821729c90bde34d85e91c7d0bc62ae8b4485d71b1c362876e856f1adc83b42a18a961a3a135c26b2a162a32135c5d70bb62a3a107cd61040b3bf420c8eec840743cc87584191ea907a630b843683b32f542c641d78aba25f20d7c5a7246a162456141ad835a3d340728f7a835b038406f90d283470ca40ac419d840a18b42048940831351cc2d041638ae241ea0a7d0c906da438209bc6911cbd048e2c485a4820b2e640d140e78d021ed206ecb230555035e281895a81430a34052408f804a1632043c0530206065c09a405b80620074112404ba9823e32009c37f11e100463fe8b32801f02f415b90648003433c898800f225e15ac0738001225a123c0da807d00b6418c9ab8809262606140c390bf152a425c02d906301f644c478e912a801f00448948001225a016c831800f1ff2117470093890095003e008912b001e0a346f8400f80b6418c0089129008e44c40da8001225a003c175934f0c4601aca6f80131ec901be67a843c809700048969131091e06d403e92d5001f036406f800f1ff1004e898805b010e140c0094011a262004484b81e900b6418c07d8001225a123c0da807d1cae3964a0880d901be3fe47b2804b08e6360c4ef4011870a01bc85f80110a46070a008d12b070a3d9406f805b20c60044000912d1ffa1c14385875b0e2633c409b8457097901be7b2805b20c600048968a2b2261004602d9063030a06345218ff8800300047fc90cf00b6418c0c6808f093204140a7400f851a3d92000d12b002211b489780012252105424390cf01ce115c02d90632262003c0da856b03ae12c40c387d1217e4d3c0438bd68023433c0a7912f01ce00048949131091206d42b5800f03ae061455d8f65084601bc51f400fa2561d34007800122521d4431187b71eca4d3c89890cf00b62f5c04380110027004c84b400f80020624894400180b6418c0008ff902c6023c0c690ce8003015c000846f0142194c1e38e5907f22464007912f093215dc25f400f800211bc329805701420f1c1fc8bef0b26139c02d906303b23d9401c818522560a1c042841d01c601ac383857f0dee048c07c800f041e080c87d408fa25e037402d9063007e06747b2808f225a350c6a9408f81ae023a0cec1d9011f44bc894808f03131054895408fa25e44a402d9063007e44ac40887150f5e118c04783c107c1023e2438463082a023a06bc0d7225e058e234814e81af035c0ec8f6481af058c89890cf00b6418c0c6856b01ad058e250800123de2c12082c05b20c6000423681051ff21c5c06c818d0e2604dc262414f8932000426041378ad20fac0eb410580b6418c22b846d1c023fe2077c5232409021e27e850328ea425a02dc00101de52c47b285692256016c8978b05090e038c082912909f2021c22b84b1029e1f42043c1052252038c04380ef0ad2000459294a91ff20f1c599912d0e1e116c0d6405b82c644a40438a431ff213e402d80ef2262433c2ba89e713fa04dc23490bf1ad644b40c485251285058e8679131036a0004a588f6501be23d48958419007a0556035862310b64d5a082c08701de15a408287b7087e1eb2043c0ef0ad200040c280871ff2065c86790bf035e058c894819d225e039c0eb87510c461edc0aa419d810e3fe40ce82a082c7021c7fc819d01de058c0438ff9219e065c85f81af030a03bc2b4912f01ce075c3a8862303b23d9458293ee810f03bc0c2856904d63d948678087160a035e06b8b330e1644c438983b0810f021c85f8199054303bc0b1ce571cb2127a043d0cf04d6) (q (ReplayFast.packedGroup 6 0x227409288b8815f06a40578906824b241c0d4807900f654240fd883a80eb002409280750bfe220203ac07900f601d45b38743250617fc5f888b680eb04c403a41258bfe04c40d4800906ae01e403b807b110222dc46288fb17e21e54397860911aa07544bd81930a2e2372057c21f2a1100260d4813103d6049400480ae824b0534004885306fe01e403d83690f1e1e8409283a2829b0024448860b125d04964268857059221ca058c46d183d02be442860b119101d62ff88c4801304941dd80750aaa01dc03e807b2006002480e945f1301002603e807500ee0eec0e0903102ee05d42aa81c31faa40bc00480b1015e08bc36984fd119a22f446d837b029a182430183dc838305dc0ba83bb00ea15540e1807d00ee40bc0e0869d0a26143c26f928509863fcc816856b087623fa0e0c3bb00ee01f403a85550e3a40740ba81c31faa077c8174177824a01f403a8077077605d42aa81c31faa40bc03d900306ee153c012847d2852521480e817720620af454d81c103bf1104281902683831a6c03e80771b1619fc2898ed9103e0b420bbc377077601f403b807500f6400c2a79485203a1134012902f0da60f22092c175077601d42aa807d00ee01ec80180d1019e159a03ac17507760a140bb8c8900ee01ec03a871d1ffe077c03d80771912070c7e890051af207040928503088105de1dd8c8906ee05dc9ec82aa82ef01dc1dd807b200e40146448d7902ea3ffc0bb822f03820094486860708990a160ba931105fe2ec41428175077601e403e80771fca3f9c7ef822f0da6144c46688bd11ee237c1bd8b5711521fb43a98fdd251a0d3c44f42ff82ea4c3a117c6d3088223fc2a988f682ef01dc03d9007200a1b4c7ff417585fe0094229837705fe0eec012845b02ea233c03a807d00ee077c4818177203a1174818417785fe0094481822f06ee0eec22d8531089201d40ef8377004a116c0ba88cf00ee05dc810861726b905de03a86bb03be0ddc012845b02ee19fc03b844d0c2e40cc2ac84410d3a0b3c3e6445b8a8601e403b807b0aaa3f6c66994851fce3f7c22986d30da2116c22ec617089b1134464445b80f201ec45b93cb1189114e4868601124d1136497837f1171110645f88eb06fe22ba21dc07900fa01ec46088ed02ba32a43f58bf08383070c33f869d1db2143c0e080cf24150f26303890c8777027417fc2ff0c12180c48f42ff91b217fc46a422f845e23f20f5c2ff06ee07ac6a34285a61e4cbc94241eb80fa01dc03d86bb1bd20a146bc81eb1b150a166f492bd0d7602741dd82bb050a008c0689434877737a499386f885ff21340b0c60b10e504c609881a90a2e00340b083710a92028403e807b1a8e1aec6f483bb087607ae99783c882c304c40d4800d03d6075c0b086df109a0dbc17f4357888237a217fc67f09d621245dc886483d704c40d4851710bd058628b885f001a0584143851710920dc42a480a11a8e01ec6f487cb077505860b0874724821f640eb811d1dd5058603c80770326075a098c869026206a4002807910ca058442f851310c20db4268855327b61fa43b5926f03d505860eb807d00f22d5c3f68753251a214a098c1a9000a21cc098816083d7314c48741618c16182444186a5115904c643986dd0cfe058430881d700f201dc94687950e5e064c098416190e607ac117816126be4a343a988470a260bfc2ff892685ff17fc4528d1f11d1058636e867f02c107ae0f5887282c32254289816083d717fc35d807503d62372117c5ff11f504c630586090261058644f88970c22058443c41eb8a2602220d4c92b0bfe248a098c87d0d4a21da097c6830a41005e00b852c8253152c99d40dd81ba153402081a5013e04bc0948394825f08bc094c12f01ba010426981a9026204a417f835705ba07aa1abc90912e90bfe288854d09f2037422f8357097a010426981a9030604a4289890909120bfc49e8b8a85ff242427c82ff267214442a684f901ba117c1ab84bd0082134c0d481830a26122406542ff825e04c4094851309a6010406e81a9013e1a0c280923500660bfc9fb848883d7027c02084d30d061a8444d82ff03d629821abc09d025637e2117c4f90082153406e84d30352060c289809f06be05145e48197a2fa3dfc1b6841922fd060e90980eb034d04be06e809f09a61aec3348357004627d422940dd8a2611840988197025204bc040809f09a61a0c11781830d4225d406e899b0712226c17f81eb08990376020809f08c2065c117818301ba05141ca845b17923ac222dc08108c204bc09489750d4204c40cb809f09a61a0c44d82ff03d612ba06ec0dd0155060e1178461032e04bc04f8a6d01020104143863108ba122422d84771336060c00591ab214640648709191172a468c0d8921488ef117422d849906d9116e288822f08c2065c094854d013e010418284bd08ee4a1c6fd81cb1646116a24cc08108ba12241178a3c89131a642f8447781ea04aa22ec4f908c108be288809f06be11840cb82dd00820aac04f835f08c2065c95582dd00822c8c1dc86bd24e2117412b82590d060a1499c80bd01a208bc70a80ca88c7484c07581aa88c333942c6445da7ea0aba04fc09f144511366c48a4c880337e4a148401093205aa17ac7a51642108c59e409f842e245c05985110082027c28984f7171e0d44370409f813e) (ReplayFast.packedGroup 6 0x1bc2468f0b16d20f1c2348d9313b601941cb406f9ac2003c75480e103bd016e102823f0cbe096433185cb0cfe016c2a286310e362f9202dc205038e08fc32f82590cc601742e5833107a61a043418685063e18c477e8f0b1ac23c7c24683c504f20b241fb93791052115c239805b0c4e364c143905d00de1e220e3c20506da09640e340c386da1a0433f80c286631a0434183c708d20ffa102cd45040a090c7628eb704bf107c1b6420584be3acc6a2800f0d021a0c342826d08d64de422b820500b60b6e143851885af10941b6425f9a8a3adc107c41906d9081675984731afd061e03381870409071e1078187830e3c3c6a84187882e107c6a6412f884a10846ac402b86da1b2434086831e26358420a8eed07ee08b4327805110a1003e847802b001e091432f86cb0d8619941e883b6805704bc1d186630cbe0db40c380c5019e0ee401585ca830f003c32b80c1025e003c17182db0d961b0c0668569038e095412f8e311a8a061c1db8e0d030a222447c41c78746198c32f85ca825f003c171867f04ba52c40c3812f051a52220c3c6c90d021b2c36186830d0a04e41f9400f8746061c31d84dd001e09241dc800f06da0984015c25f06d1003e0c383a30c76137400782e501e2071c015836d0fee3b1475e84271a89003e331865f01a2003a0e3c4dd0c76198c32f80f505ae5194172418780561a0433f8187087e0cc20c3c3c900560e6c0e381c50ba2095412f82610cfe1a140978dd11c6235147068def0ad200ec06f891d05f2075c3e181871da50e6e16c839a87930f2401587f6879300ac757867f028a2f22066c67f025d00ae0158153019a0e8c36486630cce1b0c33f868304721e2c12f90a90a424e6c2bc43bb88ae3802015c3a30cfe08e4015812f0d921b0c2bc402b8d921a0434180f50772031401584c08773198c32f82d70b9d0e8e1d183b18cfe1a042f843a38cfe0be4340831f0c623c7c1d1868b06ff0dfc31086151a250e8e18f86311e3e1a041d1836186c2340a1d1c6010c0e34521b0c3611a090dfe42a8d0a86f74a3c1b643699a8a0d7e75e841d1d6d0226002808886af1034320880e866f415419b8ed2869f0a34a588aec866b1b7c05983ca86670ddc2d9409981320892142c3330c160a12199cac10bfe2afa198c35f1d89063e2c285830e32063a187c405126101566ed80550aca4022183d2910ef2000a17fc6a70be10bee2ff8a4885e7075c3cf846485a328746014207840e1a22063cdc5018d0b261b3940e83b32c3c668416f867205bc0ec4207840e1bc2091c3ed02450af611c947520850a163028c0c845f151c0598f40843f1a0422c41f78cc61a04857400980120bca0f8c009076107b6004830683d7002474141bf801206fa049c0090125077e004929a83ab002467741c3801238ca0e0c0091b0106a60048d7283470024371419380121d820c7c0090ddd05de00486e682eb002457b41718a3e027c2904147a32225548cd410b817e4a4c0b840b58b1a4efc3e481d88163142c9f040ad85160a4c87f407f80fe0a3c1498e7680ff38a41458e2c80ab376c32c828f2201008636186cb07721fda008c4930906123c02a807f002219b419a850d14da110c0ac40118926123c02a828700fe334c01080b100da00441608175066212741f5850b28a6042c2e081f08023120c0368493091e015403f828719a6008405880b518ea124c241848f00aa0a1c03f8cd30042063c03680b1016a2b3c056849d14da0c6c0bb814722a245e4008917082ef40ac8009023007a10943ff41478926123c02a849d02120f3c33b806d050e334c01080b1010a0a4c14590ff130a41a40458176816b02d42dc8630816b021405a802d003200bc085848b180d02d66cc879c8163361c740828b1d3501fe143916700fe2dd401084ab221101fe8b3828722aa374c14480b1221101568ca80550212040486590890fae43b202ac06d22ea3bc4143933d236a064c0d4805528ea068c0ac90cb21da0c6c198833522861b9405a908922b60c3c31791170cfa0a4c2729027101614da02ac06d22ea3bc4143850b0a1a051c8ad828b0512409c88b807f00aa07b20a3c50d0a1601b477882bd028d06a60368ef1050e06a4285850d0a2207048ad862f060a1e720e0cef1050e0a2c1449027222e01fc3e98df5130a3a7a0d4d33d236a3bc403694750346056486590ed06360cc419a91430dca02d4844915b09e64a2a0c9c03100da0a1c0d4850b0a1a064c00e8ef1050e0a2c1449027222e1f4c205840e835300c499e91b528ea0564865831b0662450c05a8193971a456a058c05501610046212801082ef0a1c31790d121da434c1458e1f08da3fc2045c08b1ff905d61988a6c82c300b40fb81f528a6055a0a6c009036203eca0841318d4238fa092c26f05f60cca057c6951e0501f604e948880f737fc043922080ef040c219400980ee0024357831f001101e600281d680ef01dc45c800510521e3c946897c80ef00142ff897b10521e3c94688b680130584004884c80eb497c9e7400987c200244248075035201ec03b851711fd01de03a807900ee237c05787950e5e064c03e40af80ea02ba03dc07500f62d9c3a19283015f4a3403ec005113d01ee098885680eb01d448f8075026201f403c807b11722fc4464407d80ea01f403d87930e56180496b890f015e))) (q (ReplayFast.packedGroup 6 0xcb41f780b30542048c19c86c70a3e13cc1cb81f10caa37fc3fd801f154e0d3417a82cd105a014c04380e5049a489c78b8781071a120c7738aeb0385023e05a83bb15fe0ee404780111146001416185ff12f90eee1dc80b525bd0ee605a868b011e0044451800512f60ee457e82c318010ee605a868b0bb90dfe9678cca86c30dfc1b043b186ee0274312421d89aa008205ac08f063e00444518005016a0fbc0fd820d043a0e8c08a927303ad0d9634580051806222c4be42d18d16228c00282d11116075a047cc9f011e2b721a8c31f000a0ec2142c01106ce20a43bf8351063e0014142836515fd0d460088351063e027c46b435186a222c218fc3b90bfe27dc1c58a23063e023c03c859f12950ee6511838b063e023c03c89f90b3e2532009d3cf0c82004a189c68b06250ec6142836586ca075a0b7c68b151e25f43378c46816b02d46da816e875b1c0c01043a38a96527c27143a18a6600821cdd22100410e5e04b858c866b0f5c1b6407d866a01f464f407b843201ea1bdc02d13990da633a836b1cf501d603a8d2a86bf463c8c58525218107a60f489f880e30a3403885fb09010d3e36d857886930ddca40426b84d60db219bc377038d0cc628b8b16824b30cc2ff8c30801f003c0924161801e05820eec00f03b90c9e0078a6885e7003c48d4297801e0a5a170c00f28a50b260078892854b003c5324191801e064214dc00f075909e6007896a84c7003ca86422b801e4802102c00f288507de007942c83e7003c61641f1801e127a0efc00f03e5076e00782a4838f003c36741bd801e19f20abc3271edd04663c1815709b213ea00ac1d707c2170c17085e5147500460088005144607ec10b82f28023288c2c68011004a0e2a008ca230b1a005418f8005023225f4008833716e104662ff85ba802b00544fb80150bfe27e200ac31f000a00544bd859f14b24f047694015800a288c18f858d08ae4b442ff93bd0d5220bc3938829101a25f42cf8a9714b62a4c54f82e720aa3b4c2c086210b6e3a8c02281190b6a372c0f084cf099a05dc00a876d0c0a4f542fe41ad801e4df420741a9801e2c0a03ec00f0dbe0dbc03e9201013a27d495e9383275a2d320c3d389077505e634f85f2818f05e4063413186da04c425e853c82ab2a9c1b6412f8dba0dc41a486692789038677392250351033632183550d7a21741e640c38bb60db2015c3db06d9008614d8a0e80230c7c7ec8ef6801f0044340867f004217c4131824f04b616a400740218042004403386c90d021b2c361867f0d061a14146937700163c7c77e8ec504ae00ac49283970356238a007c011001e0a347188e9100021f746bf402180420332035cca925760bc2010c68300d6004400786c90d961b0c342857901e652c412b826304960a341a791ef055e16346c7847f19a600844a98da71b620e5c6ce8da10006165c25b407f81e623ca037c8ab15e63802035c06b1d7a0db4037841b1d6d01be0078e9100221a0433f806f1d8901ae008800f1d221a0433f806b00df096c2f88e31049e16a400087dd051a35fa035c01100d60e14759406b9d8a0db420b8eb680b7228c1b38733085900461b6806f00b6004400786810cfe1a0c0358d591a7601fc6a680e104d234dc2f881e10b5208ac3ee87671a521eec5b48d511aaa121c1e280c281c301ac0088d591aa2106c825407f802201ac6ac84151aa101ae02d8011001e1a0433f906700fe399c0708ee5025e3c4c2f885a91d7a09640358e4481c3004403f8ef5083e3c4c07082591d790386340867f00223c4c2f885a91dea016c733806f0d0639149ca87dd0ece36343dd8b691e0a0f1424680c38a3a13f4209407f80b61074730841d00fe25fc12c8eb680ff016c008800f0d0219fc13485f1018616a4007906700d71ba49ca405b802201ac02d837b049a01fa061d2311c8901fe1af836c80d7016c035406f8022003c7508d411d36019620e836c80b7016c008836d083e109c77a405b802235641b6841b1aa10086007807f1af635c41448d768023030c010836d0022016c00786810cfe1a0c03285f1163609a415f864f030d019607080650042016c9bb806f1c623834764803b01be06d40a181de81c34e7400840658042016c032406f8cbe19fc12681f680cb003c340867f1d823c647248ea50be209342d48e6b272a4bb43828f42804335846998d5d004206d4340867f1ac217c42d4805b1a6e003c6a08d3b0fba07ac694848f075e3552008c01100b634dc6a4800f1a8201942d48d33036601ac69d87dd03d634a41d78d55091e3572035cd61004309346a240118022019402d800f04de09a411c800f00410046008867f0d0642dc28e40118cfe1a0c290856906da01ac007865f00de106474d8ed11d6e06b470b8ef9049a06cc1d081db03ee00440f8406f8cfe1a0c28e84fd00ca16a402d800f02aa09340378ee11d9a3a5c7098ee91cba03840d98493102501be00786cb00dd055675986cb001e016c037c6810d060fdc23982af15fd01ae02d86810d061a1471a836d1c7a106471c83f708d211cc7208d71091a01ac6e380e91b3a022c701406b837a244a032c05b07623584726803b1db6388477e80650366003c75480e11dfa061c03581550e1a125424693051e3e3c2c924923d1d1501966b0803b001e3aa436486810d961b0c3418e210366) (q (ReplayFast.packedGroup 6 0x8bc10c8381266508be6278319188d086e0ec83191999086610a820b0436278c5d683190431086e10583930ba2144c002871f06aa12f435e83ef0145086651682158416030c0b484bd07de2882105c517002108263058aae840701948d142018a3a1b6c090c51d024217ca0fcc10b004107ce217836c83e3100c1b641cb880e0db20e4c41506d9070e20d836c8383128c1b641b988460db20c8c42706d9062e210836c8303105c1b64171895a0db20b7c40906d905a62f0836c82cb148c96241638a464a12010c5350041055e29b8020829f14e40104147890a00820a2c447004105062a18020826b14fc010410b89b60082075c6bb0041032e2a78332819301f42ea40c78a9651fa05ac0eb021502b62c98200810f021c05690010512402a056c0ad110d02ce35b90d88137080c1b6408fa96213ec28d4087a1fe3fdc1459102801f003c2a2407b801e253a02fc00f02d1016e007801d045e4aa2016c00f15b5007e0078b0c803b003c6504015801e4aa2009c00f07f5004617c800f850a0514008836710521dfc007835080230a141b388330eae003c04780050626192c176801302dd003e2c6831f011e004404f800f042e00b43638215000a20942a5801f10c620c4104881b003a09641288257047e0db4065801500b614cc010805f0d464c342bd81f280bf1a2c1b388270fbe02ca02dcbef19a60aaa00ac259047e1a2c0fd80050b920052016c31f0022152c00f809f0af2533a00fc00f042e007412c831f0022027ca67823f0972007c3518987261a055c2e4857b284207cc15e80b4803f0014345836d03f600561908014803b0c7c008809f1146003ca6782150a96115c143801d1d8e007c2bb84bb03b6484c3a5401f803a003c10b831f0022228c047809f06da1a2c00f8b7723361e3427c820b051a058a00fc31f0022003c002808f104a152c43182cf003a085c351823928560de482888f10c26172200ec01d001e085c17f401d863e00440078215000a023c412854b003a218c418809f042e090c351936f28ea01ea00ec31f001e082410a808f0022027c10b801d0746090c12d838904aa533c00288250d4e15dc52181f10be20a744828a53055220c401680f6803b090c008808f0d4e186418a85f0801f0c7c2a5808700220d9c417872510521f9c451808f013e0db422b828709ce1a2c353801d003e003c00c803507e2026c0b8848108fe128425d84310be2031c02f8067296218ac02d83ab0042060410583c10992062c0a783e50a56092c3d581650382230a02fc31f07e2004402f811505a1031e21785192049007ea4f88e510c610a4480400f863e0044043801d0a96007c45186a702e2003c06385f1019204d44cd82cb03960a6415181f90af20f4c35385f100220d9c417872511460db434584a1085e0d8484890f9011640d209ac6a7010e007418f85f1001e00440b8854b003e09a4712921281931a9c043801d063e17c40088171003e14a41ba8634818f1a9c00e80870be2023c18f80870432152c6ca831f001e099c002808f026a040c08084f3010e0864008882510621a9c0b8854b1146027c1b682850d160b2c13480cb058e0b640e4837306f20cbc0c880210df615ec0e18c2e801f0c7c00886a702e200140478825003a021c451836d046208d401980c7001e086408081030436092c19581c90e7d031e04382fe801f0c7c008823107460f4c00e808706ce20bc39288a3011e027c1b6868b001e019c146824b0856438480c907b031a082a007c0c7000a023c18f8825002208c440d801d010e228c1658591001d031e18f808f0022027c00e801f010e228c1b6868b0d4e266c12482450712466c0a382f3041613e42b88358803b0c7c0438011011e001448280c7003a2094418401d863e004406382fd0cf219ec1b380870a96241411c86a3105e1bf4451801d07e2026c1d5847f090204542e784a106ca184c6698651058e0aa2063c011010e241435380c7013605c418f854b07e2120425d801d002208e4351808f01924d1c02f84d5094e53d2063c31f002200140478825010e08e4351809f018e25d41d2818100f5031e18f801f00221a9c0b8809f010e1a8c11c802d057a01ea05ad4f5004101ee3458367104e0c7c8289221004205041bf402d805a023c18f8285002208e4351854b037250842e7857b03e600840638d6b0af21f5423483a2803f01ec35e831f003e0fa41f88011109e021c1e182790af608e43518831013e02d4a3a9221004207ce345837f03870d9c41380050d161a340a08382816b0a1418f8011109e007c1f883e910621b1c35e807b010e0f0c0f9823911461a2c821837905760a9c16386fb137901ee18f854b0022027c00f83f10d8e0e5c35e808711460db434586a7078617c403d817103e202d45f782ad19a60d8419d40b586ce209c3ef868b0a660084059ca2114065104514407b863e0fc4909401f863e004405982390b521b1c1cb86bd010e03240e190e9016a1b1c35e831f06da152c047800503e209f403d8479069a0bd44168781003e301c16681b5090607aa0e1c31f002208e435186770cf6173c314849b03e21312064c31f0a9652c426b8703051a4d1a059c087016602d618f8011013e533a059c0110d8e1af4451836d0d161a9c31883610be207c40644087863e004418d808f013e0db42a580050d4e) (ReplayFast.packedGroup 6 0x33c40b2904683bb1f5c7008fdd2022404c0b28cf0826701ec6b28f8b21c2428c2b882c4811302244b28089002e2bfc1f7860912ad022600b808907de0182094c129144a0c64516412982d221d2044c0110192003c00b8c5309f2145c08382ef01120c940b78b188113422c814818d21dd005e00880c9001a04cc35885ed002e04a4360823f01120eb402681dc8113022411fc01102661ac49e24129802204cc00b82610d6e2dca044c0110266005c12d8261051a1adc28b800f0dba07bc09486c11b223a9c72582af076a0a4c97c4017802204cc28b80170bde022425e90e90ce604a60088c9f02522bfa044c01102661adc0aa4017802200340648017001e08fc1a98088847f004400680c90dba04cc35b8cbd0bde1a1c2f684f70722145c11f82e3271a04ac0aa423f8f3602aa099c0110192003473a835d18a6381c336866b04b208fc05588e1246a13ec5888687072204ca11fc0111c0e19b41ae8517001e0b8c11f899b29620eac1d684bd020e099e0f791a0847f0044703866d0a2e003c13383ad21d212f4083823e84cf004413383a91c0e19a415c426780220964703866b0cda314c1ae8e750192003413a84fb246a0e44343816c84b300441ae8838847f07bc11f40c980220d74064425185ae06047d14245848a06440c581c31f3509161228fa103923e9a126d1db041e3eb2122c1b900ca472a11fd1d123c20b5c7d540c9802215341b886dd01921bfc2f940c980221b7435b80c929b1016602c835e846b08d47cf8fab03923e9211ac235037201948e44235a3a2083c8ec40c9802208d42a686dd0ce613ec57380c8846b00442a683710dba324411a86b715ce47bc1c44235802215341b886dd0dfe381a118c01f03ea3e0a114c22903eb007c0fa919a84533e2c7c1800b003d086e0028d850272415a10cc2f70021085650b8203946215640ec41ef83de50e450f41ef8ab607ba0fac191232d016616f820f00b107be2ab8a0083cf17b400841a981f6394a09ac6930db2156c1cd412395b201d42ad815f0735039e10e813481bb15b42748e64806700cc02fc2df00ca01668cc90c30a4a4652029c4bd08ae05ac07a80d105b60b92016c5ab0b5e3e3400082c11535007e00f825f03863e1a00fc2031f15007600a8f8100ca462200ac1c903723e0a009c0a920e1003e28980150a26003c5f3801c801f007c02c802d11960fbc0078a7d246a040406e400f803e004c30c802d07de144c269825b04b20e24073800f0c62017c12180ad009500b6289802d042e007e00f805317aa0376335876280a7144c00e40138a26004a00fc4f7003e134c6cd80530082048c06e83ef060629b414a9295019e3c5c23f40dd80a601040d4405389ee014c1f783f5003e29b414a80bb000a489c06e8e0480a72fe400f8d9b020213dc2ef82e1127a014c438829514da0e6c0678589037611fc0d4c5130059007e289801e813f0dac0fa8282803f027c00f405ba31a3e1c1079196806700cc8cf402181620082011c02300b6007a064d4b10711016e011805a815b464c107919c80e302b41ec40238a2e0d7400280230dbe01c49e285ef0cd601ec09c85a315ce04bc08180c880f701ec83d40718a2e0d7400280710a920dc405086ed04520e2414d40d9841e4364784909c81533cc4107907280e3145c1ae800500461b7c1cf813900f641ec038907120f232f482b9073092606d41078f312716098412d800320d60a7c83040718a2e001409c835d004601ec83d83f70a8e41cc05482b700ca3cc403891ee8153145c1ae8023000a04e41cf8569070a290c83c90571e62000c06c81b516120e1a03dc07b20e241cc12f81c31e620e1483b407b830241ca011c023000a082c0ca8a6f00460014105807b061a413a03ec10b0741008e08a948900fa1b7c2a4857906e206940d4815f0cd202a495b8023038a2cbc1c7866106d24e6c22a40cd819a43bc87b825f1ea10336066806503863d52066cf4d032243ca043d01522d20a4c8854033a3421494862403190d60fbc00585d118a63a741ca833d020e020c8c0400b8432145c4f182190016145c07780310ef60332018c21901de086c118854d0ba2002c34d8385072600c406880bf09364c0c338897513060dec629847310863394172803280630864077821b04621534005869b070a145c1c980310ce2163c4ba898306f611cc262816b017a339413f80338a9a06b4043896502d2257a018c21901de086c11885d100161a6c1c28517072617142e580310065021e488825f010d077e7ca825f237100ce0ef8305042a00cc0de41df87d212f2019c54d0066043c0fb837b08e60682018c03103be07bc0f393590f8a0eca118c00b04321a6c1c985d114f503be077821900161a6c2e88e070432145c11740ef84620e141cd80ef046a08fc12f90ed0a4a42e211fcf450a4a3d3a118c2190a2e0c140b28230846b3d4c12f90f08463086428b83050a7613b409a422f928e05a46c2421b8432145c1f884bc843300541f7800b017200b210acacf073a008a09ac1350741002e10a820b13c6002a10ac20b097a152c4f184ed060a086418d82150ba208bc36e8e0706ba13c428986ff02b6086c1b8863126660e8413582310dea0f82118c37d098d08be1178219042a082c4f193330d2a12f42a584ed094213c41d08ae5143508be10a820b13c6)))) (q (q (ReplayFast.packedGroup 6 0x474c12f91c682cf08040158220801b00340b340b3801a08ba029c00d00a500460598010854b25dc00842a3866200420bcc17900210a860068444853f0034227429d801a0baa14dc3df00210a66450801084e300341384293911e0042145c33f00210a1600687a285030034185427d801a1372093c00d024d09ee2d8801084f3003418b4277801a35d213ac00d128d09aea5a801084d310e40084267801a4f5a12cc00d1b09073e00681ce84ab00345c3423f8c860042110c00d156d087e00688e681070034041421b801a2aa210ac00d19d50806006831083fb0034a7d41f3801a53e20f8c00d28bd078e006932c83bb4ac400841cb801a20f20e2c6db002106ee3588010836f1a7c00841ad8d3a00420d4c69b002104960068124834700341cc418f801a0e520c3c00d188d060e00682e482f700344de4177801a270a0b2c00d1375055e00689be829b1adc008412b8be6004208dc00d18b503f6359801081f71ad400840d5801a1cb2024c0490aa10086008835514da0082043c0110a920d3a02dc5ff173d015e0068276809b15cc028822d11a224dc6ec40178022013436d8e0b002d010e00885150bda080200bc011009a145436d8017008641dc002819500ae468c09082b080af00442f78330809b43740268057001a004400281d7008641dc00b8167023a0c5c8d18951032a08bc061862d2a1202e443581fb126206dc9114057808641dc00b8011001a00142f784510329013600890dd002e010c00281d7030a01341e9805700ce0a34028901500c606844cd93cd02be45a42e8825b03e6442c3de8347299a0f8202bc011009a437400b804320ee3e1c02b901500c64f3400880df007217bc03483f7030e1c1a02bcf87009a07d400890dd1f0e037c00b80431d7e0014359805b2216015c1158b0a80af004435985ef00ae010c83b8039002e3afc4d383fd077e10440e3915700d2066c0f18705218a03f40d1405b88d6167467288d12521013600b8043231a016c008828d00c615cc9e685ef00e1005e0088043001e145c0268011001a005c8cb8517001e4374043818504f605bc2274087810e3e1c86e80df008641dc01c84e701aa431407e8e5281ab003c86e804309ce021c7c380df20ee00e4a3a81a9213d021e0088087232e145c007804320ee3afc05b828d04b6098480a85ef049e442c8b490dd007e0f7c0008edf2a0607843ee8715213e07c407d8176810f004400b91970a2e003c0219077003e099c8f780d521ba46841cd8493042a51d40b7814d213d005e008800d0a2e010c34d808703ce468c2f98017232e007c1468063045e4372043c0110a2e003c021804d84ce0eb2021c0051d7e465c0268103231a055414681172962096c1309015049e437484f80d52216021c8b48043000206c43ee81cb08ce0c72081c43302361ae2026c011001a00148d1801f03020134a58918d09f210cc09d81390206153c0c186c70e3e020ca0b918082370044358859903ed045e0809505001e1e0c05d94b081c305c4a19409b8022026c2e886b7016625dc10790d681a734042ff8cfe81a305bc76e861b0c1620fc420840d0efe1dcc92781171c6e046c2be818e81571454008402786aa0042011c00d032a086a006c01106ba004401386dd004600349e685ef144a2624013c6070156004406986dd004600349e685ef000a387409c81710c9a009c16e906a8157004406986dd004600349e685ef000a387409c907700460044069800d0dba12f4182812b08e211cc23480ab0e921b041b78a5f279a004406980050d6217bc13187b90eee0c3a055c011097a04ac2388da508e60c14069869f1cea05941a9933b01a205ac05580e10b32219c0de8ae9037604440bd40e18156034c006822d11a205ec30e81ac81a3004400280d3097a04ac238816506a64cec73a869f063611a42398305001a0344241849b0502297c0ab82df16aa06ec14d825518a61e9c124822d00022e5c3bb8a450bee39a407094d08377034c002800d035a16742cc8055043e1ddc17d8a46835b034c002800d045a23445cb8ab90eee01545094165802239d436e82610f820882095c0110dba32f40958afe828b01640ab412fa212441c1078f5a821717bc008410982c6137c084850e8053193c01440d38022034c01186dd001a4f342f783f7097a003408380712319034e008854f06e21b741de83b7000a003401180a1279a092406980eb06a62cbc75d8a99034a4ca40dd40d3802204bc36e8ae718a60034011851b0d3a00141b8854f2156034c2a78371000a00340d2832727c9034e00886dd076e0ef415a81c501a605940b1810b028a0e820b2c0110dba0edc0e282a50e9104ce0b8887a825700449e285ef26c903b6798806520e5022635f83891d7e0a3404440c98aae042a044c38501e604aa018c0110d3a143a006c01106ba003200bc0310021003600b84f5019200341468a43011237cc8f8846f0176297c01980e68113004400b84f506de0224648400d80221b7465e800c81130ba4008400d8022005c0448385001e0e2400584f509f213c4064800d0a2e139c1cf89e3097a0c1427684571b4a03b40eb81330d6206b40b2897720ae425486c90cd1fda436c58480fb106e14641e2870503fa068a0b2c1651e623cac40b8f3a82cb2c245aa80690e0a1c1c3ad938903ba41cc0019075103a) (q (ReplayFast.packedGroup 6 0x1ddc0a781cf0aae182c06e895880b70bc41ab898e806301ec00c92d1041a042c145858703121b1c36286bd0012001406d802311de04c41648e3b033d00a600c807b01722b7a00cc07b0032076404881fb042e28b44b48209000a0d5c4bc4019801200c400c8ba3198e337403d810b0012030c0b8801727020f9c568823b2079006603d810b0012003c0d680290256028436286c71b4a067c00c805b0122025404c82bf047a18cc1f3801f086d0266136828502090256909824128a20412048c07b0216003c01480798b4e26740b6823b017a47ba02dc07b0216085c225816c8063016c018807b0216186c0618340806301ec0048997021601e4048810b012a00c4153405b80f6042c002805b17422d04048862119a90246173838124d610341a2849080b7024403d810b0012186c0618171002e0f9c5688a9b238a0e0402d409180f6042c0048cc51736186c0618381230a09448d5407b8132414400480cb04461a541c0807b14362894018860f1176399473181cd03a607040ba407b80120244065827320a2088c1c08607023e327c57f807b04e9034614f90568197002428d905101220024002800f03ae00fc06b80fd01c2032c51081d9145a055c50b8aef02e2183c4a4808904562582065c0e10252032c5128a0302662852065c0f10c1e03bc50d8a0112ba03444a280cb07c103be307926902de2bbc2ac865d129a398c9f6821312c903864cb898d01de264206bc00f20a2024400480d701e203844cb898d01df264c077898e81e304940ab817702ca03be0b7865c81c3024409490510702063c8c240d78012414400281d7001e280c4c8817b142a156404a40b3897a12a203dc00f00f5028606984bd01c2005a03dc009000a153c03d409d84ea415a04cc2a502ed0256173838127da398c1a283228123327c0d481e702561b1c36280090122025404c809d014237e427c81aa81430254048800901320f9c9cd80b2813306a40f3812b0d8e1b14002809907ce03241108737044a09bc49284628133079c9c280a1242602640c181cb05661722050c1a903ce04ac9c286c70d8a02f493f84f908c603c204ac0910352079c09580050142128406b80ef012a49fc35c806281e30a7404c40ef894206a40f3812b000a03bc46894ef23de267435c8099046e0a72077c4a10352079c0958363051a091204cc1e7000a09b413782330131035e0d481e702561b1c362809d1bf250f41e387b90355028604880090352079c09586c5000a01ec004801707ce02440d481e702561b1c362800501920284136826f04661bca064c0f50305024604881e70012001407880ef0192008c06b81e9005603fc5e78b4115062a445d040ff953e046c5ad904919b9032600481e7012203bc00b8ad1000a010c04380c91c3903be00b800f01fe043413a80ee821b05a487091a7020f07f40f940ff84b203be87090d901de060486b40f182e2096487081c321b1035e06b818681b7002428d40d7951e2eb46668aef1a25008e002800f004503260b49184816706a40f3812b0d8a36940028ce500f6260c13d409180123cda03dc09d0e620d241d84043800a04e483d80b320ad00c60648030807f12f4083801680370a9c06940098086082c002801b001202ac2b4803f00f6075c0ce8f8300724364784811d03d101ee004801b041602ac002819d213900fe10580050036002404880ab033a006c1058569213a0a34033917f20222c4401f811121b206340d8893f066a1d52004c091000a082c00d813920de01ec81b8a9920e6415c0d880d7051a096c130824f00064184835800101b620140f0800920f9035e002820b003604e482b9073206e03b40098f31002e037c5219079161206fa048c0050416006c0438139015601ec81b80911e6241cc00980ed002e290c83c905716aa140c24981d701fe04944c681d502790246146800304b60984127906120d60434000408794e6488c1c0827903ad006e0e280430156006c138820b010e035c08583f7045600140dd81d70122020c1f0826307fa52940af94c90ea6211c3078a25132228a43568a2081af063c043801b01ae01ec0c2856901063dfc84c881521a9035e002820b02761cc41c540878086006c0c281c501ae04ac3359235010d03668c8918904be3e02043c569010e04a47c5803d01b1035e08580430156006c138820b038a035c1158071010d035e085812d0216181c10589f90056021e055909b2312463c281929680ab0a341058385010d006e02a801b051a082c1c291ef002e2c448bf81c3230a042c043c04d07ed01560558043051a15241058005003647bc05e80f1014a0ddc10d82a11ba6093413f40438416010a00dc0b7041602ac0e2818f00aa09844cd8121003206bc00d801705520a840b391888037266c055820b038a09840908b890036094c123818f051a152400280a5066e2fec10a8105043e44148069153051e258202ac18f051a15241058005010e03cc0529213009e0ddc00d80d704360a0c02a40d7815642648b1918301ae45fa154d17d039245fa153c3e30c360df2152c60702f5094654c8804837b01441468850822346248f78f82821f044408781bc849b00a446840118ba20a940328010845f154c2ad80d28053042c1068028844306a40f38506833f042c0cf416b898a05ac1ad42018402094412642019f3a) (ReplayFast.packedGroup 6 0x1d0400b4013800e003479880fd1eb60e2400c800f021600c4059822b002a004c124861f1eee3dcc14489608027003413280d5050a09f40b58267002500560068007002a0994142804a802b001c0068f5b008a09247bb861f1ee60a241488964801b0a340068679002a098400d801f049e042c00080310065007e00c800d0cf2005400d8261051a00241278001298603dc0a9803303e2068c8f783e7003e00bc00b401b801206dc00281170fe5005600c828d001e002400281790d8a1b1c00a80a700c5005600c800f000a04e400d8023018641ec4718340801b006414680b7001e002400280150686541401a8179133a06bc031800c806b00640078005001200541a1950500020a34130810b006600d41fb8385009a00c201ac019051a002400a8001001e00141a1950504c2042c019800d003e459c8b281c9002e12f41f3920703ca33ea00fc185051a002418d80352212441c7fa81c9008e01cc00b90fd097a100400f4035851a13f4004831b1dce1d7c9c481ff2022403c0e48d19002e01fc80d403380120c6c83580030eea4182006c019001e00c482b9071001a09d2018c0190046003c002904e801b00ac0064015848e093c00c828d001e002400281790d7a157c2d082052a0a018c5b580428027001c7c487351f1a3dfc36980d2800f01b40338019000a001c01c8013002e08c40aa810301d9004e0048037007a00ec01c803500da003c00284bd002611cc2388b091fea36949f5843d0d71004e0368067001e001406c8013025e00cc07e810b27d6202c0ed8306802300240db800502a603a403e81090341001e00c800700ca005c12f820f00da019c0078005097a0f9c22b8a9b002a01a4382870725864e24008803f0062026c871847301d23fb482b808d030a238a018c009003201b4003820f04be019400b84bd002a01a438393890e0a4b0c008803f02a21d6c1f38a9b060a019c02080d9015a463c07e81b5006207b402991648083002400c806d000e083c12f8065002e12f400a80690e0e4e2438292c3002200fc0a8845708e236940cf804100c21462020c4bd08d211cc1f38a9b202e404c80d81b516a100fe22b80052126428c84d810308e640dc7008fd2802b019c5aa80df08e6026a008c067001e13f4004831b000a416c0a581490136415c07c947a800f001c318919c800f001c00c800925d6019c0078005002210cc83988e3292a067c25e80148023019c0aa84bd08f6067a003c01900124bac8cc8067001e0014008919d0286001c86c803f231212f4028803327c611d461b8013028a01048fd8be080a306d406f8067001e001404580a90272061422b808d03261c42020c00923120b5c8cd80fd036a037c036831b000a3ff404587050c4600cc03892c31a5e024c23a830922aa459c0e388e3213a05845fd403fa1b2003c00286b907ee11cc839808b2021001e00492eb00ce003c00280068023006400492eb00ce003c0028741000f055400886b911a2001c839901101164362008c00925d64664033800f000a005c0aa86b907ee00fc2858153002100fe004907301c60c6c84e8aa5061100ce807820f202100c622b806d00ce083c80783af08ea462c0a281c719e2066c0be402fa2ca07248b3401f801206dc04f401180222a540b1854f0741006e002862d01a1006600f851b0052005c00d85930012001405180190102021405b805e805319cc35f8389016a195200fc51b0036164c0048005094212f4044854b1b4a028a00dc01f0052006c28d802f02e2005c25e830507ce2a6c4f1854b0232131c018803303e6186c14f40338216234a018d0d921be140c849402f803600a45168a3b02de15648cc401b803e18c400d810b0682467412f81c303023e3400b8385232500a600f8029198a17fc6614029805233742ff8cd88053076450281710186186c00b83e71536042c8d5401f940621b45148a150ab2002400283288033146c004800501d60e6c04080a2802b042c11840118066051a004c009000a0e2c00c8011022e005400f800f035a02ac095828d00c600a200fc0092a06004200ac261051a096c2af9502802300641c58009000a0044055820b14da53cca788159045a0d2c0098087032d004600c838b0012007c00794f102b6056405d80cf060a00bc00b946b002a03f4008891904ed007e0048a6d00320e2c002851b0082007c14a810102721ae418289f527ca050411a80a10aae324a00fc38b0a3601040048a6d0032001400f80298046181c13a83a6803f06942a78141134e028464984bd0aae08d200cc38b00120064a8181dd0532085c007804100a247bc2c4809707f100661c582170031007614b84bc80334b4408582108013006427e807b0216002400e8587246a007c4f1851a803f01ec085801d005208641208230803b01ec01482170216002401f801d002a0f9c0184015803e005c00a81f50221007601f801909fa002428d807b0052085c08580bd159a032400b8229003900fe00c84fd0012146c014807b009e0a3407980c7007d00a603d810b25a24e0403c401980f60064092802925a20242018c0c9159900a603d82170502006603d8019001200a4598803e805300a400c80090062146c03d810b0516161c91a83d325a207ec36386c50d7a02e40d48009000a04c46d2819f03ee043c26f805b02e2005c2398469034a))) (q (ReplayFast.packedGroup 5 0x2434984d1045e1e148e191bf0db2070c28288408013034c180815d0736057c00482d329921e443a98765108e1b5c36c8497004206d40f594bf131d0086310861b146500060108000804f092c000402384ba000200fc2570001006e0a68000803303ec00040178026005600a818b030246da00ad1af038646b2009d139203e443c3ee916e80230044009818b03723e5a009cf9305ae4702008d1af1f1e06448d9400d8386097c7d5400985e2049c978815c800f009c0004003800205341228200800300040048007038a09a457f4001850e002400381c504d2001400682a3000e00440e28009002602ac2a38001041609a422b8005027206dc3ac9071045a005479880ed002e290c28c8002802b0e140de4001800a00241058139038a09a4149802b1c3a02a4146826104b6093c01980008027001c004820b038a09a4038800700120714134820b07ee001409c8b1720e100360088009000e071413480130056005475a800c802b082c0e2805507ee0e241154013800e0714004823f0c6209a410583611d9608ac1fb807123250046003820b03d100361158c9e800f001c004823903ce00347b7878a801b0024003823903ce004444c8389001a099c009400d8012001406081530019004e00481b71ead004600380110026002400280b7002a003c11f86bd014500560f3828d001205e43d980628023001c00980110942249407984c5018a006400a8275000a0e9a00ac607002900660048005001e022405140158022001c12c802301e6131406280130012383c786829b03d10046003801700260014008800f004604e40b8806b0c0e0272009d2d104820862008c009000a02dc28d8029001b17ac05140078012001400c800f001a001c146825b009e094c120817901e651441a186c50d8e005ca8280a5004605c4035813e800f001c00c800f000a004c7988015001a0064007801102aa08c400d859d04590046003800900263cc400c831b097a3d2422b854f003e3e04234847300223cac25a8f3a803f001c00c8f4907ce004c25e8ce501923ddc0728a9b1f1a3e0c24a801f001a13f40c08f8b0486000402581e317063dfc0d982d4803f004c0068019001e0024089801b097a06842a78473186e01640fc401b800a0554118846b0b3a017446881730449004e00c8009001a003c00292eb1a9500360038009000a00347c1801302f23e2c11886c50d8e060425e802d1f023d2414f847300c601dc0d34013800e00347ad8f8307120064007800501fa004c09c93eb0206055404d84bd07ce0c14115827f01922a6c0d18f731eee3e347bf80e5092a06cc3904015804601ac47181711f1a) (q (ReplayFast.packedGroup 4 0x288c00480050bfe000450c8551004a04e49e182550005002602b81768007192482f4001800e00242b4818f001e006c0018001124a0e141d6808303de00a2000c003001a002c00784f9000a006c0048569031e020c1f081d7000200448dd90e5210a3e5c092898d140e07bc0da803907aa01d40f680ae801b000c00d818f0136020c00880090ad2003c0f7800d020d00460ef91c2801b0064075839b01ce0eb40cc801c8007006c0048569031e000c27884f3016208740418011051a005480f8435238643948539085045e01ba001c01b031e000c2a584f501060044011828d003e13bc2d3860c8007000c04185a9003600240c7800d00460a3400f80270026172400a8a8b23dd003600680cc8007006c004818f000613ec00b80cd01060036010856b238600348dc4021a36e470412f8f92802f003c00d8009031e008c8f7828d003e009c05e80bf0c6e020c1038013040646fc0e191b88007003c00d80090ad2063c27c80030046023c00f828d004e02f405f86370106081c00b40098012082c09340098416003c5008009041605740c7800501a60bc400d8001004204541d6822f005346c48e18181237100865c0817f02be1df48f98134800313d400591bb238608bc2818001214d002610581d1041650940ae818f0036034c34981650246) (ReplayFast.packedGroup 2 0xd838b1446000400181c50091000600380010716000c0558a0513f2288c00281d7132e4abc6db867104d60652001c38b0002000c50d89f9147600140eb80091446001c4cb81dd0172085c173838107a628b496981370f6212441638a05044e229c2af40038716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40510 : (runProg 6 (evenMask 217) (s40510,get4 s40510 0) p40510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h23 h28 h30 h46 h54 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40510 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R Z6975 u99 99),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),(R (R Z4869 u12 12) u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1764 u100 100),(R (R Z5573 u93 93) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6292,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4107 u117 117),Z7140,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5023,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1976 u118 118),(R Z5700 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6466 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4676,(R Z7512 u28 28),(R u65 Z415 65)⟩,⟨Z1288,(R Z5302 u127 127),Z1288,Z1288⟩,⟨Z2206,(R (R Z5851 u120 120) u127 127),Z2206,Z2206⟩,⟨Z3339,(R Z6650 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z7736 u28 28),(R Z650 u93 93)⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z6064 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z6840 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,Z7008,(R u65 Z25 65)⟩,⟨Z909,(R (R Z4889 u12 12) u76 76),Z909,Z909⟩,⟨Z1830,(R Z5604 u117 117),Z1830,Z1830⟩,⟨Z2836,(R Z6342 u80 80),Z2836,Z2836⟩⟩,⟨⟨Z295,Z4319,(R (R Z7254 u28 28) u111 111),Z295⟩,⟨Z1114,(R Z5196 u100 100),Z1114,Z1114⟩,⟨Z2030,(R Z5748 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6514,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4712 u117 117) u120 120),Z7577,(R Z461 u12 12)⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5869 u117 117) u120 120),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3385,Z6712,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4816 u12 12) u76 76) u93 93),(R (R Z7760 u28 28) u111 111),(R Z699 u80 80)⟩,⟨Z1614,(R Z5478 u120 120),Z1614,Z1614⟩,⟨(R Z2608 u118 118),Z6118,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3615,Z6861,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7054,(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z4929,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1895,Z5636,Z1895,Z1895⟩,⟨(R u54 Z2882 54),Z6378,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4443,(R Z7354 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5232 u93 93) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5795 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z6558 u28 28) u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,(R (R Z4742 u12 12) u76 76),Z7610,Z493⟩,⟨Z1389,(R Z5387 u120 120),Z1389,Z1389⟩,⟨(R u126 Z2382 126),Z5986,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z6759,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4834 u12 12) u76 76) u117 117),Z7789,(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6168,Z2652,Z2652⟩,⟨Z3658,Z6892,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4015 u12 12) u76 76),(R Z7085 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1015 84),(R Z4968 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1936 54),(R (R Z5660 u100 100) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2950 121),(R Z6422 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4590,(R (R Z7451 u28 28) u80 80),(R u7 Z340 7)⟩,⟨Z1222,Z5266,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z5819 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6602 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z602,(R (R Z4779 u12 12) u76 76),Z7687,Z602⟩,⟨Z1458,(R (R Z5419 u93 93) u100 100),Z1458,Z1458⟩,⟨Z2423,Z6022,Z2423,Z2423⟩,⟨Z3501,Z6801,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4853 u12 12) u76 76),(R Z7846 u111 111),(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5541 u93 93) u127 127),Z1735,Z1735⟩,⟨Z2678,Z6228,Z2678,Z2678⟩,⟨Z3719,(R Z6925 u99 99),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z6982 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R (R Z4876 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1773,(R (R Z5578 u93 93) u120 120),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6304 u80 80),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z267,Z4224,(R Z7152 u99 99),Z267⟩,⟨Z1077,Z5034,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z5705 u100 100) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z6484 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4684 u120 120),(R (R Z7524 u28 28) u99 99),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5306 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),(R Z5856 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R Z6664 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z654,(R (R Z4802 u12 12) u76 76),(R (R Z7741 u28 28) u99 99),Z654⟩,⟨(R Z1577 u23 23),(R Z5449 u100 100),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2541 121),(R Z6076 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z6845 u28 28) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R Z7017 u99 99),(R u65 Z29 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z4893 u12 12) u76 76) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1839 u44 44),(R Z5614 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2848 u23 23),Z6354,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4367 u127 127),(R Z7265 u99 99),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),Z5209,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2042,(R Z5770 u117 117),Z2042,Z2042⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6526,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4720 u117 117) u127 127),(R Z7589 u28 28),Z473⟩,⟨Z1370,(R Z5338 u93 93),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z5954,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,Z6720,Z3412,Z3412⟩⟩,⟨⟨Z703,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R (R Z7767 u28 28) u111 111),Z703⟩,⟨Z1634,(R Z5493 u127 127),Z1634,Z1634⟩,⟨Z2613,Z6128,Z2613,Z2613⟩,⟨Z3620,(R Z6868 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3975 u12 12) u76 76),Z7059,(R u1 Z45 1)⟩,⟨(R u84 Z1003 84),(R Z4934 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1902,Z5641,Z1902,Z1902⟩,⟨(R u54 Z2890 54),(R Z6390 u111 111),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4459 u120 120),(R Z7360 u28 28),(R u71 Z328 71)⟩,⟨Z1197,(R Z5244 u120 120),Z1197,Z1197⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z6566 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4746 u12 12) u76 76),(R Z7617 u99 99),(R (R Z517 u3 3) u12 12)⟩,⟨Z1393,(R Z5404 u117 117),Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z5994,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R (R Z6783 u28 28) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R Z4838 u12 12) u76 76) u100 100),(R (R Z7800 u99 99) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u65 Z1694 65),(R Z5514 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),Z6180,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3666,Z6896,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z4023 u12 12) u76 76),(R Z7111 u99 99),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z1019 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,(R Z5672 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2954 121),Z6432,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4607 u117 117),(R Z7463 u80 80),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5278,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5828 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3320,(R Z6618 u111 111),Z3320,Z3320⟩⟩,⟨⟨Z615,(R (R Z4784 u12 12) u76 76),(R Z7692 u28 28),Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3517,(R Z6811 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4857 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5556 u93 93) u120 120),Z1743,Z1743⟩,⟨Z2694,Z6244,Z2694,Z2694⟩,⟨Z3737,(R Z6932 u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R (R Z6994 u28 28) u99 99),(R u1 Z16 1)⟩,⟨Z899,(R (R Z4881 u12 12) u76 76),Z899,Z899⟩,⟨(R Z1790 u3 3),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6316 u80 80),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z271,(R Z4251 u127 127),Z7172,Z271⟩,⟨(R u54 Z1083 54),(R Z5047 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1993 7),(R Z5731 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6494 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4696 u117 117),Z7538,(R u65 Z431 65)⟩,⟨Z1336,(R Z5310 u120 120),Z1336,Z1336⟩,⟨(R u108 Z2269 108),(R Z5860 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3372,(R Z6680 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4807 u12 12) u76 76),(R Z7746 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1585,Z5456,Z1585,Z1585⟩,⟨(R Z2556 u117 117),(R Z6092 u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,(R Z6849 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7026,(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5621 u117 117),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6362 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4390 u93 93),(R Z7293 u80 80),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R Z5218 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z5780 u120 120),Z2052,Z2052⟩,⟨(R u108 Z3105 108),(R Z6536 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z485,(R (R Z4734 u12 12) u76 76),(R (R Z7594 u28 28) u111 111),Z485⟩,⟨Z1375,Z5350,Z1375,Z1375⟩,⟨Z2339,Z5968,Z2339,Z2339⟩,⟨Z3424,(R Z6738 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z7773 u111 111),(R u7 Z710 7)⟩,⟨Z1650,(R Z5499 u117 117),Z1650,Z1650⟩,⟨Z2631,Z6138,Z2631,Z2631⟩,⟨Z3642,Z6884,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3992 u12 12) u76 76),Z7066,(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R Z4949 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1921 u117 117),(R Z5646 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2903 u64 64),Z6400,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4504 u100 100) u120 120),(R (R Z7427 u80 80) u99 99),(R u71 Z332 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5253 u100 100),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u57 Z2095 57),(R Z5808 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3229,(R Z6574 u99 99),Z3229,Z3229⟩⟩,⟨⟨Z535,(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z7636 u99 99),Z535⟩,⟨(R u84 Z1425 84),(R Z5408 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2396,(R Z6002 u99 99),Z2396,Z2396⟩,⟨Z3471,(R Z6788 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z7809 u111 111),Z774⟩,⟨(R Z1706 u99 99),(R (R Z5518 u93 93) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,(R Z6194 u28 28),Z2666,Z2666⟩,⟨Z3691,Z6905,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4038 u12 12) u76 76) u120 120),(R Z7129 u28 28),(R u84 Z179 84)⟩,⟨Z1023,(R Z4990 u127 127),Z1023,Z1023⟩,⟨Z1961,(R (R Z5686 u100 100) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6444,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4632,(R (R (R Z7471 u80 80) u99 99) u111 111),(R u71 Z366 71)⟩,⟨(R u57 Z1253 57),Z5287,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2164 108),(R (R Z5834 u117 117) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3324,(R Z6630 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z623,(R (R Z4790 u12 12) u76 76),(R Z7705 u99 99),Z623⟩,⟨(R u126 Z1542 126),(R (R Z5428 u93 93) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6046,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,Z6818,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4861 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5561 u93 93),Z1756,Z1756⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6256 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3753,(R (R Z6939 u80 80) u99 99),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z6999 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,(R Z5590 u100 100),Z1822,Z1822⟩,⟨Z2828,(R (R Z6324 u80 80) u99 99),Z2828,Z2828⟩⟩,⟨⟨Z291,Z4284,(R Z7248 u28 28),Z291⟩,⟨Z1104,(R Z5052 u117 117),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z5740 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z6504,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z450,(R Z4706 u127 127),(R Z7547 u99 99),Z450⟩,⟨Z1340,Z5314,Z1340,Z1340⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5865 u117 117) u127 127),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3378,(R Z6702 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z684,(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R (R Z7751 u28 28) u99 99) u111 111),Z684⟩,⟨(R (R Z1603 u93 93) u127 127),Z5473,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2589,Z6108,Z2589,Z2589⟩,⟨Z3609,Z6855,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7044,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z5626,Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),Z6370,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4411 u93 93) u120 120),(R (R Z7300 u80 80) u99 99),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5223 u93 93) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R (R Z5785 u117 117) u127 127),Z2058,Z2058⟩,⟨Z3119,(R (R Z6544 u28 28) u99 99),Z3119,Z3119⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4738 u12 12) u76 76),Z7603,(R Z489 u76 76)⟩,⟨Z1381,(R Z5361 u100 100),Z1381,Z1381⟩,⟨Z2346,Z5976,Z2346,Z2346⟩,⟨Z3430,(R Z6745 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4830 u12 12) u76 76),(R (R Z7779 u99 99) u111 111),(R u7 Z719 7)⟩,⟨(R Z1656 u80 80),(R Z5504 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2640,Z6152,Z2640,Z2640⟩,⟨Z3649,Z6888,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4000 u12 12) u76 76),(R Z7073 u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z1011 84),(R Z4962 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1925,(R Z5650 u120 120),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4543 u120 120),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z5261,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),(R (R Z5813 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6592 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4774 u12 12) u76 76),(R Z7650 u28 28),(R Z543 u76 76)⟩,⟨Z1433,(R Z5415 u120 120),Z1433,Z1433⟩,⟨Z2407,Z6010,Z2407,Z2407⟩,⟨Z3491,Z6795,Z3491,Z3491⟩⟩,⟨⟨Z782,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R (R Z7824 u99 99) u111 111),Z782⟩,⟨Z1724,(R (R Z5524 u93 93) u100 100),Z1724,Z1724⟩,⟨Z2671,(R Z6208 u99 99),Z2671,Z2671⟩,⟨Z3710,Z6919,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4059,(R (R Z7134 u28 28) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u23 23),(R Z4997 u100 100),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1971 u118 118),(R (R Z5695 u100 100) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4648 u127 127),(R Z7488 u80 80),Z387⟩,⟨(R u121 Z1271 121),Z5292,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2177 108),(R Z5844 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3328,(R (R Z6642 u99 99) u111 111),Z3328,Z3328⟩⟩,⟨⟨Z638,(R (R Z4794 u12 12) u76 76),(R Z7716 u99 99),Z638⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R (R Z2504 u80 80) u111 111),Z6056,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3550,Z6831,Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R (R Z4865 u12 12) u76 76) u120 120),Z859,Z859⟩,⟨(R Z1760 u100 100),(R (R Z5565 u93 93) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,Z6272,Z2735,Z2735⟩,⟨Z3759,(R Z6961 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,Z6976,(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R Z4870 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1768,(R (R Z5574 u93 93) u120 120),Z1768,Z1768⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6294 u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4199 u93 93),(R Z7142 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5026 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5701 u100 100) u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6468 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4679 u117 117),(R Z7515 u99 99),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5303 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5853 u117 117),Z2207,Z2207⟩,⟨Z3341,(R Z6652 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4799 u12 12) u76 76) u93 93),(R (R Z7738 u28 28) u111 111),(R Z651 u93 93)⟩,⟨Z1566,Z5438,Z1566,Z1566⟩,⟨(R u57 Z2521 57),Z6068,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,(R (R Z6841 u28 28) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R Z7009 u99 99),(R u65 Z26 65)⟩,⟨Z910,(R (R (R Z4890 u12 12) u76 76) u117 117),Z910,Z910⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨Z2837,(R Z6344 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z296,Z4352,(R Z7255 u28 28),Z296⟩,⟨Z1116,(R Z5205 u120 120),Z1116,Z1116⟩,⟨Z2035,(R Z5750 u120 120),Z2035,Z2035⟩,⟨(R u121 Z3059 121),Z6516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4715 u117 117),(R Z7578 u28 28),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5323 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2295,Z2295⟩,⟨Z3386,Z6713,Z3386,Z3386⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z7761 u28 28),(R Z700 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5480 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2610,Z6120,Z2610,Z2610⟩,⟨Z3616,(R Z6864 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7055,(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),Z4931,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1897,(R Z5637 u127 127),Z1897,Z1897⟩,⟨Z2884,Z6380,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z325 71),Z4452,(R (R Z7355 u28 28) u99 99),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z5798 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),(R (R Z6560 u28 28) u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z509,(R (R Z4743 u12 12) u76 76),(R Z7612 u99 99),Z509⟩,⟨Z1390,Z5395,Z1390,Z1390⟩,⟨(R u126 Z2384 126),Z5988,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,(R Z6761 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z7794 u111 111),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5511 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6172,Z2657,Z2657⟩,⟨Z3661,Z6893,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4016 u12 12) u76 76),(R Z7097 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1016 84),(R Z4971 u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1937,(R Z5661 u100 100),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R Z6424 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4595,(R (R Z7452 u28 28) u80 80),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R Z5273 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),(R Z5820 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z6604 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z605,(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7688 u28 28),Z605⟩,⟨Z1461,(R Z5421 u93 93),Z1461,Z1461⟩,⟨Z2425,Z6024,Z2425,Z2425⟩,⟨Z3503,Z6806,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4854 u12 12) u76 76),Z7848,(R u1 Z817 1)⟩,⟨Z1736,(R (R Z5548 u93 93) u120 120),Z1736,Z1736⟩,⟨Z2680,Z6232,Z2680,Z2680⟩,⟨Z3722,Z6926,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R Z6985 u99 99),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R (R Z4877 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1787 u3 3),(R (R Z5580 u93 93) u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6308 u80 80),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z268,(R Z4240 u117 117),(R Z7153 u99 99),Z268⟩,⟨Z1079,(R Z5035 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R (R Z5706 u100 100) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6486,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R Z7526 u28 28),(R u65 Z427 65)⟩,⟨Z1317,(R (R Z5307 u117 117) u120 120),Z1317,Z1317⟩,⟨(R u108 Z2219 108),(R (R Z5857 u117 117) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3355,Z6666,Z3355,Z3355⟩⟩,⟨⟨Z657,(R (R Z4803 u12 12) u76 76),(R Z7742 u28 28),Z657⟩,⟨(R Z1578 u23 23),(R (R Z5451 u100 100) u120 120),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2542 121),Z6080,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z6846 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7020 u99 99),(R u65 Z30 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1842 u44 44),Z5615,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2849 u23 23),Z6356,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4371 u93 93),Z7267,(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),Z5211,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2044,(R Z5771 u120 120),Z2044,Z2044⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6528,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z476,(R Z4723 u120 120),(R (R Z7590 u28 28) u99 99),Z476⟩,⟨Z1372,(R (R Z5339 u93 93) u127 127),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z5956,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R Z6721 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R (R Z4823 u12 12) u76 76) u93 93) u120 120),(R Z7768 u28 28),(R Z704 u80 80)⟩,⟨Z1637,(R Z5495 u117 117),Z1637,Z1637⟩,⟨Z2619,(R Z6130 u28 28),Z2619,Z2619⟩,⟨Z3632,(R Z6875 u111 111),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3976 u12 12) u76 76),(R Z7061 u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z4937,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1908,(R Z5642 u127 127),Z1908,Z1908⟩,⟨(R u54 Z2891 54),(R Z6392 u111 111),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u71 Z329 71),Z4464,(R Z7377 u99 99),(R u71 Z329 71)⟩,⟨Z1198,(R Z5246 u127 127),Z1198,Z1198⟩,⟨(R u57 Z2086 57),(R Z5803 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z6568 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z4747 u12 12) u76 76) u117 117),Z7625,(R (R Z518 u3 3) u12 12)⟩,⟨Z1421,(R Z5405 u120 120),Z1421,Z1421⟩,⟨(R u126 Z2391 126),Z5996,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z6785 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z761,(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z7801 u99 99),Z761⟩,⟨(R u65 Z1695 65),(R Z5515 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),Z6184,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3668,(R Z6898 u111 111),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4024 u12 12) u76 76),(R Z7118 u28 28),(R (R Z163 u3 3) u12 12)⟩,⟨(R u84 Z1020 84),Z4983,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1952,(R Z5673 u100 100),Z1952,Z1952⟩,⟨(R u121 Z2955 121),(R Z6438 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4619 u127 127),(R Z7466 u80 80),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5281 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5829 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3321,(R Z6620 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z618,(R (R (R Z4785 u12 12) u76 76) u93 93),(R Z7695 u28 28),Z618⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5425 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z6036,Z2463,Z2463⟩,⟨Z3519,Z6812,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5558 u93 93) u127 127),Z1744,Z1744⟩,⟨(R u84 Z2696 84),Z6248,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3739,(R Z6933 u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R Z6995 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1791 u3 3),(R (R (R Z5585 u93 93) u120 120) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2825,(R Z6318 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z287,Z4272,(R (R Z7192 u28 28) u80 80),Z287⟩,⟨Z1088,(R Z5048 u120 120),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z6496 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,(R Z4699 u120 120),(R Z7539 u99 99),Z436⟩,⟨Z1337,(R (R Z5311 u120 120) u127 127),Z1337,Z1337⟩,⟨(R u108 Z2271 108),(R (R Z5861 u120 120) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3373,Z6682,Z3373,Z3373⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4808 u12 12) u76 76),(R Z7747 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1600 u93 93),(R Z5460 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3594,Z6851,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7035 u111 111),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,(R Z5622 u120 120),Z1876,Z1876⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6364 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4392 u93 93),(R Z7294 u80 80),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5219 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,(R Z5782 u127 127),Z2053,Z2053⟩,⟨(R u108 Z3114 108),(R Z6538 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z486,(R (R Z4735 u12 12) u76 76),(R Z7595 u28 28),Z486⟩,⟨Z1376,(R Z5352 u100 100),Z1376,Z1376⟩,⟨(R Z2342 u111 111),(R Z5970 u80 80),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3425,Z6739,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4827 u12 12) u76 76),Z7774,(R u7 Z713 7)⟩,⟨(R Z1653 u80 80),(R Z5500 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2632,Z6140,Z2632,Z2632⟩,⟨Z3644,Z6885,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7068 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z4950,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1922 u117 117),(R (R Z5647 u117 117) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z6404,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4508 u100 100),(R (R Z7437 u80 80) u99 99),(R u71 Z333 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5254 u100 100) u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2112 121),(R Z5810 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,(R Z6576 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z538,(R (R Z4768 u12 12) u76 76),(R Z7643 u28 28),Z538⟩,⟨Z1427,(R Z5409 u120 120),Z1427,Z1427⟩,⟨Z2402,(R Z6004 u99 99),Z2402,Z2402⟩,⟨Z3472,(R (R Z6790 u80 80) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z778,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z7810,Z778⟩,⟨Z1712,(R Z5519 u93 93),Z1712,Z1712⟩,⟨Z2667,(R Z6196 u28 28),Z2667,Z2667⟩,⟨Z3696,(R Z6907 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4039 u12 12) u76 76) u120 120),(R (R Z7130 u28 28) u99 99),(R (R Z189 u76 76) u100 100)⟩,⟨Z1032,(R Z4993 u100 100),Z1032,Z1032⟩,⟨Z1963,(R (R Z5692 u100 100) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6446,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4636 u117 117),(R (R Z7472 u80 80) u99 99),(R u71 Z367 71)⟩,⟨(R u57 Z1254 57),(R Z5288 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2166 108),(R (R Z5836 u120 120) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3325,(R Z6632 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z625,(R (R Z4791 u12 12) u76 76),Z7707,Z625⟩,⟨(R u126 Z1544 126),(R Z5429 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6048,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3546,(R Z6819 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4862 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R (R Z5562 u93 93) u117 117),Z1757,Z1757⟩,⟨(R u54 Z2722 54),Z6260,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3754,(R Z6940 u80 80),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7000 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1824,(R Z5591 u100 100),Z1824,Z1824⟩,⟨Z2830,(R Z6328 u80 80),Z2830,Z2830⟩⟩,⟨⟨Z292,(R Z4300 u117 117),(R Z7249 u28 28),Z292⟩,⟨Z1105,(R (R Z5053 u117 117) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z5743 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z6506 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z457,(R Z4707 u127 127),(R Z7551 u99 99),Z457⟩,⟨Z1341,(R Z5315 u100 100),Z1341,Z1341⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5866 u120 120),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3380,(R Z6704 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z686,(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z7752 u28 28) u99 99),Z686⟩,⟨(R Z1604 u127 127),Z5474,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2596,(R Z6112 u80 80),Z2596,Z2596⟩,⟨Z3610,(R Z6856 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R Z7046 u99 99),(R u1 Z38 1)⟩,⟨Z969,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),Z969,Z969⟩,⟨Z1888,(R Z5628 u117 117),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),Z6372,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4416 u93 93),(R Z7301 u80 80),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5227 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R (R Z5787 u120 120) u127 127),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4739 u12 12) u76 76) u100 100),Z7604,(R Z490 u76 76)⟩,⟨Z1384,(R Z5370 u120 120),Z1384,Z1384⟩,⟨(R Z2347 u111 111),Z5978,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3441,(R Z6754 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4831 u12 12) u76 76),(R Z7780 u99 99),(R u7 Z720 7)⟩,⟨(R Z1657 u80 80),(R (R Z5505 u117 117) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2643,(R Z6160 u111 111),Z2643,Z2643⟩,⟨Z3651,Z6889,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R Z7075 u80 80) u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z1012 84),(R Z4963 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,(R (R Z5651 u120 120) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z6416,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4551 u127 127),(R (R Z7447 u28 28) u80 80),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5262,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2121 121),(R Z5814 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6594,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4775 u12 12) u76 76),(R Z7667 u99 99),(R Z544 u76 76)⟩,⟨(R u84 Z1435 84),(R (R Z5416 u120 120) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2413,Z6012,Z2413,Z2413⟩,⟨Z3495,(R Z6796 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4849 u12 12) u76 76),(R Z7825 u99 99),(R Z783 u12 12)⟩,⟨Z1726,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1726,Z1726⟩,⟨Z2672,Z6212,Z2672,Z2672⟩,⟨Z3713,Z6920,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4060,(R Z7135 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u23 23),(R (R Z4999 u100 100) u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1973 u118 118),(R Z5696 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4659 u117 117),(R Z7491 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5295 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R Z5846 u127 127),Z2187,Z2187⟩,⟨Z3333,(R (R Z6644 u99 99) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4795 u12 12) u76 76) u117 117),Z7732,(R Z646 u93 93)⟩,⟨Z1554,Z5434,Z1554,Z1554⟩,⟨Z2507,Z6058,Z2507,Z2507⟩,⟨Z3551,(R Z6832 u99 99),Z3551,Z3551⟩⟩,⟨⟨Z864,(R (R Z4866 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1761 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2738,Z6276,Z2738,Z2738⟩,⟨Z3760,(R Z6964 u99 99),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R Z6979 u111 111),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4873 u12 12) u76 76) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1770,(R (R Z5576 u93 93) u127 127),Z1770,Z1770⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6296 u80 80),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4203,Z7143,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5029,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6472,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4680 u117 117),(R Z7522 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5304 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z5854 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,Z6654,Z3351,Z3351⟩⟩,⟨⟨Z652,(R (R Z4800 u12 12) u76 76),(R Z7739 u28 28),Z652⟩,⟨Z1569,(R Z5439 u117 117),Z1569,Z1569⟩,⟨(R u57 Z2522 57),Z6072,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,(R Z6842 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,Z7014,(R u65 Z27 65)⟩,⟨Z915,(R (R (R Z4891 u12 12) u76 76) u120 120),Z915,Z915⟩,⟨Z1834,Z5609,Z1834,Z1834⟩,⟨Z2839,(R Z6348 u80 80),Z2839,Z2839⟩⟩,⟨⟨Z297,(R Z4355 u117 117),(R Z7256 u28 28),Z297⟩,⟨Z1119,(R Z5207 u127 127),Z1119,Z1119⟩,⟨Z2038,(R (R Z5751 u120 120) u127 127),Z2038,Z2038⟩,⟨(R u121 Z3060 121),(R Z6522 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4716 u117 117),(R Z7581 u99 99),(R Z463 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z5336 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R (R Z5871 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3388,Z6717,Z3388,Z3388⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z7762 u28 28),(R Z701 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6124,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3618,(R (R Z6866 u99 99) u111 111),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,Z7057,(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z4932,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,(R Z5639 u117 117),Z1898,Z1898⟩,⟨Z2885,Z6382,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z326 71),(R Z4455 u117 117),(R Z7357 u28 28),(R u71 Z326 71)⟩,⟨Z1177,Z5241,Z1177,Z1177⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5799 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),(R Z6562 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4744 u12 12) u76 76),(R Z7613 u99 99),(R (R Z514 u3 3) u12 12)⟩,⟨Z1391,(R Z5400 u120 120),Z1391,Z1391⟩,⟨(R u126 Z2386 126),(R Z5990 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R Z6764 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4836 u12 12) u76 76),Z7796,(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5512 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u99 99),(R Z6176 u80 80),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3663,(R Z6894 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4019 u12 12) u76 76),(R Z7100 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4976 u93 93) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u54 Z1940 54),(R Z5667 u100 100),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2952 121),Z6428,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4600,(R Z7459 u80 80),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),(R Z5274 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2131,(R Z5822 u127 127),Z2131,Z2131⟩,⟨Z3318,Z6610,Z3318,Z3318⟩⟩,⟨⟨Z606,(R (R (R Z4781 u12 12) u76 76) u120 120),(R Z7689 u28 28),Z606⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5422 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2426,Z6028,Z2426,Z2426⟩,⟨Z3505,(R Z6808 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1737,(R (R Z5550 u93 93) u127 127),Z1737,Z1737⟩,⟨Z2683,(R Z6236 u80 80),Z2683,Z2683⟩,⟨Z3733,(R Z6929 u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R Z6992 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1788 u3 3),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6310 u28 28) u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z269,(R Z4244 u120 120),(R Z7157 u99 99),Z269⟩,⟨(R u54 Z1080 54),Z5042,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1990 7),Z5711,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6488,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4691 u127 127),(R Z7530 u28 28),(R u65 Z428 65)⟩,⟨Z1322,(R Z5308 u117 117),Z1322,Z1322⟩,⟨(R u108 Z2225 108),(R Z5858 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3357,Z6668,Z3357,Z3357⟩⟩,⟨⟨Z663,(R (R Z4804 u12 12) u76 76),(R Z7743 u28 28),Z663⟩,⟨(R Z1579 u23 23),(R (R Z5453 u100 100) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2547 121),Z6082,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z6847 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7022,(R u65 Z31 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z4895 u12 12) u76 76) u120 120),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R Z1843 u44 44),(R Z5616 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2850 u23 23),Z6358,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4379 u93 93),(R Z7273 u99 99),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z5216,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2047,(R Z5776 u120 120),Z2047,Z2047⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6532,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z483,(R Z4724 u120 120),(R Z7591 u28 28),Z483⟩,⟨Z1373,(R Z5340 u100 100),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z5960,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,Z6731,Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R (R Z4824 u12 12) u76 76) u93 93),(R Z7769 u99 99),Z705⟩,⟨Z1641,(R Z5496 u120 120),Z1641,Z1641⟩,⟨Z2620,(R Z6132 u28 28),Z2620,Z2620⟩,⟨Z3633,Z6876,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3983 u12 12) u76 76),Z7062,(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),(R Z4938 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1919,(R Z5643 u117 117),Z1919,Z1919⟩,⟨(R u54 Z2894 54),Z6394,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4467 u127 127),(R (R Z7401 u28 28) u80 80),(R u71 Z330 71)⟩,⟨Z1202,(R Z5249 u100 100),Z1202,Z1202⟩,⟨(R u57 Z2089 57),(R Z5804 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z6570,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z4748 u12 12) u76 76) u120 120),Z7632,(R Z519 u3 3)⟩,⟨(R u84 Z1422 84),Z5406,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2393 126),Z5998,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R (R Z6786 u80 80) u99 99),Z3469,Z3469⟩⟩,⟨⟨Z768,(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z7802 u99 99),Z768⟩,⟨(R u65 Z1703 65),(R Z5516 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),Z6188,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3670,Z6899,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4028 u12 12) u76 76),Z7119,(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1021 84),(R Z4987 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1954,(R (R Z5679 u100 100) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z6440 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R (R Z7468 u80 80) u99 99),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R Z5284 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5831 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z6622,Z3322,Z3322⟩⟩,⟨⟨Z620,(R (R Z4786 u12 12) u76 76),(R Z7696 u28 28),Z620⟩,⟨(R u126 Z1539 126),(R Z5426 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6040,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3521,Z6813,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4859 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5559 u93 93),Z1746,Z1746⟩,⟨(R u84 Z2701 84),Z6252,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3741,(R (R Z6936 u28 28) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3823,(R Z6996 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z902 84),(R (R Z4883 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,(R (R Z5586 u93 93) u127 127),Z1819,Z1819⟩,⟨Z2826,(R Z6320 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z288,Z4275,(R Z7200 u80 80),Z288⟩,⟨(R u54 Z1089 54),(R Z5050 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1996 7),(R Z5734 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,(R Z4700 u120 120),Z7541,Z440⟩,⟨Z1338,(R Z5312 u127 127),Z1338,Z1338⟩,⟨(R u108 Z2274 108),(R (R Z5863 u117 117) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3375,Z6684,Z3375,Z3375⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z7748 u28 28) u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5462,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u54 Z2573 54),Z6100,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3595,(R Z6853 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7036,Z35⟩,⟨(R u84 Z948 84),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,(R Z5624 u127 127),Z1879,Z1879⟩,⟨(R (R Z2874 u117 117) u120 120),Z6366,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4402 u93 93),(R (R Z7297 u28 28) u80 80),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u71 Z1163 71),(R Z5221 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R (R Z5783 u117 117) u120 120),Z2054,Z2054⟩,⟨(R u108 Z3116 108),(R Z6540 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4736 u12 12) u76 76),(R Z7596 u28 28),(R Z487 u76 76)⟩,⟨Z1377,(R Z5358 u100 100),Z1377,Z1377⟩,⟨(R Z2344 u111 111),(R Z5972 u80 80),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3427,(R Z6741 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4828 u12 12) u76 76),(R Z7776 u99 99),(R u7 Z714 7)⟩,⟨Z1654,(R Z5502 u127 127),Z1654,Z1654⟩,⟨Z2634,(R Z6144 u99 99),Z2634,Z2634⟩,⟨Z3645,(R Z6886 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7069 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1009 84),(R Z4952 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1923 u117 117),(R Z5648 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4539 u117 117),(R (R Z7444 u28 28) u80 80),Z334⟩,⟨(R Z1206 u23 23),(R (R Z5255 u100 100) u120 120),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u121 Z2115 121),(R (R Z5811 u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6580,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R Z7645 u28 28) u99 99),(R Z540 u76 76)⟩,⟨(R u84 Z1429 84),(R (R Z5412 u117 117) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2403,Z6006,Z2403,Z2403⟩,⟨Z3488,(R Z6791 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),Z7817,(R Z779 u12 12)⟩,⟨Z1714,(R (R Z5520 u93 93) u127 127),Z1714,Z1714⟩,⟨Z2668,Z6200,Z2668,Z2668⟩,⟨Z3707,Z6911,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z7131 u28 28),Z194⟩,⟨(R Z1044 u23 23),(R Z4994 u100 100),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1965,(R Z5693 u100 100),Z1965,Z1965⟩,⟨(R u121 Z2960 121),Z6448,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4646 u127 127),(R (R Z7473 u80 80) u99 99),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z5290,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),(R Z5839 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,(R Z6634 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z629,(R (R Z4792 u12 12) u76 76),(R Z7712 u99 99),Z629⟩,⟨(R u126 Z1545 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2491 108),Z6052,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3547,Z6828,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4863 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R (R Z5563 u93 93) u120 120),Z1758,Z1758⟩,⟨(R u54 Z2723 54),Z6264,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3756,(R Z6949 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7003,(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R (R Z4887 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,(R (R Z5597 u100 100) u127 127),Z1825,Z1825⟩,⟨Z2831,(R Z6332 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z293,(R Z4303 u120 120),(R (R Z7250 u28 28) u99 99),Z293⟩,⟨Z1107,(R Z5054 u120 120),Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R Z5744 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R Z6508 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,(R Z4708 u127 127),(R Z7568 u28 28),Z459⟩,⟨Z1355,Z5316,Z1355,Z1355⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5867 u120 120) u127 127),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3382,(R Z6708 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z695,(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R (R Z7753 u28 28) u99 99),Z695⟩,⟨(R (R Z1605 u93 93) u127 127),Z5476,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2602,Z6114,Z2602,Z2602⟩,⟨Z3613,Z6858,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R Z7050 u111 111),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,Z5630,Z1893,Z1893⟩,⟨(R u54 Z2879 54),(R Z6374 u99 99),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4419 u93 93) u127 127),(R Z7305 u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5229 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5791,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6550 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z491,(R (R Z4740 u12 12) u76 76),(R Z7605 u99 99),Z491⟩,⟨Z1385,Z5376,Z1385,Z1385⟩,⟨(R u126 Z2377 126),Z5980,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z6756,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4832 u12 12) u76 76),(R Z7781 u99 99),(R u7 Z722 7)⟩,⟨(R Z1658 u80 80),(R (R Z5507 u120 120) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2644,Z6162,Z2644,Z2644⟩,⟨Z3653,Z6890,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7076 u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z4965 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z5652 u127 127),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6418,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4575 u117 117),(R (R Z7448 u28 28) u80 80),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z5264 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),(R (R Z5815 u120 120) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z6596,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z545,(R (R Z4777 u12 12) u76 76),(R Z7671 u99 99),Z545⟩,⟨(R u84 Z1438 84),(R Z5417 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2415,(R Z6018 u111 111),Z2415,Z2415⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4850 u12 12) u76 76),(R Z7832 u99 99),(R Z784 u12 12)⟩,⟨Z1729,(R Z5534 u93 93),Z1729,Z1729⟩,⟨Z2674,Z6216,Z2674,Z2674⟩,⟨Z3715,(R Z6922 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4079,(R Z7136 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z5014,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1974 u118 118),(R (R Z5698 u100 100) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2964 121),Z6460,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4663 u120 120),(R Z7502 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R (R Z5847 u117 117) u120 120),Z2189,Z2189⟩,⟨Z3335,(R Z6646 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z647,(R (R (R Z4796 u12 12) u76 76) u120 120),(R Z7733 u28 28),Z647⟩,⟨Z1556,Z5435,Z1556,Z1556⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6834,Z3563,Z3563⟩⟩,⟨⟨Z869,(R (R (R Z4867 u12 12) u76 76) u127 127),Z869,Z869⟩,⟨(R Z1762 u100 100),(R (R Z5569 u93 93) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2745 u61 61),(R Z6284 u111 111),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3762,(R Z6972 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3791,Z6981,(R u1 Z7 1)⟩,⟨(R Z890 u20 20),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1771,(R (R Z5577 u93 93) u117 117),Z1771,Z1771⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6300 u80 80),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z247,Z4212,Z7144,Z247⟩,⟨Z1076,Z5031,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4683 u120 120),(R Z7523 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5305,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2212 u44 44),Z5855,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R (R Z4801 u12 12) u76 76) u100 100),(R Z7740 u28 28),Z653⟩,⟨(R Z1574 u23 23),Z5441,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2535 121),(R Z6074 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z6843 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7016 u99 99),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4892 u12 12) u76 76),Z917,Z917⟩,⟨Z1837,(R Z5613 u117 117),Z1837,Z1837⟩,⟨Z2842,Z6352,Z2842,Z2842⟩⟩,⟨⟨Z298,Z4364,Z7263,Z298⟩,⟨(R Z1124 u118 118),(R Z5208 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,Z5761,Z2041,Z2041⟩,⟨Z3071,(R Z6524 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z472,(R (R Z4719 u117 117) u127 127),(R Z7588 u28 28),Z472⟩,⟨Z1369,(R (R Z5337 u93 93) u120 120),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5872 u120 120) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,Z6719,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4820 u12 12) u76 76) u93 93),(R (R Z7766 u28 28) u111 111),(R Z702 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5487 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),Z6126,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3619,(R Z6867 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7058 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),(R Z4933 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,(R Z5640 u120 120),Z1899,Z1899⟩,⟨Z2888,Z6384,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),(R Z4456 u117 117),(R (R Z7359 u28 28) u111 111),(R u71 Z327 71)⟩,⟨Z1182,(R Z5243 u117 117),Z1182,Z1182⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5801 u127 127),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),(R Z6564 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4745 u12 12) u76 76),(R Z7616 u99 99),(R (R Z515 u3 3) u12 12)⟩,⟨Z1392,Z5401,Z1392,Z1392⟩,⟨(R u126 Z2388 126),(R Z5992 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,(R Z6769 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4837 u12 12) u76 76) u127 127),(R Z7798 u99 99),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5513 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z6178,Z2661,Z2661⟩,⟨Z3665,Z6895,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4020 u12 12) u76 76),(R Z7104 u111 111),Z141⟩,⟨(R u84 Z1018 84),(R Z4977 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u54 Z1943 54),(R (R Z5669 u100 100) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2953 121),Z6430,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4603,(R (R Z7461 u80 80) u99 99),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5277,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z5824 u117 117),Z2136,Z2136⟩,⟨Z3319,Z6612,Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4782 u12 12) u76 76),(R (R Z7690 u28 28) u99 99),Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,Z6030,Z2427,Z2427⟩,⟨Z3506,Z6810,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z5551 u93 93),Z1738,Z1738⟩,⟨(R Z2689 u20 20),Z6240,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3735,Z6931,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R Z6993 u28 28),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z4880 u12 12) u76 76) u120 120),Z897,Z897⟩,⟨(R Z1789 u3 3),(R (R Z5582 u93 93) u117 117),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6312 u28 28) u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z270,Z4248,(R Z7170 u111 111),Z270⟩,⟨Z1082,(R Z5044 u120 120),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5717,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6492,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4695 u117 117),Z7537,(R u65 Z430 65)⟩,⟨Z1328,(R (R Z5309 u117 117) u127 127),Z1328,Z1328⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R Z5859 u117 117) u127 127),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3359,Z6672,Z3359,Z3359⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4806 u12 12) u76 76),(R (R Z7745 u28 28) u111 111),(R (R Z675 u30 30) u46 46)⟩,⟨Z1584,Z5455,Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6084,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6848,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7024 u111 111),(R u65 Z32 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z4896 u12 12) u76 76),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1844 u44 44),Z5619,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2851 u23 23),Z6360,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4387 u93 93),(R Z7280 u111 111),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),Z5217,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2048,(R Z5779 u117 117),Z2048,Z2048⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6534 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4727 u120 120) u127 127),(R Z7592 u28 28),Z484⟩,⟨Z1374,(R Z5348 u117 117),Z1374,Z1374⟩,⟨Z2330,Z5964,Z2330,Z2330⟩,⟨Z3422,Z6732,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z7771,(R u7 Z707 7)⟩,⟨Z1643,(R Z5498 u127 127),Z1643,Z1643⟩,⟨Z2623,Z6136,Z2623,Z2623⟩,⟨Z3635,Z6883,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3988 u12 12) u76 76),(R Z7065 u111 111),(R u65 Z64 65)⟩,⟨(R u84 Z1006 84),Z4944,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1920 u117 117),(R Z5644 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2897,Z6396,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z331 71),(R Z4496 u100 100),(R (R Z7413 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5252 u100 100),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u57 Z2091 57),(R Z5807 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6572,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z531,(R (R Z4749 u12 12) u76 76),(R Z7633 u28 28),Z531⟩,⟨Z1424,(R Z5407 u127 127),Z1424,Z1424⟩,⟨(R u126 Z2394 126),Z6000,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,(R Z6787 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z772,(R (R (R Z4842 u12 12) u76 76) u100 100),Z7806,Z772⟩,⟨(R u65 Z1704 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z6192,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3689,Z6900,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z4034 u12 12) u76 76) u117 117),(R Z7128 u28 28),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z1022 84),Z4989,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1957,(R Z5680 u100 100),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4631,(R (R Z7469 u80 80) u99 99),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),Z5286,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5832 u117 117) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3323,Z6628,Z3323,Z3323⟩⟩,⟨⟨Z621,(R (R (R Z4787 u12 12) u76 76) u100 100),Z7703,Z621⟩,⟨(R u126 Z1541 126),(R (R Z5427 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6044 u80 80),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3524,Z6817,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4860 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R Z5560 u93 93),Z1755,Z1755⟩,⟨(R u84 Z2707 84),(R Z6254 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3750,(R Z6937 u80 80),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R (R Z6998 u28 28) u111 111),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R Z4884 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,(R Z5587 u100 100),Z1821,Z1821⟩,⟨Z2827,(R (R Z6322 u80 80) u99 99),Z2827,Z2827⟩⟩,⟨⟨Z289,Z4279,(R Z7217 u28 28),Z289⟩,⟨Z1103,(R (R Z5051 u117 117) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5739 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z6502,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z446,Z4704,(R Z7546 u99 99),Z446⟩,⟨Z1339,(R Z5313 u93 93),Z1339,Z1339⟩,⟨(R u108 Z2280 108),(R Z5864 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,Z6688,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R (R Z4810 u12 12) u76 76) u120 120),(R (R Z7749 u28 28) u99 99),Z683⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5472 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2576,Z6104,Z2576,Z2576⟩,⟨Z3596,Z6854,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7043 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1883,Z5625,Z1883,Z1883⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6368,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4407 u93 93) u117 117),(R Z7298 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5222 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R Z5784 u117 117),Z2055,Z2055⟩,⟨(R u108 Z3117 108),(R (R Z6542 u28 28) u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z7598 u99 99),(R Z488 u76 76)⟩,⟨Z1379,(R (R Z5360 u100 100) u120 120),Z1379,Z1379⟩,⟨(R Z2345 u111 111),Z5974,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3428,Z6742,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4829 u12 12) u76 76),(R Z7777 u99 99),(R u7 Z716 7)⟩,⟨(R Z1655 u80 80),(R (R Z5503 u117 117) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2635,Z6148,Z2635,Z2635⟩,⟨Z3647,Z6887,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3999 u12 12) u76 76),(R (R Z7072 u28 28) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),Z4953,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R (R Z5649 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6410 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4540 u117 117),(R (R Z7445 u28 28) u80 80),(R u7 Z335 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5256 u100 100),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u121 Z2117 121),(R Z5812 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6584,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4773 u12 12) u76 76),(R Z7647 u28 28),(R Z541 u76 76)⟩,⟨(R u84 Z1431 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,Z6008,Z2404,Z2404⟩,⟨Z3489,Z6794,Z3489,Z3489⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z7821 u99 99),(R Z780 u12 12)⟩,⟨Z1723,(R (R Z5521 u93 93) u100 100),Z1723,Z1723⟩,⟨Z2669,Z6204,Z2669,Z2669⟩,⟨Z3708,Z6918,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R Z7132 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u23 23),(R Z4995 u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1968,(R (R Z5694 u100 100) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6450,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4647 u127 127),(R Z7481 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1270 121),(R Z5291 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2175 108),(R Z5843 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,(R Z6636 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z632,(R (R Z4793 u12 12) u76 76),(R Z7713 u99 99),Z632⟩,⟨(R u126 Z1546 126),(R Z5431 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2497 108),Z6054,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3548,(R Z6829 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R Z5564 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u54 Z2729 54),(R Z6268 u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3757,(R Z6952 u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,Z7007,(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z4888 u12 12) u76 76) u127 127),Z908,Z908⟩,⟨Z1828,Z5601,Z1828,Z1828⟩,⟨Z2833,(R (R Z6340 u80 80) u111 111),Z2833,Z2833⟩⟩,⟨⟨Z294,(R Z4311 u127 127),(R Z7252 u28 28),Z294⟩,⟨Z1108,(R (R Z5055 u120 120) u127 127),Z1108,Z1108⟩,⟨(R (R Z2024 u99 99) u111 111),(R (R Z5747 u117 117) u120 120),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u121 Z3048 121),Z6512,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z460,(R (R Z4711 u117 117) u120 120),(R Z7571 u99 99),Z460⟩,⟨Z1358,Z5319,Z1358,Z1358⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5868 u127 127),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3384,Z6710,Z3384,Z3384⟩⟩,⟨⟨Z696,(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z7754 u28 28),Z696⟩,⟨Z1606,(R Z5477 u117 117),Z1606,Z1606⟩,⟨(R Z2607 u118 118),Z6116,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3614,(R Z6860 u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R Z7053 u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z4928,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1894,(R Z5631 u127 127),Z1894,Z1894⟩,⟨(R u54 Z2881 54),(R Z6376 u99 99),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u71 Z322 71),Z4435,(R Z7322 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u100 100),(R Z5792 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3198 126),(R Z6552 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4741 u12 12) u76 76),Z7607,(R Z492 u76 76)⟩,⟨Z1388,Z5380,Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z5984,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,(R Z6757 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4833 u12 12) u76 76),(R Z7788 u111 111),(R u7 Z723 7)⟩,⟨Z1659,(R Z5508 u127 127),Z1659,Z1659⟩,⟨Z2646,Z6164,Z2646,Z2646⟩,⟨Z3656,(R Z6891 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4011 u12 12) u76 76),(R Z7080 u80 80),Z87⟩,⟨(R u84 Z1014 84),(R Z4966 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u54 Z1934 54),(R Z5654 u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2949 121),Z6420,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4587 u127 127),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),(R Z5265 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),Z5817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),Z6600,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R (R Z4778 u12 12) u76 76),(R Z7672 u99 99),Z599⟩,⟨(R Z1443 u76 76),(R Z5418 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2417,(R Z6020 u111 111),Z2417,Z2417⟩,⟨Z3500,(R Z6799 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R Z4852 u12 12) u76 76),Z7835,Z811⟩,⟨Z1734,(R Z5535 u93 93),Z1734,Z1734⟩,⟨Z2677,(R Z6224 u111 111),Z2677,Z2677⟩,⟨Z3716,Z6923,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4092,(R Z7138 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5019,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),(R (R Z5699 u100 100) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4671 u127 127),(R Z7505 u99 99),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),(R Z5300 u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2200,(R (R Z5849 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3337,(R Z6648 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4797 u12 12) u76 76),(R (R Z7734 u28 28) u99 99),(R Z649 u93 93)⟩,⟨Z1557,Z5436,Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z6062 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6839 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z882,(R (R Z4868 u12 12) u76 76),Z882,Z882⟩,⟨Z1763,(R (R Z5571 u93 93) u127 127),Z1763,Z1763⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6288,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z3763,Z6973,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40510 ok40510)
