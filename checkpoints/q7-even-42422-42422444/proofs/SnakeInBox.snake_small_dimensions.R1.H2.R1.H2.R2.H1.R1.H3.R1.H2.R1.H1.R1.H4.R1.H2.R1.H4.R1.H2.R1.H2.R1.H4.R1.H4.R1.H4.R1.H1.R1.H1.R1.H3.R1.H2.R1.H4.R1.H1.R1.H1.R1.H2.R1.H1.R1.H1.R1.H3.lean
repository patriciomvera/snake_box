import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618414134) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 9150620983040286703660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769868) (lf 1026932873683042380) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577650871) (lf 8781541968785162420236) (lf 16577650871) (lf 16577650871))) (node (node (lf 106507) (lf 1026932874555457612) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1008905281033994292) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 16442982504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391773) (lf 7674737329858134196246) (lf 3391773) (lf 3391773))) (node (node (lf 5570207763) (lf 7527091322972686172188) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091751) (lf 1116992771602710582) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321377) (lf 6125012661583527231496) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 828759099599880230) (lf 3375445) (lf 3375445))) (node (node (lf 103914386186389) (lf 819749694074175532) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115943859833552900) (lf 963886874261880896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876621) (lf 8191264170624869285896) (lf 876621) (lf 876621)) (lf 85771235622940))) (node (node (node (lf 1335429) (lf 116553870163979) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 98960878813236) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 140753864720572) (lf 891800697082265620) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 95118293082253) (lf 1117010364661170262) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1008906378532044854) (lf 1450033) (lf 1450033)) (node (lf 15101255893) (lf 134701986414640) (lf 15101255893) (lf 15101255893)) (node (lf 3178801) (lf 8781505947684724785178) (lf 3178801) (lf 3178801))) (node (node (lf 5704687637) (lf 1026906483658850332) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 126450682888250) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 936836692550746120) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7010555475006696325162) (lf 3391845) (lf 3391845))) (node (node (lf 6375596059) (lf 94565114003500) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1035953265466703936) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678)) (lf 810742500255236140))) (node (node (node (lf 4630585349) (lf 117657073008704) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 98963160563764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206733) (lf 1035951068054077536) (lf 15101206733) (lf 15101206733)) (node (lf 3547567) (lf 855765300040679444) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 126453166194790) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 963870381587365942) (lf 12148170915) (lf 12148170915)) (node (lf 120960373571738) (lf 134706147213416) (lf 120960373571738) (lf 120960373571738)) (node (lf 3440955) (lf 108864000491590) (lf 3440955) (lf 3440955))) (node (node (lf 3691175955) (lf 9150539909450900865052) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956063) (lf 117654858416186) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616103) (lf 7231889363602151653384) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359091) (lf 891817192172601406) (lf 3359091) (lf 3359091))) (node (node (lf 12013838499) (lf 1026915279751938092) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1035944469373550664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 891800696545394700) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116987274916986924))) (node (node (node (lf 1105927) (lf 117657073008712) (lf 1105927) (lf 1105927)) (node (lf 3288702989) (lf 9150503893848021368884) (lf 3288702989) (lf 3288702989)) (node (lf 1728659) (lf 134699302060040) (lf 1728659) (lf 1728659)) (node (lf 3293455) (lf 765699907649880086) (lf 3293455) (lf 3293455))) (node (node (lf 5435957257) (lf 7822194192156302082076) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 8412679167994082541622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418591) (lf 7453151213295266594824) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227975) (lf 122056528953438) (lf 3227975) (lf 3227975))) (node (node (lf 10404098780955983101962) (lf 1116978477548781596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 136347898544186) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7305766411889671651336) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408255) (lf 7305793463174249873470) (lf 3408255) (lf 3408255))) (node (node (lf 125905692565667) (lf 954857686116761644) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 126450951569480) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 8781415867995595816972) (lf 2023543) (lf 2023543)) (lf 963869282075574283)))) (node (node (node (node (lf 548869) (lf 1035927978913873974) (lf 548869) (lf 548869)) (node (lf 12282290339) (lf 819754092120686644) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1117004865827848268) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 7305586274501646270484) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1026919679543509044) (lf 7449468967) (lf 7449468967)) (node (lf 14430134471) (lf 134702523777060) (lf 14430134471) (lf 14430134471)) (node (lf 3522845) (lf 101165808435226) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 8486322014807327686684) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 117653516058682) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821457) (lf 7231817306008113594376) (lf 17248821457) (lf 17248821457)) (node (lf 3539285) (lf 909828290939273254) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638229) (lf 7822239236948668891180) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377182403) (lf 116555346772032) (lf 125908377182403) (lf 125908377182403)) (node (lf 630829) (lf 999873891047030792) (lf 630829) (lf 630829)) (lf 954848892238331932))) (node (node (node (lf 1335431) (lf 126450682773515) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 1026919677798334516) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 116556689129556) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 87970863185940) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112710479093893) (lf 1035951068658057312) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 1116992771199549494) (lf 11879702701) (lf 11879702701)) (node (lf 15034138836) (lf 134704134553680) (lf 15034138836) (lf 15034138836)) (node (lf 3326257) (lf 101166211137574) (lf 3326257) (lf 3326257))) (node (node (lf 117110136283283) (lf 85770363207708) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 954875276826345530) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7047258181) (lf 7305649318299359805448) (lf 7047258181) (lf 7047258181)) (node (lf 3228009) (lf 7305766430581369323562) (lf 3228009) (lf 3228009))) (node (node (lf 123705863938193) (lf 918828887084367916) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768226848774) (lf 126450951569472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17248690353) (lf 666609717644263436) (lf 17248690353) (lf 17248690353)) (lf 94562295316491))) (node (node (node (lf 2483200005) (lf 9329000512) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 954862082686779444) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 1035953267077333092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 882786897804951572) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 126452293746699) (lf 1695889) (lf 1695889)) (node (lf 819754100241744018) (lf 100064014434358) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1810637) (lf 6272523563778688778248) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 882809991307231294) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 963856089278496796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564846) (lf 123152416636986) (lf 1564846) (lf 1564846)) (node (lf 108203214782563847118798918) (lf 8191120055436793167880) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375481) (lf 104465953521726) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 94566456295468) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 1026938369496236104) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007219) (lf 828752500785184780) (lf 2007219) (lf 2007219)) (lf 819754091852234763))) (node (node (node (lf 581639) (lf 126450682888203) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 8486457135990288580660) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 1103475376589717516) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227927) (lf 891800697216483350) (lf 3227927) (lf 3227927))) (node (node (lf 11879456909) (lf 6715425576528734748700) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 8412724203990356328502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321423) (lf 5682272789415183171592) (lf 15101321423) (lf 15101321423)) (node (lf 3424585) (lf 7010528450110397169700) (lf 3424585) (lf 3424585))) (node (node (lf 85772310036618) (lf 810742494819418156) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161600707) (lf 125351037042752) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 855758702970912776) (lf 57731273498697) (lf 57731273498697)) (node (lf 9060171787) (lf 891817186803892286) (lf 9060171787) (lf 9060171787))) (node (node (lf 15369347237) (lf 8486466138791496826924) (lf 15369347237) (lf 15369347237)) (node (lf 5167996941) (lf 8456585288) (lf 5167996941) (lf 5167996941)) (node (lf 8121147447) (lf 792710507210866700) (lf 8121147447) (lf 8121147447)) (lf 98965107064884)))) (node (node (node (node (lf 548875) (lf 100064618856502) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 7822239241346715402292) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 963886876946251860) (lf 5302214727) (lf 5302214727)) (node (lf 17249018041) (lf 7453178241490100633620) (lf 17249018041) (lf 17249018041))) (node (node (lf 1155085) (lf 1035944469373550603) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1116991671688314932) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 134702523793446) (lf 14967038103) (lf 14967038103)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 85766739279900) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7114063930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 8191047997842755108872) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 1071957877524906022) (lf 3277151) (lf 3277151))) (node (node (lf 6936696433977169445004) (lf 819749697295401004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 1035945568885194816) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438291535) (lf 720657313635139596) (lf 69826438291535) (lf 69826438291535)) (lf 1035913683047514123))) (node (node (node (lf 1597579) (lf 136347495383051) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 98964502691892) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712209) (lf 9150611998930776129622) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 828755799856988180) (lf 3162371) (lf 3162371))) (node (node (lf 7526974222789667537028) (lf 1117015862219309152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 954863182198341686) (lf 11879686289) (lf 11879686289)) (node (lf 16644833492) (lf 134702925938750) (lf 16644833492) (lf 16644833492)) (node (lf 3506485) (lf 891806195445710890) (lf 3506485) (lf 3506485))) (node (node (lf 117110136283269) (lf 85770363273244) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 112157300195386) (lf 12685058205) (lf 12685058205)) (node (lf 13134550210374361710628) (lf 828753600028393480) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457387) (lf 7674728333653995716650) (lf 3457387) (lf 3457387))) (node (node (lf 123156108116112) (lf 1026915279751872556) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023109831) (lf 8456585280) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753461969072) (lf 6125012663782550487052) (lf 140753461969072) (lf 140753461969072)) (lf 94562832187403))) (node (node (node (lf 11074084997) (lf 9060728896) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1035926877187407924) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1117019159479009382) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 7674755343157132083220) (lf 3195149) (lf 3195149))) (node (node (lf 1695879) (lf 8456585227) (lf 1695879) (lf 1695879)) (node (lf 1387137825643986964) (lf 918834386655871030) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 8190984947447971807240) (lf 15101304989) (lf 15101304989)) (node (lf 3506497) (lf 999906880153960516) (lf 3506497) (lf 3506497))) (node (node (lf 963870385950048390) (lf 1008892085552283676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 21475369022) (lf 125351439925306) (lf 21475369022) (lf 21475369022)) (node (lf 131407143526567) (lf 7453277314084833198088) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473785) (lf 936856486981271620) (lf 3473785) (lf 3473785))) (node (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 12101532526851584983048) (lf 117656200593480) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795)) (lf 98965375156276))) (node (node (node (lf 1630343) (lf 136348502523976) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 8412679166894570913844) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916741) (lf 1103473178103300116) (lf 14295916741) (lf 14295916741)) (node (lf 3490073) (lf 828753600967917590) (lf 3490073) (lf 3490073))) (node (node (lf 14026940553) (lf 8264952078723155656732) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 8486529194683838267446) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 7010438362724686807048) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 7010555471708161441828) (lf 3244363) (lf 3244363))) (node (node (lf 156132597514260) (lf 7822230229749414133804) (lf 156132597514260) (lf 156132597514260)) (node (lf 8338874188302428700867) (lf 8456306752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621353597059760200) (lf 7674728314962298044424) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 774704907143184412) (lf 8191246189211708604484) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 99517413499013) (lf 8486511174787770613804) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082885) (lf 954875278302806092) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 909828289194442764) (lf 7986798679) (lf 7986798679)) (lf 1116991672963498036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328656442) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 8486322028001467220020) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 792721505279934484) (lf 2105533) (lf 2105533))) (node (node (lf 42334217805837) (lf 1026938371845161046) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 100060390441014) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 134701315325990) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309863) (lf 909828290133966874) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 85769020981276) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 116553870278714) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459523) (lf 855771899257929736) (lf 7181459523) (lf 7181459523)) (node (lf 3440993) (lf 855775195645329446) (lf 3440993) (lf 3440993))) (node (node (lf 8117414155484147122316) (lf 918828887084318764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 1026943867054456896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538449985582) (lf 6493920523659648335884) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1116978478823964700))) (node (node (node (lf 7158066364012550996100) (lf 9060286528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 963869282075672628) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 1117010363385987158) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 882806691967041556) (lf 3252619) (lf 3252619))) (node (node (lf 253969) (lf 1117018059967332359) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 1035927976698970166) (lf 3959857203) (lf 3959857203)) (node (lf 14161633435) (lf 134703462809670) (lf 14161633435) (lf 14161633435)) (node (lf 3424567) (lf 999895885037682736) (lf 3424567) (lf 3424567))) (node (node (lf 954862087049461892) (lf 918820094346887196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 1026937269984591930) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 7674593206973476683784) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 891813893100847152) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 918828887084433452) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 112157300195400) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 974899) (lf 8781343810401557757964) (lf 974899) (lf 974899)) (lf 1035922479140667403))) (node (node (node (lf 13221601413) (lf 112159514787912) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 7822338320538517733428) (lf 3020251173) (lf 3020251173)) (node (lf 1761491) (lf 1103473177297993736) (lf 1761491) (lf 1761491)) (node (lf 3162383) (lf 999880488116797460) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 6715389547731715719196) (lf 1140957193) (lf 1140957193)) (node (lf 103916265447589) (lf 8412670160794827784246) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 108862389420102) (lf 3227973) (lf 3227973))) (node (node (lf 18790662152) (lf 9150611967044938924060) (lf 18790662152) (lf 18790662152)) (node (lf 5033730115) (lf 1117019159478976570) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 909828288926007304) (lf 131407143297191) (lf 131407143297191)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 918828890439909420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893214411) (lf 123153758814280) (lf 13893214411) (lf 13893214411)) (node (lf 2040053) (lf 7010528436916257636364) (lf 2040053) (lf 2040053)) (lf 954862086109429812))) (node (node (node (lf 9740205138888510980100) (lf 8456306699) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 8412724202890844700724) (lf 3288719403) (lf 3288719403)) (node (lf 14832803989) (lf 134700107366420) (lf 14832803989) (lf 14832803989)) (node (lf 3277083) (lf 936849887629803542) (lf 3277083) (lf 3277083))) (node (node (lf 7674638256168252833928) (lf 9150395794262824747036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 1035927976967716918) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 23623114832) (lf 7674521149379438624776) (lf 23623114832) (lf 23623114832)) (node (lf 3391821) (lf 855774096133701668) (lf 3391821) (lf 3391821))) (node (node (lf 88521223397525) (lf 8486313016404165951532) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 1035940071326974016) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181262891) (lf 7674737322161552801800) (lf 7181262891) (lf 7181262891)) (node (lf 810733704162213916) (lf 8781560015069509140550) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 8412526040113556504708) (lf 1026915280154820652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 9150593979034708475980) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130775) (lf 7453340366678639755276) (lf 16712130775) (lf 16712130775)) (lf 100059450884107))))) (node (node (node (node (node (lf 90117) (lf 954863182198259723) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 1116987273641803820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 1035940071595622476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117028512710705334) (lf 8781650055176219508748) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 221195) (lf 1035940071326973963) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 8486529193584326639668) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 1103473179177041956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3440925) (lf 891795196571336726) (lf 3440925) (lf 3440925))) (node (node (lf 1812127763) (lf 7822239228152575868956) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 4832362554) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025113761) (lf 6272586614173472079880) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391829) (lf 855785095410728998) (lf 3391829) (lf 3391829))) (node (node (lf 103914386186381) (lf 819749694476828716) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115943860034904068) (lf 1008922871206674496) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 876589) (lf 909801898499457032) (lf 876589) (lf 876589)) (lf 85770967253020))) (node (node (node (lf 1597573) (lf 117653516009483) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 918833285130829876) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 1026937271729553492) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 909815095591780372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112710479126669) (lf 117656200593419) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 1026920777309962294) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711868629) (lf 134703329247300) (lf 16711868629) (lf 16711868629)) (node (lf 3211569) (lf 8191246166121964421146) (lf 3211569) (lf 3211569))) (node (node (lf 46732801187861) (lf 1035913683047809052) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 7114129466) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504007331) (lf 999887087334047752) (lf 15504007331) (lf 15504007331)) (node (lf 3457383) (lf 7305703380186586021930) (lf 3457383) (lf 3457383))) (node (node (lf 4228112407) (lf 1116987273641410604) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 125351439925312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248936145) (lf 7453151215494289850380) (lf 17248936145) (lf 17248936145)) (lf 819749693805658123))) (node (node (node (lf 1409392645) (lf 123151745286155) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1116991671687970868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 1117015860944126048) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 7305793440084505690132) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 1117019160485757030) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 1026920777310076982) (lf 12148170899) (lf 12148170899)) (node (lf 122059885199514) (lf 5460866824533992112136) (lf 122059885199514) (lf 122059885199514)) (node (lf 3473723) (lf 114361558630480) (lf 3473723) (lf 3473723))) (node (node (lf 3691241495) (lf 954848891365916700) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705591) (lf 117656200593466) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 7305676339897124077576) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391859) (lf 909831590682116158) (lf 3391859) (lf 3391859))) (node (node (lf 15235063971) (lf 1035922479140896812) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 116555346772040) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023669) (lf 909815095054909452) (lf 2023669) (lf 2023669)) (lf 94566456066059))) (node (node (node (lf 73735) (lf 123154362794056) (lf 73735) (lf 73735)) (node (lf 3020201997) (lf 918833288486420532) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 1103512759717183496) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 792721505414152214) (lf 3326223) (lf 3326223))) (node (node (lf 5436219409) (lf 8412490002516081475612) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 8486466144289054965814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12913288357932668928030) (lf 7674512142180183867400) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743))) (node (node (lf 10404224882845128286218) (lf 85770363551772) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 14161584323) (lf 112155286896704) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 7453340364479616499720) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441023) (lf 7674728344649111994430) (lf 3441023) (lf 3441023))) (node (node (lf 125906229436579) (lf 9150539918246993887276) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 1117019159478976584) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 828759097855049740) (lf 8523817079) (lf 8523817079)) (lf 1026919677798285323)))) (node (node (node (node (lf 286727) (lf 1035927979182309430) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 819754092523339828) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 112158642618444) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 7674521155976508391444) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269899) (lf 112158642372619) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1035926877456089140) (lf 7449600047) (lf 7449600047)) (node (lf 14430134423) (lf 1103490771363348516) (lf 14430134423) (lf 14430134423)) (node (lf 3178789) (lf 855771900465889306) (lf 3178789) (lf 3178789))) (node (node (lf 14161191059) (lf 819740901202378780) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 123151745286202) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206689) (lf 7305604282303086018568) (lf 15101206689) (lf 15101206689)) (node (lf 3359063) (lf 936849888703545382) (lf 3359063) (lf 3359063))) (node (node (lf 121506840682645) (lf 7896026213243641315372) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377247941) (lf 1117009263874179136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639368545190641708) (lf 1071931485487693832) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 1026906483658555403))) (node (node (node (lf 1597575) (lf 126453166161978) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 1035926877187293236) (lf 12416589961) (lf 12416589961)) (node (lf 14966972615) (lf 1008923972731666518) (lf 14966972615) (lf 14966972615)) (node (lf 2105593) (lf 7674584206371291693076) (lf 2105593) (lf 2105593))) (node (node (lf 112711552835717) (lf 1035951066443415563) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 100064014319670) (lf 1450159) (lf 1450159)) (node (lf 136354475983060) (lf 16443179112) (lf 136354475983060) (lf 136354475983060)) (node (lf 3375413) (lf 936839992696242214) (lf 3375413) (lf 3375413))) (node (node (lf 99516339626117) (lf 1026906483658915868) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814563866) (lf 1008918473160097850) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7047258149) (lf 7453223270889304653832) (lf 7047258149) (lf 7047258149)) (node (lf 3309929) (lf 7453340383171314171946) (lf 3309929) (lf 3309929))) (node (node (lf 10805805200) (lf 954857684640202796) (lf 10805805200) (lf 10805805200)) (node (lf 98531217821735768159698950) (lf 1117019159478976576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17181819088) (lf 8781316788803793485836) (lf 17181819088) (lf 17181819088)) (lf 94567328645164))) (node (node (node (lf 4630814725) (lf 136348502523968) (lf 4630814725) (lf 4630814725)) (node (lf 95669055742090) (lf 963869282075738164) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 1117018059967381604) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 126453166358630) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 7822338321638029361206) (lf 1482805) (lf 1482805)) (node (lf 1810589) (lf 7010393326728413020168) (lf 1810589) (lf 1810589)) (node (lf 3375425) (lf 104464342908990) (lf 3375425) (lf 3375425))) (node (node (lf 118209782145171) (lf 9150548916650155622428) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 1117015860944044090) (lf 12819284142) (lf 12819284142)) (node (lf 108203214782563847118798886) (lf 765686710423339016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408249) (lf 1071961177267748926) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1035945568885194824) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7010501415318493364236) (lf 2023651) (lf 2023651)) (lf 98959939239947))) (node (node (node (lf 1122439) (lf 7114129415) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 954862084163272756) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531270608053633044) (lf 1103478675124649996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 936836693490270230) (lf 3277079) (lf 3277079))) (node (node (lf 14026940557) (lf 810733698726395932) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 8486511180285328752694) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 720658412878348296) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457353) (lf 7305676355290286866468) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 810742495222071340) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 126450682888256) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 8781505937789120135176) (lf 66527500755017) (lf 66527500755017)) (node (lf 117656804573195) (lf 936853183077679166) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 12148056197) (lf 963864885371519020) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 136347898544200) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 855785093665898508) (lf 8523800679) (lf 8523800679)) (lf 98965375500340)))) (node (node (node (node (lf 286739) (lf 100064014286859) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 7896026217641687826484) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 738678309751390228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 24740957921293) (lf 116557561544788) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468655) (lf 98964503085108) (lf 16040468655) (lf 16040468655)) (node (lf 16577650887) (lf 1103490771497566246) (lf 16577650887) (lf 16577650887)) (node (lf 3211559) (lf 7010510430214329516058) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 954848888547131420) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 136347495432250) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 747685508200841224) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 7231979452087373643814) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 819749698637578284) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276964839618) (lf 117654858416192) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438291503) (lf 6051198665889813790732) (lf 69826438291503) (lf 69826438291503)) (lf 85769020735499))) (node (node (node (lf 1335443) (lf 136348770959418) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 98960878862388) (lf 101166211170440) (lf 101166211170440)) (node (lf 53331750395977) (lf 1026938371241181270) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 7674611227969055965204) (lf 3187075) (lf 3187075))) (node (node (lf 7527046280383705464964) (lf 1035953267681312868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450129) (lf 963870381587300406) (lf 1450129) (lf 1450129)) (node (lf 14967087307) (lf 134703328591940) (lf 14967087307) (lf 14967087307)) (node (lf 3522869) (lf 999892586502799402) (lf 3522869) (lf 3522869))) (node (node (lf 810733704834072708) (lf 8412634117704157593628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992669) (lf 1117004865827602490) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 7010510420318724866056) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342701) (lf 891806191687614506) (lf 3342701) (lf 3342701))) (node (node (lf 15033704592) (lf 94565114052652) (lf 15033704592) (lf 15033704592)) (node (lf 963883583311200390) (lf 136347898544192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17181573296) (lf 6272586616372495335436) (lf 17181573296) (lf 17181573296)) (lf 918828891312324652))) (node (node (node (lf 13221568645) (lf 8456241163) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 98963160629300) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 1117019159881777254) (lf 1745107) (lf 1745107)) (node (lf 3244301) (lf 8191291198819703324692) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 136348502573176) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 9150503894947532996662) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832804045) (lf 630578721601978376) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 107762877792324) (lf 3522881) (lf 3522881))) (node (node (lf 117659959222406) (lf 1008892086894460956) (lf 117659959222406) (lf 117659959222406)) (node (lf 21475369008) (lf 1117018059967332410) (lf 21475369008) (lf 21475369008)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506553) (lf 107764488405060) (lf 3506553) (lf 3506553))) (node (node (lf 55528894341157) (lf 8486421102795223040044) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1035951066443415624) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7010510422517748121612) (lf 1859763) (lf 1859763)) (lf 98965106786356))) (node (node (node (lf 1122313) (lf 136348770959432) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 8486466143189543338036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916693) (lf 1103478675661520916) (lf 14295916693) (lf 14295916693)) (node (lf 3522841) (lf 7010510428015306260502) (lf 3522841) (lf 3522841))) (node (node (lf 11879587985) (lf 8412526031313100505116) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 1026920777712959542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556818512) (lf 7231799291609604079624) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260747) (lf 7305703376888051138596) (lf 3260747) (lf 3260747))) (node (node (lf 156132597514252) (lf 7896017206044386557996) (lf 156132597514252) (lf 156132597514252)) (node (lf 1613893) (lf 954875276826345536) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311496) (lf 8191237149027105013768) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 810733698323546119) (lf 891820485338775620) (lf 810733698323546119) (lf 810733698323546119))) (node (node (lf 125906229502117) (lf 1008900881645305900) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301387) (lf 9150539935839179931724) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798647) (lf 936849886958714892) (lf 7986798647) (lf 7986798647)) (lf 98965107228724)))) (node (node (node (node (lf 1106053) (lf 9060286522) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 819754095341912116) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 1008922873220038740) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 101165808386068) (lf 2007261) (lf 2007261))) (node (node (lf 80999653353768227677749252) (lf 1035945571099918422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 918834384642457654) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 1103512761730449446) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326247) (lf 7305766421785276301338) (lf 3326247) (lf 3326247))) (node (node (lf 3556941843) (lf 1116978477548388380) (lf 3556941843) (lf 3556941843)) (node (lf 12416639157) (lf 117653516124218) (lf 12416639157) (lf 12416639157)) (node (lf 15504023779) (lf 882793497022201864) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 7453376409769309945894) (lf 3490145) (lf 3490145))) (node (node (lf 8117414157133615890572) (lf 954857684640153644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172895966150788) (lf 1035951066443415616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538181550126) (lf 828743704692031500) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85770362912779))) (node (node (node (lf 1089541) (lf 116553870213131) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1008905279020466228) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 8486529217773582450784) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 891813891221798932) (lf 3318163) (lf 3318163))) (node (node (lf 647185) (lf 1117018061242564708) (lf 647185) (lf 647185)) (node (lf 3557187619) (lf 100062672191542) (lf 3557187619) (lf 3557187619)) (node (lf 122060556353738) (lf 1103512763877933126) (lf 122060556353738) (lf 122060556353738)) (node (lf 3522871) (lf 96767761514544) (lf 3522871) (lf 3522871))) (node (node (lf 7822230220957683957892) (lf 8412670146501176623132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956091) (lf 116555346772026) (lf 69823350956091) (lf 69823350956091)) (node (lf 134155788124324) (lf 747672311913824264) (lf 134155788124324) (lf 134155788124324)) (node (lf 3309935) (lf 855780693203468336) (lf 3309935) (lf 3309935))) (node (node (lf 2886000675) (lf 954857684640268332) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1117004865827602504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 765699906978791436) (lf 811091) (lf 811091)) (lf 1035922481624170540))) (node (node (node (lf 11074183301) (lf 116557292929096) (lf 11074183301) (lf 11074183301)) (node (lf 3020251149) (lf 7896125296833490157620) (lf 3020251149) (lf 3020251149)) (node (lf 14430134467) (lf 134702523547656) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 720660612841160726) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 774704902110019612) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 8486457137089800208438) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701911) (lf 828743704423596040) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342661) (lf 111061412675658) (lf 3342661) (lf 3342661))) (node (node (lf 18790645768) (lf 1026906485403975708) (lf 18790645768) (lf 18790645768)) (node (lf 5570601027) (lf 126452293746746) (lf 5570601027) (lf 5570601027)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3416479) (lf 936859785516154954) (lf 3416479) (lf 3416479))) (node (node (lf 11611185315) (lf 8265096202707324796972) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 125351439925320) (lf 13758980291) (lf 13758980291)) (node (lf 2007269) (lf 7305676342096147333132) (lf 2007269) (lf 2007269)) (lf 954862082686615563))) (node (node (node (lf 9731907717) (lf 963882479503720524) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 8486511179185817124916) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 134702523662358) (lf 14295802005) (lf 14295802005)) (node (lf 3293467) (lf 101165136936982) (lf 3293467) (lf 3293467))) (node (node (lf 1204243) (lf 810733703289798684) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 1035927978309894198) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321437) (lf 8191029983444245594120) (lf 15101321437) (lf 15101321437)) (node (lf 3178833) (lf 7674728330355460833316) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 810742498040643628) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 112157300195392) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459)) (node (lf 85765799510027) (lf 8191291226307494019142) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 855760901994168332) (lf 16712130743) (lf 16712130743)) (lf 100064886734902))))) (node (node (node (node (node (lf 155653) (lf 963870384875814966) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 94566456573996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989720716) (lf 9150621000632472748108) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2039929) (lf 828744804740546580) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 112159515033676) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1026919678201331764) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248573974) (lf 1103475378200330276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3473693) (lf 936831192845123606) (lf 3473693) (lf 3473693))) (node (node (lf 10134659219) (lf 8264961085922410414108) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 112155286831162) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305041) (lf 6493947543058389352456) (lf 15101305041) (lf 15101305041)) (node (lf 3424597) (lf 882806693175001126) (lf 3424597) (lf 3424597))) (node (node (lf 121506572230797) (lf 819749695013699628) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1026937269984591936) (lf 117111747289283) (lf 117111747289283)) (node (lf 827469) (lf 8191291192222633558024) (lf 827469) (lf 827469)) (lf 918820095219302428))) (node (node (node (lf 1138823) (lf 123154631229498) (lf 1138823) (lf 1138823)) (node (lf 12416589989) (lf 954862082686664756) (lf 12416589989) (lf 12416589989)) (node (lf 13893198023) (lf 1035944470984310868) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640414) (lf 936836693356052500) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112711552868493) (lf 1026943869403299936) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 1035927976698921014) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950551) (lf 134703463465030) (lf 16711950551) (lf 16711950551)) (node (lf 3244337) (lf 8781650062872800903194) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626131) (lf 85769021030428) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 136347495497786) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 87970057879560) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539303) (lf 792726999885283370) (lf 3539303) (lf 3539303))) (node (node (lf 6375596055) (lf 94566456180780) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1117018059967332416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248936113) (lf 7674512144379207122956) (lf 17248936113) (lf 17248936113)) (lf 819749699509993516))) (node (node (node (lf 2483134469) (lf 125353654517824) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 98964502741044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432081) (lf 123153758896224) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 7453367392674450538516) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 100062672257078) (lf 12282388643) (lf 12282388643)) (node (lf 1843421) (lf 5534653800828964536328) (lf 1843421) (lf 1843421)) (node (lf 3506491) (lf 122058140024926) (lf 3506491) (lf 3506491))) (node (node (lf 5838725143) (lf 8412679153700431380508) (lf 5838725143) (lf 5838725143)) (node (lf 12819284142) (lf 1026943867054456890) (lf 12819284142) (lf 12819284142)) (node (lf 61029808365607) (lf 7453250292487068925960) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506547) (lf 936853188446388286) (lf 3506547) (lf 3506547))) (node (node (lf 11476983971) (lf 94565114118188) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1117009263874179144) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 999887087602483212) (lf 2007267) (lf 2007267)) (lf 94567329153068))) (node (node (node (lf 188423) (lf 125353386082376) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 8265096207105371308084) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1103463281961631756) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 101165808402454) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 774704904928591900) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 963870382929657910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12913288357382309134366) (lf 8191020976244990836744) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293511) (lf 7010510435711887654948) (lf 3293511) (lf 3293511))) (node (node (lf 10404224882845061103626) (lf 1116978477951549468) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 116553870278720) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 7674701293364533772296) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506559) (lf 882809987549134910) (lf 3506559) (lf 3506559))) (node (node (lf 12148121765) (lf 954857687458938924) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 126452293746760) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 7010555458514021908492) (lf 8121147495) (lf 8121147495)) (lf 1035926879402246196)))) (node (node (node (node (lf 155659) (lf 1116992772206690358) (lf 155659) (lf 155659)) (node (lf 12282355879) (lf 819754093060210740) (lf 12282355879) (lf 12282355879)) (node (lf 6376005711) (lf 1117004866230616140) (lf 6376005711) (lf 6376005711)) (node (lf 25233924200) (lf 675621314945531924) (lf 25233924200) (lf 25233924200))) (node (node (lf 1400971) (lf 963886874261880843) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 9150620987438333214772) (lf 11879702699) (lf 11879702699)) (node (lf 14967038151) (lf 134701181108260) (lf 14967038151) (lf 14967038151)) (node (lf 3195173) (lf 891800697484918810) (lf 3195173) (lf 3195173))) (node (node (lf 10403111059) (lf 819740902544556060) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 125351036977210) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821409) (lf 7453178234893030866952) (lf 17248821409) (lf 17248821409)) (node (lf 3408215) (lf 999900283486847014) (lf 3408215) (lf 3408215))) (node (node (lf 103914654638221) (lf 8412535047308448284716) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747289221) (lf 116556688949312) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999)) (lf 1026906486276390940))) (node (node (node (lf 1204363) (lf 7114014731) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 98963160514612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714439) (lf 8486529212276024311894) (lf 16040714439) (lf 16040714439)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 112711552966797) (lf 123152416636939) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 100060390490166) (lf 11879686289) (lf 11879686289)) (node (lf 16644751572) (lf 134706147819630) (lf 16644751572) (lf 16644751572)) (node (lf 3391797) (lf 999890387479543846) (lf 3391797) (lf 3391797))) (node (node (lf 117108525670533) (lf 1035913683047874588) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 1026932871938015290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 8191093033839028895752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342697) (lf 855777394668585002) (lf 3342697) (lf 3342697))) (node (node (lf 123156108116112) (lf 963864884029161516) (lf 123156108116112) (lf 123156108116112)) (node (lf 127007486173379) (lf 126452293746752) (lf 127007486173379) (lf 127007486173379)) (node (lf 17181819056) (lf 720658413146783756) (lf 17181819056) (lf 17181819056)) (lf 94562832187399))) (node (node (node (lf 9463472261) (lf 136347495432203) (lf 9463472261) (lf 9463472261)) (node (lf 94569476931722) (lf 1008905279020531764) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839167571) (lf 125352782151780) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 8191246162823429537812) (lf 3326217) (lf 3326217))) (node (node (lf 1695883) (lf 136347495776267) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 8412634131997808754742) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305045) (lf 7305541231908302716936) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 891820489096872004) (lf 3408193) (lf 3408193))) (node (node (lf 100065692762246) (lf 8412724189696705167388) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819284142) (lf 123153758814266) (lf 12819284142) (lf 12819284142)) (node (lf 108203214755541699262988326) (lf 7010555456314998652936) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424633) (lf 891820490707484740) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 7896125292435443646508) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 117654858416200) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 7305649320498383061004) (lf 2023635) (lf 2023635)) (lf 98965375107124))) (node (node (node (lf 1237127) (lf 9060565064) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 9150539922645040398388) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531270608053633044) (lf 134699570495500) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408153) (lf 999887088273571862) (lf 3408153) (lf 3408153))) (node (node (lf 10805715081) (lf 810733699129049116) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 1008906379203444790) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038159) (lf 6272568599774962565128) (lf 14967038159) (lf 14967038159)) (node (lf 3162443) (lf 765702103586127908) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 810742495758942252) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 7114129472) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 7305793433487435923464) (lf 66527500738633) (lf 66527500738633)) (node (lf 136348770959367) (lf 999903577860980798) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 15369412773) (lf 9150548925446248644652) (lf 15369412773) (lf 15369412773)) (node (lf 5436448781) (lf 8412670172889455689804) (lf 5436448781) (lf 5436448781)) (node (lf 8523800663) (lf 882806691430170636) (lf 8523800663) (lf 8523800663)) (lf 1116991672695062580)))) (node (node (node (node (lf 548883) (lf 100064887291958) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 8264961099116549947444) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 747685509006147604) (lf 2105589) (lf 2105589))) (node (node (lf 42333143965709) (lf 1117009265149542484) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 1116991672091082804) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 1103492970520854566) (lf 14430036119) (lf 14430036119)) (node (lf 3227943) (lf 8191102050933888303130) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 1008892084880883740) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8456241210) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 765699906710355976) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 7305766428382346068006) (lf 3375457) (lf 3375457))) (node (node (lf 8117414157133615939732) (lf 94562295431212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954875284410613892) (lf 1117010363385823296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503584176538450182190) (lf 6124985642184786214924) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 85771235967004))) (node (node (node (lf 1597587) (lf 8456192011) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 918833285130879028) (lf 101166882275464) (lf 101166882275464)) (node (lf 101553310987325458780586000) (lf 1035945569153761366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7674638249566820237332) (lf 3195139) (lf 3195139))) (node (node (lf 7527046286980775231620) (lf 1035953265466703883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1008906378532094006) (lf 1466419) (lf 1466419)) (node (lf 14967005387) (lf 1103496271203270726) (lf 14967005387) (lf 14967005387)) (node (lf 3359031) (lf 855780696961564720) (lf 3359031) (lf 3359031))) (node (node (lf 954848892909928580) (lf 918820093004709916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103915929829532) (lf 112158642372666) (lf 103915929829532) (lf 103915929829532)) (node (lf 134155788370116) (lf 7305658325498614562824) (lf 134155788370116) (lf 134155788370116)) (node (lf 3162479) (lf 909820590197129258) (lf 3162479) (lf 3162479))) (node (node (lf 1335331) (lf 1116987273641459756) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1026932871938015304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947)) (lf 963864887586111532))) (node (node (node (lf 10000375941) (lf 9329164352) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1116991671688036404) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 136347898544234) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 936830093333495828) (lf 3260685) (lf 3260685))) (node (node (lf 927837190414745734) (lf 136348771008632) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 103915996995749) (lf 918834387998048310) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832803997) (lf 5534689829625983565832) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 936857584882286662) (lf 3547567) (lf 3547567))) (node (node (lf 1543675913) (lf 8486529180390187106332) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 125352782102586) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 882806691161735176) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539321) (lf 936857586492899398) (lf 3539321) (lf 3539321))) (node (node (lf 10773132750418740527108) (lf 918828889097732140) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175202411205714526218) (lf 123152416637000) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1728691) (lf 8191102043237306908684) (lf 1728691) (lf 1728691)) (lf 98965375221812))) (node (node (node (lf 4899020805) (lf 8456306695) (lf 4899020805) (lf 4899020805)) (node (lf 846773498580074636) (lf 963869283418030132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 134702523645972) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 855785094336987158) (lf 3195163) (lf 3195163))) (node (node (lf 14027071633) (lf 8486313007608072929308) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 9150611981338590085174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 23623114846) (lf 7305586267904576503816) (lf 23623114846) (lf 23623114846)) (node (lf 3293515) (lf 792723701350400036) (lf 3293515) (lf 3293515))) (node (node (lf 1279038238836817932) (lf 8264952087519248678956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 963882476215304256) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361843598295112) (lf 882780300735184904) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 810733703893778460) (lf 8191291225207982391364) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 125905692565637) (lf 1008900882987483180) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 8486466156383682871372) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 101164465848332) (lf 7986667575) (lf 7986667575)) (lf 98964502642699)))) (node (node (node (node (lf 1138821) (lf 9328721978) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 819754096684089396) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 8486529211176512684116) (lf 14027448523) (lf 14027448523)) (node (lf 2007229) (lf 855771900063236116) (lf 2007229) (lf 2007229))) (node (node (lf 81000833945388945089052676) (lf 1035945568885194763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 954863182198292534) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 1103478677137915946) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195179) (lf 7453340374375221149722) (lf 3195179) (lf 3195179))) (node (node (lf 3557007381) (lf 954848888547180572) (lf 3557007381) (lf 3557007381)) (node (lf 136901614297269) (lf 123151745351738) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789635) (lf 891800696276959240) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 8781559997477323096102) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 1008900880973905964) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 123152416636992) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055)) (lf 85771236130844))) (node (node (node (lf 872488965) (lf 117656804573248) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 1026919677798383668) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448525) (lf 9150612004428334268512) (lf 14027448525) (lf 14027448525)) (node (lf 3449251) (lf 936849887495585812) (lf 3449251) (lf 3449251))) (node (node (lf 647199) (lf 125352782102539) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1116992771199598646) (lf 3959873587) (lf 3959873587)) (node (lf 122060556353690) (lf 134704133898320) (lf 122060556353690) (lf 122060556353690)) (node (lf 3359035) (lf 104465953980478) (lf 3359035) (lf 3359035))) (node (node (lf 954862087519248516) (lf 8486457122796149047324) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823350956087) (lf 116556688949306) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 7674728336952530599984) (lf 3342703) (lf 3342703))) (node (node (lf 11208532131) (lf 963864884029227052) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 112158642372680) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 101165808320524) (lf 811059) (lf 811059)) (lf 94567328989228))) (node (node (node (lf 13221666949) (lf 116557561364552) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8412634130898297126964) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1103489669972656136) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 7010456384819777716246) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 774704902646890524) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 954863183674900534) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701903) (lf 7231790284410349322248) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162439) (lf 999913477223727184) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 136347495776314) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 101164197412872) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359103) (lf 114361558171728) (lf 3359103) (lf 3359103))) (node (node (lf 12148056227) (lf 8412670155297269645356) (lf 12148056227) (lf 12148056227)) (node (lf 13893198019) (lf 1117018059967332424) (lf 13893198019) (lf 13893198019)) (node (lf 2007253) (lf 8191120057635816423436) (lf 2007253) (lf 2007253)) (lf 954862086377865268))) (node (node (node (lf 79174032212100) (lf 1026932874287022156) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 1008905279691817012) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 134700241584150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326235) (lf 8191210135125922136086) (lf 3326235) (lf 3326235))) (node (node (lf 1543675923) (lf 819740898383806492) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1116992771199942710) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321425) (lf 675614717875765256) (lf 15101321425) (lf 15101321425)) (node (lf 3244369) (lf 828755801064947750) (lf 3244369) (lf 3244369))) (node (node (lf 103914654638235) (lf 9150395803058917769260) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926090784102505085681668) (lf 1117004865827602496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164155175485482) (lf 891787499989942280) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85771235573788) (lf 936857581124190278) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 56628540137507) (lf 1026915281496997932) (lf 56628540137507) (lf 56628540137507)) (node (lf 990906280989769924) (lf 1026932872340865100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781975) (lf 8781505939988143390732) (lf 16577781975) (lf 16577781975)) (lf 100059853537291))))) (node (node (node (node (node (lf 286725) (lf 1026920777309929483) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1116987274044571692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1035940072937799756) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 7010438369321756573716) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 614411) (lf 1117004865827602443) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 9150611980239078457396) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038389123694614) (lf 1103478676735262756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3490077) (lf 765699907918315546) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 8412535038512355262492) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 116553870213178) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304993) (lf 7010456377123196321800) (lf 15101304993) (lf 15101304993)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133))) (node (node (lf 88521223348365) (lf 7527091331768779194412) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 1035944469373550656) (lf 125907840311491) (lf 125907840311491)) (node (lf 827437) (lf 936823496263729160) (lf 827437) (lf 827437)) (lf 954848891969896476))) (node (node (node (lf 1204359) (lf 125351036928011) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 1008905279020417076) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 1117009263874359380) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 999887088139354132) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95118293049477) (lf 1026943869671735392) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 100062672142390) (lf 11879702701) (lf 11879702701)) (node (lf 16711950549) (lf 134703731900490) (lf 16711950549) (lf 16711950549)) (node (lf 3309873) (lf 90170691747876) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670547) (lf 1116978477548437532) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 8456306746) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 7010501413119470108680) (lf 1876069) (lf 1876069)) (node (lf 3211625) (lf 891813892698193962) (lf 3211625) (lf 3211625))) (node (node (lf 6375858207) (lf 94562832351276) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 125352782102592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040730801) (lf 8191020978444014092300) (lf 16040730801) (lf 16040730801)) (lf 94561892663307))) (node (node (node (lf 4630618117) (lf 7114063883) (lf 4630618117) (lf 4630618117)) (node (lf 783720904639398026) (lf 918833285130944564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206673) (lf 1035953265735155812) (lf 15101206673) (lf 15101206673)) (node (lf 3211529) (lf 7674728321559367811092) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1116992771199664182) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 5682227753418909384712) (lf 1810645) (lf 1810645)) (node (lf 3522875) (lf 12349341800) (lf 3522875) (lf 3522875))) (node (node (lf 5838921751) (lf 8486466129995403804700) (lf 5838921751) (lf 5838921751)) (node (lf 1564854) (lf 1035951066443415610) (lf 1564854) (lf 1564854)) (node (lf 61029808136231) (lf 7674611221371986198536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 999903583229689918) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 1116987273641525292) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 116556688949320) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 87970326315020) (lf 2007251) (lf 2007251)) (lf 819754097288069172))) (node (node (node (lf 319495) (lf 126452897726536) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8412670159695316156468) (lf 103915728511147) (lf 103915728511147)) (node (lf 186922681647172) (lf 1103472078054785036) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211543) (lf 855771900197453846) (lf 3211543) (lf 3211543))) (node (node (lf 10805715085) (lf 9150359765465805717532) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 963870384271835190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 666607518621007880) (lf 15101321431) (lf 15101321431)) (node (lf 3342663) (lf 828755800930730020) (lf 3342663) (lf 3342663))) (node (node (lf 10537361555) (lf 6715425585324827770924) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 117653516124224) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 8191210127429340741640) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539327) (lf 7674737351848366751806) (lf 3539327) (lf 3539327))) (node (node (lf 11611185285) (lf 8412679162496524402732) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 136347495776328) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 7305703363693911605260) (lf 8121147479) (lf 8121147479)) (lf 1035926877187244043)))) (node (node (node (node (lf 286731) (lf 1116992772475125814) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 7527091336166825705524) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 8486466160781729382484) (lf 7449747535) (lf 7449747535)) (node (lf 16712130745) (lf 720660612706942996) (lf 16712130745) (lf 16712130745))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1035926878798266420) (lf 11879702695) (lf 11879702695)) (node (lf 16577716439) (lf 1103512761596231716) (lf 16577716439) (lf 16577716439)) (node (lf 3227941) (lf 909815095994433562) (lf 3227941) (lf 3227941))) (node (node (lf 12013723795) (lf 85766202408988) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 126450682822714) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9445746397716005126304) (lf 7674539163777948139528) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424599) (lf 101166210678822) (lf 3424599) (lf 3424599))) (node (node (lf 121506840682637) (lf 8486322023603420708908) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 1026938369496236096) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324327) (lf 5682263784414951669772) (lf 69826438324327) (lf 69826438324327)) (lf 1035913685262712860))) (node (node (node (lf 1335435) (lf 136348502523962) (lf 1335435) (lf 1335435)) (node (lf 101166882275492) (lf 1116991671687921716) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040845519) (lf 1026938369899003990) (lf 16040845519) (lf 16040845519)) (node (lf 2105569) (lf 7674593213570546450452) (lf 2105569) (lf 2105569))) (node (node (lf 6346382602072256233604) (lf 1117015861950873696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450157) (lf 918834384642506806) (lf 1450157) (lf 1450157)) (node (lf 16644833494) (lf 1103490773108179006) (lf 16644833494) (lf 16644833494)) (node (lf 3424565) (lf 91270203375654) (lf 3424565) (lf 3424565))) (node (node (lf 117110136348821) (lf 85769021095964) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 1035940071326974010) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 6272640657369000624136) (lf 6778560549) (lf 6778560549)) (node (lf 3441003) (lf 8781505956480817807402) (lf 3441003) (lf 3441003))) (node (node (lf 15033704604) (lf 1008900880973955116) (lf 15033704604) (lf 15033704604)) (node (lf 127008023044291) (lf 136347495776320) (lf 127008023044291) (lf 127008023044291)) (node (lf 15973613744) (lf 8781325796003048243212) (lf 15973613744) (lf 15973613744)) (lf 94567060275244))) (node (node (node (lf 10000343173) (lf 136348770959424) (lf 10000343173) (lf 10000343173)) (node (lf 95668988559498) (lf 1026919677798449204) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839151171) (lf 1117018060370149476) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 891794097059708948) (lf 3178765) (lf 3178765))) (node (node (lf 1433735) (lf 136348770959466) (lf 1433735) (lf 1433735)) (node (lf 169328347856916) (lf 8486421108292781178934) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305037) (lf 7453115184498247565320) (lf 15101305037) (lf 15101305037)) (node (lf 3440961) (lf 936856485370658884) (lf 3440961) (lf 3440961))) (node (node (lf 117657878806662) (lf 8486511165991677591580) (lf 117657878806662) (lf 117657878806662)) (node (lf 175926223028272) (lf 1035953265466703930) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 7305703361494888349704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 1117010363385823304) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 738667311682322444) (lf 2023603) (lf 2023603)) (lf 98960341893131))) (node (node (node (lf 1368199) (lf 7114129419) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 954862085505450036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681532436) (lf 1103472078591655956) (lf 186922681532436) (lf 186922681532436)) (node (lf 3424537) (lf 87970997403670) (lf 3424537) (lf 3424537))) (node (node (lf 11879456905) (lf 7822230220953321111580) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161687) (lf 1008906380545622070) (lf 65425170161687) (lf 65425170161687)) (node (lf 123160269340878) (lf 828744803935240200) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195211) (lf 828759099465662500) (lf 3195211) (lf 3195211))) (node (node (lf 1279038238836817932) (lf 7527082324569524437036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 136347495497792) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598311524) (lf 7453367386077380771848) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 774704900767711243) (lf 7674737355146901635140) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 15369281669) (lf 8412724198492798189612) (lf 15369281669) (lf 15369281669)) (node (lf 12248998395249496195084) (lf 8486457149184428113996) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800631) (lf 891813890684928012) (lf 8523800631) (lf 8523800631)) (lf 1116991671687872523)))) (node (node (node (node (lf 548899) (lf 4295442443) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 8412535051706494795828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1008922871877861460) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 765699907515662356) (lf 2105565) (lf 2105565))) (node (node (lf 42333143932933) (lf 1008923973335646294) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 100059853570102) (lf 12819226795) (lf 12819226795)) (node (lf 16577650839) (lf 1103496269055787046) (lf 16577650839) (lf 16577650839)) (node (lf 3260711) (lf 855785094605422618) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 1026906483658801180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 112155286896698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 101165808287752) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 7453340380972290916390) (lf 3408225) (lf 3408225))) (node (node (lf 8117414157133615939724) (lf 94562832302124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026932878448541828) (lf 117656200593472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503516619794991923246) (lf 6272559594774731063308) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116978477548142603))) (node (node (node (lf 1597603) (lf 9329164346) (lf 1597603) (lf 1597603)) (node (lf 101166882259080) (lf 954862082686713908) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396576851988690042896) (lf 1035945570495938646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227907) (lf 855785094202769428) (lf 3227907) (lf 3227907))) (node (node (lf 139271) (lf 1035953267949748324) (lf 139271) (lf 139271)) (node (lf 3691421747) (lf 1026920777310011446) (lf 3691421747) (lf 3691421747)) (node (lf 14966939803) (lf 1103503967784779846) (lf 14966939803) (lf 14966939803)) (node (lf 3408183) (lf 891809493980594224) (lf 3408183) (lf 3408183))) (node (node (lf 954862087519248530) (lf 9150503880653881835548) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 1008922871206674490) (lf 1564735) (lf 1564735)) (node (lf 134155788370084) (lf 7453232278088559411208) (lf 134155788370084) (lf 134155788370084)) (node (lf 3244399) (lf 855785096081817648) (lf 3244399) (lf 3244399))) (node (node (lf 2617548835) (lf 94566456229932) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 1035940071326974024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974931) (lf 7305604284502109274124) (lf 974931) (lf 974931)) (lf 1008900880973791243))) (node (node (node (lf 11074117765) (lf 112159246352456) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 98964502806580) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1103463281693196296) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 8781587009179482718228) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 6641602571436743295004) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 720657313366704136) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 999907979665588294) (lf 3195205) (lf 3195205))) (node (node (lf 18790662164) (lf 1026906484061798428) (lf 18790662164) (lf 18790662164)) (node (lf 4765294659) (lf 126450951569466) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 891813890416492552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3187075) (lf 108864000032838) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 9150503889449974857772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 1117015860944044104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108019663920054450) (lf 828755799320117260) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 918833289358835764))) (node (node (node (lf 4899086345) (lf 9060728904) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 963869284760207412) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 1103489670777962516) (lf 14832804037) (lf 14832804037)) (node (lf 3244315) (lf 891813891356016662) (lf 3244315) (lf 3244315))) (node (node (lf 14027202705) (lf 810733701947621404) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 1026920779055136822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818512) (lf 7453160220494521352200) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342667) (lf 855785095276511268) (lf 3342667) (lf 3342667))) (node (node (lf 156132597465100) (lf 8412526040109193527340) (lf 156132597465100) (lf 156132597465100)) (node (lf 55530505183301) (lf 1026932871938015296) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960491) (lf 7453376393276635529224) (lf 7449960491) (lf 7449960491)) (node (lf 810733698323546123) (lf 936856481612562500) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 125906229436549) (lf 8486529189186280128556) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 1008918473831350348) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7305766414088694906892) (lf 16712130791) (lf 16712130791)) (lf 98965375664180)))) (node (node (node (node (lf 1204357) (lf 112155286781963) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 98960341942324) (lf 12416589991) (lf 12416589991)) (node (lf 14027448519) (lf 1026937270387376212) (lf 14027448519) (lf 14027448519)) (node (lf 1810621) (lf 882793497827508244) (lf 1810621) (lf 1810621))) (node (node (lf 81000834017446539126980612) (lf 1117010364392734806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 963870381587251254) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 134701583761450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309867) (lf 8191210137324945391642) (lf 3309867) (lf 3309867))) (node (node (lf 5704491029) (lf 963856087936139292) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 125351037042746) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 909815094786473992) (lf 15369789603) (lf 15369789603)) (node (lf 3539297) (lf 828759099868315690) (lf 3539297) (lf 3539297))) (node (node (lf 4228112411) (lf 1026915279751823404) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 123153758814272) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023)) (lf 810742494416699403))) (node (node (node (lf 2483101701) (lf 117653516058635) (lf 2483101701) (lf 2483101701)) (node (lf 58827831861283) (lf 1035926877187342388) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101206735) (lf 1026943868799320160) (lf 15101206735) (lf 15101206735)) (node (lf 3514795) (lf 101165002719252) (lf 3514795) (lf 3514795))) (node (node (lf 647215) (lf 126450951569419) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 954863182198407222) (lf 12282405043) (lf 12282405043)) (node (lf 122060556288154) (lf 134705073422430) (lf 122060556288154) (lf 122060556288154)) (node (lf 3391803) (lf 107764488863812) (lf 3391803) (lf 3391803))) (node (node (lf 1237015) (lf 954848890023739420) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 1008923970718318650) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029942616135) (lf 7010528434717234380808) (lf 61029942616135) (lf 61029942616135)) (node (lf 3482023) (lf 882809992917844030) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 1008900880974020652) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1026937269984591944) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 855771899526365196) (lf 679987) (lf 679987)) (lf 1116987273641295883))) (node (node (node (lf 13221798021) (lf 117656804573256) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 918833287144243252) (lf 3288703013) (lf 3288703013)) (node (lf 1728707) (lf 1103490769484300296) (lf 1728707) (lf 1728707)) (node (lf 3260687) (lf 8191048005539336503318) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 7527046286976412385308) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 954863185017077814) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701855) (lf 7305577260705321746440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211591) (lf 114359947558992) (lf 3211591) (lf 3211591))) (node (node (lf 85231410240267290920763402) (lf 1035913684658733084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 8456585274) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 7231979435594699227144) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 130854232637544) (lf 3383707) (lf 3383707))) (node (node (lf 15369281699) (lf 8486457131592242069548) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 125352782102600) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 765688909446594572) (lf 2007221) (lf 2007221)) (lf 963869285364187188))) (node (node (node (lf 1138699) (lf 1026932871938015243) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 9150593965840568942644) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 134703329050692) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 855766399552307222) (lf 3375389) (lf 3375389))) (node (node (lf 1812111379) (lf 819740898920677404) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 100064014712886) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821471) (lf 720660611901636616) (lf 17248821471) (lf 17248821471)) (node (lf 3342673) (lf 7010528451209908797478) (lf 3342673) (lf 3342673))) (node (node (lf 86322065875085) (lf 810742499382820908) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 112158642372672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 8781541966586139164680) (lf 876645) (lf 876645)) (node (lf 85766202163211) (lf 999907975907491910) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 10846928735012479320070) (lf 1035922479409578028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936861435992506508) (lf 9150611993433217990732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781943) (lf 8191246158425383026700) (lf 16577781943) (lf 16577781943)) (lf 100064886784054))))))
set_option maxRecDepth 524288 in
private def p29125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc7ca43df811e0f7a10bc06f042d093e046824e84930234124424b811a092a126c08d04990ed603883b482a701b40a940b1811202c2057c089015d05460368150829f01b40a7453b8bb614ea29cc5db0a7111f62ee847c85c7177c17142e98bbe0ba2170c5df05c1184e2ec861282d3022c0b443b780e20eda1dcc07107710ece03883b29f7b0d9c7de50db80a63eba7c0c06f1f01388e14f9062832704140a641918326187c0c84dc39b8605b4711414d80da053286cc04d01ca01f286bc5010359435628581ae877701c41dd50d389de1a6622c84c08cf719ec34c46f78d921bda868c08b21953e660468f989f47014c7d150cf84a640fa32fc2990b41080603382008183197c06050cd81ee107c06a50cb81ee432621080d4a18f413c04f50bb80e242ea37dc6dd0c89196606086fb0cb1431615580d4a18719d436f509186ba424281ad0350181430636f86ef8eb21bba85fc08d051a035285ec0f301a942ee24a814ea17303cc0d550b780c6030432c87570c8a01e4003901ea16b0ac406a50b38c461392854c0c903651b8627e85b28cbb030432c865d0eae1d1c32286e121520e8a858c30b069942be037828f01a942b621885b2a15711042d950a7833e020c85350a9801201e2853c103214b0bb481b50a385d60d32850c03d013d427e06f84112119426e204806306ba426a84ec06321370f141d25099856216ca84bc0df082e150c846501b8502406a331c6630181425606086590eae191403c509388f612c2848c57b07ad423e32486fca11b0f1c31cc0630c71422e32c80c0a03f407c10047438eb61d0c2e04fbb80b63eea81ad0350409196e00c80c10cb618d234fc7130d3d40ae046902aa1130a4c2d04265837e099236cc7470db1421e0df82708dcf1b24373467b8e2619ea827d04f0181409e19280c1204e057a842c2930b5541de0469076a10741e41a94265811a099412650818c92194a120c325048141fe0428240a0fb0cec1a7507b8ec21afe3ad86bea0af0224074826920ad41e63a686cea0ef071414a824ea0eb24fc535811f11ed24fe08e8121127d18fe31f87069fa73f4c27a4ff18bc6182235ecff10d791d363a7874c8cc3198406047038eb61c0a839c2b9059d41c61a786cb8d961af2837d00d059941b622085b0a0d717b426d8628a0d30ae416650678d661b543aa860aa0cb0af41a18328a0c7108c06a469181ca1a42830c06d0606053282ec2b920b9417e0dd8547040d406e060903520351a563a386948c931d1c324503780ca030481b81488c67030432c86330d420a9282ec2cd03920ca282dc75f0d791a8e80686088d3b1a7435182a2a0b3013c7d746518eb2194282bc057015d415613f903ea08f021403381bb208e090c34990538eb21a7281ad0350d2941460339046a09f19643ab864ea067036c12e82a28d23022402680ae8c771a4434c86330c7619143729032a09b197406046398182196432e86330c7219143709033a06601e2825c7470dc1412634c87130dc9411e0dd8200a08b0d7424083aaa08703d4820c50b036540fe06086590c661a84151503d8ca21a8e3ac86a2a077023c81cc41d01a919a63a38668a06f19a481ac7470cb91a9e31d86a6a06700241d246658eae199233cc7390cf140c614b8348a047408c348502f8eae1a4233ac7590ce940b60638348a05706fc12746dd8eae1b72814c0c1204f19d432dc7590cb5409614883488cd719ac39c8696a0471d5c322501d811a4072810c63b0d31407e34c80c10c76198280ec2970495406e0dd81fea033033c1a65017818e0d3280acf8f0c0d3e4e2f18f928d770a7c1a446418c821aea7f5c2cf03933fac35e41c7838e07242eb50138e0e182c31fc63f0ea51d762f1900f0c87190c3ae40a381461012808c707057218fc35882cea01f178c3144fe19fc21af2806c74b0d5b1d6c356500b8e96182a31ec74d0c7a1b3c1a746438c861d24305500985420d3a37dc6330df610da803c44d08d1401606984eea007046416750018bb218ac3094fff8b7e0b3a7fec5e30c153fee0e080388d97190c3654ff989ea113438c870508d13fde31f871b09e93fd638d863f0da20d427f9c5ef0c513fc632186cb06a13fbe36586b58ebe1ad27f6c7030eb61c5a357c6af06a218f43674feb8ebe1aaa7f4c2b7059d3f9e26486209fcb051c17a4fe38d061c163a787048ce318fc3384fe18ebe1d227efc63d0d720bd2385c75f0e153f763418fdb8e9e1aba7ecc033006a1492123c297048d3f5e14a82489fab13cc7e9c74d0e9e1c6229ac5db0a693f462f7833d05e53f3e22684669f9b007c01a83948933127424c81169f970b5c08481329f9304140994fc785461a443ab86a09f8b03240d64fc38dc63f0639c866a9f7f03340688038838307040e185d69f7b01c421283b29f770b740994fb981da06aa7dbc5ab0b660a4c7dac42f01a93ece26784009f6303b40d64faf81da01f6035807c9f5b133c2024fab818a06c27d4c5df03da14ea7d3c41f1f4b01c41af83b49f4701ac078807c9f43107c1d94f9f83ee078c01c4f9d89ae0ccc3104f9b89ae18827ccc29904951c863ad87209f2f133c3104f958ab23e027c9c6091f23189c7c7c7491f1b1d7c3ae4f8b8bce182a7c4c5e90c153e1e22a845700713e1630585b905993e0e15e8339064d3e060e28295042d) (ReplayFast.packedGroup 6 0x6e412b907ea35f14842ff85d6a35b106429f83a4a35712540868150a35310ac1dc5169884a45a28d3c2bf06620b8a8d2c4a10729468e07480b2a343140425e51859fb61b3a8b5c4d7015a066a7f1cf8d0c49232626d906b118b13d4455c71b0ec922760f282e09123133431048698bf640023c8c459097904f60838168826f04f400f813687df2324448916b0f220fbc4628083010221a445584a5113a047c22681751fc611a2434d16b0f22020c040886922e3047c0ba48698d121c7c34187050cde45ac3c884f910d2047c23783cb02b523268b5879107de231446480830102129c25188ab113a136c27a81730d021c5a8b5d16b09960fbc46288bf8bb222fa8b4c36707690e76056827487270e4c011839c917f18ac31048b581d602ca441c36107291ee62e5853687df22d41f788ab0c5e0fbc45584c50bb618848c2874b0d7e45a43dc47e788a611f237cc33b06550fbe45f87b9230a1d2c04187e70df20fbc44884c90ea61c6c38186bf0d0202148b18791015a45c48bd43ef810e020422984c708fa0dcc1c58869110610cc1f7519f871611f28cec601093d466e3008312a333136c27a5197856e0cf417a51958ba214dc29a805f06c60e528c9c2bf05c946461c58538a31f1b047ed9072a31b136425e51878c5e18823f3c1190fce461c44848298a3a14d23f3c119010602043f3879102ea1a0c3a691848fcf046446485e3025e1f9c305874b0d5a41cc414518b8a3e00e28c4c6190b55461e0418085230a1d2c35f870308d245c62df9170a30b3ff44645183a2fa0b3a8c0c12d08f945fe28f851d007145f62dc860aa2f7119c1b9840522f310c427c517788a612ea8bac5db0c4145a60418085065e45a28b9c4410b5542d615490b4a2e30cb4414516fa0f20d420d4c1a901a945b609782e6917f220c2c088be916b22d42bf88bea2d70ccc3dcc7b90b0622fa8b4c8290fce459e15c832ca2cb06fc1245163810602040b951618d821d34305515f852e0d328aec0670dca412c810904d001e08028adc087082a1c728acc08901ce03528abc61f07f9455626484c09d3f0d7c1d94e7d80b202c272fce5f033a39f272fce5f1cba069474f4e5f8346067c0d38e5ea21b03d48864e7d8342067c73e51538ca21b7a8a8c35d078e453e1d286fb8df601e2864c0f52191453603284810e7a3f0c0a4514b8082037c1e68078a29313440cd404d809a02c28a3c10d02994516276914388b212ea8a0c10d02d144fe29f8596a27b044c0b4513b891612ea89cc5d7038200e428e81f8a26f116426284e7097544d6083817902d143fe1af849d21fd44ce0c5818921c944c60c68620a25f1084277454f8a9e15542eb5105892a4412896c5250bad44ae0c7818d21c944a626a8620a24f0dac1b485d6a08303cc82051258dce0e8a813c0850506409a891c33105c1448626783fca23f408c100511d86ca0e5288dc41f0769446609c84d5032d445e81181fea22b172c3095113857e0b822d2c5a50c4143a614081bb010a019c826869521d1444603680d48b5316a4310510f81a61122886c5030361442e1998272a2130a44865510780be0e52711c06d1c4544160a780350765440e1b28398a20309ec2a085969f6b0a7c7da50ff88560eca87ec2b9064d43ee1f5809ca1f3107c22450f786be0e5287ac037072d43ce13d85411f8e0802878c481029143be01981f8a1db12440a950eb86be0eea874d0a303fd439e3248078a1cb143431050e3885a3e92870c5df0bb20c8a86fc29f219b10b406a50c78d2a1bf2859c05701ce09ac853c18d015d428614f8344a13f03ac1fd80b2a13b0d7c1cc50978da60d421b2c36506c6175a848c2f30d3b1ad4355424384f2094c0dc869d0485422e38d84f2a0bf03d42245035a06a053a823c0db04f601140db825d03fe1a4c328809b02d63ee2822c1051f7540d63008310862f12541d9430f861e173c18b501f8102431a3afc067203d1d6e03390348eb3013c03e4757810e427a3a7c27b212d18ee034863a848302141204747810e42423a2c41b21651d0614390a68e7f01a482f473d8826411239dc07121991ce6205909c8e6b020485047318502411a03cc06300f1057e041815e83ff019c0ff409f8102027a121c08504850586041816082cb020c0b243a780d20e9a1d2c0690749026e040809a874701a41d143ab80d20eaa1d4c0690751058e04181628407019c101420780ce081a102c06704090526032814887ab021c1ea409d81020272122c08504890f5e04383d68e1f1d3c38746e98e9e1ba235cc74f0d7119be3a7866e8df31d6c37c46818eb61a0200cc74700311ca63a387288d1f1d1c347471d8eae422a318c7570c611bb63ab87348dab1d5c37646d38daa1b4a363c6d50d8d1ace36a86b28d131b5434446738daa19ca38dc71d0e351c1e38e87068d0f1c7434347238e7e1cc2375c73f0e451b2639f86ea8c6f1d7c31b458b8d92162a399c6c90e791cb6364872c8dff1b2437f46db8d921b6a389c7130e751cae389872a8e231ce438846358eb218d236bc7590dad1a363ac868c8b831d142e046378e8217022c5c7330b15006631b80188c6b18d400c46318c62006286ec297049d3f5e0468fd6848f02341234fcb80b63f2a7d0c0711f4102d604480b48167022405945378bb614da172c5df05c90b9e2ef82e69f2b)) (q (ReplayFast.packedGroup 6 0x4abe1df8d70a4f71dd42ee80d1019e01bc0358027003600a42d385a30c420b6c099833324f6180411881f9249e1682956c4f70cdf1c64337815aa557146c29b48b38ad615b445952a3804e006c09c81350bbe3e6a945d28b0eea424c95383c125494a2e1e683c725154a6694c92a3254e0f34945c77500e24a2a954d2631d994a9e03892631db14a8e1e083c725464a969318ed2a5474a643ba9092a5334a64950c3c7253f498c714529d8d5a0b4a94dc35d0822034429e84ef08fe43041d5529980e215969318e208ac315942e58560a52f38ec94ac3c71c7d4a4e1e08f50a52300441d5528f8b5208d279cc1551ced3c9e79382551e713a36746816d1b8118fe31f8fcea51b1dd42575289a4fa0f2c93f877500e24a24945d26321263b32944d27f24fa498c928c07100da49428cfc45109a6467a943c5fd249d4a16062928383663472940c0ad080949fe1e2927da4c649a2860d0c107a9403e19d900ea4f70b6c19152798d5a0b32903d2070c1949de06281b31d5549ce9338d56a4bf1abc83947758eea49bc939926d10c613d438a8f8d10ee497c7f9526d818a06cc936527580e201ac6ab83c31ab949c6038806b24e149ce06281b3100249b69369268a4e3339c1e18cdea4df0c7c92e514f802e001c8a74cfd80e201b40358cfd078633d2936c071079e49ae1e28ed8a4d301c40358d2507863472721c07124d20f141e58e42a4d301c40358cdf077a33720a0c1430282196a933c3c507963d3292ac6450dba0e8a8a9d15301393b161e283c31b1121f6090846e8eeb034476284ef094621f493187751cca3aae0368d1500d6345a732c027003604d419881389a2b386c0aa8e648eeb3b1443e926301a213bc251847f00e201b43ba8d1502aa39a473783c710b6048419087d29a2b034476284ef08fe128c43e92631d561dd4302807100de388470a8e29078e216c43184f70e2e1c7c41c85430ae61c0c369872d08de0d4c326914a8eeb3aac931806b19ae498c067807100de01b403580291a26349468e8ceb0a8603f41908775066609241a48d151a320a040dd81a305da1f96103866b02911e3e3f28f9b0f1d3aae013801b05b604e243ec0d109de128c24785d924c6400430892671fce01c4037802b00360e549348edf1daa3b3c75592550a86216c433924f10f949a60358d20a4cf03440628fe7089149860aa8e789d8b498476284a300d6498c691926900e23b8476b83c710be051c18f88009d8b498c7625261895217e4800926324ca009c00d926924c2499a934c06d1cd9499e0aa8e26a4cb01ac6915263818a06ca930c3210271497e43b833d1071422e2fb90008ecb422c3b2525d819e01bc0368349061d496e1a792598da61d9a706c2b7067a17bc31487610ece1ab436982cd1c1a0d3a8b5c33322d5495e35682ce9c1b074415082309c1338242a18e0ca4a3494473452559d9e0f3476f52539fb61c62928c1551c413a161e38e849f370cc47cd524f80e201bc926c51b0ac5492e0909006a49309ec3af463b8c760802923cfef06a14916265819aa48706dc920c2890401439e21a90e70df948fe21683b4a1630a6c858523d833a040c0a4523b88b648e61b785d6a46f0a04103523583460522919c4c907b24512918d16f0c1906060c0813ca45f1c1436748f388520dbc1ef47d9835248aa3c3c787023a048449d478791e6047c53347758fb21dd409087868fb3047c08e87d8a45b01b40a7802d01a947de22885b98c02175a2dbc5b70b7247da915c4d10a1d48a622c84bb22d2127a913c51b0a69220e29b853500be220a912c2c302520b9a911c333015a09c2910c33d06a1487e044808d03e609ca88fd11f00f1487604780891f65486e08f9006a4331f0490bc583119d48562c388baa3cf09746eb4771a3ce1dc2909c2810e3948462fb8612a41f0334047808b0b9a13bc26151e9899e47a22e0c5c10e0e119a906c4d7080122162c48884a4171634313520983da14da903c74b0d5a41ca3d9d2010f6548160909203a0ce0b3a900c5810f7947fe0f4826ea3fb0adc08e82cea3f737ec12b8ef89bcb095c1298de49de31d2c35690689b97372c12a8ef0a3d3023c0448441080136ee04691e91b7605b470b4dbb811202346dd48858b0622128f6c08f0116131c8f651f9a3f2047c08e87dca3f31de409087889fcb17d47f251f788d247d616791f38d661c2288cc089005a00740459119032147c611d88cea3df02240468270a3db114c26051eb8112023413951e5865e47928f4c08d01163a1a40ad1e9102a0cec3ff51e986720d0c42a5151882245428f3c5830f291e863d085830fd547960f28272a3c7022404591e19d1636fe70e816d1b7d477e35f86b69fbf3f7c3b151dd811e022c34c51db805a05328ecc0590165072e0e581cd0bad475e04282790cc14756208835d075643041eb51d38a0213ba318c067036e18c28e8c3df239f13243c851cd850e069c82651cb8bd6189a8e4c42d07713e161a886cd0d9e1ab43a68f84a38f014403e487da38e215c1bc887ca38f0dec1ba8864a38b0f941f18d9ea38745bc7c451c181ea039c6d242f988160f1437d83a885e30bc42dc82f8a37f15ec12151bd80b604e28ddc559042d46e6316862082bf0674081815ea11f423c21b51b78af616628dac08d052e03528d9c6350c8d46c602f8038a0ff) (ReplayFast.packedGroup 6 0x2266035818102aa04647558f751ab606040aa927485b7060416d8c571eea0554038806d1131338625784d519c13dd628592628acb15941e583cd1ef93a0611285369c870314931912b0355315e0c082db0232494244cce81079e3a0a3b5c4c9080114162828e4285b701ac03881811aae0b6c68e926300d601c40368cf501fa142c2808d791af606947ba8c570ed6227c7bd8d4f1afa15b42b58899113608949554f7b80d601c40368cf5034a10340378d35019e09ec071903705d63dbe17688a498af01c4035850b00da33d42808d7b034a3dd46bc840d0a1a3dbc26884a118ae01ac0388c5f0056006c1ca8f9b0c420c8c1758f7a9edf03140d542db80d601c47b78d7905b601b467a8c5f028e051468e85070a1a14046bd840d0c423dee037807100d634d406780c500c200a40d5818d06663334124808101ba406c6a14f7580d601c46bc85011af61034286850700de34d462f80cf018a0184015801b0052129c62b83950c420f840d5816b031a0ccc66682490102010c06e809d1a86484c3274f6f85b601ac038850b1a393b7629a82dd8ba211f216dc06b00e24a120c0c07100d6060416e82db250a01ac76e92631a353b7603583bf24c63492732c4b1095e39362698ce188a211f262bc07100d613ec6b68d79079235f227dccd51aea0ef46c342db85ba0604038806b1c9a13ec6708c571a3a0b6c66f4c5799c213ec0358c5719ba0b6c68d4c5780d60efc62b850b1a49315e1de8ce109f601ac62b82db1a41393616e818100e201ac6ab8d551a2e0ef42858d5a9c8714243104d5980e201bc2fe856299c3009c00d8505099a134409a8c5699ab0f0c9574c5780d6390c67144fb80d6009c00d85df0bba04e462b42dd89f60f3416e8cd519c2142c0388ed899c313ec1e682dd254d335627d83cd07960b740388f7c85b70b6c872409f84ba027a27dc2dd030213ec66a4cd98c5e143a66ac0710acb3dbc1e78f7289f701c40c082dd255201c40c082dd0a163b3216ec3c7078a0f040c08f7709f6110416e44fb878e0f040c092a485bb0f1c1e283c1030203440628f770892142c769418189f60344062802b003606042b282dd072a11ec66a83c5078e3954224850b1c513356035802b00360e5423d839701a20314037806d19aa33649388ce70902338c2a18449234a129c44d924f0a3617fc29b81ed06450b760c084fb09b200ac013801b19c211ec1cc813905ba356429b4d718e0611aa6acc47b1cca35c430884ac99c315946ac8ce11c9a0f1c2208e549c9b01ac2208ce299c3356427d8565254201ac1f0841700de01b40308ce319aa33641f88ce106ba3dd46734d598aca01ac1e283c319cd1596038806b0aca35647268e4a9ab30604015801b08f60e546b8862f1ab13b4611d8f829ccb01c403685d11b17172c24f45658aca1424732847b1b153996038850b1c4115960c0807101a2031422485651ab3424c3088d708303225c27d807100de01ac015801b1da2399476e839507e2356471d8f7b03024a3a7bdc4d9097d3dc638486b305a535667328edd09f63dc4035802b00360e541f88d5907c235741ae806b00da33bc0378d31082e01847bac54321821cf27b8ce650056006c76e8395252a3dc46b8862b09613dc62848d8a9dbb01ac038847b252e336a732c06b1dba3dc47328d5a9ee33b741e292749dbb01ac0388d571eaa0f3c7ab4ed180e2185c23b8edd1da2362c71d4edd80d611dc30b8d8b19b53b46015801b08ee0e541fc83c51ccb0f1c7ae4d89804e006c1978333026522be0dd875e91530a0482842db804e006c16d8189026522961a28d60912f00ac00d85dd0bb60e6227dc897114a01c4035802b003622a427d84fd0a1235ec6c483bf115e35ca6b8c47b254513ee4548897114a01ac7688d711b12229444b88a91da235c427d84ff1dba0ef40358c611aea11ec7324edd912e22944548ed11ae201ac6c34d7180d600ac00d83c3077e35c46c2847b072a13fc9514ed19152225c452807100d600ac00d8d791af613fc76883c9115e35b2768c8a900d601c46be48a9912e01c445483cb07823b4403884fd0a163b5a768cf7b0a023b52454c8a51152225a767d06720e522be23d88ae9ccb39943104d8b8056006c457d2a3072922a6038802b004e006c454847b07320e5409c81350bb63e6c286850909fe3b741e28ed6915301c445483c51ee2140476648a991523dd42808ece915313f42858ed0912f22949448775251a4a1c4548897078222bc2b590932549225e944928d250e22a41d088970eea22bc2b588a500de01ac8498d5d1a7635d42a383bd0962362c6c3847924f54a1e4529289251a4a2c3ba88af00e201bc035856121264a6425884af08f24a1c6ba83bd24f6361a94ccd5d077e3552946c8a525164a243ba88af00e201ac2578d7d250f15ac9564e598e961ab47f448a59cb201c44528e4b00e201ac726ccdf079e393a452d2891cb201c472680d11c9e13f43ba88af0ad615b445488a5250e13ba72cd28d078a0f1c72a8e5909fa4a7a946d28d253212943ba529980d64a6467252ad8ada22a494388a4a53301ac958806b25324ab2946c06b19ca4a3403592b189fa4ab69388ce2a5330344062844907c201ac25884af09a6467c228847d07e23384035806f19b201c466f8ce72536150c45988c2a51313c494c92892559))) (q (q (ReplayFast.packedGroup 6 0x1104287531b8e1219cc0ad531992ee25ec2c38a84a62f051c384867302ad431615990c4a5e34bc452253158bf60c7c30949778afe160c4bb531392e2160c53553118b1a16c2987c583261b160446f530b83a648e615b82cc86db0db491c53098b02160c4eb53078c5616aa982c1d125554c0e0e982d2a603160c2c0896ea5fb087c2d6520ba41616aa856c2a121592ff621480d493ab4bf45fe85870b0a27525fec9f90b122ff297fc58912693026501858918114bf62c0857f0b06274297dc97b0b12297a97cc05701614ba615b92e8a5ef16042bf8beca5eb048c95352f38422158a953c5b7254d4b5e15792d6a5e3163c51f529f867a4a7a977d2e118954bb62c0857f17fd4bae1b78524a59f048c2db92cea5d3074416652e7a55e0f7a972c41d07bd3ffe52e8581150911b67ff846ca5c70abc2d94ff989b63fe2970c58518114b7e2c08b76a5534aa454952dd86ce10941ef52db8afe160449952d98852168284bd0970ecd4b5e0f4826ca5ab415c29d486381fa218a837c2b720dd4b4e14f85b0a5a301f411852cfa52e182a966c12700714b2e806860ca303134c1c69180a593041c09952c78672470a962c0fd10e120e607e8838a5870cf48e1486d81fa21b2960c15d22cd4afe01a8023027145ee8bd860ca37317648dc5083a106182a95ec2cf1fee1ac295dc2af04e94ae62f7833d0c4d4ade08c815d033145ee26b874b0ea61c0c38d917aa56b03d40cb5299888218bc94c41c9839243f2959c33b1fe23f8487e52b1a0e640347f852af86de0d8429a52ad839a06fc29b52a9867a286a953c60b254b1d2c951c6ad0e064732950d06f0c194a7e3578fe8a537146c2fb855ca5330abc2d85297a53a1d2a94ac45d0bad3dc67b8846ca51f11740a5919ca51b038c32c528b8afe2e12944c57f17314a1e2bf8a78a50b459c0e49068a503145c2c7857ca4ff0cec5a9527d86f23f3a72cce591f1149ee1c78404a2c3178c8b0527583d214e23e9c0fd0fa549c60f4853aa4db40ac13a526983d214da930c1e904e94946091924f9ee211ba42dc0fd10b549062bf8b88a46f15fc5e6521f818e093c0198168a03f106c80f5213855a09d2907cc130afe305a900ca790afe29f28fbd07b0c4d47367ff8468a37721b42bf8864a34b15fc51e50e781c2439a813c19f204d379621491d09b9737946e5514f80ce473217cc0e105f145360d2914ca27f106489f50fb81e21d6267ec43119f9430607981b2813f011404f4cd5878e3352853c1a102c9419e2ee91f6a0c3037487d5051852242f2120c28304811d1e20887468e8b069c3a2473f850a1cfa39ec0690e79406e26b9280a02b17e49074fd7853a46ea7cdc33d1fe51cd606c87349ef70cbc90f4f778b1248027bac3df08a60d8423e4ec5845616ba742c5470c75390e041808522cd361614c80d49b0710ac2468e9e9a97039c8534d3b8ba6158a31dd14f0c7534e60dd92369a3f0ce470e4d138be2179c2f68c5299fb0f142b24cf9949e2efc091892a809b03940264cef88a612f2675c5d706ca334e29180389167178c80a862491370d7c7d04899838a3f5a1bfc04b079214b41bf4897821a4182447c4d10666461a43dc1bd042d168e02c80ae85b7151c92040fd80da01ac07e82db0b46223c6758f7510f5223e1e3806d111e0f1403692631cd5223e7ba8e6e8b4703f416d85a3111e0f1c285806d1cdd223e2d1850b00da01ac07e8cea8b4701b407e806b0b4621ee67e8cf88f1f194c34781d68b470b6c07e806d078a3a12284c50b030317742ec84b081fb06040aa80fc85b3134c23e40fd81fa0b6416d44fb8b8e170c24f417b82f602c216cc06b09f610c47ba8cd3077e346a07ec87b11320b6c0c080d1018a01bc035815519a61e3c67780fd05b2344c6908543118622cc1c58449094213f444d848124c90b66037806b1eea34e42a192630942140444d84811b0903f60aa807100de158407e806b0a12498c2d18d2081fb05543c78cef08ee225c015801b0c4203f41cb851b249e14dc2ff82d9064503f60aa878f19de11c407e807100da01ac1f0888f1a76128424f92631a420fc494d8d1e9a77225c0aa878f08ee1884677847100d612bc69d84411a4134ee0628501035605f425e488f8a7a225c06285fd0bfe12bc80c888f03563e6c191488f80de01ac6898d211a320fc427e81a305da347c8a692648f1f225c035802b00360e641ca888f0f1e146c9278d590c1e12b2447c61109621426284850d1a411e3e037806b19a61e3c2a18d391eea344a3c7c88f0242047c3c74cef80de01ac25384a30eea1204931831f1a26201480c82ed1a31334e0358d871eea3492321c6430c4921ee43d82db07860f1444b806b1a96390c669487b85b60f140c08cef1a7649fc25092690a023ddc1e183c500d6360c76283e5090221ea7bbc09108623eca6a5c3c524d134ee936818105b6226467780dd00860f1444b80fd01a201ac01584a724d2140476284811a760f7a677c04319dd34ee1f080c500d614342808f97035605ac0be8f9b013a0c8c32982eb0cd248f40a481a51a2133be44b83c50056006c1ca927d07c2037404083c30816033c062806f00d6018401492691a7614342808f971d8a06940d5816b06660274124864f2426352a62bc3c11eed22660c081191d5601ac16d806d113233bc1e28f7524c1) (ReplayFast.packedGroup 6 0x51e429981df11060b242eb9485290f17f42565485a26e180aa41c4d101aa10fc2748cd8a90306cca37547fa556146c108947b03de43daa3ed14501a951e615585db255614dc2e985cb0a3e447410b805328f151ee2ff8562a8f30c8c11954778fa64b1407e906f100148961c8922483c3147c0f08536a8eb41dc2af94738b3e093aa38c0c7036551be0cd8197020e46f2a0bd0a920be505aa36c05d027147768ee9435007151ae21785a0a87750ec5d94d1384ca093c06380d3053211242d7437188b60dc261bcd13186d51a6a1085b09e3f09cc13a82a9049d0496198819b032e049478f546789ce1e4268acd151a2d51964d994638b0226a2a30ca8f0ad6295aa2fc38b08095176129834ea8b716242c18b30a8b326842c08998a883094c87e52958b12160c5bd51e78bfa4a5278fc08b00713b9e78f91e71dcd3c86a1085ae9dd3372c7908dd904ba3ba29c1c0c327054d5e0479440a5cf46549fb935725cd515e19e833b1301515619d8328a8a7506c2dc5451866204940b38198a89f0ce450e53978b9a4e5a9f6c16727d95136146824a8b7311642dc544ba1a612faa24d41d288f50842d64f37a842507277bcf371bd6097477b544580be14d2830c04720c1510e0df824ca8830d8401c46af8d5e0b329c6d38d098150fe14f85a0a84f509c503543d8bde465aa1dcb6106722c02a1cc33b06a140d681a830ea86f446c91f85aea86b132c2308167286250ce9cd84c0a863132c9fb84bd07be059c7df542fa4721a748cb541d8b6650742d6542d97ce50ae2c08bbaa82b17fca0d85d6a7ff4ffca0a4a9986762a62a14c1110bad509e62a823b16c150961e183cf1aad508e29b85d30a3a147c173812500710b0e16082c30071489619883892449506e162941aa13f016484f5421818e03242d0541f88b24fdaa0ec4230891506e1638038a833108422454178b4216ba7c8c5e31f21504e277842f084216ba321c5e30c8548960979224a55b4ab4a0985aea82b2c4c1a18abc886710cc27c5413a21e093aa08c3490621503e0b384c0a81b0cec314907b0655489691282e7058200e2978d2f11481502e5ae858f16b1502614c92ad049d501e300845d058e175a8c3c4d1230d4836056920ca80b0cec19e8a9ea8070cec1935401960e0d0c55853ff867a0cec55451b989a246e29fec1090216175a9fdc5f70ac54fe626b8402a7ef132c25d53f585720adc55053f3836606429f8c33d141d4fbe7788ff0a7db118425e4c378bca30da9f5ca0b0686287a9f4c0a104e14f6e01693daa7cf17f42af53e59576051c5c953e381fa1eba9f0c35f076d4f7e11a91c7045d482e2f1876124154f769e682e088870dec22153db803a04e49c253d9a4b2189a9ebc33d27ab425c95c444386f22eea21dc443087603529e9c56d14654f462fe85d719a7148466953958a464e529e7c38508f94f360ee81eb00714f2e22d852126b54f262c18ba2a78f27ec2c18c4a9407161c2bf8a02a0ab038c82a53318b0e4cc29e2c69d059d4f0e15b8121059d4f069a38c4ca77f04bc17153bd8bda17bc50953bb86a246168c282cea7731ab433653b7804200cc09c50cd80e243328fac12123e94ed6090924ea767048499f53b1819213ba7c8cf910c154ebe0888150a75b25b42c18a52a75704ac0fb82e6a753184c2fc84a8a74f01640cc53a589b2127a9d1c4cb117d4e862f58bcaa63f048498f539f89ae22fa9ced2af2737109c1ef539986ea3f3a9cbc45926e94e561058562a7274e4c2c4858113214e4e56893018b06261a7eacfd50c152fc65f885890b0227825f8cbf10b06272a97dd30125f54e46010803707294dde029823093e74ddc4f9527b83de14ea054c4d7015249ea9c7c2b70bd20bca9c6c42709dd4e2e43680fd0b061eba051c0f501454e262f185e90bca2bea9c3c0c3036644629c2c08b011206629c1c1b3032d06560ca819901ce06ca9c0c38b26ff0d841ef537d8bc6480a9bdd37b0b02160c4ec537b940a162460553098436184a604d30918114de62ff82110a36157a801c44b0b7e400a92dd25b0c4d4dde2c18581139d4dd62b1855f085a0eca801d00308f94dce1b78534a6df047416952cba5960b4a994c74b0d5a4ca49b7858726e347f44c8536fa3fa2bca5fbc58d0b5927ce5fb858913e54db62c389b2a6d7147c29a5369867a41aa9b3c11d253d4d9602a80e9015d4d8e21984f29fa73f4c305536182323fa29afc51f03be14da94bc60b03a24a5a9aec5170a914d6e2fe85d6a6b306ac66c5357883a10a42d75355898e114c02f805b08f918f631e8608a6a7163415085b0a6a30a841a9534f8c3e1012051c4d701454d3602f8398a697163c2f58624a693048495353478b0627f29a2d08525b14d0e21485aaa68316342d7533fa3ea11ba99ec4db0c4915261d0856b0a914cee11285b28a93182c3a886eb0a914c8e2bf9322a6730adc2f98636a66f160c614533597124cce2c189aaa31714ec29b838f2315307e99993350b0e307a99ac58326672774998c57f13c1421684285b2a11342242d9532f91ba160c497532d8a3648a2995c97f0b062a4a992c96b0b062902979c583137d255e28d85ff25e5238e471857f2649238e4718956a65323942c38956a64f074c837d06f1f114c962c388e4a647160c4d848e38b06238a990c62b26294c7e8fa924aa63b)) (q (ReplayFast.packedGroup 6 0x35c418f89869ae3051c7e9896f056e26a44ec833d0c4917867e9896f13b218ac30985fb0bf2261c4e682b70bc2272c25389cf028e18941a189988bc318ac30985f9139a17dc4e985fb130e17842e58fd312de11344dc8147024215a41d089d1090614d438683731ae13f4e7e989d70c563f4c4eb82e113a20c8430985f713a615a44dc42e1864207b485682e10c32445429b50ad8ba614da84ac62f0b5540e608f846e863b17ec18e4fd3a0723f4c4e95039a126275218ec31d20013f7e29083af0ac53f4e2b589b89f5704bc8d3436f8ba212f4260836f27353b5e38487030da61c5c3b44eb9a63611ba75bc05300f93ab602f93568c7f18fc7fe4eab8bde50ba736c5470a823d5a731c5ef1fbe3fca713d2ed25dd383604580f5207133be0c7913091a70d742088069010e067433186f707a9231607184369187018c84a489f81c60a8c21b86ff0d512146046829501a9212e208835d074520f60d290f0905f3ae475b84811cc52046a5c86cc901b131c677480581be01e23f6c4d909e9034606887df8c0a12ba3e3c33729410346068889f0eea52ac43140d190c603f4a5680d110c61f1c46940d18fbe034427788630fda2044062806d0366499471381551cd91fb64318775100a0c7c93b47df90c652ac08c88630eea234c3f6882f20e61aac7c6906b0676212a3e3c7ed056e051c3128343105d18962f68fdf20d512aea5d831880c301843e387df01a211fc277807124c63b5a030c7c70fbe034423f84ef018a01bc03081b31d5901863ef87c70eea018446984ab10c6189440687f3867a2322312c5e10bfe230c2a388c50c491f7e03084ab0f8e1dd43f6806f00d6227c300880d1c1a234a3e3c06110c64b142fc94aa8957218c42587750bf2214426d883c80c320e430280270036018426384cb02763eac75583230c0212aa3b4c353215a13e2030cfd30f8e1784431860b0eaa1b4c1a987530e3613e4071806106a209f40d3840d0b9a13643a586bf0ed212ec07e80d1005619641f083de8f8f3f4c43186050fbe1fcc3e380cf018a0cf41a581b306463af23efc60129621f7a7e9c5e11fa6218aa5dc3370eb952e635f94b2a96f048c7f447699c861da2a5ac2b728ed52ce15c8328a963136c3f954af82ba4192a55c0fd295552b63ba94ab90be136c43b481191a6136c44f4805900a136c40854a9824611baa53c1551a495296037806d0ba6172c18a51b3a36601e2a51c2bd06720bcaa50c07100de01b42ff949fa8f6174c18c53fb8a3601c403793faa93b0a64a4dc1cb049d51462659450a7f302b49fc53ab86624eaa04fc0db013d519e2629466a7db132c9f65499820a053a0a0c0650281525e15781e5046d47d692582b923e9525608e9072913b0cbc44e5493824641caa48c32f0c41523e02e8394a91b03d48314fdd9fba41ca8b7d16f0c11522e15c9477823a480a969c29125a5482614990bca30b4614a1c5089a11216aa849c51b241113ae2ed84eb06623ea40f685370ba6461c84982e6a707022c0449382a4b70ccc05681e9257513ae05984d728ee18bc22085b30b560a842c6948b24b60e2c275525b90724b1407e88771036178c19d925aa91718bc22090850b56489c96c83fc89d702cca3b85db095a18bc22085b3056642142d591e901aa13ac895c429245644ac7d9547781664ab426b935f09620e2ca09853b0a6a07442e885d30b9611f40939485007201b40678349062651daa42c089011e100aa41c08b011e1302a40d16922360ff2a3ec14b06290c4e189821b06314fce045808901864fcaa18c2ab0b3e16baa04c5cd0b9e045a956c38f24f502ce2ed80b3066607a415792d704ea02848c394092559505e2ff821126e9504e28e83890a694e2e11d90fca273132ca3e4d598a7614dc28e839483130cec51040b3a6be0624a4094890166489c1c48d590c5e16cc23884fd286135660c480b3244e0e2428d948929024d7c23891ed286a50c401c8d59282502cea4080b30c5e16b42c68c0926f63e44a429464816752049af80b30c325122059c5db031213549c3938b29123e1c059853b0a6a11f42e985cb024e44e2059d48103121354a44847b2906066ca0b80c7016552261c8927aa9030a849bd8c091ffa1d54369835328cb4a54a32539d843e0c62973c5d30b960c4a059c0b30366066a0c4c5db232a4b9c9b5927b244e14ec29a85d30b9614740c4939d290218bc2d685b3087e1684a1f80cb019e083418c9139029612b2a42c33b28b3516ca2c5481a5ce49ec9138189290614eca2486170c325204a3780c7282d520e05988b51e4151e618a8313282308341a4539d83a24e7431785ad0b66508421f85a1053a0c8c9ef4189a5ce14d42e585d30a760aac10c822528224b9c29a85db232a4dac93d92270a76074428e939d230e134415980b3044a089c15585cb28f204e40828189095a520c8c48cd909d61682a41d11b09fa127aa3cc4d128f205f4a3384aca8f306448a38d14a73b51dca1a943123ba3efc27751dd89964772973d39d096218bc97385b28aaf155c2eb52e789fa4b9a9cec4b105664764a429479055613447e6919528da522492e948302fa13049ce84bca90706440459482a91312c41599485055613448ca85db044a14dc2e985cb223a007400d9483035205f427484bca90b18bc2689174a8f312c47e691950bb6) (ReplayFast.packedGroup 6 0x2342d0815f02c609042a1880b11960d0c41542419a5e15ec69e41639a7e15ec6b5415f819600bc10b808f1ac633dc69b8f1b05da202a022c0450283032c1a4409588fe053a049c47b073101163d28069011e022403f8031003a023404580451102476c45281411cbe02546748cc519da33ec67b841706ba024c1ea83e107ce0e5c679409385060c9437a86f30dee1a7c33c8663214e058c04980130481050644091db114a033401880c3011e022400e808d011647b40af84e51992351436f90d3099211241cd81411a8d1b7e046808f1a8a02246648031003a0e6427e86df1a8113968f6808f011200c400e808b064a331c68684e5073213f468486df87fe335442c44e58116023c06680c321a6132c0d68cfe82bf47b406680310186023c00e808b09ca434c26484490736057a272d1ed006200741cc84fd02bf335440e40959102422c8ed88a50a7a0224016808d011602546688d111a920c9414184e50dbe414c33a907f02be34b40b5816d1f763392272c08f1b020d7420880c3006200741d283bf1ae60e6425381b31a4502560d1853d011e00c400e808d0116105c24080951a1a3514192828309ca0eac1ab8d6f23da0e62272c08f011a35140448ccf082e01a403f86df2096414c826907f01b634ac1128d50812b14f4044808b0e7a1b7c33a84e5012a331c1928103214d139639e86e30e223f042408417034602340458d03020648f43da834309c9025629e873d2096105c0d1806900fe022c1418095209a036c06e8d051a1e087c2d38560914b14f4047808900fe02340458ccb1ac6341c69f88a519e202546b348a5811e358c0448ccb0062007445284a7073213f466a8d5f07fe21661f38858914b023c6b180891996033401880c3003a022c86984c923da11241cd8d65028333541f28858812b0674081835d082212048a6873d23aa1b7c33a86ef214e05841ea823d047e025404b8140910317dc18f8880808b14f43d280cd0196030c047808d11aa01142ff8833042251ec42785d306760c646b18d3f1a6648b4208835d115211fc8244045914a235429e87a5101e213c19e804506450756157826e808b023c6b1835d0822023469f80891996203c16591db19e2051c1d586df0dca1a3481088a91a66086c10f8d271b9601140dc81d4914b235445285ff11012296407884f11430cf46a948818422158c2e983108f6b02340458d0319da352439e90c3214d1e9644087a50f6922261928d608f6b22ec45091e9111222c443983771ad91e962fb900106420c7c3d2853d0116342c0468d43019600740178d35037622a43499053114a34a40fc82510f6922960468d430376022c6858089199a032c12b87b5848222923d2c02d063e053467a808d1a86030c044821f0436353c1378d2904a61e940a387b5094a4a0a440c0c3006200747b788811a3a06cc8f483969103023c0448ccd1aee35b41f3888107fe410c68e4881910215a442c48b1806200748f6839a9143235445d80cd011e00c400e808b1162228486984c923da22241cd889506f635b2450c08b011e35ec26d88a108b2130a6bfcd7f0a8234d27b7c8c7019600b40179321042e202c69a814d1ede33d294dc08d1a86023c6bb8d7f0af6233c94d88c0a9e700dc01a82c8a8e70844157823121b209d413786190b6616b40789473004201f216ec4d307160b748c854f1806a117c0b49154a9df09cca76c0e9016153ae19781e504d953a619d93d9a7b250e293ccc6124f232f2a73c0ed238d53962ec85dd0959538e30a85b2a4f30f1465c45318e4249e42de8530a9c306dc10146a38bd21a8c91c54df8a6216f416650479942323463690471931412682483aaa9bb06dca6dc27b040153661fd8e7ca2a7037442583e522a5535e2f4916e8f0b16043c254d58c2a10847db49419282048447c54d38232186c30e85dd0bbe4e148fc54d1867a398aa67c2ab041a08d2319c0e30c6553362ff83189cf73c3c73d82ed1e91532e0508274a25317741999128a99312347de54c7a7fa00e2a62c13d22a943d601090f483e707cc9555209885e4822a61c323045d0aee15d82cea983187c138432786860af41934e899d1236f27e3c25d01b63f1aa5fc6a5054552f6083810b097952ee26a847ca2270c6c889512188824482a58c08d05325232a56cf410a863c0aa55c5fd272a3f7c01c54a1975a2c3c1a18ab89d0b1064742542f81b201e29e2c299049d4c6e20f83b8a0e33e0c19c90708e1f1ae43878f7985ea16fc2414f1da4b2488278dcf791e3614fc78e4f798a8615047bc4e8982da3a2270cc8bb0f82074c3f8478f9c32384c022825d0f1e027a977c10302c149de0e58248a4cb0fc420e937ea34f007c8d35263857a0ca26d9c085010636ca92bc533130d18ce13f8632a34f00d41cb51979d6e03c407785b2a26300dc01a82c906c94456086814ea1e3013c09c50ad81da06ca7e9c42506ce0eea6b8c54124861a6c396857093b3004400b875e8b2f160c2cb49d786c24e6a4e8c06500ce0bda4e7d0d90459273609092568bc33f4c4b785e113ae26e42b689d10166237c4ec85e3291626624c3c05f03f117864e789cd0bc23f4c4b7831f130e26a415b89d9067a4eec09084a31395273e2f08fd312de273c4e5831f130e04842fa90ad13b1273e6b884a7139d42b615b89a9028e4f148cb4d718bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3432d87811b750fa6059865b07d2162c05987310112022c3b8831b1d111dc6059865b0ee11e0632d80cb0112022c08f8e0f064a0d248f047718636386a398c65b01960d148f187d5106e196c0658345102a478a32bcf891fc23e0a2c5c2bb0ee10fa63c08dbb10320aec3d5823b10910aee044808d23c9096e30284b0808b1e1408e801d005a0b2c0b5813301661e246dd80890f1a386c6c8825b07d201142c586570e6a056c66b866d045208ac35682bb0f1d01166dd80891b22096c02285670a561cc4709821b1c291e3608e87f68f13023c044808b1b863a3a3c2c78901660224045878d0f6a1ffc0c887850f291ffe3c4878d0f6a0b2c059802d003a04cc12087d08f1b1e2416580b30112022c3c6819109aa090423d94850fa11e363c6857f0f291e2602282cb01660224045801d005a04e40c891f90f12022c1658089003a00b409c819123f21ffc95388928fff0b2c00e802d02720224045819123f21fde3fb85791b751fde04780890116370c7084789a54e1e223dac4d307165212059c0c303661ed406191e9016606ac3fb815f0fa21fee044808d2215057e00e802f02bd1fde06181ab01661ed400e802f0fee07e419991ee8fef47a4044808d04de1f423f8c4a1282d02ce06181ab23d21ed4022860501651f464428f770bc11ed606185df036606ac3cec331230d1a7678e8f9a8cb747b40128089006200b400e802f026a04e4265812482bf0abc0fc4141811e022420040d9819a023c045944a808b033401880450766023c0458489091a130a04bc2af0b5901160a0804526420c6c15f889d2431011632d8141019600bc10b8345008a20cc40c882b064220dc3ea94ac808b0504022869d109d011632d80cb005e085c0a091db008a0d1406c869d101e0ce42f9879d012e057c46a479d828207b43e888ba8d3b0c8431581630c2503660658141068a196c0178217008a01cc463880b06420ce411980d903ca1eec11d88c08cb7050432d832121150366044808d01b1196e29e8141008a022404688330cb6203c34e85610eda1e743e087b5109e0ce4467823b01b3376401e80d9011e023479591511e511e76044808d03ca227410f826e8edb173c2e9855c8d3b050432d8089011a479440788330f82213c2c688cf11aa08ec193907b2571196e18d82bf113a424c3ce41418cb601140a087f100e60224046869d055e47bc42c826f066622ec3b688c70fa315a4439476d8f3220cc06585ff04221e9411a8349062641143b6469d808a050434e87c08f3b48543e0469d808a050490b465b808a0504427865b1066203c15787c123e20a84838465b808a050432d86190b66187c3f8880f109e032c047802d003a022c419834506721a74199879923da12fc44a813b221a048c70e469d86721fc43e0888103a248e446786ab0476416c7c1465b808a0504427880f0fe2032c8f787c110660d1419c888103a248e435588cf20b64e2a1cac1551c6d05061ca802d264205340a080cb0186007404583450cb604cc0d5869d0f3a1f540aa8e5c8f3b007401681330fee20dc3b6879c8d3b022c707465b805a022400e808b0d390e5601693210282022400e808b0fa20e540c881190cb604e23e8c7d1018600b400e808b026606ac3c0811d1c1d1f5619d833d0ff51df674d85431d250506044802d003a022c0a0869d872a06448f681388cb71f443ff881910aa0ae4839869d0bde0d0c17a84a3028e21022b2c2b923090e56018801d018606cc25284a7208648741ca823d103a1f5442e91f510c108f61e385648283030c0d5814123da47e20a0c01d005a04cc04780890116050411e8dc3019602240178d911c36036401e831f22a214f42a182171c29050600e802d02661df40658141068a196a0a0c08d063e050471883251c6d196e32d808d1c2d1db6061808d011605ac08e81ab1c1e385c32dc3251c39057e2a094e8812f018c047808900fe02340458eff1d26374c78b8e731e2a3b940dc80d9007a040c1e3835d2365011604b9321008a196c42c815f019a032c46788c70f8220cc11d85a11066213c065808d11aa0d242c7833b1e5d196e04b9321055e4862120c3332231057e04b89570089025e022809702be090411392aa84831ed49558225116e203c42788a111a9057e3da8045012e196c06680cb0b4209040af929a8cb7089c11585370b9640040658345005e085c407884f1066231c19c94ac847f3c9c6f7423d9d1a388204bc7b5011e022403f808d01161bd4662876d101e233c42791db1066222419c8d071a7e332c6b18d4d19e208f411f80db08220d740ce810311a6030432d8679012e0582662c045019a032c45b85a1119718ac2d64241819603342d0802f042e09046bf48b78c5622920afc15f04822302444c08d0116350c4448d0a8483150c12048a58a3617dc2b1930925552206044808d1dd12166044808d23fd011637a80448f6b032c1a247a58b9e34ea37ac0c3003a01f2371c2531b311b7e6c9852d1b3d058e047808b0b9a058c80a44e589de058e26284c0808b058c02284e52642231a272c163008a1e9429f932111aa20cc06680cb0692213c19d85a11ad5058e02287a502c609021cdc0cb019a1682120c0cb005e085c046808b1a5e34041a68d33064a20643fd833d106d058e2a188b70a8615fc460415fa3b6032c0178217019a) (ReplayFast.packedGroup 6 0x3ec0198d07084610b421784291b4a36846d38da30506085c175899306163634240883d061b3f0c425430b80660a0413b8283042e3194088830d06163674a4e8d048507341c29e84291b4610bc6d3842d1b420a0413b80fb0066093c6cb82831b3a0d3485882eb229a3632683c277004e00b401980d5049e365c13c8557856636622a8c5510aad0a066ca82811b2e09dc399c033049d1ca60d38895060636720dac5410512080434d86ff0e661ca2014c033199214f4014820b1b2900a6683802f005206d404280871b2e368c14684251a170354684c0f31b2106d6144840f19d206d43af4d07805e00a40d281a31b4e36446ce842b20a134161418d969a0714f42ac87391b413406149906299ff02148674cfb879e36a2674c0e119d133de011807c99eb09946cb4cf381be33a66c883a519850a9613f82a499cb0f3c070840d11851cde20c841b082a368439b8da6934b12041d449838ade330a396cd990d43087c6cd44b380e2009406a91b504ee0a6c1488d971b2a366404281bb19ca080406f92490d3612cc39983cf220236942bd86a11b451ca614484070856107c212859b1b4e36946d183cf01c21ca426f84388dc7038446146df885a0eea346c0f32221165e11085971b310e961d2856f8446366a1d2cda901da36542b790db074a36846748faf238e365c011803b1b261b7c0dd868c874b36546d4854321b6367c1df8357134a369c20b83a50dca40844548d970ade366c114822b1b26260c6cc468da47e14f445486930d1a366c0eb822b0dc515be86d8dab1b3e36a46ca854101da539c6c986df19e6490c1df83c90d3636846d2872d083e142c2b784490c0a3992679cd930dbe35c2678c3cd19db0ed41af8d9e99d310b4076806b011a36124c1c299011a03b403594b11b4a260c06a4ce5804a150c2a08da121be36aa18bcdab081e038c29e827701a611fc18b8d8d00ca068c1038d95052a365c8eb87130b36188c66842078346019417687e5209a40dc34a8013040d1f96006800f0fc90c5e1d7831699a312346d34ccf9b1a0c2c6ce48c784f2231a666c10f2851332e8118078999305346c648f588fe120447a4889834a06844444cc78dba0c047ca8f811b4214f41d48cc5878e36a264dcd9b0436364a63dc3c509fa36925cbc085050641325a1c0bb017a102c204840d081e36846d18da71b56023c7e992091176366254cc42309fa13ba1b3c3671f4126de1b291b0860b366c1828d8c934b14048564995892244524c9c3c31b51260e0db827b01c610bc2148da71b463644043840b00d2233c4c186e52096408482681ff034a06841758889911236324c1c35d074a25c62a18da892af03b48e08cc3119e00fc47048f582a23632470c0e100f12356071843891a7150c10048cf878a0ef466190db1b3d231e12982a2915f0c146cd46f186ba1d1c378904b235a0efc1e38d9f1f46330a180c3011b35165604288ae8ae3038c14483c51d0912ce05c854111521a6c39985710af612cc6d14571866e150413d91010b2a106c2b881bb1b2e0a5c46390a3040915c62a0827b21e6080434d872d0ae1231e34d872d0eba15ca123c27b00ce1d7c81f81b5037609441238d96896712cc21886a1112f47046c846a1884a01c42a091b51b2e06ec45490f3205e094c3228d9325ba0fc46cf914b198608a46cd44b38d4212cc6ce46a1834e067c3508da6896736941aa8da106ce01c42a080bd004a09ec63288971b1e06740d08d8d1b4e127425a84b31fa6053c0a9801f05d65054102869b06de1bfc1f088c4912f12dc6d381a51b1a225c6cd48c18006003c88f48bb8a7a10ac03885591b2a36a413d80250b3e432406a8da501da330c1e787290e6f53246d14729810e102485b46a9869236740cf86a1896e363a2cbcda906ab09fc0718355054614fc20586a10e6e165a350c27f01c60d54151853f07861ca42b8c5870ae10d5629f83c304fe038c20586a50d421aa482586ed0dfe46b41d4859b118a10e41aa835d09b60f846d1939b1b4d22866cc827f01c60f147428d95114222de10d8d9a914336646d483c504fe102c0718d93007e01e4322864d0dda1bfc89f8581118922560a6810d02a6363c0d088938922369a444d1471b1d220616d8da090c3463ca59485d856616cc078823690b31614531484f909e1f5242ac2af29d5213e2c38786908349fc5d24837970a0cec59c481d902a20742c3882a906752845ad833915f520ae57b8ba706722d5240ec5871033206455b83431619206619e833b15450906a50833d0481205640a8983132a0d0c4db4815a8ae264c19c89a4901f21ec11b480ba7fe50ea3ffcab506862c2a3fbcb8b124e048c52147dda836466a3eac7d511c2048446b47d5823a047c4b847d1a38a391a3e6c7cd1ca20f9c6d247cd87d60f8c6d147ab892a1e860aa8c7a8f2b4e6c0b484bc8f1f1e3c2a0854319751e3e64d853f19250a1614291b68f1b24f409088f48f13048408f88fa8f0b0cec19e8aa08f0317aca74477981b203523b8c4fd01ea06ca398c33d1531162e56f8b3d06722e321f4cb4315ce0ce45cb42bb8bda4e82120c33b154904961e283bd1ae902ce010803707310116097833109aa4e12012c04505760fa400e80b3011200bc0128031008a049426b87d0808b02cc1f4804504821e821f4c0b3008a0fa43bc91ed0fba)) (q (ReplayFast.packedGroup 6 0x154e033840902ba10dc14e84e30a7a019c6c6819d010610246d082811b36088c8468cc2886f50243b6855d0ba2045a204c0671b1a01941408c65081210dc29e85790cf636542ac8dab0aa6363c041819d0dbe198435387130e6636743508d99054a0cf42cd4733886e19ec6ca820f2146102236fc4370cf636541078027005a035c67480d5083e36922a9c113022a154a33dc40900ce36340a180671b1a10241768d9d050210dc29e8579214619ae14882971b32365c67985948af3102417580671b1a00cc39b8dab1fae3654272c2ed21423672259c0671b1a009c01684b2886f00d421b83b48967442407b8d9d215e0bb46ca449985023e046cb8085118510de20482eb00ce363401980d3042e365417683471b3910260338d8d050203ec01a8409080e10ac212841f1b4e368c6d281a5010e33a481b847f076e10242158da700ce363420381a5083e369467480fb050210946d18087206e019433186ff0cc21c4c2168dab0192007c29e807d198636a41e7843909b6166a204cd0f006a0ecc6688ce9006a0ed429e83b308ba11fc0338d8d050203ec63281a5081a40dc04187e51b1e3654089855287af201400381fe840b08146d543bb91821d6a186c66b1a7104463508d94821b19dc34a81bb01770bb40ff4067850203ec01a810d1b1e020c05d830d022236ac149829f05320a746cc8d9d1b2e3654679832500ce0eec1eb8da10812369c36f8da3214e104c81443d7817604446d5829d1b2a0f5c14c8d9703760a044b8820087af02ec0888dab021a363c14f8d9d0532365c192830d01f60d9e1b38692877702ec0888dab053a365414c8d9703760a7c6ce810d1b1e0a0429e8d050cf60802088c0bb02223664146828f1b2e36541eb8693077614f445443bb87ae1a4c05d81111b320a3c6ca828d1b2e06ec44080bb022236641478d95021a363c1488d9d051a365c192810f01a600d41dd84991b4e36a4311854116b50f5e0868d8f017604446cc82911b3a0a346cb8325061a03ec1b3c67502c904461b38da10222365405d80d3006a083c24a83ba86cf04446ca8d071986018c0868d8f01760a6c6ce82951b2e33cc06380fb0832409c0b581ab1b21044667981111b4e106c1868067021a363c0418281209a412c330902106ce36842a382db0eb6005c17583ab08fe054a1b3c0bb01a64412088c111081e106420a8da51b42368c24e8366822333cc186810d1b1e020c14080bb01a600d40888da10a8e1cca186c0bb01a6031c0868d8f0502009c01680b9017a06840cf8da71b2236747da83a5053636ac6618d95040a36846628e84840b12cc6d440bb821a363c01a83d7086e368405d81a11b4e044624e83b2817700b401383d701aa36448e082051b561a346cc840f01ae02ec6ce830d1b2a04346c78083048e10dc6d081111b4614f424a8fd2886f08146d5802d004e0f5c06a830d1b2a0a046c880d7074a47041e9c8cf1d0a330a088c0bb1b3a04440a5834c822310dc6d082051b5610541e9802d004e0f5c06a80d7017636741868d95021a363c0888281006a0eec29e857909ca369a21bc2051b560c346ca85470e710816016802707ae035406b80bb1b3a0c346ca8111021e0a0401a8c65287e14f42a78da11b521ce46d183df07c211141a68da505d6102c1e18437218e081239cc02d004e0f5c06a80d7061a365414084111b220e948e088cf0c76330a399c75b05d643b22bcc0830342428c3ad43d7861a365468887331b2e06ec203810d1b1e020c14083d71b4210ac2168da71b56068444a875e87af348c6d2830d1b2a34443998d97080e019c0868d8f01060a0439c8dab085e10a46d38da303420d7433186f70af20f5a39cc1bb080e04346c78281003e0b6c2a3869b0b2a1b9c0d087391b4e0d742138da29a4734443998d97080e032405d8d9d061a36540868d8f050200b420f8e23084236846d58da70a8e06842ca4d1199d2343e6d28d0da0863642683c3a51b211ce6064873900fa330a05dc0bb0cf204346c780330ade34160cf80fb064a0592378c3df099212f236fcde50dbd102624e86de817702ec271810d1b1e067c1868d9500ce020c088810f050200d463280c10de2369c682840b081236846d1849d0a9e3f4a682c0bb021a363c0cf808305020c346ca806709c603040168027080e1bce44b80d48de3319420b8da10a9e48fa271c027005a035c67480d50846369205dc10d1b1e067c07d8027005a00cc6d586f101ae33a406a8da5083e108420e8da11b4e368c31180bb0de61d1c2b740bb99d236942108da7017619e4388816109c605ac2788fc51b211bc66d5830d1b2a1bc444ac5411b511bc60868d8f033e0c346ca82810066093c6cb8595021e043401a841b081e10646d38da51b4212647d0430d915e0c3231cc4190b2e330c1e286390ab714fc6d4430d8222043c0198c65042e0c346d085538aa6156c2eb430d98ca04440878033042e15446d5810d1b1e0a0444a830d006633a46d2841d1b4636a4378856f849e365a186c56f061a330a44acc650222043c01982170aa236ac013802d01aa2254661859701e2369244ac02d004e035406b8111021e00cc10b810d1b1e0a04186cc650aa236ac20c853d010636a41e388950c710a0e41e81491b4e11fc27785011b210a0614082831b5609fc396430b861a0522141c28104ee) (ReplayFast.packedGroup 6 0x23d21a0c30d1b56341c6618289036a42fc6cb8d11115240bc32283411b42106419243419a0e330c6788d07198601e40208cec836b0a246838cc3080e34441928da1036a06ec6cb8265036e364a192c3c70c750c360128d07198604341498da501aa33a421684291b42368c84d86e52042454401f8d93043236544548cf485b70bac152c2ed199107166d5842f1b4e01a46748407037a07146c98d9704f233fc142888885373664679842d084a36ac6d1829b037a07146c991bf1b2d0a6e2128da30856369c2168dab19e6019c10b828513060a0e1e78282850b06940d38cce8507018c043827f080e4a3446191c500760d7c7df4281a05e1b7416d8017235905960438da2828b019c0a7847f093a1d146d3411580de21446cb864b0d4e19143768063004a0354857829d053636646d58d9d19e610548ad82a506820a12086c0f71a0102e60128da880cf10246d0810d1b1e019c20b8411028a369a033c027005a0c346d380b9022a36ac21780d5112e019c6c840c192e20592033c0b9022a36ac21b830d1b4e0c9414180c11b2a10246d080671b1a01941408027005a0e9490488cf1986366432e83670dca1b9c810864d02860f5a1b3c4091b42233c1868da7074a330c0338d8d0502019414180b9064a10dc32e884b0d52368a08ac0b9061a369c013810d1b1e04546cc90d11b4a10246d080c11b2a0c941408d91074a0f4a08ac4091b4203046ca830d1b4e02e4013802d1b220e948648cc30ae2369205cc283018236541868da7021a363c0338d8d050203ec25b8da3010e02e408a8dab053e36740d190a4822b02e40868d8f061a369c25b8da3050603046ca84091b42019c6c682810a8e081c8ea8d9d0af60a5c6cb40b981a60a0c1868da700ce363407d80b919d233cc6d28d9909660a4c14681491b56365c33386ef02290a0e2048da108fe03046ca830d1b4e009c0168d91074a140420e8cc31b560a0c8648da50ae2366485490bc8507034c8e94145896e368a060c0c11b2104560868d8f0812368425b87471b45030606080c7061a369c0868d8f02ce435a060c30d1b4e04346c781150226019c6c6828101f600cc6328325018205146d58551086e085c175903703460d246ce414586ce126466184091b421a8445040c186ce0c346d38325021a363c2048da100ce36341408145018236ac25b8da3010e18e2060c0671b1a05140a3830d1b4e0c942048da100ca0a0407d8437085e03047e08282893310242cb8da0883b10bc8e94367861a369c013802d1b4a43246c84325804e00b406b8ce901aa10846d2430d861a36541928cf30e590c960868d8f064a0d9c1758033061a365414d821718ca0454089855122be365c0428dab0a7a019c6c681a5081236840328281004e198c31c86e71b4a1cf46d18e0d1b210d9e1868d95064a0a6c0338d8d034a10246d08481050203ec1b39037010a41dc6cb436788123684271841c864b0c346ca84091b42009c016832506ce035c6748cf31b4a3664680828f083b36ac2ad841c86cf36742048da101f6019c6c68325107a19a41868d95034a12040328281206e2e5c6cb8295086d0c961868d9500ce36340d284091b42120414082eb0d4236646cd8cf30446086c1928cc31b2600fc03c864d0932230c373853d25210c961118da9078e330a186c3671b3210246d084ff1b56151c18680671b1a0c94272841c861b10246d080671b1a03ec14682911b2e3674176830d107913fe1b38d9900ce36340d284091b42120414080fb0526138c21b903709cb0bac33d4437806602142b743a38a8e05921b3ccf3064b019c6c681a5081236842408281006605942a38dab064a02149e28d96864b019c6c68281034a10246d0848101f640dc17584e482cb45744ec83aa821b04341b38dab004e00b414984e31a160d9c6d580671b1a067404184091b4201941408407085210bc21186631b46369c6d286e706ba12044c983a2821b019c6c684371b2a05941768d9d05d604341a64165821a10246d08027005a15e46cc8cf306ce36ac0338d8d033a020c2048da1050203ec81b847f0902369c2178a9909de13fc2d9410d86ce36ac21b8d9500ce36340ce828101f60a7c14c8d9d1b2e0c94086816486cf10dc6ca80671b1a06742048da10502151c20c855306ce3664679859b05da19ac6ce43678aa610246d084371b2a019c6c6819d01f60a341488d971b3a0c9417683670e7d154e2048da1086e36542a380671b1a154c330841d0cf70bb41a28d9c8cc310246d08419086e36542a380671b1a067404180650502198433190210dce166c16d8017028e0eaa2cdc4091b4210640338d8d033a0a0404184371b2a151c3ad45538812368420c84371b2a151c0338d8d033a020c14082eb0eb610762048da100ce363407d8027005a035c67480d51b4a108420e8da7229a368a21bc4091b42019c6c680fb004e00b401984370aa6035c6748cf31b4a366414790af1a02432c10b841d1b56369c1758da31b5214fc8a645538aa6019c6c6819d010610246d082810b3636ac6cd82231b52330c29f908c8b37020c0338d8d033a0a0403284370aa603047e084091b4203ec019829d042e0bac41e8da7085e0a0a2a9c4091b42009c0168419081636ac6d2829d291a364221bcda902ba10246d08067004e00b421b829d0aa615e6203840b0de5))) (q (q (ReplayFast.packedGroup 6 0x146838cc30196225a001c2a11a0e07441188005000e36448e080f51a0e330c0428d970022000c15080d71f0236a41e780790c8a1b7468185ae800f367400280071b2a025405c8d9f112e021c6d180050106363c006800305d600a46c680c9017a1914332923508fe3a7c6d0883d096e369a05ecd071986001406b8cfb00f102e60028557012a02146cb8005112e001406b80b90c961a9c14082a28173341c0658cc2812b00a46c681a3000a035c6838cc300c61c743228d0f012a032c6cf4095805236340d18d071986001406b80c50186019c6328d9b05fa0c1c04a8d93007e33ec4614095837a26da003c2eb005236346ce81a3000a035c0648d07198636448e080f31b32025405c8d9f1d3e36841e280070006003c88b88048173010406583cb11861914007902f03fd025600280291b1a36440fd8d9d0346035c033847f0c021d0410383191b1e14f42ea8169099602542469228812b341c6618005238200a46c680d71b4246741e28007096e0592014c0051a12030401480bd0c8a02e46ca80c108fe25c424880951b4d02f6033814d1b3202e46ca80c108fe0bac449827b1a0e330c00284171b224704467811107ae0024892869a8173019c457814c812b105c36e80051a0e330c1d483c5112d001604a8da1000a02e421581451b4d02e604a8da11a0e330c00280b91b1a068c6ce80bd033a363c0458071034a369c7da82048183019c0a74029892a3682002cd0d1b4a02f404a8da100e200a40028d9504f6341c6618cf300ce04546cb80c11b3e01041e580cb11861914043800f205e368c0ff842505d646d41528d9c818302546d0835f022a365c0468d0d1b4a02546d08071005203041da91b501aa0ecc6ce8299062d030605e80951b4200a40028d9519e610946d18087036a0edc29e80c1048e36720dac029000a365413d8cf31a0e330c03180bd012a36842128da3010e40fc12880d3022a365c6328489092649da08acd0d1b4a02f404a8da1005200146ca827b1a0e330c6798063010a06ec2ca91d7209a14f434f87130c92032c6cf835f22d248fc1da8da31b56034c2bd8633048a166419d90e91b39032e02083cb11c1030605e8029000a365413d8cf300ce0b6c3ad40bd812a368403887371b5602f46d3840d082636946d1903b0b3e45a205ec7371b5602f404a8da1005233cc2468d911176472205cc0951b42019c85d409580ce02e405e8094817300146ca89711a0e330c014827b19e60c946d4409581960254065806d0182104420b8da30172369a060c029000a365413d8cf3018102e605c8da50842341c661903b036a0f0463d8114836b00a40028d9504f6341c6618cf31d0a36ac6d482990a86365c454869b205e1b9c32283a700122012065c029000a365413d8d07198633cc065853d1b520c9420b8da71b2202e43b88da48197363401480051b2a09ec67980cb1b56151c20c83a307de051c3ad40cb8172369401480051b2a09ec6838cc31b52108c2a183c707de1d5c3a78da31b4e364428180cb1b2e22a48178645229604566cf83f10891032e43394b0817300a40028d9504f6341c6618cf3078a102c4b8863a800f018c82688c30cba1a54003814703fd001601482a11a0e330c002829d1b56032c6d280b91142368205cc0050052032c6d282951b2e33cc6838cc31b520f3c08a820f1b2645a405c4115807e01e432586a7118d032e00282951b2e0a746d5802919e6341c6618da9116e364c12188c70af61a946d1864924ca452c6cf40b9837a00a46838cc3000a0a546cb829d1b5609dc06980cb00de019c6d1857b022a452c6cf805f00720d7c6d083c70a7e083c5f0400580de00146d2903b1b4602e40da8da0817300146d2806f083e02e20dac0051b4a01bc0da8da7084202e605c80d4836b00146d2806f1b5200a46838cc3004a03542118dab0a7e09fc3ab8145836a366a002c06f00520a846838cc31b5200941e780d5028a0a6c6d083551b5607142178429042e369c6d182eb050a0c14240830b10960014373864d022105166838cc31b5200a46798067051236842ac842b084a0ec46d58da71b4608441058151028a0a0a144c53d080e341c66183cf00520d546d584291b46426c82586fd11aa13c40d98d908503094444c41b58e5205160d28d8c805300a46cc4111878a2382014cda9022200a401285410a8636ac6d08293219900a66838cc3005201b403780711b1a34446ca8da1078e05140da880905da36746cd82251b2600fc03c8645050242846d541b58052341c66180711b420f1c0378d951a220bac0da8d93044a366a0a2cd07198600a40388da1078e01bc6ca806d1a221e940a282eb0bfe0c541128d93036b538401f8cca828b00a480c8d07198601bc6ca80711b4234446ce8287064a102c6d290411b2100a61868dab004a341c6618341005236542b08289036a42fc06a8d971a220a4404288a91b3a1a5c34a871106ce05146c681a305da1cdc1dd43679a0e330c1e68d9f1b061cdc8a78da680530d041868dab004a42bc0148da10432364c68883668053101c147802500ce1cec1d683b11b4a0e9401d8fbf042600a21d2cd0719860a3c012873b1b4a0f3c67488e10c96193439586ff0ae610e430284f1095d0d061a0811086cf341c66183c7007e101c033915100f2368c32284270dba369c1d489a5060a) (ReplayFast.packedGroup 6 0x1149c346558ba2195213bc5c504ed06d62fe81b48d1b134c9e7467d8386495a33dc03d285d19e62fe8fde8c971814325466b898e45da334c0811b65199e07594d88ccb0cc4a1141bf837e344a331c40f20a919862f385488cbf17dc2af465d803e50d232ac45f272d192e2f18c368c8b3ef444d84008c77203c11a417b81ce05ea31cc05b1ff518ce13d88d287ef01641b083f7072d166e14c91648b3349cc7aa42778b96174c13b4597825a049c669459582aa3af41158d18815329040548a91152628b4281d43920f23ff2054c62b015113fe38b84f8896713fc38b40a994a612cc53e8a410152297c219871f0da60d4451683390a050d5619c856e81530d540548a850b0e155c4bd457b86762322054c355145a17642598a7d14821fa43f585790af617e4549833b06a21b4438d84f509f2136421880a908b24fdc9f692af007207048c5457b896612a22bcc38b282614d42e8851f29764604966435586aa2a1452084b314fa3b5c2bd85f90af229d22bdc6130af629d499092ad26be286c0a38a5314ea12cc0d787e90fd612a4269838b28263e1c23e9227076e3f2454583a11cd115ee25981af11ee128c5298a6b026e047c714846f079a0dcc66b82290a750d5652084b314fa23dc1aa8a531dae128c535837920710d5653a84b314fa2a4c26d84f50e2a3e341aa4579948212cc53e85fb15261fcc50d45738c0a13aa2b8c5f72556086c9264499866622fa109c1e90a7600440f082af0c56025c24c9421082a0feca0c41cf8426073a2b7c2bd1fc915462f6833b20fa49643144503a642286a259ca2d14822a4c28184b30aa22a42259c4b314be294c25284a714ea29ac9cc922f2871140e259850315224bec2abc3332745140e549833b14a618142758a850ada48c2259ca530aae12cc54984a70a062a422abc56f0aae2a422b7c4a514ea2a2c5298a41074217c49908a1b2552051c387855b8d9e0d42259c4b309ca18bc2208a6b0fd21fac2ab8a91094a16ac84285b314ea167434690510fb24c8447b81371436047c0a38a412552381a2abca9314a61814281c551148213ac542856d0a063fc22a8c4b30c5e154452f844109ca06ac07985b28aa30f842a892fa8aa751fc9134551952629042a98a6b145a12842a88a748aa7154c47b8a5306ea40e22a9ca41152628b419d862f0fd21fac38387030ea6482c7f8843f216a154a105c5dd0415154e31787e90fd616cc2d68a53088e10fc2b580d50b3e2a2a2a8cf8b0a4341e4a1c45038eaa1b4ca1c8a2c89ff1c0c81c44e58c5e133c98e44b389fa18bc2d584b3152213642c686431525138e1c592268967129426c862f14ea13f42538a6b14a612cc2d58a930b1a138c380927d1f9e2a141b9922689c717b47f144b389fa18bc24cd307085e422221cc12302e110de1c9839900b23eca212d035029910762bf936c8833145c2c7854a882f2e340918928882b4f14137441383d24aac32f92d6881311ec185409380ba024a1fac51b26b50f5ea79912687a7051c17b43bb828e09e21d6c57f13890ea67f782f2874f262c99089ec874b0194031815887471d9c1bdc6d328710d9e7788ffc86ab29d45208a2d06830cec8354325823a048448e4317823a0484489430d828a14947ec80210265025e31580968617017495f8398860f024412a8ee6860b449c1d94301804200cc09a42fd818e06aa173c033006e4e448c5839885b7293c152ca4706f62922151c78d023e0474534429b80b2440a14ac33906862dc2148c3c105110446088840b24a90a2637d884a8363030c0d842858b0a16046264283827a1a62140c055016109e608e815727723fa213bd127076d091e230845f1f3d0916a028ab2848718bc7cb420b8c5e2242103c1e72575081619c94d683ff114422a9416838b0e3416c412b82560b9a0ddc6710ea506d629083af0ab9059619781e52225051601a80230265045608f812111e103e6047806f053a2ff2006c00d1bd2373c1298dde818b39e471e81551ab5030609180bfa02211ba05ec4c90173177ca484095866245b203cc57f169101d6832834302ba46343ae406784760c9a014c0391f0e0e14a5d401381d602ba008c1e92555003e09b8d148013103406e83e502c219f433c86f70caa0f54004809c801b003479282571de9003612e82551dd9001e1fa88b500464b92002c3f723b1000e6c88003000a03cc6cc827d1b3a09e46cb827f1b5609ec6ca80bf005236346838cc3000e36840068645198e11fc240841d1b4d003600280f31b32001c6d0800304f636544ab8c9a800f000c13e8d9d04f2365c13f8dab04f636541808f948007001468480031a1e10346d38431000e368400280c51a0e03e42468b42800f001420588968007000c8168004800700142ab800501ae341c6618063005236346ce81a30006413434a86690e3a1914064800d1b3e001c6ca82ed0eb60f5c05d8d0f0a7a01d40098111246a368423f90ea800f001c0148d8d1b3a068c6838cc300c6001406b80030e3a19140068d9f001e00ec01f8d93037a001406380c50186341c6618067042e14f401c935706be368c6d087571b51003e0148d8d1b3a068c6838cc300c6001406b80030e3a19146c880bd2381000e6ce80291b1a00140628067010a021c0078d971b46000c6c981bf1d5a367c0068645205e02ec45b8d94801b)) (q (ReplayFast.packedGroup 6 0x3060268333065e0a0c109811502860ce419d890d0b162b24060837306f249c437f4143865e0ccc0268283022a0ae410984590c3e0d4436686d10d5a1afc38d82cf29660574a3384bd09b213d40a1812312a609ac4824143983609ac56b411584260cbc199804d05060d1c08a8a1d0676050c47483171421050e4748a11094a04dc133411584260cbc199804d05060ce48e18213065e0ccc0268283068e04545378a95094a04dc3c481af1a3d0456109832f066601341418339068e04dc08a84a511f2099c5364115865e0ccc026813704260a0c19c8347035e050c53281151c39050e1978333009a04dc109825105060ce41a3861f0e52347c0a18e6706720af40aa94391a321b3486c86bf1b7e51520a1cd1f0bde0ce43bb8773287253a473385950da2050c75a871b0cc613e2109c32f0666013414183470426291450588ed146e0d0c1778a43094a0c5a177c32f0426282c5228333009a0a0c2f783430c3e1d7430584d90e961e4435f94ae84cf0c8c08f8e3684270cbc199804d0506116430f82ef065e0ccc02682830572084c55e88fd156212940918ab504ce136495e42678bf2187c1998729245200441334213865e0ccc0268283042610e42528bb327fe105a21cc61f04261e440ae832f0666013414181af09e61a645c6892902423f7421c4699868617bc83286c70ece189c2c6809684270cbc199804d0506139c10944f3868e0c8c5d993ff1d79084e15784d90c3212c42d9821308621a6427987151f1a1aa45d3857f17611a669448b9c882f0134199832f0fee2af415c861f0f2205747f5926285df0bbc47e92f515610bbe2f4860b1d9e1d2c3a484170d7e3e341a190650df63fca141c61f0e5218641418b15152e17bc5838a1f121e048c15b813728ee3fa458986b1094a2c0c58581af05b238a2141c34705060bbc51888eb144a282419e8317826e06bc08f8e1c85df0d1c09b81af062e0bbc5558b4d164e3fa471483a385b21ac2177c3171c3a38a4398833d0f0a2a7416c86b1059e16fc76b846885b319c438d815b079e13e2141c347094a0c8c1418a09153a2aa418b92a685070a0c51892c3145d0a0e09b82b7062e381471b82ef067a1b945b0426b87463e6a133cab70afe2aea026c4a3009907568189077061d013630f833303aa1ca4133804d0d421164a41861d04d612ec26086df091a44f40198027280e149410894cd205a3ed42b0426b84d6075422c82af05b218641f885b284d70abc0ea83330d42013404984a10232099c197861904d615fc141848f0d320b4c16781d1056a51cc18690668d3315fc35886b30e361d547fe85b322f230fa247c71314510a0e3798c4e84d70ccc1358119009a0cbc30c872b015216cc21882830d621acc38d8755091e13e4621428385a614ac141448f8c1a3ff42b68be884cf0cbc191826684d706bc89a946684cf075422c83330c3e099ca6284c1226e0b648a081af1a2a43647d1876a84cf075419984a1035e187c39484590c32099c16c81c507e2345484c807c84cf075402683330c3e1a8404987370942099c3c894bd02d1099e6c4923308b2187ca41848f0e72099c20284450c3208d407c85ac84cf3624199832f0c3a0294055826b01aa04cc116820f00664bac9fe41d58946013437b845906660cbc30f84a1035e075423e81190d32099c39f8bbd14c615b4769852f25951cfe0d78ffd0e961ab439f90730a0628d239fca23162e0b4c2b682838a5e3b4a133cb77165a140c60041d5809a187c199828307ee0d841cb935500a60754133873da0ee08c2141c45905061b7c8d3847c8d3329845998b7d0aca3032026d2710716187c19984a30712116430e84a10e5211ec39e84ed091e01342eb913d27361a62026c38b07220ccc30f85d30a3614cc7ba836f0dbe009c39f804d066606bc197861f0c3234541918739063208343a0404d8666187c026807d0e72487c137473d8c3e0ccc39492690b964cb205dc27b036e3f1c05d4739854e0ab43bc47378c3e43ec86c84048def1164199861f07c21bdc39b94130e7211f429a872905064b749cd8d8a8e731bdc39b83912826186430f832f0666128c1f0858108f6128439481af0e72180439e81e9255649a491485d310da13b439f8319041a087c3a0c5a10b591cfe199902d204a46d473e826e8e7b180422c948324ba506c3ee941106291ce61f083231a2a01347d18dbd07da3b0a39bc6f724e20f8422c83330c3e3f3436f83610f290b468f982d08e6705a4a33472d9fda52a237bc5810b0a1bdc199832f0f0e1cae5a88ba3015215946264729892245043c847138e262a2237fc81910551bde199832f0c3e1bda37dc15d23191bde2c2858109421bdc054895b17be04745aa9073187e494c21946f7894612842c286f30bc61bec37b84d90f22057437f8a290e27140c51e46ff8b0a3ff43a587530d7e1c6c37f871108662c7a388c33b29651bfe2c2843316d11bee5a2894d291629e2379c9590de6047454346f78b0a1d747fe87530e361bdc9b1833b16d11bde2c28b1f26c62d12379cb53174a210492f8a868ddf173c2e485d529351bb62e985cf0baa072ca3a46e5a40628c236fc16909811b761a1906a8d530d0c7f946a78bd2178c57344198bd6106205dc28701751a962f6933c824b0f0c09246a187b653c234fc40f11891976019865c8d2b) (ReplayFast.packedGroup 6 0x112c2e885d528f60c641cf813f0905262e0ae94b88037049c00d4983827e53324bdd3c913610e8e08e83a3059d25c610481dd0465255e60e8a8325ea255222dc45b11a91f4e3e98be6928710e448947d38b06271a03ac45900e910e63e989371286255c281843892af140c5b44943964e4b1c5b849418afe2fa249bcac3126315fc5624731828e0af41a18fe50d6e398c35f84d924c61cae0ae880c852b1cac556872b052a2c0a395c72b06721cc4564491d83960932489c44317b9243e22888d4921b031c14e92d087cf03240d543e387ce24341f283e31bd924367a783eb1be10f9e6f98f5b07ce3d42482d131072d23f619c92470add1d0615c874091f34d4418747af86661eba117c233045e23de077807c91eb53cc18241ff8ba207fa3f3c7e7149d23c60e887eb855e0c3a00dc01b0fd51fde00d87f68fd3006c3f4445f8036117a31cc01b0c710c5e00d83168b2f006c2cb4579803615e2475c01b2189091e00d824685cf006c17347d980361f6246ec01b19a5235600d93d091a7006c4db410d80360432014c01b0051233e00d9414918f006c8bf477980361de2462c01b29a9230600d94aa9177006c90448b78036477245ac01b2271199600d8664915f006c9ab48a18036514a161c01b0585225e00d92248877006c21d48958036506a444c01b2799220600d918a90ef006c6754871803642f2433c01b20a1219600d90b490c7006c8ac41a9803606a242fc01b1f69216e00d8fb681ab006c06a4039803600e22f8c01b1f0d170622685f10a26170232cc5850cb1215e08e925e90970d3c11c82a1244520e69908ac29037160c5f3480190961fb62c383ac8fcf33e495347d3963e15fc59147c780b2352a3d7c0ad04e51e0e24685608eeb10c406843d987b22ed432cc57f1771110e2bf8be687b316142c08bda85632b2499389c885532f142218bdc81fb006c9ee40d19fea13e2067c01b015a0c3c15482b109ae06643fb843d07b2483204acccd029d01c60908ece80df04bc04a85d5297501b626387e680c31694118402b86a21034071827d034e009e81f85890cb1006e06780fd1072006c18d832110022204438401b80de03f443387d3004e03443ba8119023a1e0c00d80610c5e13ac89488650b0e4f8a00dc5dd01fa21c42f2860b0e921d2c356806d103641a415c81d100360b7442b888f1111006e26a85dd0bca03f4015801b10ca144c0e986370f5e400c1998243072d01b607e88710bca182c3a9871b00e201b443184af08a21fb424f477581fa01bc433802710e21794305874b0d5a1f4c839881a81a301bc07e8867004e21c43e9934910b5009e06787d301fa01c403680270036183c93780d11002216c09c82b72786048435586b50f8e051c42f84a508b21dd23e3c5f300e201b470482f680df03f403792c527f646ea037c0fd10ee01bc03885610b1a03f441c87891f221f1c4004893856e4c7a444c58927c5220e19c945d1f050e76199826c861f0ccc1ce40cf819e4b1441c80fd110601bc036830f294a0cdc07e807100de0d44367874d28f6182c2f288669107200407e8881a58e206a436c4c519b1033e92e80ce81a3129c25180d0819f033c1a5883900e201bc07e880110ee0cf4315886d0c2617dca5688668eeb4e943ba486d80de01b473d485180ba4e9a092c1251b0e315c7be484b97b6160c4e0412599fa04946be483d965616244ce482b857a0ae450a48198716134c76e41bd8a3e06f429b481187ca1cd2407c4d70809202630a85aa900b41dc13647f78116035216dc2db14ce0dd452e47f384a63722168d4a902460b42353c5e70d4d1fae7c3847c8fd3175c22fc46108be00e22d8c62b0b611f9622385b08fbb11ec09b47958f2a06740d18e8a8f2b396c0cf8e66872b0e546a9479188520f7a3c6cbb717de0de45fd47899f123e3c95c4773834a39ba035c06b009e531a1ddc9bd130a25b41dd88dc8edb18bc26784410ed716cc20080e90eb51d7e2e785d30abd1d6e20085a307f91d5e50193c68e9f0e2c93846f782ba1bda20ac61908290ea61d48350882b0abc20a85ac8e8f2e942bf8bae882b0ccc30c81e9082a49c23a2c33906a11d0619c93ba8e7f0d1c75e4739a4822e1239bc17704fa1cb604f903d20651cae3988b26891f02a42bf848e8e27160452e469986761a6237bc81106a11bce0088b848dcb07a4157853b0b5a10560f085b30cce105236fd2d306911a661a890791fe1198e3c48943023a29ba2cacb530afe2d7208bc5d30ba2052c08b44f396d210e62bf8b6c882f15fc054431783b6079c01c42ef926215b44ad428386a21b3436786ad0e9a460a109c941023e047453641d5867a0cec5044115a89e28c2060ce29294e39ba026c11509da139c26c83330182180402684590c3e520c394821309621dd418f94790e720752109c2830426045419984e709b2030402686f7065e4c845ff8bf9126e2fcc5308bbb06f21cb427a4283822a139c026825a83ab497419986a12836075405581e704dd099e2bf8c0a84270454273804d0962187c199804d08b2084c01a851d0d42220c36f42138666045427384d90eea187c39480c10c021164a41821328360c7ca3c42138c3e0ccc08a8459003e07d436f939b071e14ea0a1d1610e21045606084590666187c3c89141233a12ec96e804d0c324c8425882af2155))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c0f78117004a1684216842f251e231c1d18534887f0184013860509d6154c3af866703de0bbc21f84470bb600943008719029601f406a88c7299e14d417f911c8bc316042c185e08ccf009c030860509d6154c3af853b022e0e8e1b983a326f5154e2ff92270a3608442a983870cce4dd21d1cffd07461d2a38cc441087e465427e919d076a3e9c4144667a556489c02f851b0bb60094450433f8cce0cfa1d1c9a50745119e513833b14750fb680583a38e0611bc5f8433f9cfa03a47904337a026119a10ac5ff0b3e08542af4313944a298a16ccb8d12524b3c5224261891a4fb20b9c0af20ae3c82013c0610c0a13ac4608911022e009c46a946102e621d45f28bd910f2179401541738ad609844af8c410e321d348be83a2822f4d7c012831b057e07b47d4853705ca14740b4948e804f181403084eb118224449af802505b20fb412d9413291217c444a8039004e3ff43a48f8d0bc61814257860102960cfc19b919b06320c4c10f853b0a6e50dc3ee8117251e057426c934b125e05cc5ea40279ffa1d2c3408bd3004e24b21f6cb630b022db216cc60500c213ac460935f004a15ac2589413291217c444a803905b2181425894130bc612bc300814b067e0cdc19d919b0632087ca1b928f09b2190c2c685af08623f545a3433f9ffa1d543698a2c85b315ac4918a3f173604747fe82d90ea509862b58c410866301a0b9cffd0eaa1b4c3a9871b0e961a040b984f506a2420c27c840d067e09841f6889e946f24b45e092f514a128b63ae84d9233a4024a1b4a258b0202a2504c535220e14da4f6c6670b5d2776012853b0a6e0e4446349c9804a264a4d2c7d50b0641d24c9c039118e260e1c38534910314ec1c3888092232304302806109d6009425884af28260e2c26988190c0214ec29a948100b63f2c0e8851f118e05a40a5928f09b20c4c19b875d11aa3e14a30443d888a10f406a48d5975a15ac5b848c18c0a12bc3028061244e4aac02f851b0bb60094258941311410d9e7fe87550da61d2c35f833b06ce510483e483793ba16245f647a58afe2f823afc62f00d611049a2876c8b4b160c4fb44df8b022fea26ec9f70b06311a1d2cfd9280d0186030856b074a13745ef402b8c161d5436987530e3613d427c802b2105009e8b1802689bb1374030856b074a140c58f44dd80c215ac1d28b6880c30e940308b4f074a01845d0850318910e9603085670ada2dac5f285031641038e2628620804f3ff43a98671074a1d54369871b0bc613d427c908306a2137c26e80e3067e009a2aec59d0762157224ec5dd08a6175a14dc285180105a60988992827f0ff414d840080d718bc8b94061837601844368a1b0a0610aa030c13f0596084433c806b00c205a42b083b1226e18bc8b983de82d30b2c0358061027e084433c816885072d942b68b8482d3167c2ce862f28ce44dc1ef90ab05661fda030c9c9027e17fc1088605004a01849f3875f0ac20a0c258849506322034335834925ba50c41f88e650b2e04f203dc6170b59018609f82110cf218142c6864309b21164258806102d101ae035807b093912ae15085ac893b084409f8561076218bc01288eb0b5901ee035813f0b1a01ec7c8833b2692128441b856d1631126e22385b280f712849a489d880d704fc2ff821100d61d7c2b0807b1ffa1d54369849506320cdc1a8428389b21274255407b827e4d244ec821100d615849f385d10ebe17fc263849506320cdc7c2828303a2046423e90250b5e3e8c118406b827e084433c85ff0c0a00942c6859d0b3e01ac7c883370f4a53340a580d511d6126c25885dd11aa01ec1188639062e169224dc5d1093651ea3d2c13f1ffa1d2c35685e3042219e430280250baa0ad444a9203059a04640e89473096216960e289d480d7167c09f821100d616941a4849129991696108848d0f4901ae09f934913b201ac0b4454f8c7211f20b4c4510bba16741088679004a2034335854f07be4a3c460918102d101ae09f934913b2114410886790bfe00942e982c7058a225426385dd004a16942e2847d0c7201ac11845c580be4dda2d2c5dd05960abc2d2833523022752030c025112a08443d282c50ba617742ff866b26aa131c96e94732302071419a806b00c104fe09f81bb0b8a21b69e98a3c8b8b04fc0dd8a1b0fbe18bc4c1858d1f220cec215ca210ada28a20ddc2110bfe269209fc1bb13921f7c108842b122204fc2c685c5087e0f9c436413f9ffa1d243858a090bc617fc7c88337027e131425d84bd1f7a4454a4f442b84221364321858d0ac210ac2e249118bfe24442af85610ba23ef49fb49118c5e00942ce859f145906ee3ef862f042228940dd89110b1a260e51b85c492233e4419d83371ffa1d4c33885e31306245c2b6891085df181425641bb85de27b408e8283066e179c7c581bb130528963ef862f144a167451bc43f0b5528963ef862f004a17142c6859f144a190c26c8a2d8fb2111c06a4a2593da28942b68940944b3e2c3a586ad189a2d5483481d128e64d1a2e2c2110bfe1d7c2af85610b8a0c124d2c2bf06362692511ca4d0ada29e250dca570ada2a22504cb8f0ada2d9a501cb8f0afe2e4a4f6cc330ada2f424eccbc70ada308a4c1c11d28ee055c15a898293932dc42b68ba6936f10744bd49a5862240b481293de932704a401c413f8bfe) (ReplayFast.packedGroup 6 0x3f9417b81b7050e080434986350a32113c31b41e38c3209b2037c12f00de52ec0fb81e28d4f163c3c4426984d2468a333cf451e863d1c74b80091bd5182e32b86b30eaa182c2f485e515e1195e834923915451786a618f8104d90b662bf82d8814f0ccc053820689bf20141184241848220ca15ec5e505790cde01281ed0cc905ce02b817284b704f417140b996fe0ce459a407980f22d12038c071131a15fc4c840718b06161c579402b804e096c44f80710172137c12d81b500e202e426f875f0172096c03884df0a9e179419b85830f621eb44df802b134d0cde437886b17aa00ac5b6425b80e202e426f802504b60cdc2aec1ed0aa7199429b85d327550cde03880b9066e137e013843f865e21540f282af1f020b463538274857b179c2f48ae284b701c42b580270aba096c05c833709a60e2c40c853b025210fa158cc030cae2b3a12dc07104b615ac2f0425b84b601c43af40b9857a02e403882b114a2159c52782d124e20e2c3f3833e85a30af49d682b1857a009c3028439017201c4158874f057a2282158c2bd036a0ac416885e50aa50b4615e80710a9d0af605c80710c0a15b42b582d1150613ac2b6856b15061d3c2b582bc85a315ac2b680710c0a242416884eb188e15ac2b680270c0a13ac57885e90c161d2c35684df0ad615b40138af1055e4ba4187455d8aba199c2c0865793a62de432b8b2e921302e4168807112121d3e3a7833f855e105493881e9067e09d2484c56b0ada009c57882c912a923663178441071642ac96a8fac85a30cdc038856b05a217a42f0855381720e2c40c81190aa50b462b582d085070ccc49140b98172236414147e78c0a29442b384eb149d0a0e05c802705062afc4888bc685070a0c05c8071004e181451b8567055e1f9c20a8908921f048c99f40b9850615ac2b6807101720ccc496890f12522a0a496c3330ad615b460e8929855e07a4491c30f04ea029c6ac490f8c0a13ac199856b0ada01c40138af1188e17a4305874b0d5a4a9c91c8581023207440678bfa81730a0c03880270c0a02e420a82af121307a496b8f81298523fe1ba878c85a3009c2ae428385064eb414182d111b3009c44fc605087313ac21c44dd958a160c4c242d18506137472c932f02460b4226ec027157e4bd447f428380e20a0c2b984dc8abb2be42c1898e89bb15ac2b684dc850715ac0388283057b02a42c18978850701c42b5802705060a8c72c428395b64bd448440b98ad615b44ab407180e2004405c88a083c7078c2f84071913e02e403884e3036b06d44dc8581138906d62c18589177102e62ae801100e217742ae8283099a18bc2b680270dfe0abc2d6858d01723e4457b8a1b111e0b240da42838aba00442ae82bd03ca0a0a43ac5dd121d0a0e2ae82bd065e0a0a353d0d9046108f611e8cd51ada0f246bc442ba84a356c1e38f5485e70c8c86c8236857b181415e84ae81d703ac97c42bd8ada15741578605004e01c402684510bfa1bfc2ee832305b221e42f4949b0c1609c43a490d90d6a08d40fd938f05e60af4215455d80e20cdc955855d03da181427587188abb181419b84eb00e212bc913851b0bfa15749c0863f88a2131c260913d093912ae2c684aa866f15b443a42d9956e2bdc2818aa2859317a4a5a41b592b6245c1a18f9082274fb408b407180e2004403892ab03da01c4955811303a2009c989906f15622a744c4836715bd044e038909300e24d7c30284eb255607449138373004e0b642c681130d4e0b2483780a9066e18fc2c1897282274aac913805f0a3617f40da93e70226282410c83f10b5d0b66164906f0152236416c8a310cae25fa19bc33720de113453b48d98f1241bc992486d8b0602a2168cbc30b0626ea164c2d1154e02a4164890a85a3160c4c0896711b20b2615c82d08227176c01284590fd244c41648a0902264552414c62f215501c603882ee8caf08ec32b407180e2227c026873d83ca0a0e157885504ea436439e407180e2276450d8829004e0a0c57b4829804e15b456482838bd20adc9024071913e21b4038882925860a0a414c0711ffa0abc3a9871b105228f43c4858d0b5a16bc317843109f2288a46ac6ad278501c601385e3142e2b640388aa290db227c2b688d510da24469618b6490db235430282af10da1e242c685ad0c5e12c2436c86d1053048441448d58ada009c49848c1861e4b7a450c0270871227e44f887490f3031c10793de90eb009c43a887913624b1c4cf48798b062e8c9638b50856321e450d93c1004e15b4158489f8ada1fb243cc89f0fda21e244fc56d10f3009c43a92c312f521d64c6858315e520a615b937c876316741d88560862b087411483148fe3105496b47dd8a3649341af9374887b10f42d94553a52e14ea223c45f09750e8e0f69112822f4d7c0f780388163042ca3640618a3a147c0b44027804e18bc08b92e300c20e8c01384cd0fba045c30284eb0882111c05882af082a498208bc3a30c0a018427580270c5e045c2d985ab0566154c266842f26b1154e31790892826154a3eec01f072210fc4ee411780c2009c30284eb0746110408b8719866a082a2f0c5e10ccf300c2c489fe8aa7146c3f8454f97c2160c4e1443fa826176c01285350ba2172c2a743a38c0a018427580270c5e1b94177866700c2009c317843f210a16ac30284eb0aa6)) (q (ReplayFast.packedGroup 6 0xac2f486070e961ab40ab80a5278625da0abc4850afe055c7c4874b0d5a0294231802b0a2e1e1c7f482b08a2f029401586050646118c655888f0961055e05285e9005615fc30387510e921d4c3758f8d0ce2145c0dd8ba10a92248408f8ba70b1e10648e582ed02ad15260f282af1181145e01585e90c0e1d2c35693c31479145615785e0814b029428a84850cc114564db8485837610fa21cc581165902963f3802b0bd2181c3aa86d30e961ab4052928b0afe299c91c8fe903a21e1c47c92f6814b011401585e90c0e1d54369874b0d5a18141918439090a15fc28a80a50563081451440a588a2177402692391fd2074408c80a5038a01f41a982b1054217f43c4949b04d9145638982c925b5121621c80450056121428a80450bfa11442ee860506460abc9118879293514562bf804d0c0a0c8c2f486070e961afc15782b12446074411c86a31f0628a2242c02b008a15fc02685e90c0e1d4c38d860505e607443518a4f14ba10cc2508a78887300ac2f486070e961ab421c8045009a1814179c2af05e609d221cc1d10afe195c51e42b1855e0ac2022c04505dd0af62bf8ad884ef3dec2a9411b851e085a05ad3ab0cc902662ef879c808b02d4022860509d6162403840458c0a02d421c85bb016a026415e802b0c0e1d2408d8485008a18ec28a84850a2e0af42a483a10056181419192f10a2e0af430384d504ee4f840a381531ced14562c189ac808b01142bf8ba1171e145c2a4858f174d046e05a860509d6181428a83230c6a046c28b85bb016a135404c82bd0056181c3aa86d30e921ad43a886eb0d921d2c35685a5074215340fd857f0f6248e413b81d106e60f44039935104591ec61aa8a288b4b15fc17e4515816a1814198851485fb160c4f3411b8c6a16ec05a8099057a18142d284eb0056181c3a482fd0afe0fbc08d8a828b4b01142bf85a48c6b16ec05a8099057a00ac30386050c6a13ac3a486b5185e0d545a8404583da011231dc3ef147e046c5c84485857a00ac30387490e161ad49f28b93090a2ea22ddc0b50b130ccc2ee8605230e12ba28ac20b095d0eee538858514b50bf62bf8c2c856309b413a8f81139d05661c5853a816b056405a860500e24e4c3f284ae816b056405a8099057a00ac303874b0d5a0ac428a82fd0592160c4b542fd8c0a12bc04c82bd0056181c3a586ad02b202d428a82fd0b060eea17ec0b501320af401586070c0a0c8c3aa86d306a63b1c15082fd07ce142c31d83b921b61ec228ac0a9106621ac8378e5903a2046416e858911410ac630284af02b2231499742778e961ab43a490032671046e837811b1cb102d60ac851503da018405a93928477160498040b58b7614540f6806102b2026415e802b0c0e02d411d858116c508ee0f68061013200ac29b935f04ee16041588b05049a26a45ba823b07423cca05ac7550da616040f680610056522405a935f049a08144cc8353054200322ddc605095e14540f6806102b216ec0da4061a3221ed403048c582b214542dd87e5261d16ee04c82bd0056181c3a4870b0d6a231446c8b9327ca12161d081f7090a120c2dd85490c462ec246cc02b0fca0814a2d89a080c3018416e48c5986a2ea41aa8b568a2b056403881590a2a1f9e99186618afe00ac102860b8b06267a28ac159136e00ac10289a10b0e2d420acc0990c0a0abc0ac841503d209d421f82f282b3181425788c5055e026415e86051286056430587e70a2a160431782bd291651dc5528a9b153e16f422093110cc114563178a171432284c28a85850cc2236450747e78afe241a305c0a91216522c55341598c0a250c462832301320af401586070e921ad43f388e302b207442bf860b145229c41aa8a3c82b30b243038581055e1d4c33887510dd6242428b891103f608b403991a524620bb40ac49118c5e15342a583a10b1a41b452d4909947e081451548e38afe25144908355122d1f9e01586070e921ad405487e71cb123662209310918b1814257832f0415228616489348fcb15e446c47ad863625c2067c333019d1bb631787e485cf1724376406f805e0b9a022c7ad008a01ba058c4750161227e2208fac900b0324402465d806a1972346c51d1305115622a868c8317062c23c8136912f09ec7e34413882a104a387c5f50e1d04461e2811085230104148430785420c1a173c02105cd00260d080088af31ed42bc4805819a231231ac02b0c1a1d2435a8587100a26ca04cc0990bba06ec3028323095e223c275863490df4c14837411b80921ad415b89d1023520164c889eb06aa2682266c5830fa902661778605095e06ec40284cd013218bc19a91748133201404c80711cb204744714099837620144bb81bb100a1814191802b01521834435874b09c64aaca4486ad03a202d441992391bea242c04c8ad090d700ac994860c90674dc447248058c0a12bc0dd8605064600ac157862f0b66142c76347e7823a2524492835512311ec67a98f57077a3d723d6c045112d1e2610782a70459029605292128e9f3da46b483c11ec91cf60158aff176208145af4637a78a15820ddc1bb065e1cf20ddd09303760bda22bc5d508ae115444482e48c6b0d1c015881d1e9115be1bc8aca889f0de41bb8b2885ef00ac4db807105ee161c40a923085ef1bfc8e14201868615ba0fbc1471ef1046e08d86b5028e) (ReplayFast.packedGroup 6 0x41dc31b41dd8a2e2bf20b4d1c9263616aa049c2050e9d01d603a8093090a05a419783310c3207740f293a9232e07ac16041e581260b540f282e5088205a419781dd00ea0cc416187c71f660d841cc801f0ad90b0e40e873e83bb024c16a848502d20d1c19881dd094e06bc2c441dd80ea024c16a81e5071a115424285df05ca12848f4860308ae0b0c0ee42e582d2024c16a8347065e0cc40d7881d1d790b560f685370ba60b92160c2e50582046a0eec2e50bae077429241e580ea12140b48619232e07941c9939103da046a0f2c1690c32121403a91970662024c2ef84c3116243d48d3811b05aa234c22785f9094e0792227c07502d2186424284c31162465c87a811b0bbe469c16a88d3089e128430144c383da5224333444f82d2113c19881af0e7d113e022880a87e710b484440759f52024c0b4832f0c3e186403a90010bf217342e7847d05ca4ea440e844f07e5126e82b882887e70d1c1f9444fa38e089c24d43f382a60e52102c2051abe0f1c7b04205879a0efc6b0407582d20cc41978485089e19844a1861f00ea11047d686910b3101d64a1881d068e01d479f82d70b1615ac47f4075903a0d1c7b284ad1286207416b9389040a181c3a584c30d7e0dd41f98c0100ea2cb2227c09302d20d1c198861f089e011404580890186202c3cc81ab23c1196e8fd8f2c8127196c02e816905be121419886190cce11ec0494667a6be217403e811a8cb705a4198865b06020b7c242861910ba1d6408d465b82d20b7c24286190bbe04c432d84a70942180c42e822f00fa046c23981c68cb705a416f8331035e14ec24283470b131624353448582d21864242832f2126096a0f5c1ed03d60e4c1cc83610ed915b639984ac889f115c23e420586ee113c1bc856d0cb608145b9465b95a648c455742e785ce0d0c19e8b0485cf2a6c19d8aae82d305a417385df230d040e72f8e751d2e040c33342e78cb6227442a82e7087d196e0b4865b09d6096a32dd0010cc2173c9df4657a8162d8231ad0a923a50fa65a68b9f06722bba122c3e9048a0d0ca028b088b1715ac2b68c1c898720dc2c2858713950b866b48f6b078a3da2136d4ef04d90b5e16b82e11841116e2c5940106760cf454e411b846e046c11942e9910a1eca170c37506f22ffa16bc37706f22fca12dc0450ead08f625e84c3047a4d0c37841e582a206bc68a416982d207942ef850721c907960f281690c5a121417083470ce20d1c2c441e5868e01144058ebc82d306bc0b480c30c6a196c8ed8d1482d3079433082e903ba07b40f5816904b611544ea425b88f20ba416b81dd03d605a42f881ed035e177c353845b04b618ea22dc035068e116c2c4cebd0cae3b1a174c2e908f611e429d85890c6a436407886fa8b130ba423d853b08f2177c2c486fb26ca08da37dc40513a91a9e1a381af0ce30a5475e41e583ca525c31a90d90ccb03bc13a4661895212c42fc90008caf09042b486fe8c774e3425e43dd87ba22d231ad1c700fa013c174429181be0a421cac3951ce917869358ede8b77479c22d80388b4b1f343e88e448b330ff48b481248b1316a411b43dd87ba03522a9c5531a6105a616181688adf134c201455d8aba15042a18f588abb3c1c29f8f108aa73c1c1e28f0a87e715bc56642998532092211ec3f325c9049611e81248857086c9ba42e388560b8a28ac5990a2a4a4c6ad4549836e225ca6d42e39aba3d741e28f5682d305a417145178afe2bd228ad267077a35521a6c0d3069913367ac8f110a863d7a049c05d012600d409a44858bee0c843094467918e22548334433861e1ebc146949a86af179c9ae42d1855e0844168425ba27a096a19fc7fb10ca532c06a42f780220cfa179c4f50df605c216cc4532866203211dc1511a29055e0968127118d029680d88af24190116052804515762bfc2818aa6808b055c16c804504ee029411d42778c5e11048f4876d105201ac84282b308520352022c4850c0a01140268157014a00ac306874b0d5a09dc17942d9814a18141ab82d904760bdc1f6c1ed00c212c217bc2f706af121416cc15700561814191851484ef07440f4857f120e4dbc50b41578c0a13ac17b80a5008a181413b82d882230d5c08840a5814a055c961873c82af0fb40ab802b0bd20294303874b0e0626cc219892508ce2e2408f846f06e6161c7d48ba288cf055c05289b307da26dc0f6853b07164a52219c3ed014a055c424855d136d0fb60ab802b0bd2029430387550da61d4c38d874b0d7e1ab402280a9056e3fa4166811907da10cc233888327862cea233d3c313c110ce25084672616220c5a88b491646467c2198b3088cf1d144d043ed81523fa408c89b327864c2c5c48ba3233e4a520abc485008a013401585e9014a181c3a586ad0c0a02a491c81d105e502962f4846702ae02940f6853b06e606ec21f84cd0056145c30285830b020fb43af84b087db2fc41f6811f11bd145e0f680610b0616041028998899b119c0ab80a503da14ec1b981bb087e17a4266802b0c0e1d2c2c18703135640e446d44cd837610fc0f680610b06518a0abc605064600ac2338157008a13342508515835e3b1a266c137099a38fa0abc0a5008a18140f4801102ad119e2b980a484ef07a4008827702af013428a40a582ae02940dd857f136e160c4fb86a713f90ac62338a80814b))) (q (q (ReplayFast.packedGroup 6 0x28fc0178699145518f6a518a288c6f20a425845e18c0a159e01383228abf17842af83c7078634822afced5079e3472086c10d085e143a241d4410c7910ae9bc804483930724839436f8a3617dc21542bb8e061ab41b7406796ce2f4458d806705760cec9ec80671796163c5e643df8ace1a62033c067246e2f22033c4830a3649a456083df17a217bc5e6858d137a2c6c033834323ed0f7e0178a4b07be2f3c015855f246e2f249bc86a31581157e5e681d12556157a1efcbcd07be157e2bf8bc887bf2f445b385f7005e292c28d801126f2157c4de8ac103f60adc7e886b70d5a48e40e881d325562f220b2c6091fe205920c4cbeb16de0cec59241658bca2f92089d2af0c6e044c3c885ae827b062451941138cc2059425b92af011e044c3308165027a4504957864b07be3f1433345e18bc23492333c227044a3452330d2af0c6e14dc29d83010a3e23cc1ef9307231203242758e7d1e3e302232dc5cb0ba64e74973416582ca196c29b4165a55e17449cd81650479196e32d92af0f21196e9578637011e16ac1ef8617084e12f423081168c9718dc047862f0b6616ac322c42911d518ee48d894b12ca15444934637a5ca49949b9461f97c62fac2c78be68c3318ac844419b8336065c08390f080c3017c0304603842251ec1af88eb0b8a233a2ead23f223616aa2ddc5bb077e0f3468e45cf91ea0eca2ddcecd078e346a2dbc3cf078635822ccd0a920bd1656860819a8b17031c88745899c4a34840aa8e6a8adf0ee41db80c919ed068e0d188c28253056409442dd85ba04a20fcc033003e07e22b6d321095d152e0138f928a4740c4812827083eb078401c81f51101115e30084568a2f17ec316861289874d7c9568992890b163c05444838bfe489c10887dc88eb095c7914387870e0e3c44a446b92c2048c6134467a932491222bc2c728f9113e04a8fd9029d05160a28454888f13540968851297510fe1bc8a58880b20a41c981248807074c4f843fd8e0e11aa1f6cfbd0c8a100a18bc4c7062d0fa60e5826c83d7134c0f5856e862f114c31d41db80b607e200dc1db03ce006c18b43a5a10219ea1b2c05b21de04ca164c02f06020e9414d8a5d05920a6c18083a5004e24cc1b28b2c85930a6c18083a5126629741648acc85370fa41d283010b020a6c015869916a10fa60178301074a28f4490811d05922adc013920716190f76026833483db07b478f43af842214921d2c3a50b0a099a1d2c585008a009c7f887550da615fc5bd83a3a8722cc21b7c12305a614bc2364365823a481a197c5870b0a25ba160c527058100c601883dc85b3131c16c41cf8a46073a0fbc5f503ed0c8601794c286370a4c48643138116023c25f4301a55604a2177c8af088d09a615784de835310a40d441298ae604a20f6c05503d904a61348129005e00ac32586070e961ab41778b3514c6525449c42ef8c960c4c2c0896329162d7a134c2f7005e00ac094864b04d2519429b86070e961afc263836f02ba0bbca2c412985ee0114015853704d212848f6853b07221804463814b08ee48a426c812885df0cec0a186f91f2615dc054426985ee00bc0158bf125f609dc134858325fd055e2e8815729750ba61c8838908cd073e16281ce855316ec01c85d5075e127a140c02f25f509de09185b7254a181a134d30d11c908261228295074209020f6c26d0502031c12740e38c5e038a0eec4c5097906ee05092b482e70d9405a41658c2e0dba094c60d0ea63fdc4f940b5838244b202bc05704d101d607b844880c3016478f402f805e4c8405a402f805e018419880b502ca0e8c3ab406180c202d418d816500ea09dc3304061816a01d40308165025101860f68060827f465c1184129805e1d5a07ec70d090501d60948075264204a403a816501f904d616b82a8826321046274129863602d207ec02f1811026687a83650a4900be0178165008900be0dd802f013207b4022831b00c20afc891875f0cc102660178fa9005e07b4022831b2326017415f9123013204d408287b928f1026601781ed008a0c6c8c9805d025214dc17488c6805f06ec02282bf03ba2754177809901fa00bc018852520cd03f67d584d30c020afc2ef813f026204a407e90fb002605cc1c2923b080505ce3d6803881fb04fc094813109a63eac30082bf01fa00dc1c28321080a05cc88940fd8c020afc01c80fd0412186436f8310827f11541d24099808a0bbc4ea81dd07d202648f484cf08820afc2ef813f06020cba1f4c1dd0cc104fe30082bf0bbe0e9491d813e874b177c8c983a511110bbe4ea82ef0fbe01140ee8fab0ebd0d5e6268c4906ae30ca190c5df026204a41904337843216b2197c6a10a4a16e2190c61f0642149401c85d708ea5212190c38506da15bc009915685cb144c2a541eb80260ff20eec31b008902d605a81dd212610fa05ac075064207740f68045101614dc2e9935f21260d1c12680b503d61d7c60440b583da02d49d583370112196c3e041eb80ea0c840228c0900ea0c841f681dd80ea0c84022880b03d60774172823910aa509a0eec1eb00ea0c84022880b065e0fa442a8239008a0d4436686bf064e07721f4c0750642096a197c075064201142ca41eb80ea0c840f542e596c22c0435e8f8285ab0fa43c287fe8587508437642c1a5da4b82102d2ed189507ae022874683cb) (ReplayFast.packedGroup 6 0x2cdc04d8b83182e30640138c1b256615dc04fc33b0a9502762c18c16813700bc532406986aa477c768405d98362e0c0349321012e017456b4069970630641ef8b3680bb163495c87670da650e459b405190f60a7419b404f866204aa023c0091cda1332021cc27023e2582020c02f026500f6983862b085e484484440099d5200248218f0a802f3384258400980823aa40d58ea9008206cc0048ea9031a063c01e4009802e3c1402380091ce23aa40208c9101ae34c40aa8e2d035644cc860403d99224392004c0171e0a011c021804f1a62002421885531d5237440a7802d01ee054c0208f0f004e00f4784805d0aba15844348be2809f436c754403d87ca00f2004c043293238b46e891151d2205b40a780fb002e3c1487f8fbd1e1a00247844043892a3744754804f008e053401680f701ba3c1c0348ea9032638b402191471d2205b40a680fb00660144781819f204e3bf4146809a80a30534016834d10cd013e23f8047002e3c146e88ea90c02115c0278e2d008601440b58f0f004a009c04f8867218212940618f07013a0f0c9ca91530c6e3c24214855c818710c42169094813f374400b8f05008e013c028816b1c5a010c22b847f084a0b14061809d9e1e00940208f070786454c78488af00a634c417c855d00bb0a4c214911080a33aa402081aa809f005c782802f020a0bc2023c0171e0a3aa486d8234807b00f447086470ca2037404e90e702d613c40d64017802e0f2478740179ba20fac02383730862005c027805100ba023c78483ff06b20df40178463005a00743eb8139024238b202ecd3107d6037475480f7211e032a028c0171a62374436d805c809f005c6988f011ba219241f586530dfa1cd404f869f04a209547718f110b363bf200bcdd102120074028804f1dc638b4787852d07d6011c754804127be03dc087868f0db20dfc00b8382821f0fac06e8ea90ca61bf4830843502d613c47d84109808201f207bc40f081a3c4445d8f0c802f005c09081d881af014c117822727bd026e0408249278a0944788809b0516413a02ec64d0cf5010602e80f71d221b946e8816d1d5238b407680f30082016c1164041860a017407b8e910dca37440b68e2d0212010440680d681ef01740b5913d0609017602083050d4e1b946e88ea901da34c41d28f0700ba030c738810f25de03dc748410f8c9219da07bc0ed1a620c1489e817902aa38b2061c10f2175017602083a51e0e3c3418281a1034a069c7488e711e060c248d540419d52010406491d280831a8c23f805d1e0a03dc7858d31091a3c1c020811080bb03dc785805d0816360c783405d8186124473886a3060a031c69881551c5a042402e847b02720afc1a240d782d600bc09d40c39e06030c06480c71d5221c4780827d0dca37440768d31007a020435380d70922068c73843058d461b946e880f71e160c14783840b1a62193c1f083d50dca374407b8f0b07ca3c241f589d71e090c1637583d501ee3244064848d054246a418285550b5d0f5607b8f0b0192031c786840d1d5203b44318d311ba20f54327c6a701ee3c2c06b908f0cf50f561d28f07018e032407b8f0b1d52218c6e883e107ca4b7478443a5818e03247868ea910c637441ea8f090dda031c0648ea910c637440798f010dbe031c0648ea910c637440768d310d4e0e9439a43d581ee3c2c75480f31e02031c06488631ba203b4698840d06ba0f9437b88110c9e1b541ea46f7818e1b7a376c0f71e1603241f083eb26fe3c12324c6490cf51bae78080f31d511b960738ea88dbf094412e82551dc6459477e46a781ee3c2c78783cf1a621a8e0768ea881ef03c407b82348d4331e43104655833208e4960464b85721834950864b0ea9117e0178a66871f117ca078038870f07a418041bd8bf61764913851b071e0e1c2eb87e9037a1952338c5f7290d199e92d86e48c6f18dc5ac464b83a21b4c47c463d8c7a046483986ab0d5a416c366884b21f918f626b80ad06661bdc0cc463798a618dc31e90690d5a192a31ecbab067618f487e86bf0c971b34333463d83a208e412c8a010c7a0b2c3d7864a8ccf50e45d5464b97560cec3258a8c8cc30cec05694390d9a1ab435f9073256e52ca325c85712b918f6602858118a118de0178a8c8acf136c3b286a4884300bc054441988420352178c47b28d90b96172802f05e2290c5468a950bd602a42c794e9145d0bc610f821b063e10640fd802f0c560bc429b853b0b66147c253838b0b16085a178c62b0946159c52b8a3314a22834033833d028e0bc432087670c6d159e31584a30ace15a45448a3d142e29c419e83a1028e1c3c3b1863797ee472a2b3c4a314322a3c51f8a73067a051c17886410ece41ac2538a7a88330c7c2ec821f03f600bc20c856714322a3c51f833d1196163414e92b9042e1d8c35c82f10c1e051c0e3845914e5159e2b3862b0ad216b40178a89142e28f42f781fb0b1a4ae43b186b90c79159e0fd802f14ae28cc50685ef1196163495c87630d72528c5104419843614ec315831f043601bc10b829d25f90e66238839885cb00bc20c8a8f03f6159c54485e5005618243a886eb05ca087c31b882910b118de2c685e5005618243a9871b150245e42d745678c0a086c10f8301025218da20cc02f0c0a159c2f1802f03f618243a886eb0c961064054464b805e)) (q (ReplayFast.packedGroup 6 0x2842c5813c8063005c02d80ab025a0b1416382bf009a446401c81870dde4fa400b805b015604b416282c7057e013488c80310071061e15382ad006105ee055805b025704b407bc04d01ab0abc1ac84de80b702ac15f82c7058a04cc7e5805b0592389a055c05509420b1402684512976393423e861701aa079c05594ed01d703ac2d940d59e3e436413440a180aa0b1c16285d309a6521402d803907b60dc202ac2c702f6022417482bf08120afc163817b01120ba415784a100aa0b1401c835f21b20e1445780170ba60ad430084510bba131c31f830505064514050812b28320354301820d1a2a0bec07b8230815f18dc32b9285015d03de99081d10182009c1b080f70c6d05ee25082c500aa0afc026847b1e3e05ec8cf8455112a057c8f7417b809a0b1478f80ab855e06fa02ac2c5009a018200bc2c502f6128c250804d00c2081c02a801680b7013422880ab038a016c78f417b809a17740bd889102f644a40d7417b894201340bd81b1112905ee02681af02f6061c0d9417b8c2e06bc0268455032a05ec0d9c1b32182031c1a541b18d2a06c20dfc1bf04e104f60e8812506c2009c09e436196de06243578a54827b183480682cf14ae04f43ae4359a1b2199403e434b8dde09c21a2cc750c410cfe8398fe9130104260848903024223a219bc57f18690cc60178a728343068431b4323844a16ba189c03d07b10c2601781dc860b114c03683f7098103de2b4813101ed038e071882f04aa3ac475984811cc10be631592e285ef0adc8488fe885df00bc19142e188da046406781d129bd0b7e013860885bb009c30642c3894615b2158d315068d0aa6157882883eb146c0fa429b8afe07da149c5e70c0e1d4c38d9198833f16ec0cf428d86c60e620ddc333037506760ce92ee851717f4154428386260bba132c333067d05c608e8170836b00f40fb416584ca05940fb407b8c2e3cdc03d4165a64213ac13e81b5244e14ec0e881650506271a0b2c02b02ca1d2c35690691646160c4cb4283a642206a0dad32109d609f401e81b507164c84258427da6be07a493887f1082a0abc78f93c513d909960fb84dd03c20114563422d8c5607a4333822c83ef07dc58f422f804e3fc20fbc1f7045e20e45b48bdf04ca1ab413bc6cd287109961178bdf27862efc251873100cd08be5ef8bdd1286009c958822f023a24aa117cb6917be2f742f18943004e18243aa86d30e961afc9f781d106764acc83e848304720a841ce89c083ef00bc52741e183c2025c9e287f083bb02a494381f714f600440ee41f783ee08bc013932114fd08be5408a3b00f208bc50a85f329d108be03c882b1476285454085f303ee150419e83a883ef07dc53f8a810bd628ec158916e83ef18ac0ee8097055e16cc211841324010636078818c83eb17dc3ee853883bb21b44ba4017802e06ba094c68d03e901e603c81dd025201740178a270242493c1b99271045d07760fb81d103ba08be4ce85831691077603c812903b907de117812900ba245409181d103ee2d2c315812900ba01e429d8373267e4c549fa41f782520174017802b04ee289a094c1f7169601e458e802f144e04a455085e904ca2d1c2b586070e961ab4974936105b90996017886f144d04a603c812909c601e4008883c825307dc2578079168e07dc5a580270bca181c3a586ad025207440178a2705a6046440c941326be522408e88b7122907de03c84a303ed08be0178a2683ef2cfc58e88250c564c84a098aa1045e2d1c1d0802f29124d7c513803903ee1aac8fe89150af219720fbcb3f15421ad438582d503ed08be908836f255508b617b81dd855e0a0a0ecc97d0242278a0d6c32511d9068e0158636833f3b6476983c11a49063e1f0829a81e7114c25e806d26aa4b22074c51b0bee14dc913862b0fba086c908403d898a00f407980e9097613a4a41862f11d61b820c6cfa3238e14ea074d2af01d1040e29d85350a3a045a079c453232903a6262803d01e64e6c9728cd880a34c5402840e39b8a37042408dac8197511429b40af8152163c54a403d81e61394220862f015e1294983803d210a10bc06585a0815f13ac07192ab088218bc08180e9033e4ab4057410381c603cc317844109ca4aac2678401084e4222071c0f309ca136422091e9099e176c31780e30936100444f8361096a12dc213853300be0634414885b21120a84333902d119e0cd4022880b05be478431d40e38bb6038a079c62f0a1616cc0c782650a0e03cc01787f122ea13ac19a40f38a16068c29a90db0a0e140431785b301e6421498384a5031e22fc8598e81262a48440a99089069605a40d5842905c605ac0be82950205068e0c7862f0b96184c285933a831f18bc28585b301e606ac0c785370a0e22fc28085d102fa07720d0c61f17d62dbc3c08b24833f18bc333418f831e03cc27581aa831f4aac27582c30355063626284e70a1d05b64d18a07067626d20a7c5db07e904ae88a8995227503a60749468822313648e7410f9156189a084c11f023a2842082d0d9033503de17085b71ece0f1c6b240d7a4b60e1a065c51b0a6a3a7c2b840c38ba214cc23e409da692308a04dc4d7066602b432a87ae80bb026c315809d13b6017460a8011241d017604e89db055e16cc04d809d13b6025c211809d13b6026c04b841300ba304a04dcc19008a) (ReplayFast.packedGroup 6 0x1604466405580aa001603080048117048494f400782420172002c08b000a0c7c0418087010237c40038e98811700142ab8083010e02041a3808b013220d43fc833d1d3a37e40c181850c5645d49cf89d48133001404583470106021c040809910260ce474e8df9030606143159175015d0266002808b068e020c043808106763a740038df88117020c40b885310861ff41a190650d8e1d9c7f986dd09b2507c41f40058106001426c80a12642022c40b87fd20ca41ec354408b805e4c84050800509b2020c04280990f96022c3e440998aae001426c80a126420264055869d0ff102ae0418085281a4a142f585ef03a2074c1f792ab100d0266041808501321e9a050c005096e4c8441a88530bb2020c040834710260ce46da862b19de3a2a002c085014202ac0028081000e3772055c5570106021405a80ab0f521e9c37c86bf04ed02ae0558583105902ae2ab80ab016a020c042832b0d7e1b342c19439108d02d63e1858311a102ae05080050156001c07280b501a9039619e8343102d03563fe833b0ff102d60408085016902ae0408085000e02ac0728dd9016a0352072c081010a02d41a340ab906a214c04080851bc21aec6ec8339016a204a050c0050aae176404088991f3240c40b384b9123a17e42fd85f702a23f4c1f78007014202ac06a8dd30a8e37da06ac62310a620d419c8812815737f47008daf09020912003c4cb030622fa002c55701ca3e642ab80e51132020c040824b2886093406380d3006e07348e8865f07de3f4c075800501ee04ac2a380071b61001612681cd203a020c0408db91d42035400280ab0a72136c057412ba89a16c207bc24d039a407404180811b6e3a6c00286230a7202ba075cea51d2a151c75140e58c5617643348083010a33bc74340d58f6e160c45640b5863e375a057c8bd0afe2342055c83f11460cec411406180c20ccc8dc40a19baa380c2a38dfe80c300bc03040998f46022e2f7940c80c318b425384a500c202643ed406180c200f420b87e280c3048403087a7007a022a04cc83b111a208472186c10d720d5498a8802811704842c38061104d01ee03d86831fb61c1404581232399022e90d87e080f7020c040917080af390c02b4061a31e390a02dc76f0b061e4a02bc02f0fdd01562c188cc8083458c3bb4039808200e426a804d033202b42518017008a015c7134041802e0d1c23d84a1009a135401c8451088e010409781190946005c2ee82ef008a202c79f8d5300aa0f2c1e08f451e8206ec87c841f092612341eb86f127f101565b78beb158e4a7c52a4041a0b201f4072819680730abc020817f009a09d400d8271002e44a431582ef03a2457c0968127011600e4097815d0bba011411c94f3278a202c9e580af1e95010600b91470082005c02284d509461284026880b00ae0154056916b0b2a51c4936922280af128c2754055802e0d1c25182ef08a252ec1cb805307290106251804508a252ec22a83891c4d00c61ae84110755006e8438274802f0104018805b002e180422885dd02e6015c2ee84d50c02005c251805b0062010404c804d005e446400d836d27f2018402b85dd09aa180400b803100f60264026802f2232006c1b69127044a08a423f805481330104018805b002e180422885dd02e601ec02b84d5008200c400b8601009a1774250869528e242a400d836d27f2417c2d0832280f7015c020803100b6005c30084510bba419c0e080b502e64bac1b584a129764fe403d90592152417c09283d880f7015c018805b08a217743008017038201040b9906725d64fe42518ec700c3009c31b82050ad250b202bc0410062016c00b860108a2177483380b502e61284017830d028a11f4157807a80ab3b6c6928ed31db20a4475d40418062079c108804100aa015c300801702960c6426994bd0d761e0a02bc0170c021144020804d00aa08440a5831909a611f4291834907f650c202ac04d0082134c00b85dd10ea05042d491ee8083114400b85dd235e1804018805b009a12841cb805508fa015c31c93830081015e22880170bba46bc08382d880ab135430b803100aa015c0754055809a00c422880170bba46bc10886010382018411291ef2982015401c4061802e0844300804d0a460c42018c031009a0b4202ac6010296437418c40318062114402a81c501ed015602680170062128402d84a30c0211442ee80612976028483380550132008c2c5949b04d9028605081f680c3016c02690f500c20352050d4bb01550266018805b002e180402684510bba419c04c94bb0142449c02a40a1802e419c018805b0c02013422885dd297604941ac802300a900c602d80170c0211442ee9067014200c40e383ae81570b2422140318062180400b831920ce0284026805b08a2177423c86210256072c055412b85a21492050c0170062013430085dd006e11e431080a106324374055d02503c502862ee8479009a188483b82af03c500c60958601009a11442ee803109a61ca2018c03103d9016e0f4804d23d6016c0a582e90a75016e00b90670a3e016c86e87f080b7013400b906703d249c41c883590cb6137a02ac525016a00c601083e8802f174c02a9275094602ac08c80550942005c16382c5057e0ad4300804d00b6446426a812d007205ec0c38031018e083403e82350cf20bfc91484d9091a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0fb80b10f49044e2bf8420816303dc07d80d900ce010404b81f70b1a15fc56280b116d903ee5f480af053503de990806681b3019c020880081630cf484b91ca815f0104033c0b100ce06d4057804480cf036403380f705d600bc07d858302ca25b207dc165015103de02280b081b3019c0fb809b025d019e0588045005e0b743a587530e3619643f6857f17aa2fa405480d9125e0aec5e180172332019a06cc045005e02a416e874b0e061ab4390802b015a03dc5e192a701b245ea07bcbe9008a00ac00b829300cd03a686c87592291036623282e081631f4c5f3942b122621cc01e8129031211840d080f7029e0b1c09740938a5614a49284075887644ac3ec40619dce01843f98de2808300bc020862b007a01d409693b1225e216a03ad32101624d7c02081e10c56181401e85db0a4e123427680750c3243b43b8868d255a3f9c264844500fa0f741a380d90ef205ac1c788eb098612dc1f885ad01f61e5414e81510126153c765877d0aea058433a87268163010431580e9242212342b840758c3218ac01e844900ea511a020c0410c5600f499080b1094617e49d482251d024aac2e8851d0baa127c8a3823c8163010401781e10c56176c05882250c26058c0898fe709864fb419a4113807a044c25440b1807a12a40ac811280a30bc411d40418c5616cc0c680410c5616cc9af85ad26423f5c11880510d1a50dc0f09227007a138c1b981d1086204f49da802f03ba02a42c1896b102a0342028c1ef0c5616cc2d6803d283a0144913942080a3226c25190f6808318ac2d980b1255e4b94058862b0b6600f41f8804100a212a2020c02f09a6010209ec45b027902c631588a5016249ec29a85ad03c200f402884a9073650840ab81eb2839014631585ad0b664c844528051208614d42e881e1007a183c218849f028211148ed8e2302a2024c0b780d125e62f520b7cb6d0b06269a0a8c19f0529050631588a5007a512209ec0eb01a20172058c62b0b66410c05840518c5608d40288236816318ac2d985ad084600f4058858b0b4102c601e862b0b660e2c25483f9117e078484f9321005e02c40c9914703220f72058c03d071612a42fc92ad26be00bc24f845d016227240604113822619aa097c7f1055e07a483b8320825b0334277412b8832216a07bcbd717d6232403340f381e603dc5fa40f386620cdc61680f324b6251c0958c0f025a4bd43158636825b0cdc616866701e504ae19b8c2d02b20cdc61681e901e703cc4f440f78b0230d2079c583186903ae99a80eb248207a45c240eb81e601745c6812b09b62e0426c80f7171603ac9208045170a180418084c9239e496c8a09228825703dc1578b8b01d62e1c5c685eb01e601743218fd50b1a10c42d740f7a4822e145c4822d266503ce01e873881d72e24999857f0de5039611181f4817f01740ee8079024202fa002c0050dc503560028ce48197001431840bd800a1c7200cc005003102d6002903e815f00bc20b8313015e074c4a083ad253215fc2c68b23013e2db2057c02f015e1d2c16e40af8d5a105c2bf90691645026e25780170961026601e84ae810f0a941bb843e810b11341fe408382424a8a040c48b275d01fe12a825d1dd501ee03d825704ba327203dcc8504aa321a030cee7060e095c777405b892e054a02bc119013501061c5853b0af203ca002c0050afe01043a58056808300bc35f805a800b0014020804500f6020c04288d1045e1d2c35f806080f70014015807b0e5e1d34306407b800a011404083ef00fe01ec00280450a364aac10a80050056021c042902b02263cd203fc005008a02041f7807f0106021404c85110b6a16f416f874b0d5a1afc05785db25560744065868d119e0cb416682470f9502be0208085117a500c4134099800a011404083ef010e02142be858d013222f4057874b045d02be0208083010a1afc37c8826813310ac0024081800a021c04285e525020b7c45e874b0b06160434087c31116496c8b1879a80f7160443f405b8152390c416404180ae01043a54057800a0156015860c80831afc0178098800b001401787cf00b6015402086831fb647f499087fc8083001401787cf0102016c08e808302e9001602b8005008200bc3cf4041800a015c02d80550106020408e816f0d063f6c8fe93210f45001603d802f00aa001405781dd008218ac34486870e3e1b443b440af80b6020c040811d02de1a0c3438fdb0da20b4c12f835280f701ec02d80550106020408e858702de1a0c7ed91fd264200f4403407b805e016c02a84a500f6129c3ed40ab8d9641f202dc00500ae016a04cc7cf1c86205a030c6f91059015e02b8835000a015c3cd805722c619fc82d8e43005e1fd202bc083010a015c04c882d108e018437c40a190ae02a204cc0550106021404c80a10c5602ac40b87cf06560c9c18e80d48157020c04286f90f96160405e881e8143026472180a10afe209a050c0550132390c40b805700fe021c04291630d0a1a1c2c087230da2207c940922107de06f43fc409980ae0186362868722c5015e0028083010e02143bd879300ae1b0c391857f25021e2c1f792ab03e60744942877680af001404180850ef61be43bf4055800a1e5c8b1867f20b6015c4184005800a20c4002884d005e1fbc02a87bf0106021472192850d7e074436688f9110e) (ReplayFast.packedGroup 6 0x41d2098c57f0226011416e874b0eaa058409880170576061c6144131822615fc067804505ba1d2c35694951681033e2bf81310226011416e874b0d5a0584067929d20e60602067c131008a0b743a5870300ce49f408986ad004e058408c80cf20d20622067c119030604c40b081d1019e258a0c1c131008a0b743a5870300ce49f408986bf0d5a009c0b08183023215fc0c480570d3224920c4cb3b030201b41b98530830704c402282dd0e96044c3568161253a41cc2bf818191e22462098c04505ba1d2c381806724fa044c356875507c206042bf818703060464098929c830f2cec1bd80ea8307044c2bf804505ba1d2c356802707c201b41b98531030604c683981311621060e08e8112830306042bf8b5e8303044c02282dd0e961ab4a4a409f85ba1d54369907d26a6027a0b0c04505ba161c20e857f140a14844d0413185ba1d54369874b0d02009c918873706a502e617582e7017104be1ba8066803300645d2404f823e4c5c90d401982622d4c00c895910ae060200cc75700322e946278141009d00666278c3116a617b45d2833b003203fe84b8628803300bc54382b9174a0cec2f684cb02d622e426c84e1025e1ab435f82cf059a500c19480ff009206e40ae8161097a19dc22580190e861464625412f84ee2e92052c45309a246840c1404f9c4e2d4c0c3860124fe30f4056863d150e0afc02780d1086211640979451014a070c0a7418795ea2d4c017927f04d6132c22c84d9097a389c543815d16a62e94055863d20ba097c4fd418582462182055c0ab0e21060e2658305032106060178a86820b019c1718105095d05fe0bf8ed307863b320bfc3c9077a3b620bdc42d02bd05d6199946e82e70494033416fa7da0a0a03aca03008201d45ca4057a0d241cc0e8805680eb280c2b9891f008a00bc0138a39023a481c5844005800a01d20b2c0051209058e00283d682bf00142e74157800a113a0a8c0050515053e0028432812b001404a4141800a223a09fc005048504f600288d2827700148984139800a3e7209ac00519dd04be00285b8825300148c34105800a141207dc00510ed03e600281c681ef00140e540e9800a0702070c0050c41036600285d681ab17d41e940bb8a2a019a058c2b7067a1aba057c259064d02261bc806680f70a141338c00807f0abc19a4033805e2a22002c00500f500b60ad80830cd900160168089006600fc002861b0c3a18542ec85dd0bbe08a486c8105042602bc111813f016100b60448033007e001430e85d90bba177c076822920b201f486c802100a609d405881d9053200b2058c0050c3a09d430d85db0c2a17643508c6f18e631dc001852d04ba27ea044c033007e001430d861d0c2a17742ef8089045202ec06a905921b209d46368ca1191a1a8412e80b081ab177c2f040bb8b1a00cc7c8803f011208a4076807d21b2007c11180d5029a00ac0028c6d1942323464c80bb18f9035601f800505d6009c82340b193ca04844bf4089805602c404484d90b1a22cc01f861b0c3a17742ef81050cc502c6019803f000a186c30e85dd0bbe43641148105031e02bc639800318de088c638827b0e5902be2ee85df026d02260c08033007e186c30e86150a1e03c411480e909ca0b22019c1810bb617642ee80330882019c6558393194600ac16b403f8bba176c01f85d9006602bc1c9403f80661424033803f01120f3464040af888212c2044c50918fd01ee00286150b5900fe01985db0bb217740c084410726317409a802b18c100ce00294e2805b001403d8c6b18ce094c634401d8ab23f5c01b83b4800b53942ed85d9000a0abc12d4005800a186c30e86150bba177c10883b111d60074016802529a64f6c09d86a0800b176c2ef82af000a0234044802502be323464f8c6d04ae0e6c3de87c50f76163c6604005800a0aac475880501ee13ea002c0050066176411584951956329400485430345001601985d9016202bc31b80d903a208cc87080d51932318401f8c610556171c4758407100a32fc07b8cb9233a151c1818cc11962169c14381a724f2001465e40d58066176405880af0c6e036415580d518b200fc07088eb01ef1cec216880881c311fc649878f078e169c64b80e10512191464a40d58066176405880af0c6e03640e8823321c2150c2a080f7060623ac40280f9007e125465d8caf196e169c14381a701aa32d207ccc5f085a318a07bc5d9016218dc2a0854300660acc05780d903a208cc87085c30b920c6407b8cbb10be13ea07bc0b1015e0aac30a80f70e7616aa07bc6150b4e0fca06cc2af01b203dc1128c830a8615046458c8f085a23aa07bc61b0bb6187430a85dd0bbe08cc62d800903f2150c8de8ca50f560d12058c0b1005603666468225195502c601985d903a208cc87080270bba02c4258850b190102c64048cbd18c2019c93c90e3079632ca057c2af0bb617642ef802502be38646464033843e0884147861b0c3a18542ee85df18b602bc10b8021006604e41a2814d0f4102be10f82210bb2316c10c8c89007e32ac159828f08fe009c31b80af092a329429f83c7195a169c07c8ca9194e038414440af8b920d248cd404f83e2013a033c0f700ce02bc279406781f6019c0588041126d02c606c80b1067a00440fb857f025200bc05483d90c7a2c8a094c57f005e02a49b3892e8163)) (q (ReplayFast.packedGroup 6 0x1167758dcd04aa3bca021c03d006300642bf8012804f13ac13e4019806201cc022833b003201ec01780a08033006409880268033006400a84eb008a017c039803100f650e436686ad2926108200cc09b04fa01cc00c8057013601ec018808f09920114a1c857b0d9a1b4402a86810e36116402182f2813701cc01884cb066613ac04780450cc2108200cc141008a10840188073067601ec02f809b06f60614384815d28ce401c02a401380260062021c0130085027e009816c813b004c31b409b802611aa04ac0130581024600983a6811f004c713408d8026239a03dc01312c101ce0098bae80bf004c61340578026310a02ac0131871012e00989b4808b004c5ae40398026268a019c01312f900c60098c54804f004c3ab84eb004d00ae0098c08804f004c5ae802f002602a401389610572047416786b10e361a1c01e8c4302ee302404884c722f2517a013c01312c20ae408e82cf0d621c6c3838687184e492c61c803d188605c427a815d0222302200dc56900cd00563ab8013813a006c01982c902b2006c0228027007206bc763801b007206bc067809d00660b240178145008a009c17584d3031e118c30280130056520429e82111d5e3a9c76981b7040612bc246804b0d261a5c23f84951dc21b5c7e08e6f0ee60e0400a81488057004c00d8039035e00cc1648045004e019c302817f033e3b7c87d8e64802700e400983f70056027400d8033059245a41c683f1035e019c2af8ec506364b62015c09d003600cc1648045005e05141c6808f112a06bc01386050a7a17fc1088eaf03fe3a9c6e380fb095e15240a58ebb204a5332009c373003600e40d7809d006601543a886c9008a009c17580670c0a004c29e82111d5e3a9c76d81b7095e11ec101847f0d361b9c01883d11db201cc24a80c08027027400d803305920e3401c81af019e01543a9871b008a009c0158ea700ae10c40098dc709f2098c4f74057813a006c01982c900ce134c01584010eb61a440648fa50abd00ce0198039805e00ac00d8719013900ce02280330056006c0178365007200bc019802b130e0b1433e805f051a1f7c30080d8807300cc04e80391c9a1f7a01cc02b13a900ce04e8057006614d426380c28067011416e874b0d5a074404e86050a6600cc16682b520ce12ba019c0330071015e019804505ba1d2c35681d102320b4c01cc02b050100ce022809d2826522400d860509a61ed4271838b0132130ca408067112a18040a581af062a067a015c01b00660b240f481d1005e00aa019c0450c0a0aa404d401b81ae027426a860500ae00e419980ad07da006c9118273044e0894082401b80ae049404e80332252006c127847101ed006e04e804501ae00cc1c68385011a225400d8057015a0ccc01c8125041a0a5c18c850d08cd015e09280d7013a00cc1c2838d008a029444a8057049a226480e81cd0632419c04a40578ae6006c04e84a100f6035c0198385008a08341c680a5112a049402b815706320a7c035407b813a011406b8033071a0e14052889500f6006c09282dd0e961ab404f906903a203a42f880d9013a006c022857301ae00cc1c68385014a225409280570a4903a631781cf00d651ac002409f81ae11042b98045005e033c51e809f151102960b0801a80f715cc067811280af114c24e80fb0b2e059c052401b8286160c2b980cf00ae229c00d89ee80af15cc06b804505ba1d2c35f86ad005e033c09e807b147a015c4d8407b827a03a426c8573019e011416e87491f1a403c4fe857301ae027401c807a827b15cc04e80cf133e0ccc34a801b81ae02b4199809d00720114019838d070a225409282af061e006c18b81670279050e2b980cf01ae0114013802f174602a40a189f90c962d420a1c573019e00bc0548ba316a20d9c62640e9824a027406b845309aa00cc1c6816f01d2053c2b980cf0226035c04e8453024a00cc1c684d502de03a40a7880d02ba15cc067802f03024c642c189b7028627f20c0c573019e011416e87550da61d2c35f86ad005e2e8c05489f920d2459c1298352824b049406b862f088216ac04e80d70416033c2b980450bfe18042e68033070a019c26a858d03021364321835683031104317814123d2139400287c702fa034c3788400824b011430087de8067027402280d7024a393408c80390ae6033c0138033240e044a092c7df01ae019c220889f224243647de812482c347a406bc09d0c0a035c098c039028212ba06bc57313a9027604e80d7030102760b08131019e02720b0c1312692058206bc0d704f906060228181269204c20c0c181266e27920c0c2dd0302160c07585211675060616e80eb0eaa1b4ca1c899a826300bc247803304fa00bc02282dd0eaa1b4c0984033805e033c0198a29005e035c054858312d100ce01780cf030200cc06b932a830300bc0678503147a035c9924161819e2ce428180ea826302a42c1896912d650e44bf407b808a0b743a48f8d0e961afc356802f019e015c5448a3d068229c2015c02b019e3ffc03d93ef08722d42089c60b16a1027e317809e819f1614067857f16f6033c133802b1fe21d5436980cf0afe0e8a067c0670226011416e874b0d7e1ab40138161019e15fc0988057168200e44788b3b06f214c2098c1310afe033c08982cb008a0b743a586ad02c224644a49073002e) (ReplayFast.packedGroup 6 0x3af2015d0d909a2004c01780a721e2416495f81070216066c9a7802a814f436440780a681733cfc06b8f40814f436405c94e721b202e47d78021014e01a41a390d9002600bc0b78f3f1bd638dc77b83eb12de04844e5416fa1b205b640a824d00c102e61a3809d2456064475e84b707c602e2088c013028a027406c811082af3d3475b8d56822b3ef48d484ba8167055c08a8a4480df01bc05940b981720b9c56a4167829224f2037c1df00dd045e01d9394820b116c04486fe80630ac401840dfa00200c205ac4990061025e04b8030813b18b401840638c1e00c202cc5f9006100ee2fb8030804b184c018401d8c2200c200bc52b0209000e03480251c6a395400b8223045238bc715827b036e4364001809d04ba3f1c879863329ba395c725853d22d2438c2d2872c802f00c40128e3519c6037c03180b5003a005c72a801500d20c7c04c8495091a391c7058e5306be42741c980b3034a4d3401d80590b8a0f847eb8e2b0006395c12e827f203d02d672a8117006205b4725816700d20c7c6718099016a391a0b6c39f022e005a0b3c0310c5a00942d9411780d2088c71782291c5606dc0128e3504f6395486c8003013a09748798e571f8e5374319853d2392392a012c03100d2009425284a70456338c72a803d002e02647de8e4706be10da05ace9f2152054c2c44025a182389200ec01d092a005a00ec0170062382c034831f1c6a338c06f8063091a394c0d280251c5e086c00e8e2b1cae09fc20d80b504a2094c44c8e32804b00c472a8ce30132391c1af84a5004a07ec11881170b1209840d740e5806208a40724161829224ea0acc66f09f1055e0ea93ea814300c4316850f097602847de8f66810300c418f914721da0202050cf6b013602847b190db1ac905460a488ee81ef18ac01840e182fa0382062d08b006101a60348d5b02ae03147de80f6818b00bc761815100d203140c581590a0244d425f415982ae00bc761815100d203140c584a9035e11cc0bc84c082af01a40a880c5005e3b0c89a818b1ab603dc2468489097905460a880691ab6125407b41518062054c0a884a7058505460188517095101a6761803101da42b431684a500fa3adc0118f51094e01a47aa80d9076d01a604d8f5c808322fc018400780622e7c3158041187e4c540178c4515de077415b8007002a30ac0a3827912a601e4034912913e9001e02e808900ba0774003933e829f2b7401880410579052e7de83b306d212ea0a4c031029204cc01e932115b10526099803101d605249b3804118450526018804108bd0516252803082870c7c0184133826604f6017813101d629bc56f86630e822cf2099c02f01d604c42bf80a915ba24fc94f4131a64200c2093c0c30059049615c82b715550476044933e80df01bc9b54087810e0b6a003c00703b9044601993e1022103e607c80a5013e033c6b640f981f235d406b8d7c81f3030c0648f728053115400a802911ba03e49ba41119aae03de01980f71ead043605284fe805b048401641058a52493a07dd3e126363cfc0618f4481ef02947aa40f3813602646ab40dd82f206ba046c2f9006100f60208031806200f400a808c81b717b431484d9101902ae2a880ab09b21caa066c12f1f9d00f6018803d096100e60648f391c7500ce01980a1019e356a019c0f71ab900ae260939b0979006615b85ef0751005600a84a30061005e6718e550142392a00ac4a309d600548cf827d00550056251801508f6504c01e84eb244e0bbc0d780191d7e3b1c88d809f002d006617781af1d7e3b0406b80cd002e43ec68b401785de06bc761401589460054a4480150032467c00b802a8033036c0938019005e005c2c180390065036e00a802f09d604ca00ac4a3002e0052040c0810979027606e80db1c69025671f80951c724f8471d80a1019e336c7d18e3c812b027c04d8e3d263638ea021c0890b81009e0138ed51dbe02846904027804e03240678d24804f34740528ed88027129c02140118022129c23884a3225e49940794011813a02540098027002200aa079c4c7097502761c58030804f03cc04e838b004e00aa079c62b0946010408280fb086200bc08680f3022228f454481dd14e20cf49b4808f028e1c3c3b141118be60adc088807518660cf41d4854127ad04460478111174e23f45aa4111828e04445cc833d0e1e156a088c147056e0bac37f862481e703cc6248c3b15062e8426d82b7028e5342086c01b01e604345d688fd16b504360868b9b03ba4d9c0a3894f1d5644a4201410d89b60bac120876520d5041699080fb020a0434251804102222adc57b8ae10af62a8a088c01b02090436020801b15d1041607d932115d62bec31584a301e6136c2188ab909ee1c5438f8f8d0da61a94255835281f7129c01e809d813a006c00940f781923d72074c4ad0c5a036625686710c25019e1e8806681af0ef403340cf8786019a066c3c100cd03261e2806681870f2c033407780ee019a052c3cf00cd02861e38066813f0f24033409b877e019a04cc3cd00cd023e1d08066811b010404c401d885a007203fc40500cd01ee46e815080e70334086404b896613e2019c0190b0615fc0198027002500e60468039013e215c025405f82463fe201fc03f10510116022805f1bb6094c6f3405f80fe11d202bc19f00cd01563ac847d0951))) (q (q (ReplayFast.packedGroup 6 0x38c40a40098a7a00540178039068e03dc013803721b200d401d8009003a008c37a80531d6e031c21e8164809300547de866a805700e400a802f0056058c1db402b804e006607b8018803705cc00cc0370b65004e00c801305a9006600a802f003601d40098c2b0032077200dc01b002601e41a3802f000e07740158049023201b2028c41f02bd0126430907302ba1aac7c680da8057005423b889b00223da48978f6d0902011c73f401b80260c24009801b27ea01e400385ed005602ac150800700f220340ae94b30d8e1d9c9a0862680572ad47f2880d13161ada00dc4d927ea006c5cf8ab5028e398a00dc4d9000e17b407f40198032025c2c693d7007a00540108ae08033006401e801505fa15fc00cc03d002a2b946179367129202c426a81d3016a27aa005c12f276500062c68097007a04c4038802f090a006c00c85470a82002c0008513056e0bac2f5853d0b1a012431182ed00a21d0c386848700ea005402a802b01d5014602880eb089a01d402a802a80a3112c00a84c7022a3a0c8768f7e8093006c0008049056e1adc0288055002a03ac15b93b28093006c005858d009219043b388d501d60054009807520d6025c4d740498036012202ac015011203aa024c2b70d5a3fa4024801500a33f9403a4049824203aa00dc0190a8e1504000833d248e50f41a886cd0d9e1ab437492391fd214bc0aa8066803300640058001056e163400d80eb011200ae165809700564cfa00dc0010036144c15b85eb002a01d4047854d0e4a190406a400b8b0e00062c78001007a2e8a000c03d067a1af400080b10b1e02bc5a840018b1a000401e80971361000615b85930bd60cf402480650002002c05b89d11d561ae40eb86cf0d1e52fc1a74049867a0adc2c885930bd6491c7e8943d0a8a07f42a085470d3a06941a886cd0d9e1ab43a186e9059e48e4080804903ae1a2c05e80cb00ee0d6c0334019867a0062004c0e50011011e0408008808b0b94004403b8446002201cc063001100de1158008806b08a4004402b824225aa014c0030052033c0528cde805300ac6734005800a06bc86a8013007a00a486d83e70a0e0514280814b00fe001485c402b8192393a014c005035e43541f38507028a14040a58fb902e5008e011809f01363d9a011cf63019e3d8200ecf191bf63be42a48f3a800b0014011850b01190036006801d013e030c6b4401d9aca02647b54005804614042838005097e05f4094400d9ec6357c0528f64800b00240118143068e0014283850b0a02051401d8013007a3ef408b817303ca4364111822b0452158c2e8800d020a028406b809f1ed100361a38145003a003406780a11e623bec79e8253102900361a3800d102a3d9200ec347008a20547b040058012008c009803d003a001409c8392800b002400e802b001200ec0118013007a0e4c01785070a1614040a28143005200141f68fb301a6083c09d85630ba21bc2014c17d0046004c01e813f072500160048023002600f42858393243a140400e800500d5008e0148015007a008c017830b27e6002400a803d072651c400e90c10879008e01480230ee2123485681728047132c004802f0052007402393f3004603848548038804700240a18037006a008c0a6807a808f005485480dd257e00e68e89142805300a42cc84a909aa42a4277803926fe11c425d4039801212a48548143005e00ec0af817301da114c02a4029895242a4a3884ef0052028c3fb880c805342a427784a9007611ec238838d27e64fb40144033800611a4384867302b600cc0618e488067000c052815a8057039c09a85a2804300240a1852700e200240a1802f0afe161404b808d0b1a10c40548ad105522bb42b384f915ca1c5c00a8083029d0026098800900b6037a004c03d0011007e26580b48013007c00484a9002a0314004802f004242a41dc802b0066102482c80ba806701a400a90a9077206bc01c8015077203dc06f85b30b9a0acca5d83731d6e00cc0ab402b801206bc26a90a9002a18d4a3880f501be1fdc2e684bc8043005406280210ade00ac7d18ec11d7e026c763402b802a0314010856f00d23b040678ec6804300bc68a84091d7e0084034809f1d8d00860178d1508123afc00a80c5263603cc763401f80b2037a007c0ad02ea1faa004c02100560514004856f07720d3407d8d52801300ac004802f0026007c09b800f072a405c0d54009802600bc00f80470212198c015814500c20024028801f00dd018686c802f1f020874110806104de1f52037cf41202e06ac76040518546023c2a393d500e9011e0178013003e04dc0a28094805700bc009801f026e051404a80258cc6042419e81ad023e03aa00fc01f004a044428584fd028a00bc9f68050804b008400f8013013a00bc01580250b96050429a8d15276e076c08d402b803e142c034802109a2051404e802501f2173408a401f8056007c0a280210ade3e8c75b8069202e3d040678f4880570514010856f21b21344009802f003e3adc86d80c701de066c1998815041208fc03782488043004c0a280e8803f1bd40098145013a0d1c01088f701b2007c01183b7020600ac03480b9041204147a6402b91ee008c0a28013013a03641db8221068e142c2d3804704823af2010c34721b21344009802f0056142c078819b00fa471c199802102da) (ReplayFast.packedGroup 5 0x2ae412085ef02424f0c43082f703921aac45486b50d260bd433a819c80374c0c19f400d800e00342bf8b7a801b1614003c0f700022e840028845000e26dc00684cf105201ac0398864801b00245cc89b701d600045d08003024200140418717003e04dc27c802d014a38a2003d2df17450006001801b056e000400680430012001c2c3803b003e2792006c0010036008c00480eb0b0e04c40068c1113ca0514046805d0862116c06840238002006c0098002803b1324020401382420adc08e40078012003407540018012006c01e800101d6003461140018006006c15b803d0242008c0008c33028a001c99f80830e2e004a000c003010600f400081310039008e2f982b7089a051c04789cd01f9006e0048131007a006c57b800315b20004041801d8ec21bfc8e5401b801204c40a78003011204c4090887d0e121acc83980211555003600093d6800700f498c801f0012000c0ee8151035e04dc0068e290032026404f8158803311bc75c870302190036004815100060774098803d0f0e198c084811f004a161c2f788d7011a025c218858d021e13e2001c0090006007401e8023072600ac86a81371c3e002401e801d0096213a001c009007a008c0158393003a04dc02581450262006c7de800d004a00d40018e490d22029466e400d801204c4011803d072600641a3800c8037002401e8023072603dc00d4035801200f40118393003a04dc0988047006a00942d240238012007409b804b028a04c407b804700d6110426788290ed6163401b8fbd0052198c9eb8108803b00240a28131007a03dc00e91e900d611044149085007200dc0598347001a04ec0bd84370352009a00ec009007a00ac1c9804b028a04c405983471eca00e402780451e26008c00e8f610a860cbc5414023801a15bc011404f801200f40158131068e0e4c05980051d91012e0a08009028a04c40a8804b143a29dc02788fa80970aa40a2803d077600240988145277a0aa40a8803d0056025c2c68fcf0e023e34059862680931dd40464047a64a0024075804903ba00f451e8047012e29142c6856700ea0154025801f11d901260048131141603ac5228145055201d451a80cd0e021ad41008a1e808f10c4046403b801204f201ad3f114c500ae0048086802b00247b2830b1c81004e09384f88023026471440098262002400984f1035e135400a90a909de03dc070880c801300240088fa321f601b2008c009005611ec23b8011008e0302015c015001200e4017805100ad007601780508013002400984f1002a4ec4802812d01ee04aa004c049004e00ac0248009002a091401c939502a600dc86c81e5011a)) (q (ReplayFast.packedGroup 4 0x24998402380122b6a00ec00913bd005e0048c1c8023002456c400f80123092006c0091851002e0048c22800b0024002800d0726000c09b800b0292048c04480171c91002e002800d000e04c4005800302421614480929f1271002e0048132800b0024006800302c20014499800b056e04c44834005801204dc3c3800d02c2001400481370f0e00340b083930006243c70f85bf21aa00ca002c0090002000c097878d005a0014008400d80120074006800f129a00044aa8005000605843c38137005a38a404c8018801f0024000800d003a2554002844109ca0514414800f006e1e1c011401d8262002400681610006048c0038025003a52dc35886ad09921c1c366804108d21134013929f1865009e0269221278100760018ae915ee017c0388ae1009a0072012c03f027d00360068025035e0024000816700060a8c09b80171c51009600680f7001211040008145105205a401b82a3004704dc014400d800a003422081451052139401b8027001f360c7de9120801b0024099800500060224006857f012600244a8893f003100362bf8009000624fc09b8e28800f001c0068003001203ac09883250afe2aec15b8893004a01d2006c16b0046001400689b70012135c0074025801203ac02a933e80470024075800100062c3c09882b9175a) (q (ReplayFast.packedGroup 3 0x2c00280030112002404b859d0b3e09940e893b48013001c006800b0112000c098802b001e161c40a81210012006400a400f826202240a2800f03a6048494f8f710afe1134572400f82620224090801b253e1ac40428090801b002c0018089026204949d9400b800a003c005857f0019003e003800f002200a40128049067a0082008c1410049003e003813100224f5c2c68097004d00060098001001e005c003813100464f5c2c680970b0e0072009c1310006001c0008013005a022c578402d8026008400380130116000a009c003000231240098afa8013002405f402b81ee00c2014c00900b9009e0048c1e804b) (ReplayFast.packedGroup 0 0xbc01e8003000e002c000800502424f042b28112800b007c00240018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29125 : (runProg 6 (evenMask 217) (s29125,get4 s29125 0) p29125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h96 h100 h108 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4322 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),Z5305,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u118 118),(R Z5742 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3060 121),Z7021,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4532,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5402 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R (R Z6342 u16 16) u116 116),Z2207,Z2207⟩,⟨Z3452,Z7273,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z396 1),Z4955,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1372,(R Z5508 u127 127),Z1372,Z1372⟩,⟨(R u108 Z2487 108),Z6766,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3707,(R Z7578 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z684,(R Z5208 u93 93),Z684,Z684⟩,⟨Z1737,(R Z5608 u96 96),Z1737,Z1737⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6871,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4383 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7075 u16 16),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z287,Z4616,Z287,Z287⟩,⟨Z1182,(R Z5424 u93 93),Z1182,Z1182⟩,⟨(R u108 Z2269 108),(R Z6526 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3545,Z7369,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z456 12),(R Z4985 u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1435 84),(R (R Z5527 u93 93) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),(R Z6788 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z7634,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5231 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z5638 u96 96),Z1773,Z1773⟩,⟨(R (R Z2877 u117 117) u127 127),Z6894,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4436 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5348 u96 96) u117 117),Z1044,Z1044⟩,⟨(R u120 Z2070 120),(R Z5846 u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3339,(R Z7143 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R Z4696 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),(R Z5445 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6710 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3593,(R (R Z7446 u16 16) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u12 Z496 12),Z5019,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1563,(R (R Z5555 u93 93) u117 117),Z1563,Z1563⟩,⟨Z2620,Z6821,Z2620,Z2620⟩,⟨Z3833,(R Z7734 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z845 65),(R Z5252 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5667 u100 100),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6939 u16 16),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4248⟩⟩,⟨⟨⟨Z88,(R Z4480 u100 100),Z88,Z88⟩,⟨(R u54 Z1092 54),Z5371,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6022 u116 116),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3388,(R Z7190 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z341 7),Z4927,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1336,Z5475,Z1336,Z1336⟩,⟨Z2420,Z6742,Z2420,Z2420⟩,⟨Z3645,(R (R Z7486 u16 16) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z621 u45 45),(R Z5052 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1692 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z6849,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3882,Z7769,Z3882,Z3882⟩⟩,⟨⟨Z897,(R Z5273 u117 117),Z897,Z897⟩,⟨Z1924,(R (R Z5698 u100 100) u117 117),Z1924,Z1924⟩,⟨Z3018,Z6981,Z3018,Z3018⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4350,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),(R Z5313 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R Z5748 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7046,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5407 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2217 108),(R Z6362 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3458,(R (R Z7297 u16 16) u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z421 65),Z4961,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5512 u93 93) u96 96),Z1379,Z1379⟩,⟨(R u108 Z2497 108),Z6771,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3715,(R Z7591 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z690,Z5212,Z690,Z690⟩,⟨Z1746,(R (R Z5613 u96 96) u117 117),Z1746,Z1746⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6881 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4403 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5334 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2019 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7080 u16 16) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z291,Z4654,Z291,Z291⟩,⟨(R u120 Z1212 120),(R Z5429 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6550 u28 28),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3551,(R (R Z7413 u16 16) u28 28),Z3551,Z3551⟩⟩,⟨⟨Z476,(R (R Z4990 u96 96) u127 127),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5532 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u54 Z2572 54),Z6799,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3795,Z7653,Z3795,Z3795⟩⟩,⟨⟨Z799,(R Z5236 u96 96),Z799,Z799⟩,⟨Z1790,(R (R Z5643 u96 96) u117 117),Z1790,Z1790⟩,⟨(R u120 Z2924 120),(R Z6899 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4456 u96 96) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R Z5353 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2078 u100 100),(R Z5856 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3353,(R Z7150 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R Z4707 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u93 93),(R (R Z5453 u100 100) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6719,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3613,(R Z7453 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z519,(R Z5025 u117 117),Z519,Z519⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R Z5568 u93 93) u117 117),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2634,Z6826,Z2634,Z2634⟩,⟨Z3858,(R (R Z7739 u28 28) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5257 u100 100) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R Z5674 u100 100),Z1830,Z1830⟩,⟨(R u121 Z2953 121),(R Z6949 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5377,Z1114,Z1114⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6054,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3425,(R Z7195 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z363 71),Z4937,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1340,Z5488,Z1340,Z1340⟩,⟨(R u109 Z2429 109),Z6748,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3654,Z7503,Z3654,Z3654⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5194 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u65 Z1700 65),(R (R Z5592 u96 96) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z6854 u116 116),Z2669,Z2669⟩,⟨(R Z3919 u93 93),(R Z7780 u116 116),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩,⟨⟨(R u84 Z903 84),Z5280,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u54 Z1934 54),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3022 57),(R Z6990 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4366 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),Z5317,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z5760 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3116 108),Z7062,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z247,Z4571,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5413 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2222 108),(R Z6410 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4967 u93 93) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1389,Z1389⟩,⟨Z2507,Z6776,Z2507,Z2507⟩,⟨Z3754,(R Z7596 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z699,(R Z5218 u117 117),Z699,Z699⟩,⟨Z1758,(R Z5620 u96 96),Z1758,Z1758⟩,⟨Z2842,(R Z6886 u16 16),Z2842,Z2842⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4415 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5339 u93 93) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2030,Z5805,Z2030,Z2030⟩,⟨Z3317,(R Z7108 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z295,Z4668,Z295,Z295⟩,⟨(R u120 Z1224 120),(R Z5433 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6594 u116 116),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3569,(R Z7427 u16 16),Z3569,Z3569⟩⟩,⟨⟨Z486,(R (R Z5001 u100 100) u127 127),Z486,Z486⟩,⟨(R u126 Z1545 126),(R (R Z5538 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2584 u58 58),(R Z6808 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3806,Z7662,Z3806,Z3806⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5241 u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1808,(R (R (R Z5649 u96 96) u117 117) u127 127),Z1808,Z1808⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6919,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4466 u96 96) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5358 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5864 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4719 u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5460 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z6728,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3618,(R Z7465 u16 16),Z3618,Z3618⟩⟩,⟨⟨(R Z543 u76 76),(R Z5038 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5573 u93 93) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6833,Z2652,Z2652⟩,⟨Z3862,(R Z7743 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z864,Z5262,Z864,Z864⟩,⟨(R Z1842 u44 44),(R (R Z5679 u100 100) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),Z5384,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2164 108),Z6118,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3437,(R Z7217 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z367 71),Z4945,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),Z5494,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨Z3665,Z7513,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5198,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1706,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1706,Z1706⟩,⟨(R (R Z2689 u20 20) u56 56),Z6858,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z4056,Z7800,Z4056,Z4056⟩⟩,⟨⟨Z907,Z5293,Z907,Z907⟩,⟨Z1951,(R Z5713 u117 117),Z1951,Z1951⟩,⟨(R u57 Z3032 57),(R Z6995 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4372 u93 93) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),Z5322,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z5772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R Z7071 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z267,Z4598,Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,(R Z6442 u116 116),Z2226,Z2226⟩,⟨Z3505,(R Z7356 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z440,(R (R Z4975 u93 93) u117 117),Z440,Z440⟩,⟨Z1393,(R (R Z5522 u93 93) u100 100),Z1393,Z1393⟩,⟨(R u57 Z2524 57),(R Z6784 u16 16),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3760,(R Z7603 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z703,(R Z5224 u93 93),Z703,Z703⟩,⟨(R Z1762 u100 100),(R Z5632 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2849 u56 56),Z6890,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4422 u96 96) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5343 u96 96),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R Z5812 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,(R Z7129 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z304 7),Z4685,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5438 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2339 109),(R Z6646 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3575,(R Z7441 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R Z490 u76 76),(R Z5011 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1554,(R Z5545 u93 93),Z1554,Z1554⟩,⟨(R Z2611 u118 118),Z6813,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3823,(R Z7690 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z817 1),(R Z5247 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R (R Z5659 u100 100) u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2941 57),Z6931,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4472 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1083 54),Z5363,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5978,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3382,(R Z7170 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),Z4922,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1325,Z5467,Z1325,Z1325⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3635,(R (R Z7472 u16 16) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),Z5045,(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z571 12) u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1666 1),(R Z5579 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z6842 u28 28),Z2658,Z2658⟩,⟨Z3868,(R Z7753 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z888 u20 20),(R Z5267 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u109 Z1899 109),(R (R Z5692 u100 100) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6973,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4274⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4511 u100 100) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),Z5397,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2175 108),(R Z6162 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3446,(R Z7252 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z386,Z4950,Z386,Z386⟩,⟨(R Z1366 u28 28),(R Z5499 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6759,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3672,(R Z7537 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z679,Z5203,Z679,Z679⟩,⟨Z1726,(R Z5603 u96 96),Z1726,Z1726⟩,⟨(R u54 Z2729 54),Z6864,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4060,Z7822,Z4060,Z4060⟩⟩,⟨⟨Z915,(R Z5299 u117 117),Z915,Z915⟩,⟨Z1961,Z5736,Z1961,Z1961⟩,⟨(R u121 Z3047 121),Z7003,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4315 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4331,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R Z5308 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1975 u118 118),(R Z5743 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3069 u127 127),Z7035,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5403,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z6350,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3454,(R Z7276 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z398 1),Z4956,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1373,Z1373⟩,⟨Z2489,Z6767,Z2489,Z2489⟩,⟨Z3708,(R Z7588 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z686,(R Z5209 u96 96),Z686,Z686⟩,⟨Z1738,(R Z5610 u96 96),Z1738,Z1738⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6872 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4387 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),(R Z5329 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),(R Z5778 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,(R Z7076 u16 16),Z3231,Z3231⟩⟩,⟨⟨Z288,(R Z4619 u127 127),Z288,Z288⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5425 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2271 108),(R Z6538 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3546,Z7380,Z3546,Z3546⟩⟩,⟨⟨Z459,(R Z4986 u96 96),Z459,Z459⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2548 121),(R Z6790 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3789,Z7636,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z722 7),(R Z5233 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R (R Z5639 u96 96) u117 117),Z1787,Z1787⟩,⟨(R u120 Z2912 120),Z6895,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4443 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R Z5350 u96 96),Z1046,Z1046⟩,⟨Z2071,(R Z5848 u117 117),Z2071,Z2071⟩,⟨Z3341,Z7145,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),Z4702,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R Z5448 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6713,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3594,(R (R Z7448 u16 16) u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z499 12),(R Z5020 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1566,(R (R Z5558 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2623,Z6822,Z2623,Z2623⟩,⟨Z3835,(R Z7735 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z847 65),(R Z5253 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R (R Z5668 u100 100) u117 117),Z1824,Z1824⟩,⟨(R u121 Z2949 121),(R Z6940 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5372 u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨Z3390,(R Z7191 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z344 7),Z4931,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1337,Z5476,Z1337,Z1337⟩,⟨(R Z2425 u45 45),Z6743,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z5053 u117 117) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u65 Z1694 65),(R (R Z5587 u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6850,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3883,Z7771,Z3883,Z3883⟩⟩,⟨⟨Z899,Z5275,Z899,Z899⟩,⟨Z1925,(R Z5700 u100 100),Z1925,Z1925⟩,⟨(R u57 Z3019 57),(R Z6982 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z947 84),(R Z5314 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7048,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5408 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2219 108),Z6374,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3488,(R Z7298 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z422 65),(R Z4962 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R (R Z5514 u93 93) u96 96),Z1384,Z1384⟩,⟨(R u108 Z2498 108),Z6772,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3716,(R Z7592 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z691,Z5213,Z691,Z691⟩,⟨Z1755,(R Z5615 u96 96),Z1755,Z1755⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6883 u116 116),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4404 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),(R Z5335 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2021 71),(R Z5801 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7090,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z292,Z4655,Z292,Z292⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5430 u93 93) u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6562 u28 28) u116 116),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3563,(R Z7418 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z483,(R Z4996 u100 100),Z483,Z483⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5535 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u54 Z2573 54),Z6800,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3799,Z7654,Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5237 u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1791,(R Z5645 u96 96),Z1791,Z1791⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6900,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4462 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5354 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,(R Z5858 u117 117),Z2083,Z2083⟩,⟨Z3357,Z7153,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),(R Z4708 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,Z5454,Z1288,Z1288⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6722,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3614,(R (R Z7459 u16 16) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z535,Z5027,Z535,Z535⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5570 u93 93),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2635,(R Z6827 u116 116),Z2635,Z2635⟩,⟨Z3859,(R Z7740 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z5675 u100 100),Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6950,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4497 u100 100) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R Z5378 u117 117),Z1119,Z1119⟩,⟨(R (R Z2160 u44 44) u58 58),Z6058,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3427,(R Z7197 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z364 71),(R Z4938 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5489,Z1341,Z1341⟩,⟨Z2432,(R Z6749 u16 16),Z2432,Z2432⟩,⟨Z3656,Z7505,Z3656,Z3656⟩⟩,⟨⟨Z652,(R Z5195 u96 96),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R Z5593 u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,Z6855,Z2674,Z2674⟩,⟨Z3939,(R Z7789 u116 116),Z3939,Z3939⟩⟩,⟨⟨(R u84 Z904 84),(R Z5281 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,(R (R Z5707 u100 100) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z6992 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4367 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5318,Z958,Z958⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u116 116),(R Z7068 u16 16),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z261,(R Z4576 u117 117),Z261,Z261⟩,⟨(R u71 Z1165 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2223 108),Z6422,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3500,Z7323,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z430 65),(R Z4969 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5519 u93 93) u96 96),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z6780 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z7597,Z3756,Z3756⟩⟩,⟨⟨Z700,(R Z5221 u127 127),Z700,Z700⟩,⟨(R Z1759 u100 100),(R (R Z5621 u96 96) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2843,Z6887,Z2843,Z2843⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4416 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5340 u96 96) u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2041,(R Z5806 u127 127),Z2041,Z2041⟩,⟨Z3318,Z7113,Z3318,Z3318⟩⟩,⟨⟨Z296,Z4674,Z296,Z296⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5434 u96 96),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u109 Z2323 109),(R Z6622 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3570,(R Z7431 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R Z487 u76 76),Z5006,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5540 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,Z6809,Z2596,Z2596⟩,⟨Z3817,(R Z7671 u116 116),Z3817,Z3817⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z5243 u96 96) u117 117),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R Z1813 u100 100),(R (R Z5652 u96 96) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6920,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4467 u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5359 u100 100) u117 117),Z1077,Z1077⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5868 u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3375,Z7164,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),(R Z4730 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5462,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),(R Z6729 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3619,(R (R Z7466 u16 16) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5041 u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5575 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩,⟨Z3863,(R (R Z7746 u28 28) u116 116),Z3863,Z3863⟩⟩,⟨⟨Z882,Z5263,Z882,Z882⟩,⟨Z1871,(R Z5688 u100 100),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6962,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4508 u100 100),Z141,Z141⟩,⟨(R Z1127 u118 118),Z5385,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2166 108),Z6126,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3439,Z7218,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z368 71),Z4946,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R Z5495 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6756,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3666,Z7515,Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5199,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R Z5598 u96 96),Z1712,Z1712⟩,⟨(R (R Z2691 u20 20) u56 56),Z6860,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z4057,(R Z7801 u116 116),Z4057,Z4057⟩⟩,⟨⟨Z908,(R Z5294 u117 117),Z908,Z908⟩,⟨Z1952,Z5715,Z1952,Z1952⟩,⟨(R u57 Z3033 57),(R Z6996 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4374 u93 93) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),(R Z5323 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),(R Z5773 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),(R (R Z7072 u16 16) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z268,Z4602,Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z5420 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z6446,Z2230,Z2230⟩,⟨Z3506,Z7363,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z443 12),(R Z4977 u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1422 84),(R (R Z5523 u93 93) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2535 121),(R Z6785 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,Z7612,Z3762,Z3762⟩⟩,⟨⟨Z704,(R Z5225 u93 93),Z704,Z704⟩,⟨Z1763,(R Z5633 u96 96),Z1763,Z1763⟩,⟨(R Z2850 u56 56),(R Z6891 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4431 u96 96),Z35,Z35⟩,⟨Z1032,(R Z5345 u96 96),Z1032,Z1032⟩,⟨Z2058,Z5838,Z2058,Z2058⟩,⟨Z3326,(R Z7130 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z306 7),Z4688,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1244 57),(R (R Z5439 u96 96) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6650,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3579,(R (R Z7442 u16 16) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z491,Z5015,Z491,Z491⟩,⟨Z1557,(R (R Z5547 u93 93) u117 117),Z1557,Z1557⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6816 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3824,(R Z7703 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z823 1),(R Z5248 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5661 u100 100),Z1817,Z1817⟩,⟨(R u57 Z2945 57),(R Z6934 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1086 54),Z5364,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2123 121),(R Z5990 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z7173 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R Z4924 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1326,Z5468,Z1326,Z1326⟩,⟨Z2407,(R Z6738 u28 28),Z2407,Z2407⟩,⟨Z3641,(R (R Z7477 u16 16) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R Z5046 u127 127),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1668 1),(R (R Z5580 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩,⟨Z3875,(R Z7754 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u84 Z891 84),Z5270,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u109 Z1902 109),(R (R Z5694 u100 100) u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6975,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4275⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4518,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),Z5398,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),(R Z6194 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3447,(R (R Z7255 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z387,(R Z4951 u127 127),Z387,Z387⟩,⟨Z1368,(R Z5502 u127 127),Z1368,Z1368⟩,⟨(R u108 Z2481 108),Z6761,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3689,Z7541,Z3689,Z3689⟩⟩,⟨⟨Z680,(R Z5204 u117 117),Z680,Z680⟩,⟨Z1729,(R (R Z5604 u96 96) u117 117),Z1729,Z1729⟩,⟨Z2735,Z6866,Z2735,Z2735⟩,⟨(R Z4067 u93 93),Z7824,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z7007 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4334,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R (R Z5309 u117 117) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1976 u118 118),Z5745,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3071,(R Z7043 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5404 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u44 44),Z6354,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3455,(R Z7285 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z415 65),Z4959,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R Z5510 u93 93) u96 96),Z1375,Z1375⟩,⟨(R u108 Z2491 108),Z6768,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3710,(R Z7589 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z687,(R Z5210 u100 100),Z687,Z687⟩,⟨Z1743,(R Z5611 u96 96),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6875,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4396 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1007 84),(R Z5330 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2016 71),(R Z5782 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7077 u16 16),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z289,Z4650,Z289,Z289⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5426 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2274 108),(R Z6542 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3547,Z7396,Z3547,Z3547⟩⟩,⟨⟨Z472,(R (R Z4987 u96 96) u117 117),Z472,Z472⟩,⟨Z1461,(R (R Z5530 u93 93) u100 100),Z1461,Z1461⟩,⟨(R Z2556 u117 117),(R (R Z6791 u16 16) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3792,(R Z7641 u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5234 u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5641 u96 96),Z1788,Z1788⟩,⟨(R u120 Z2913 120),Z6896,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4448 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5351 u96 96) u127 127),Z1049,Z1049⟩,⟨(R u120 Z2072 120),(R (R Z5849 u117 117) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5450 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6714,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3595,(R (R Z7450 u16 16) u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u12 Z500 12),Z5023,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5566 u93 93),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2626,Z6823,Z2626,Z2626⟩,⟨Z3840,(R Z7736 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5254 u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5670 u100 100),Z1825,Z1825⟩,⟨(R u121 Z2951 121),(R Z6943 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4490 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5375,Z1103,Z1103⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨Z3422,(R (R Z7192 u16 16) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R Z4933 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1338,(R Z5477 u117 117),Z1338,Z1338⟩,⟨(R Z2427 u45 45),Z6745,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3649,Z7492,Z3649,Z3649⟩⟩,⟨⟨(R Z625 u45 45),(R Z5056 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1695 65),(R (R Z5588 u96 96) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z6851,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3885,(R Z7774 u116 116),Z3885,Z3885⟩⟩,⟨⟨(R u84 Z901 84),(R Z5276 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R (R Z5701 u100 100) u127 127),Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z6983,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z948 84),(R Z5315 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1986 7),(R Z5752 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7051 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4555,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5410,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2220 108),(R Z6394 u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3489,(R Z7300 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z424 65),(R Z4965 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z5515 u93 93) u96 96),Z1387,Z1387⟩,⟨(R u108 Z2499 108),Z6773,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3718,(R Z7594 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z692,Z5216,Z692,Z692⟩,⟨Z1756,(R (R Z5616 u96 96) u127 127),Z1756,Z1756⟩,⟨Z2825,Z6884,Z2825,Z2825⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4407 u93 93) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z5336 u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2022 71),Z5802,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z293,(R Z4659 u117 117),Z293,Z293⟩,⟨(R u84 Z1220 84),(R (R Z5431 u96 96) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6566 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3564,(R Z7420 u16 16),Z3564,Z3564⟩⟩,⟨⟨Z484,(R Z4997 u100 100),Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5536 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z6803,Z2576,Z2576⟩,⟨Z3800,(R Z7658 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5238 u96 96),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1803,(R (R Z5646 u96 96) u127 127),Z1803,Z1803⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6902 u16 16),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4463 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5356 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7155,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z326 71),(R Z4715 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5458,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6724,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3615,(R Z7461 u16 16),Z3615,Z3615⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5036,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5571 u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2637,Z6830,Z2637,Z2637⟩,⟨Z3860,(R Z7741 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),Z5259,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R Z5676 u100 100) u117 117),Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z6952,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4498 u100 100) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),Z5380,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6094 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3433,(R Z7199 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z365 71),(R Z4939 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R Z5490 u117 117),Z1358,Z1358⟩,⟨(R u109 Z2438 109),Z6752,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3661,(R Z7510 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z657,(R Z5196 u100 100),Z657,Z657⟩,⟨(R u65 Z1703 65),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z6856,Z2680,Z2680⟩,⟨Z3966,(R Z7794 u116 116),Z3966,Z3966⟩⟩,⟨⟨(R u84 Z905 84),Z5283,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u54 Z1940 54),Z5711,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3030 57),(R Z6993 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4368 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,Z5320,Z961,Z961⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R Z7069 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z262,Z4584,Z262,Z262⟩,⟨(R u71 Z1167 71),(R Z5417 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2224 108),Z6426,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3501,Z7329,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z431 65),(R Z4972 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z6781 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,Z7598,Z3758,Z3758⟩⟩,⟨⟨Z701,(R (R Z5222 u93 93) u96 96),Z701,Z701⟩,⟨(R Z1760 u100 100),(R Z5623 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2847 u56 56),Z6888,(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4419 u93 93) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5341 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2052,(R Z5807 u117 117),Z2052,Z2052⟩,⟨Z3319,Z7123,Z3319,Z3319⟩⟩,⟨⟨Z298,Z4675,Z298,Z298⟩,⟨Z1235,(R Z5436 u96 96),Z1235,Z1235⟩,⟨(R u109 Z2332 109),Z6634,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3572,(R Z7435 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R Z488 u76 76),(R Z5008 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z5541 u93 93) u127 127),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6811,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3818,(R Z7676 u116 116),Z3818,Z3818⟩⟩,⟨⟨Z811,(R Z5245 u96 96),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z5657 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4468 u96 96) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5361 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R Z7165 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4732 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1319,(R Z5463 u127 127),Z1319,Z1319⟩,⟨(R u126 Z2393 126),Z6731,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,(R Z7469 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R u12 Z548 12),Z5042,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1659,(R (R Z5576 u93 93) u127 127),Z1659,Z1659⟩,⟨Z2656,(R Z6840 u28 28),Z2656,Z2656⟩,⟨Z3864,(R Z7749 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R Z885 u20 20),(R Z5264 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1893 u45 45),(R (R Z5689 u100 100) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2963 121),Z6968,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4509 u100 100) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1128 u118 118),(R Z5386 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,(R Z6130 u28 28),Z2171,Z2171⟩,⟨Z3443,(R Z7248 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z369 71),Z4947,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),Z5497,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6757,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3668,(R Z7520 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5201,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,(R Z5599 u96 96),Z1723,Z1723⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6861 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z4058,Z7809,Z4058,Z4058⟩⟩,⟨⟨Z909,(R Z5297 u127 127),Z909,Z909⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u57 Z3034 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4376 u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z5326 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),Z5774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3206 126),(R Z7073 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z269,Z4603,Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5421 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,Z6450,Z2233,Z2233⟩,⟨Z3519,Z7364,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z452 12),(R Z4981 u96 96),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1424,(R (R Z5525 u93 93) u100 100),Z1424,Z1424⟩,⟨(R u121 Z2541 121),(R Z6786 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,Z7622,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z716 7),(R Z5228 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),(R (R Z5634 u96 96) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2857 120),Z6892,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4434 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5346 u96 96),Z1038,Z1038⟩,⟨(R u120 Z2059 120),Z5841,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3333,(R Z7132 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z315 7),(R Z4691 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5441 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6682 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3589,(R (R Z7444 u16 16) u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z492 u76 76),Z5016,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1560,(R (R Z5550 u93 93) u127 127),Z1560,Z1560⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,⟨Z3825,Z7707,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z840 65),(R Z5249 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5662 u100 100) u127 127),Z1819,Z1819⟩,⟨(R u57 Z2946 57),(R (R Z6936 u16 16) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4476 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5367,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z7179,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R Z4925 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1328,(R Z5469 u117 117),Z1328,Z1328⟩,⟨Z2409,Z6740,Z2409,Z2409⟩,⟨Z3642,(R Z7480 u16 16),Z3642,Z3642⟩⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3880,(R (R Z7761 u28 28) u116 116),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z892 84),Z5271,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u109 Z1908 109),(R Z5696 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6979,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4276⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4530,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1137 7),(R Z5399 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z6226 u116 116),Z2187,Z2187⟩,⟨Z3449,Z7262,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z389 1),(R Z4953 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R Z5504 u117 117),Z1369,Z1369⟩,⟨(R u108 Z2485 108),(R Z6762 u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3691,(R Z7568 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z681,Z5206,Z681,Z681⟩,⟨Z1734,(R Z5606 u96 96),Z1734,Z1734⟩,⟨(R Z2745 u61 61),(R Z6867 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4068 u93 93),(R Z7825 u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z932,(R Z5302 u127 127),Z932,Z932⟩,⟨(R Z1971 u118 118),(R Z5739 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3058 121),Z7008,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4319 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4347,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5312 u127 127),Z943,Z943⟩,⟨Z1977,(R Z5746 u127 127),Z1977,Z1977⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7044,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4547,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5406,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨Z3456,(R Z7295 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),Z4960,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5511 u93 93) u96 96),Z1376,Z1376⟩,⟨(R u108 Z2493 108),Z6770,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z689,Z5211,Z689,Z689⟩,⟨Z1744,(R Z5612 u96 96),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6876 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4399 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),(R Z5333 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),(R Z5784 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7079 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z290,Z4652,Z290,Z290⟩,⟨(R u84 Z1209 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2280 108),(R Z6546 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3550,(R (R Z7409 u16 16) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z473,(R Z4989 u96 96),Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z6797,Z2560,Z2560⟩,⟨Z3794,(R Z7645 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5235 u96 96) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,(R (R Z5642 u96 96) u127 127),Z1789,Z1789⟩,⟨(R u120 Z2914 120),Z6898,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4455 u96 96) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u93 93),(R Z5352 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2076 120),(R Z5853 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3352,Z7147,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5452 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6715,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3596,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z503 12),Z5024,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5567 u93 93),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2632,Z6824,Z2632,Z2632⟩,⟨Z3854,(R Z7738 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),(R Z5256 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R (R Z5671 u100 100) u127 127),Z1828,Z1828⟩,⟨(R u121 Z2952 121),(R (R Z6944 u16 16) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5376,Z1104,Z1104⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6046,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3424,(R Z7193 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z362 71),Z4935,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1339,(R Z5480 u127 127),Z1339,Z1339⟩,⟨(R u109 Z2428 109),(R Z6746 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3651,(R Z7502 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u109 Z632 109),Z5193,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1698 65),(R (R Z5589 u96 96) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6853,Z2668,Z2668⟩,⟨Z3886,Z7777,Z3886,Z3886⟩⟩,⟨⟨(R u84 Z902 84),Z5279,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,(R (R Z5703 u100 100) u117 117),Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z6985,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4364,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),Z5316,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),Z5756,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3107 108),(R Z7053 u16 16),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5411 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2221 108),Z6398,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3491,(R Z7301 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4966 u93 93) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5516 u93 93) u96 96),Z1388,Z1388⟩,⟨Z2504,Z6774,Z2504,Z2504⟩,⟨Z3719,(R (R Z7595 u28 28) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z693,Z5217,Z693,Z693⟩,⟨Z1757,(R Z5619 u96 96),Z1757,Z1757⟩,⟨Z2836,Z6885,Z2836,Z2836⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4414 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5338 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5803 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7102,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z294,Z4666,Z294,Z294⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5432 u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6574,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3566,(R (R Z7421 u16 16) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z485,(R (R Z4998 u100 100) u117 117),Z485,Z485⟩,⟨(R u126 Z1544 126),(R Z5537 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2579 54),Z6806,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3805,Z7659,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R Z5240 u96 96),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1805,(R (R Z5648 u96 96) u117 117),Z1805,Z1805⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6916,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4464 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5357 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2097 57),(R Z5862 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,(R Z7156 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z328 71),(R Z4716 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5459,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6725,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3616,(R Z7463 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5037,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5572 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6832,Z2651,Z2651⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z859,Z5261,Z859,Z859⟩,⟨Z1837,(R Z5678 u100 100),Z1837,Z1837⟩,⟨(R u121 Z2957 121),(R Z6957 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4499 u100 100) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5381 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6114,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3434,(R (R Z7200 u16 16) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z366 71),Z4942,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1360,(R Z5493 u127 127),Z1360,Z1360⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6754 u28 28),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3663,(R Z7512 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5197,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5596 u96 96) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6857,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z4055,Z7798,Z4055,Z4055⟩⟩,⟨⟨(R u84 Z906 84),Z5292,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1946 u46 46),Z5712,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3031 57),(R Z6994 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4371 u93 93) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z5321,Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z5770 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),(R Z7070 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z265,Z4594,Z265,Z265⟩,⟨(R u71 Z1169 71),(R (R Z5418 u93 93) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2225 108),Z6430,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3503,(R Z7353 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z436,(R Z4973 u93 93),Z436,Z436⟩,⟨Z1392,(R (R Z5521 u93 93) u100 100),Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R (R Z6783 u16 16) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,Z7599,Z3759,Z3759⟩⟩,⟨⟨Z702,(R (R Z5223 u93 93) u100 100),Z702,Z702⟩,⟨(R Z1761 u100 100),(R (R Z5624 u96 96) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2848 u56 56),Z6889,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4420 u93 93) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5342 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2053 u56 56),(R Z5810 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3321,(R Z7128 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z303 7),Z4676,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1239 57),(R Z5437 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2336 109),Z6642,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3574,(R Z7437 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R Z489 u76 76),Z5010,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,(R Z5544 u93 93),Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u118 118),Z6812,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3821,(R Z7688 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5246 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z5658 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2940 57),Z6925,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4470 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5362 u100 100) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z5958,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z7166,Z3380,Z3380⟩⟩,⟨⟨Z334,Z4921,Z334,Z334⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨(R u126 Z2394 126),(R Z6733 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3633,(R Z7471 u16 16),Z3633,Z3633⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R Z5043 u117 117),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,(R Z6841 u28 28),Z2657,Z2657⟩,⟨Z3866,(R (R Z7752 u28 28) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R Z887 u20 20),Z5266,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1897 u45 45),(R Z5691 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6972 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4272⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4510 u100 100) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1129,(R Z5389 u127 127),Z1129,Z1129⟩,⟨(R u108 Z2173 108),Z6138,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3445,(R Z7250 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z370 71),(R Z4948 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R Z5498 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6758,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3670,(R Z7522 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5202,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1724,(R Z5602 u96 96),Z1724,Z1724⟩,⟨(R u54 Z2723 54),Z6863,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4059,(R Z7810 u116 116),Z4059,Z4059⟩⟩,⟨⟨Z910,Z5298,Z910,Z910⟩,⟨Z1957,(R Z5734 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7002,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4379 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),(R (R Z5327 u93 93) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2010 71),(R Z5775 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3209 126),(R Z7074 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z270,Z4614,Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z5422 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2241,(R Z6486 u116 116),Z2241,Z2241⟩,⟨Z3524,Z7367,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z453 12),(R Z4982 u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1429 84),(R (R Z5526 u93 93) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),(R Z6787 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3764,(R Z7633 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z719 7),(R Z5229 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z5637 u96 96) u127 127),Z1765,Z1765⟩,⟨(R u120 Z2858 120),Z6893,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4435 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,(R Z5347 u96 96),Z1041,Z1041⟩,⟨(R u120 Z2064 120),(R Z5842 u127 127),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3337,(R (R Z7135 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z316 7),(R Z4695 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),(R Z5444 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6702 u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3591,(R (R Z7445 u16 16) u28 28),Z3591,Z3591⟩⟩,⟨⟨Z493,(R Z5017 u117 117),Z493,Z493⟩,⟨Z1562,(R Z5552 u93 93),Z1562,Z1562⟩,⟨Z2619,Z6820,Z2619,Z2619⟩,⟨Z3830,(R Z7733 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z843 65),(R Z5251 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5666 u100 100),Z1821,Z1821⟩,⟨(R u57 Z2947 57),(R Z6937 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4478 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1089 54),(R Z5369 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6002,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3386,Z7185,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),Z4926,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1331,(R Z5472 u127 127),Z1331,Z1331⟩,⟨Z2411,Z6741,Z2411,Z2411⟩,⟨Z3644,(R (R Z7481 u16 16) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z620,(R Z5050 u127 127),Z620,Z620⟩,⟨(R u65 Z1689 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6848,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3881,(R (R Z7768 u28 28) u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z894 84),Z5272,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1920 u117 117),(R (R Z5697 u100 100) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4278⟩⟩,⟨⟨⟨Z194,Z4531,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5401,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,(R Z6318 u16 16),Z2189,Z2189⟩,⟨Z3451,(R Z7263 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z392 1),(R Z4954 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5505 u117 117) u127 127),Z1370,Z1370⟩,⟨(R u108 Z2486 108),(R Z6764 u16 16),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3696,Z7569,Z3696,Z3696⟩⟩,⟨⟨Z683,(R Z5207 u127 127),Z683,Z683⟩,⟨Z1735,(R (R Z5607 u96 96) u127 127),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6868,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4071 u96 96),(R Z7830 u116 116),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨(R Z938 u20 20),(R Z5303 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1973 u118 118),Z5741,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3059 121),Z7019,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4320 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29125 ok29125)
