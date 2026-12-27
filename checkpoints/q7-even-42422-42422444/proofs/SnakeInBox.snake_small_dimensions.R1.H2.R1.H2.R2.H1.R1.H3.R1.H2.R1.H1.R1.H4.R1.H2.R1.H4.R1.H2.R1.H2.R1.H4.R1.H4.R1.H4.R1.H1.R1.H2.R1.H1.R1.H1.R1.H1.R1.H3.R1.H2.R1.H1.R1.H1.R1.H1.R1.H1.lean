import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s15111 : Store4 := (node (node (node (node (node (lf 155653) (lf 65425170161687) (lf 132506990739664) (lf 1130494775330652172)) (node (lf 14026940557) (lf 5436383241) (lf 3227927) (lf 1130514568150859812)) (node (lf 14966841503) (lf 14295916691) (lf 3391869) (lf 1044942874816839688)) (node (lf 95669055742114) (lf 123160269340830) (lf 136351522422836) (lf 95669055742114))) (node (node (lf 9463472261) (lf 1414163271698956314) (lf 2007253) (lf 137998641790996)) (node (lf 14295408773) (lf 44535388921925) (lf 3309873) (lf 1130511270018580522)) (node (lf 3557105701) (lf 48934106488855) (lf 136349911810076) (lf 972886377069330454)) (node (lf 1062944631225090188) (lf 2916420) (lf 131955623329876) (lf 1062944631225090188))) (node (node (lf 9887652997286160605188) (lf 13624713411) (lf 136905708437720) (lf 138002668584982)) (node (lf 1769608) (lf 7449731143) (lf 3318163) (lf 1130514569895690302)) (node (lf 10846928735012546469922) (lf 66526963769431) (lf 98967589650476) (lf 7969885260326791331908)) (node (lf 12819226791) (lf 199018785882154) (lf 136353133035596) (lf 12819226791))) (node (node (lf 1695889) (lf 116561454579844) (lf 3514795) (lf 1130534358689366042)) (node (lf 120956816408716) (lf 62128917192781) (lf 3408241) (lf 1130525565817438282)) (node (lf 26940786647049) (lf 1117015867454570708) (lf 116560312827956) (lf 26940786647049)) (node (lf 12282388643) (lf 7449960527) (lf 137997836353544) (lf 12282388643)))) (node (node (node (lf 1204357) (lf 135252212596902) (lf 2007219) (lf 1130512367516958732)) (node (lf 1812127763) (lf 1477229060987322376) (lf 3244321) (lf 1130496976098770982)) (node (lf 1297089471455674384) (lf 46734814781461) (lf 3506557) (lf 7969930263337716285448)) (node (lf 1417261) (lf 1843297) (lf 1490998) (lf 1417261))) (node (node (lf 10000375941) (lf 4094074925) (lf 8121147479) (lf 1130517865612050452)) (node (lf 117110136348821) (lf 8707854109071898132620) (lf 3547567) (lf 1130522265135022122)) (node (lf 99517145063587) (lf 122610110881991) (lf 131951865233436) (lf 1044957170347261988)) (node (lf 3288719399) (lf 7986864167) (lf 136353804124246) (lf 3288719399))) (node (node (lf 95118293049477) (lf 14161633475) (lf 2056429) (lf 137999044313114)) (node (lf 221203) (lf 14966989007) (lf 3391845) (lf 138004280098878)) (node (lf 95668787273890) (lf 8120901717) (lf 116559775957036) (lf 1044953873959813188)) (node (lf 62125695672361) (lf 9224444022773874507946) (lf 123159664394326) (lf 62125695672361))) (node (node (lf 113261375897744) (lf 117661570228418) (lf 3260681) (lf 16844718112)) (node (lf 2214846491) (lf 132506252353741) (lf 3391859) (lf 138004280361054)) (node (lf 128104447402149) (lf 190221820510234) (lf 136351522422836) (lf 128104447402149)) (node (lf 4094074901) (lf 1080995317913600174) (lf 137997836484616) (lf 4094074901)))) (node (node (node (lf 1597587) (lf 8120623157) (lf 2023603) (lf 1130525561656688652)) (node (lf 46732801187861) (lf 7181295691) (lf 3227943) (lf 1130512369261789222)) (node (lf 11208532131) (lf 121510330671253) (lf 94568469331996) (lf 972868784883023894)) (node (lf 33538124898341) (lf 123710025179345) (lf 136351656640566) (lf 33538124898341))) (node (node (lf 13221798021) (lf 12819284142) (lf 7986667575) (lf 137999715434518)) (node (lf 1252047977422446610) (lf 5436465227) (lf 3178833) (lf 138001460478000)) (node (lf 810742502202319010) (lf 1108004270019068102) (lf 112161460944936) (lf 7969849215037097885734)) (node (lf 4228243499) (lf 196820500791334) (lf 131957099724906) (lf 4228243499))) (node (node (lf 774704907479523460) (lf 630853) (lf 3187075) (lf 137999044444186)) (node (lf 1286173) (lf 16040714443) (lf 3359079) (lf 1130525565414785092)) (node (lf 1384489) (lf 14564384981) (lf 131952938975276) (lf 1071984267951456326)) (node (lf 11216124826914795094032) (lf 16175177933) (lf 9150666047623862812768) (lf 11216124826914795094032))) (node (node (lf 3288473613) (lf 117661570228418) (lf 3244301) (lf 138002668584992)) (node (lf 2080595991) (lf 1080987069898670224) (lf 3408249) (lf 7231871349203642138632)) (node (lf 127554691580068) (lf 14832804045) (lf 9150539922645040398388) (lf 127554691580068)) (node (lf 1098977826827436180) (lf 62129856716849) (lf 1130522262853320712) (lf 1098977826827436180)))) (node (node (node (lf 1409359877) (lf 4228358171) (lf 1859763) (lf 137998641659924)) (node (lf 117110136283283) (lf 128656686547147) (lf 3178801) (lf 1130525563401519142)) (node (lf 15235113123) (lf 9003002017000365523092) (lf 112160655638556) (lf 972881979022753814)) (node (lf 95119232770189) (lf 123709958062288) (lf 136353133035596) (lf 95119232770189))) (node (node (lf 11342520453) (lf 105015575691422) (lf 2039929) (lf 138001460477974)) (node (lf 1212552) (lf 5302214727) (lf 3490133) (lf 138003608223792)) (node (lf 810742502202318980) (lf 53332287348821) (lf 1376296) (lf 7969885243834116915238)) (node (lf 7449600047) (lf 16644907176) (lf 2031736) (lf 7449600047))) (node (node (lf 385055) (lf 117111747289283) (lf 3293443) (lf 1130514567479771162)) (node (lf 18143888187405) (lf 8781650092566125297862) (lf 3391851) (lf 1130525565549002822)) (node (lf 3288670247) (lf 136904298930389) (lf 117659287601196) (lf 1071984269159415896)) (node (lf 3691405331) (lf 1957999) (lf 1130480481410842632) (lf 3691405331))) (node (node (lf 3288604689) (lf 5973352519) (lf 3244303) (lf 1130496975964553252)) (node (lf 6375596055) (lf 696403) (lf 3506553) (lf 127552476020744)) (node (lf 3154485291) (lf 53332690001951) (lf 117659824472116) (lf 3154485291)) (node (lf 4228309015) (lf 132507192074449) (lf 137998104707084) (lf 4228309015))))) (node (node (node (node (lf 286725) (lf 104465887019174) (lf 974931) (lf 1130496974353940492)) (node (lf 14026940553) (lf 5973254153) (lf 3277079) (lf 1130517866685792292)) (node (lf 1297054836638056464) (lf 14430134467) (lf 3416479) (lf 7674737322161552801800)) (node (lf 128654538801323) (lf 123160269275294) (lf 112162400469046) (lf 128654538801323))) (node (node (lf 10000343173) (lf 499765) (lf 2007221) (lf 1130507970007253012)) (node (lf 14295670933) (lf 114912724082885) (lf 3178809) (lf 1130512369530224682)) (node (lf 3557138469) (lf 52232641372183) (lf 1277980) (lf 130857453862934)) (node (lf 129753983254668) (lf 2916388) (lf 136353669906516) (lf 129753983254668))) (node (node (lf 9887797112474236461060) (lf 13624729795) (lf 136905574121688) (lf 138003608223766)) (node (lf 14496727176) (lf 7449862223) (lf 3408225) (lf 1130517868430622782)) (node (lf 100616656707747) (lf 8120901719) (lf 98967589650476) (lf 1044943978355015748)) (node (lf 16040452263) (lf 9224444023324234498250) (lf 128657088397396) (lf 16040452263))) (node (node (lf 1433759) (lf 116561924366468) (lf 3178761) (lf 137999715434528)) (node (lf 990878240020267148) (lf 7584096337) (lf 3457393) (lf 1130534361910591562)) (node (lf 2751766537) (lf 6376022043) (lf 117659824472116) (lf 2751766537)) (node (lf 12282388627) (lf 132507192090799) (lf 1130493675550572552) (lf 12282388627)))) (node (node (node (lf 1335429) (lf 135252682399910) (lf 2056439) (lf 1130514566540247052)) (node (lf 10403094675) (lf 1477229061658411016) (lf 3277089) (lf 137999849750566)) (node (lf 1335331) (lf 1531272257522516036) (lf 3539325) (lf 1044949471886704648)) (node (lf 26941055131685) (lf 1585320401457315920) (lf 116560447045686) (lf 26941055131685))) (node (node (lf 11074117765) (lf 4094074909) (lf 8121147447) (lf 1130534358286712852)) (node (lf 117110136283269) (lf 8707854107422429315212) (lf 3408201) (lf 1130525563669954602)) (node (lf 99517413531813) (lf 9076798002144061571270) (lf 94569274638376) (lf 882796790993518630)) (node (lf 4228259887) (lf 7449665575) (lf 1753174) (lf 4228259887))) (node (node (lf 112710479093893) (lf 8338874188302428700867) (lf 2056413) (lf 1130493676758532122)) (node (lf 10604478619) (lf 16040730831) (lf 3424613) (lf 1130534361105285182)) (node (lf 100066833784994) (lf 8120967257) (lf 117659287601196) (lf 7969930297422576746566)) (node (lf 11215841098488869093392) (lf 16175177963) (lf 9150639020528540401750) (lf 11215841098488869093392))) (node (node (lf 1187857) (lf 13826056386) (lf 3293449) (lf 138001460477984)) (node (lf 2214846487) (lf 1080987069898670284) (lf 3506547) (lf 1130534363252768862)) (node (lf 128104447402121) (lf 15101305045) (lf 1474612) (lf 128104447402121)) (node (lf 3557072917) (lf 131957436039342) (lf 1130507969201946632) (lf 3557072917)))) (node (node (node (lf 1597603) (lf 8120623145) (lf 2056403) (lf 1130534357749841932)) (node (lf 12147925139) (lf 129206375243971) (lf 3260711) (lf 1130514568285077542)) (node (lf 11476967587) (lf 9003002018649834406084) (lf 8633850931400998748188) (lf 999890383049900054)) (node (lf 24741897609229) (lf 1013431976714764496) (lf 116561923440716) (lf 24741897609229))) (node (node (lf 7231862348606289805445) (lf 12819284126) (lf 16712130775) (lf 137999849668630)) (node (lf 1252047979033116695) (lf 5436465223) (lf 3375445) (lf 138001997414448)) (node (lf 774711505958748292) (lf 1108007568621101254) (lf 116559507521576) (lf 8191210143922015158310)) (node (lf 7449468971) (lf 136905372803241) (lf 1917034) (lf 7449468971))) (node (node (lf 918820095555379332) (lf 696389) (lf 3195139) (lf 1130507970409906202)) (node (lf 18143888236565) (lf 14966972615) (lf 3408231) (lf 1130534361507938372)) (node (lf 26940786663461) (lf 136904298930391) (lf 136350985551916) (lf 1044953874765119568)) (node (lf 1466419) (lf 16175177901) (lf 136354475212896) (lf 1466419))) (node (node (lf 2214731785) (lf 5436399685) (lf 3260685) (lf 138003608223776)) (node (lf 4228112411) (lf 1080987069898653840) (lf 3424633) (lf 1044926382142177288)) (node (lf 127554691580040) (lf 14832803997) (lf 116560312827956) (lf 127554691580040)) (node (lf 134152566636692) (lf 202317723713616) (lf 1130525561388253192) (lf 134152566636692)))) (node (node (node (lf 2483101701) (lf 4228276251) (lf 1728691) (lf 1130493676355878932)) (node (lf 12147990677) (lf 128656552321218) (lf 3211569) (lf 1130534359494672422)) (node (lf 8338730055520019054755) (lf 9003002018649834291348) (lf 116558702215196) (lf 999903577189629974)) (node (lf 95119165653132) (lf 123709823844560) (lf 1671244) (lf 95119165653132))) (node (node (lf 11342585993) (lf 1597507) (lf 206716307161176) (lf 138001863180310)) (node (lf 14496727176) (lf 6375989323) (lf 3408215) (lf 138004682096688)) (node (lf 1368103) (lf 5973401685) (lf 116559507521576) (lf 7674737351848366751806)) (node (lf 11745452199) (lf 61030076604459) (lf 9150548943038434689100) (lf 11745452199))) (node (node (lf 1216014783430770704) (lf 117111747289221) (lf 3318163) (lf 1130517866014703642)) (node (lf 86322065875085) (lf 1712209) (lf 3441003) (lf 1130534361642156102)) (node (lf 26940786663433) (lf 15101272277) (lf 136350985551916) (lf 1071984269562069086)) (node (lf 12282405043) (lf 7584211051) (lf 1130484879457419272) (lf 12282405043))) (node (node (lf 5436088337) (lf 5436399625) (lf 3260687) (lf 137999715532836)) (node (lf 6375858207) (lf 712787) (lf 3187075) (lf 7305793433487435923464)) (node (lf 7181017131) (lf 123710025162959) (lf 9150593965840568942644) (lf 7181017131)) (node (lf 3691307031) (lf 132507057856721) (lf 1130488178260787212) (lf 3691307031))))) (node (node (node (node (lf 286739) (lf 1107989974220161190) (lf 203417570656306) (lf 137998104920076)) (node (lf 1204243) (lf 5973352457) (lf 3293463) (lf 1130525563267301412)) (node (lf 10625756950164884652048) (lf 14430134419) (lf 3441021) (lf 7969885227341442498568)) (node (lf 128654404575394) (lf 1008928926440472734) (lf 116560447045686) (lf 128654404575394))) (node (node (lf 11074084997) (lf 499757) (lf 2023543) (lf 1130512368053829652)) (node (lf 99516339626117) (lf 114912724082829) (lf 3391803) (lf 1130514568553513002)) (node (lf 88253503491431971867082756) (lf 103367511432038939215151174) (lf 9150503880653881835548) (lf 972867685371478052)) (node (lf 1433647) (lf 23891312676) (lf 1736788) (lf 1433647))) (node (node (lf 9887797121270329483268) (lf 14161600707) (lf 2056427) (lf 16846225430)) (node (lf 237595) (lf 14027448523) (lf 3514795) (lf 1130522266477199422)) (node (lf 100617059377319) (lf 6510288981) (lf 100067101294636) (lf 7969930296323065118788)) (node (lf 16040583343) (lf 9224444023324234498218) (lf 131955623329876) (lf 16040583343))) (node (node (lf 1695903) (lf 1630279) (lf 3211529) (lf 137999849668640)) (node (lf 120956816359564) (lf 6510223377) (lf 3482023) (lf 1130525566220091472)) (node (lf 3288670217) (lf 6375956507) (lf 123157382692916) (lf 3288670217)) (node (lf 3557187621) (lf 131957436268750) (lf 1130494775062216712) (lf 3557187621)))) (node (node (node (lf 1597573) (lf 1107989974220161190) (lf 2023651) (lf 1130517865075179532)) (node (lf 14161240211) (lf 1663051) (lf 3309861) (lf 1130507971215212582)) (node (lf 2617548835) (lf 1531272257522515988) (lf 3383707) (lf 1044957169273520148)) (node (lf 33538393350187) (lf 1585320401054597152) (lf 117659958689846) (lf 33538393350187))) (node (node (lf 11074183301) (lf 4094009373) (lf 974935) (lf 137999044263958)) (node (lf 7822230220957683957892) (lf 8707854109071898083468) (lf 3457353) (lf 138004279935018)) (node (lf 95119098552453) (lf 999917878962176198) (lf 98967321215016) (lf 127554489286694)) (node (lf 7449485359) (lf 196820501119046) (lf 136354475212896) (lf 7449485359))) (node (node (lf 112711552835717) (lf 1613893) (lf 1941725) (lf 1130494776270176282)) (node (lf 10470252690) (lf 13893198023) (lf 3457381) (lf 1130512371275055172)) (node (lf 100067236446375) (lf 123709622509781) (lf 123156845821996) (lf 1044949476047454278)) (node (lf 91882494582086001678942224) (lf 15906726093) (lf 131955757547606) (lf 91882494582086001678942224))) (node (node (lf 1140957193) (lf 14362927298) (lf 3178765) (lf 138001997414432)) (node (lf 4228128799) (lf 1008921229322190992) (lf 3252619) (lf 138004683096174)) (node (lf 128104447385737) (lf 15101305037) (lf 8855355988668131672116) (lf 128104447385737)) (node (lf 134152566751396) (lf 131407344681134) (lf 1130514566271811592) (lf 134152566751396)))) (node (node (node (lf 106663500726404) (lf 8120606761) (lf 2056371) (lf 137998641578004)) (node (lf 14295408787) (lf 129206509461699) (lf 3309863) (lf 1130517866820010022)) (node (lf 11476983971) (lf 9003002018649834406036) (lf 98966515908636) (lf 127554489204758)) (node (lf 33538393350181) (lf 123709958095064) (lf 117661435084876) (lf 33538393350181))) (node (node (lf 1122313) (lf 12819218590) (lf 16712130743) (lf 138000118136854)) (node (lf 10256777044239291965458) (lf 6376005711) (lf 3391829) (lf 138002265882672)) (node (lf 810740302977712260) (lf 1108007568553951430) (lf 117659019165736) (lf 1044939578295173158)) (node (lf 4228243495) (lf 16644964585) (lf 136355548954736) (lf 4228243495))) (node (node (lf 918828891648401540) (lf 565253) (lf 3219847) (lf 1130511268944838682)) (node (lf 18143888236557) (lf 16040714439) (lf 3457383) (lf 1130514570432561222)) (node (lf 2751782949) (lf 15101272279) (lf 1409068) (lf 1044957173300052048)) (node (lf 3691421747) (lf 15906480301) (lf 136355146301546) (lf 3691421747))) (node (node (lf 3288473609) (lf 5973270597) (lf 3162383) (lf 138004682096672)) (node (lf 6375596059) (lf 1728595) (lf 3449251) (lf 882780298319101960)) (node (lf 127554691563656) (lf 14832738461) (lf 8265105214304626065460) (lf 127554691563656)) (node (lf 1499191) (lf 202317723713584) (lf 1130534357481406472) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 4228210715) (lf 9224480056518695862450) (lf 1130494775867523092)) (node (lf 14295474325) (lf 128656686538946) (lf 3244337) (lf 138000118186026)) (node (lf 1351717) (lf 1761367) (lf 123155772080156) (lf 127556100014102)) (node (lf 129753983303844) (lf 15772442819) (lf 117661971955796) (lf 129753983303844))) (node (node (lf 92368641532036) (lf 5033746499) (lf 136905775456473) (lf 138001997414422)) (node (lf 1769620) (lf 7449731147) (lf 3490135) (lf 1130511271360757822)) (node (lf 3691323431) (lf 66526426882133) (lf 8265105207707556298792) (lf 7969885257028256448574)) (node (lf 12819226795) (lf 199018987479114) (lf 9150593979034708475980) (lf 12819226795))) (node (node (lf 1302673) (lf 116561924366530) (lf 3416479) (lf 1130525562596212762)) (node (lf 86321998758028) (lf 6510223437) (lf 3457387) (lf 1130517869235929162)) (node (lf 2751782921) (lf 16711885013) (lf 100067638165556) (lf 2751782921)) (node (lf 12148170915) (lf 62129856929871) (lf 137997836271624) (lf 12148170915))) (node (node (lf 5436219409) (lf 5973270537) (lf 3293455) (lf 1130507971080994852)) (node (lf 12819095707) (lf 14430150867) (lf 3219847) (lf 7674728314962298044424)) (node (lf 10994736874783114616866) (lf 123710025162911) (lf 128654940913716) (lf 10994736874783114616866)) (node (lf 34638307680279) (lf 132507124990184) (lf 137998104789004) (lf 34638307680279))))) (node (node (node (node (lf 1161964990027153412) (lf 135252682399922) (lf 2007251) (lf 1130507969470382092)) (node (lf 1543675923) (lf 1477229061658427460) (lf 3178785) (lf 1130534359360454692)) (node (lf 10625756950164884652048) (lf 48933972369477) (lf 3473789) (lf 1044943974328483848)) (node (lf 128654538793122) (lf 122609909481630) (lf 123157516910646) (lf 128654538793122))) (node (node (lf 13221568645) (lf 499741) (lf 991351) (lf 1130514567077117972)) (node (lf 117108525670533) (lf 112713566560397) (lf 3522875) (lf 1130517867088445482)) (node (lf 95119098552483) (lf 103367511405016791359471638) (lf 128653330300956) (lf 1044943976207532068)) (node (lf 3288719403) (lf 23891312676) (lf 123159664394326) (lf 3288719403))) (node (node (lf 9887797121271134814221) (lf 15235342531) (lf 3113020) (lf 138004682096662)) (node (lf 253979) (lf 14027448519) (lf 3375461) (lf 1130525565012131902)) (node (lf 819750800968704162) (lf 66526963769429) (lf 112161729380396) (lf 1044949475913236548)) (node (lf 1071961176664260774) (lf 9224435015574619766954) (lf 136353669906516) (lf 1071961176664260774))) (node (node (lf 1695919) (lf 712775) (lf 3227913) (lf 138000118136864)) (node (lf 1302559) (lf 101553901350691461298487312) (lf 3359091) (lf 1130534362313244752)) (node (lf 92919941079177) (lf 5570650139) (lf 131953475846196) (lf 92919941079177)) (node (lf 4094074917) (lf 131957436268718) (lf 1130496974085505032) (lf 4094074917)))) (node (node (node (lf 1335443) (lf 3691421737) (lf 2023635) (lf 1103500665357533196)) (node (lf 1220629) (lf 7181279307) (lf 3162407) (lf 1130511269750145062)) (node (lf 2886000675) (lf 1531272257522401300) (lf 92369446043676) (lf 891803990382395414)) (node (lf 26941055131661) (lf 123710025212113) (lf 123157516910646) (lf 26941055131661))) (node (node (lf 13221666949) (lf 1564735) (lf 974903) (lf 16844587030)) (node (lf 1252030385236402194) (lf 1695823) (lf 3490121) (lf 1130534359763107882)) (node (lf 99517145063557) (lf 1108007568621101266) (lf 100066832859176) (lf 7305766428382346068006)) (node (lf 3154468903) (lf 196820501119014) (lf 1835104) (lf 3154468903))) (node (node (lf 112711552966797) (lf 565315) (lf 137455329968348) (lf 1130496975293464602)) (node (lf 10604470418) (lf 14966972619) (lf 3506533) (lf 1130514570298343492)) (node (lf 100067236438178) (lf 136903762043093) (lf 128654404042796) (lf 1044953874094030918)) (node (lf 11216124826914795126800) (lf 15906726061) (lf 136353804124246) (lf 11216124826914795126800))) (node (node (lf 2214731789) (lf 14362984647) (lf 3195149) (lf 138002265882656)) (node (lf 6375612447) (lf 1080978823360118928) (lf 3375481) (lf 7969732104954111623176)) (node (lf 92919873962120) (lf 15101304989) (lf 9150503893848021368884) (lf 92919873962120)) (node (lf 134152566751380) (lf 1974385) (lf 1103500665089097736) (lf 134152566751380)))) (node (node (node (lf 872488965) (lf 171527438237736) (lf 1859795) (lf 1130488178797658132)) (node (lf 99516339626131) (lf 113263389532354) (lf 3195179) (lf 1130522264866586662)) (node (lf 12013887651) (lf 9002984002601856041108) (lf 100066027552796) (lf 891817184522125334)) (node (lf 26941055082509) (lf 123709958095056) (lf 131955086458956) (lf 26941055082509))) (node (node (lf 1188972292932182020) (lf 105015575691422) (lf 16577650871) (lf 16844718102)) (node (lf 14563844233) (lf 7449747535) (lf 3473749) (lf 138002668585008)) (node (lf 810742502000967812) (lf 1777753) (lf 123156577386536) (lf 7674737338654227218470)) (node (lf 7449468967) (lf 16108036264) (lf 1966192) (lf 7449468967))) (node (node (lf 253969) (lf 5704884293) (lf 3252619) (lf 1130512368456482842)) (node (lf 15944730714125) (lf 16040845519) (lf 3359083) (lf 1130517868967493702)) (node (lf 22542605918217) (lf 16711885015) (lf 9150503889449974857772) (lf 1071984268622544976)) (node (lf 450611) (lf 1080994218401956012) (lf 136355548954736) (lf 450611))) (node (node (lf 5435957257) (lf 4765294601) (lf 3211535) (lf 1130494776941264932)) (node (lf 4228112407) (lf 5839167571) (lf 3473785) (lf 972852292208689160)) (node (lf 1400875) (lf 6510338135) (lf 9150548929844295155764) (lf 1400875)) (node (lf 4228309031) (lf 202317723467824) (lf 1130484879725854732) (lf 4228309031)))) (node (node (node (lf 2483134469) (lf 1414164371881738282) (lf 2040053) (lf 1130496974890811412)) (node (lf 12147925125) (lf 1679437) (lf 3260721) (lf 1130507971483648042)) (node (lf 3020234789) (lf 52232775721031) (lf 128653330300956) (lf 936857579513495574)) (node (lf 129753983303820) (lf 15772442787) (lf 123159530176596) (lf 129753983303820))) (node (node (lf 1155085) (lf 13356277955) (lf 136905708437736) (lf 138002265882646)) (node (lf 14496727176) (lf 6375989319) (lf 3359067) (lf 1130512370872401982)) (node (lf 3691307043) (lf 6510288983) (lf 117659019165736) (lf 7674737355146901635140)) (node (lf 16040452267) (lf 199018987479082) (lf 9150666036628746534988) (lf 16040452267))) (node (node (lf 1433745) (lf 112163408068740) (lf 3482023) (lf 138004279803930)) (node (lf 120956816408724) (lf 7583965261) (lf 3285391) (lf 1130522267282505802)) (node (lf 3288670245) (lf 16711950553) (lf 112162266251316) (lf 3288670245)) (node (lf 12148170899) (lf 62129856929839) (lf 1130488177992351752) (lf 12148170899))) (node (node (lf 9731940489) (lf 5973352517) (lf 3162391) (lf 1130512369127571492)) (node (lf 14966579355) (lf 14295916739) (lf 3375485) (lf 7969876220142187741192)) (node (lf 129204227498147) (lf 123160269340878) (lf 9150666023434607001652) (lf 129204227498147)) (node (lf 34638307581975) (lf 132507124990160) (lf 1130493675819008012) (lf 34638307581975))))))
set_option maxRecDepth 524288 in
private def p15111 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b5224dc49b00891e9e3d381cc88a3114424c81d08f9f07d43d64769880a111c3b484e68f6710143d984c68ef31de41d145058a0a111a3e2c2510ef51f0e07480d500b6010c3d7c47509f611b2028c02100a1038e22580210046038a249c2c509251df615e82c10da9115e22b847900b51dd60858186892711143d7447d8926022423e465d841208e22fac1bd030d08ce118817d0465138e22282bd0582128635a87810d6511563c086d882fb11543e1813902f205f4301869d00e206b40e08667046a039c08080fd0c6a1aac271864e82fb05e422a87c30382112c0d985f5046208d40fa80e7020203f407084a1031e19741618071031e05f431787750c591976339865d0eeb0354288417d8366016c23c8457090202bc0be80890cb905f622280af01660014044832302fa195c3c08658894317f42fc86110bf601e416184a08dd300dc00080ae8c8b00943ba41cf80fa0adc0e7449b88de13f424d45f582f211542fa86048943022425045f583660704334823500de039c08080fd0c6e1ae432884e3858603543e2445588aa00ac0e085f502f21f4c3e580e7020203f411881f50efa138c0b381690c8a1ba416187cf0cd2194434e85e9011206cc03984a08fb71f2402d47cf835a1f6c3d8818900a21ab406887ce8fb719242f0808900ea1286250805a8fab13b424047c9890213b423c477d8222116a250c47b08fb1df4057445b82a205220e7c05b07e211f40e7845b0941186e0d687a888ab070422a8234892f07ac10b80af094613ec23f4455889207042fa819d02f20174073810101fa125c0d9861b08aa05443e487d48c3719ec318864b0cc61a1403c82c30f8a034406980510052186a22ac179038217d424b81b301fa0404073805d089206743ed86690ca218dc35c82c30f4a17a4010805500a203443e2807b0d6e0a9422a47a5803601cc01b805b0f4a118a3edc179038217d424b84490f3306740c58554892f03f408080e70d3a193c31a86ab0cce06b404482c300f2016c23c845709021e64118445586ca1ad20bec1b3057a0eec0be849708aa11dc02d80790c921f661b286728fab057c0b185e88fa7017411a45f5888a1f4a0bcc449088a05e42fa862b038206743e9c115030d18ae2fa86870d3605542fa86870d3604340bc8189089218ac02b805901ce1aec0ce81bd04721f460fa87d48c571aec2fa869b02f20624224819d0c561efc03c86748c5706f431582af0f4201a408086ea8f7f06a43d445f58fa605e40c481990d5e1aec0d385f501ce040437586750f4201e43df869b02b21ea23dfc5f501ce1f4c0bc81990d5e1aec0d381010dd61e84323867500f2016c23c8457090211d4228849901fa19840448063031204440e587ab82a2051c3ccc1f5015d17d63e587d302f20664357869b021e17d43d580d10196198435d81a70c8e1e640fd80f10f7d17d635d85f502b21a6a2fac6bb02ca1f442fa47d7803200da3d5c7ab0ce91f463e9802b0c56059c01e47ab8fa605e435d81990d5e069c3d58079046a070434d810f046207d43e847d583961dfc0a0448f89f6123a3e9c1790f871124222819f034606f43cd47b983461e6e08981868c5701743cd4559888a1e0415382a50db61b4c13986e682f3156409c86af0cea1eac3dc805d020203f437586470cc21e84315817900de01cc03d86130bea1b9c0108055054a0d9437141798f8605e402d47c381121f0a3e7c1a700f21f3a3e8c1590282040c24784fb090d1f3e08187cd80b61e9424347cb838208d23e4c02100791f1e2288463006d1f16044805b0f8711d423c845108ae121c24081050f830ddc05847bf815e1ef60a0848309be124a3ddc0af006e11fc27d84628ab315643dcc2350f6f07043dac23304611ece28684e68ab31114209840b020203f437586470cc20d9437187810ab21b6a3d8c0790f51156619a83230ab104e622281388f5f0a9414c4799810a02243cc44d98a06136209cc1bd030504c6098800b02711eb608781408f5703ac32347a983961e9e02d84990f4b13ec23a42b3888a01f40e5849908a211d402d82b105661e7a315c0d101a6035431586130f4700a402847a1888a0afc15d879f8db61e04371479d8382138e088814888bf117c271479b80be08d23ccc0cf0cc11e5e03f803c8f2b104c205826b04da0b4c1974233882a102c10442318466018c1184441888a07141f6806504690d3e210834f088113e61ae84be88c3118427c47938842113a3c8c42708751e3e21d845d09e11e3604d85018846140227fc4ff088d1e2e2168267064914060ed81ee88bb117428084468f13108417e835106e6027418a478788660d5c25fc41f08810bce28684be85d70bac03082f28f0b0cec3c1c2f706150cce12183328f030b34121829c83db108c0f6477f891e13ec24c477d89be120a3bdc3a70ef3111c26584f50a091dde16b80688887107c221477582da00f2199c2cd052d0cb6199840f06590e3e1c7844e8ee70b24178805d07051dc62f683650be50a8e12082a28edf0b1c1c0c23f04d50dfe1c0806506fd1db616382f085470a8c16282968ed70dd422747698a1a13fa3b3c4f10993140c26444078826101c1ea876586da113a3b1c2ff060200521efc3dd07be016a3b0c1150376053a3afc33f05ba0a1a3aec3430696169a16fc2df05c616f2143c267050d) (q (ReplayFast.packedGroup 6 0x6c0b0803708ce13b424e81d08cdb001440580010cda19f4325821d0cf119b60028063082a102c0888169040e051a324c4930d8118760d381ab0d3d114602d845108e917ee3e384748a07111415d82bf0d821e0435f44e989d206dc0dc868c89d31a6c0da86ca890b09dc369445588aa1b8223ec24104ee1952239c6a104ee1fca021c68f0c02007406a804288e3018c1f640cd86ca18fa002c0050c6603340ad8636819b0014319863701ce1f74232864707c2033222dc445057a0b0433642b5843a1aaa066c1b700ea016c23a84fb093207441ed87dc800b033415a815d08b6000432481fb000911ae28184e90809116e0d48668800b039c23e8004856b1994066c7b5019903660ab80d3803600da066c0d3056a0332069c2b5000201cc326868d0112116c3ea860101a2034c30e80d908d6087434442b583f60ad2235c18903321a2c33b81ab02c2006c0e580370fd6127222dc0010c9a01cc0738063088a0354081848b043a137c34484730306062400b8040856b07e434641af80e6056c0d48002819b01cc07380cd101a11fc24184fb09be118c23d82b502b6055c073806500c611143cd81af00b6138c1f686ba856b01cc0738063000600dc0d481af00361e6a066c0730002039c066800303521942066c00102b61942000c0e700c6111415a846b090a000433287a10d1220040c38189001e033406887a5102a040c3ea848b1026137c30e847301b60104300400180ca018c22285fb0dd2202c07e80e700021a7c333807308e2116c02d4471901611be0d5869c88b711ac405866700e612143dd400188d2121423580fd01ce116c00087ff015e06c43ed445b88d2121423580e700c611bc066800f010a02bc23f84fb08c6116c01b4469806a11a2237c03508d203f40d380d10bf61f74073805b08e205ec23741a78362069c3584471890a11ac073847908f613b426f8481015e021c41185fd01b61862237c06d0bf6121423580fd01ce0194020847108de13b427e848108ee02cc02d831d064606c413786be8bf7202c242846b01fe03f407386c70ce61aac03981b10bf6016c3ddc47508f213ec2768487090220822fdc0ff00ca11142fd86e10f020a7436c824104ee1b42242c46b01fe03f424281f90d8d17ee0328063088a0af41f686ea890b0ad407e80e700c6111424288150d1a17ec3d086891002061c0c481130cee1a2c0d581610f511e8615a87dd00ca018c22287a10d260eec1f6869a8f4b005c00c860101b618723d0c2b500ca11143c0829d0d2209043bac2770d1d17ee22285fa890b01940318445090a1ba616183ed0f4118ee0dc86ae892b07e4360448583ea11ac07e848503f2019403184450d820a74009814e890b202c23587dd01fa12141dd81f90d3d12160fa8485092a01940318445029e0fb40888686892b202c07e80e700ca018c22283ed0d9619d435781b10f4912160318151029911ae15a87dd0c66202c31a846b0c7e0eec232864688d701942228781053a18f412082770c75119603280630fcd0ad607e82b50c7206d431780730fba119431b42b5806a0ad4234c0730fbe19a215ac2b50fba03fc073806500c611a40ad81570d7219a43cd8825103511a615a80e708d206d4001400580c611143d681410eea199a001c46b098212540a0800500061eea235c46b090a1ba2413c2c30f4111a615a80fd01fe1ffc33586c700e600dc234882589be208a336c66f0f0219b2411c48b0906039c05780b3010a0ddc06680d10209208607380af0206021441042b581fa208c0ff82b502b61ac2411c7dd01fa18bc31c8073036a2074232c15b01fe190c23280e70f520624400817b0c69119622282bb057e18fc3c0863c856b03f40ff87ff0cd601cc01b846308ca13ec27e847508fe11bc15a81a90d61208606880cc856b03f4335807301fe1b1c0738445056a188c04380b106461afc3c086c1103f0aec02d42b581fa19ac03980ff0d8e039c032808b019a034402d82bb056a0afc3f886c0903b1ac40ff8636903706bc222847b00b60f841f687a10dd51e6e222867b0f361a7240cc661102f087435747af8f5e016a40ac0730cc9204e043863290231a7410e86b0901f1fac238480d811202ba1b4c2fb06ee0da2403c80700b5202e2228114894b140c25247d580e603ac08180af0faa1222404c27b0cb506ee13d8656822b04540dd81868013002401080e50199201e26f847a88c3118425c44f389ea13ca25ac5030969201617483fe90071b0415e86ca900311140c28183001e018c06747ff802e0064303862301b7022c06d80cc8ffb193c1dd86588ee31dc42ef47fb80ca0fb23f3c44507d91e8e13d86a68c2f08f400345fb857e0aec3f345f782c219da06cc05d0f45035e06b80d90bee034c2fd40d981b2035430b40d78c32192406b85fc8ff319bc075863e8bff199c0758634832f065c2ff86028fef0b0415e82b7055e0a9430587f580421e5a3f9c4450d4a1e0435147bf837a11140c181890f7d1fc62228299054a0a7c00b80428fdf1eb41d586a28fdb02bc31a45e382a6056c2f14197832e063c33c47eb89da119a3ebc15b0fad1fa622282bd05821f9e34987810d211f9602d87c901691f8e18e8323070e1a623f0c06504710a9622287810532182415286d68fbf01e403a85e08fbb11142d945ff831617fa3e9c6930756) (ReplayFast.packedGroup 6 0xb66009879481672074059863681b311d427d849908c61114359815b056a06240c2811301b219fa15ac1b903950206000844b088a060c0c482b505a60e1c1c1808106520e6a15ac47509f612640dc86b302b6072a00dc1b901e6016c00083ab0d16006c033838304fa09ec0b0c69707221a5200dc47509f6118c2228187022619dc00d8161006d0a8e0dc80f300021a241d586a305a60a8c31a42a7808606d4357880b0d36191c04481ff0cea03143ea42a3870e02240ff831d0fc906d622282d7036a086e0e183ec836b0b5c07980f50f761a2434e86350367056c0c7c1ff000503d60d581b50d15032635383910d51031e04481ff0fc9010e02180c7088a1e0436c827704f61b4415186e4818f010c37080c90d8e031c11940c98086032440582b48193010c34c80c70dd60d9c10d404783721142021c0c7008e010c10e80c900da01dc0be86488193011c06380c90086087409f81b3104e03d4222805b08ea13ec236817d0d621af413d86c30c92063c16283dd0a0501ae1d58774808703241d48047018e01ac09f81b3088a03243c0882701ea016c23a84fb08da080413d80d309260a8c1628299053e0eac0218664840308cc35f40d387561a52035c21d008f031c023806b101605f434f406b808e032422280d300d6019c0de829d08ce1af2035c0d3018e011c09f80c900d608040d6c1ad036e1a2a100c445030e004c14d829f053a0b140c181890f02209c07a805b08ea13ec236850305b20a9c1b1413f82f21b2a069c047088a03243c080c7104e03d435786890d3e06dc09f806b08ae034a09fc0c9088a019c14e824108dd034e24881b7000208e40fa815d0fdd011e0648445027e019c14e8241008e202c06986a0808f0324222813f00ce0a7400981a50402061402383a980ea01dc23984930d6d011e0c480c7088a03243c0829d04820a6441380f504760d8c16d849300b611d427d846d088a0a6414f80c5008e1fc41d5860086c7112c22482ad07fe013c062844506c508ee24286da8403031c11d86ae827f0324035813f10161a8410082a301a501ae000806b00ea01dc03482c50d6d04fe063822f09d211140648781104e03d402d847509f611b409f823b0306061c009829d05360b1406283a88a07005c02243a9853e062402d847509f611b42248445008e0b6402783ff06c714a41ed852685b3183413d860884771a841d58688827f11143578183030e0624009811305361a1c14f85590036011430940c986ca0d8c3bf83650192033610e86a48193031c41380f506c606941b286b500ea016c23b84fd08a6202c34986e300ce0b6406487d30ede1b3c00e826f04d60c7411d8007027e1f940664363818e0d9437183a90d4a06cc41380f50a060d8c02d450386ca0ea435280f50002140a1d4c3650bf60d8e03a86b485b3031c1b2836305b20ea4352821d0eff1edc36043a98dc606f440586c10d26086e10d821907521da216cc3650dba01dc06386e3104e03d400082d90efe1a940d9805b0a0711e42768481043a140c360477f888a202c0c3801304d61f4a16cc3650dba01dc06386e3104e03d400082d904ca17ec35281b300b611e42768481043a1af4281c23903ea140a2fdc0c706ca1b8c41380f5088a202c0c38693022606dc340805b02ae006c2fd461782b607443bf87ac8a072034066447380ea01b4302446f86ca11ca15fc44507c9020622484450306061c03481130101031e06380c501920afc28181c508de1b1a281c643000211bc363823903ea1f5433942bf818a031c15f861705b61ed40d281c5037e192434f85030d6201b400b818f0f5e010230bc2bf08961124222861705a20a6414e8241055a00fc3da81c50c9209ec35e47b58c2e0b443f34617857e0d9406480c50002033436081c5047207d43ea866e88df00042248445043a1aac40581bf03061e6c0c386990dc2042c08981b50d0a006c23786e505961ed2237c44500ee0ac402d847707da13f416a84530c2e1b6215fc365043a0afc35081bf0f3611ba3dac069010302040d1479b888a06fc0c3801305a20a72237c4450daa0b541f642bf843a0afc1b284450f6a0b6c16587c70d4a199c3cd829900e6005c14f846f0f851f1e16587bb888a06fc1f647b586ca112c22484450f6a0b4414c829d00260904156803f04f61e6c0df81868f6b09ec36e47a1863a02c23cfc6eb0646191a324c6c70d86181c1b286488f371aac30186a706ca124c352400188d20002066c0cd0c851df632382bd0c7d1ba63f982bd0d5d18ee0d8863a8da711143cf46bd888a1afc363878106ca1b02350c7f30cf30d94355463b8d3e06cc365446784ee090435e43df864602c21eec29f0531080640587a283fb1f743fe8660836306c431d40d384ee1a82002c31d011202c2000c00501a60004358846502f9000600080d30ca20014405821d0d39039e10081fd0ed1034e233800500ca111403183e902fa1b4c069880b0c3a00041ef881901ce0f721efc0e70d960f760e481650f51072622283dd0b65034e002880b0392034c34f853903161b240b4867c81a71f740e48065088a018c1f48001000a202c073881902f60f7c29c84750d5a05a427d867908c6034a369c5b708cf0014405844908ca05f41fe861d08cd19b63be86db05721b8a233c3ef08ce19b2347c18f0aa9127606a852288cf))) (q (q (ReplayFast.packedGroup 6 0x14020847d0191010600282c5101100762228781000a000416880c900220904067865504ee195a00cc7dd00ee010440582a300ee010440582c10002033c04580850022003c23481b1003a00d403986d50c7e189c00c80b300b60abc41380c70dc102ce23a847909f613b42318481006e02c40578151063a07d4059407380ee010440582c10002033c04580850022003c23481b1003a00d4039805b055e19b415d82bd0dd6031e1c38329017501ce3ee880b02c211d423c84fb09da118c240807307761a8c30f87ed003207d401b80b102a20c74059c14700ce09a2039c47909da120436d80b1063a09b2020c23300ee00742748469008208f4078404180ee13a400e80b308d20004067800f010a09c43ee8073052220040c48001019e021406580d108d2016c23a847909f613b42368463090203ec06387a50082180401b81990bed03ee31b823b0d1501ce00080cf002201cc16c40b3800a198416086510cb2193415e80b301ee18b2059c15b00ea00143ee844500b611e427684910c5a07fc0a083db021606b200ec0770fba02cc405846905460b0400081b104ca19b408780fb04f6007415a838281f70004067808503621f740b0805b08f213b424080fb0f420e1a087c2c10002033c04282650cda1f74087805b08f213b42408161035e0eec3cf80b0835f0f7c35541618532191a087c63f0dc20c8c0b040b3846601dc274821b0002033c042800f081611a4132841304e206bc03b84e9043611a400080cf001e021413882650cda016c23c84ed09020d8c03b84e904360004067808508d20994336810f01662004063c189018d02ce40e863701661f92087c21b08d20004067800f010a09c4132810f0fa60a9a138c44500ce061c152421b800a19841d5864c81f709ec15a407780ee020411980770572000423480cf010a03d410d8387063a03ec31986930162120c0c7c4df08f609c402d40fb80ee000407d82b908d2033c00880f5031e09ac359439183fe02d2138c2910fb9086e03b80fb057200040678011043609ac348421b80ee03ec15c800108d2033c042801101ea086c0c7c15b04d6063c31e421b8d66207431b821b0fca0c7413841b3836618f215cc0f5000a1944326807502b618b407b818e81f701dc040807701f608cc23480f50fce06fc08786b5047b1a4c0d9863e846703dc076862e821f08f415c80f50002033c042805b08ea11dc23c84fb09fa13b4231845309021244119810f06c718cc3f180b0821f0004067808b010a043c00380190c4218540ad81ff0f5908ce00080cf01161a7430f87d70d1106be1c381af070503ee03b8005088a197c1f283f9101101de000844500ce0abc16582d705aa01dc07d8363019e003c042808b030e069c11986b30c7a189400c805b08ea11e427d84ed08c612043eb8037015e1a440a881f5028d08ce033800106c6033c00782330721069e0d3861d0d390e460008363019e022c16b80fb059601dc15780f500b611d427d846304f601dc34a86290fae1ada1b1c00503770b2c16a81bb0cb50b6613586da80e7000406780850fba0af41dd86890c6a07fc057848309be11ec02d80730ccd0a9e07d8001019e021437582a7104e120c26f847b00b601cc33a42c1800a07f215ac067000a1f7400084450592006c167865b0dba033c1dd800f030e1a9a152c2af0fba0a9402d847909da120415383bb0d2608ec31f42a78c8e08ec34d42a5855e1a2431a81ff00b61f243f642a381ee191c31f8299877618d211dc1ff015d08ce20a840b040e053a07dc0f701f6190a03bc07700ea1ada10dc6b505761ae2100c44508a9072e27186ba83730abc3dd41ad830a06243d340f1888a1282063c15b0f5102ce35c83230c6d010e27481ad0c55001623484450166001402181c107da05f2002c1b9000a0f64119400583720f640638005088a1afc0788781100506e60598005027e036402141b5827e071400082348087010c00280b300020e1c1c18389063a19ac0748639011202c423f84fb090e031408241af86aa0cc2078c4e9008600040598387063a001431c808901e2058602d87c9016103662228160818f010c00080b30706001413d80c7010205f413e80d8818f09ec0598005008606bc063813e835f09ec021800101660e0c002844504fa03640b0c1c507d9036636183910d89034e1aa839a8193111414e40c780020e0c13e83ab02c102ce002804305a60b5c100800500860b5c09f82c904f61b0c0be80d2800b11a410e80048103111410d406b81e6031a00ec27d04f61b7c1c886dc80370b2416b86e6800b03cc0218445000a0a343c082cf05320a7414f8013048201ac00d880b0f3606140c480810da61a4435986cd056e056c00e82a509360ad2040c4450f020b0411d406b859e111414e82410f0208bc00d880b0f3613a402d823b00d60364348401b859e0a3405987f2800b03cc02181b5054e001416082bd0dd2202c3be87e903fe19bc0d786b4800b0a9c0dc80f30086000402d847909da120400d880b01021a8c16980050c6902064058081016700041c1827d04f60322040c2c90f45006e15380430546006c02180f30372016c23c84ed09020204000869105a618cc002c005070d02060dc805b08f213b4240847509f612641178001088a02040338387063a036419480b302b60b640c281890395) (ReplayFast.packedGroup 6 0x11241ff80d30d39010603c806f0c0900fe00c880b01020b5c02b401b9016010200cc0190c9a194c20a840b0035006600c868d0d6206a4360866b01d201e401f813f1006016c23a84fb090e1264022815903a20fbc1f886c300d61dca022c6c100870d94363403f8d6219ac074868d035205641b286c7007e00042f586c301060b5c0d48465008a0fbc023403f8d6219ac03c804308ea13ec24c803f03a1011e03c80e9000217ac1c1838707120c7431c8089016211fc27d8487093204140e680d101aa06240288606808b0b5c15f403f85ae11141f783e4803708140fb85888033105420580190d260834039863e803300640318045082a102c222820d0036060c06c8199007e01dc332403f83121054205820d06ce03d4079803f00f21f7414880470c66162410c80e6808f1ea40a9858903fe18c201fc41508160834345881d0b11006e20a840b041a1f740b08817077601cc3444019808a03d40798001003217b434986b50dc619bc03c80cd00361b84023803f00e20e0c035848b09be11ec24f805b0fee07240a881d080e30abc03840478cde112c30580e10939006e33780f3104e016c23a80c509f6121c0814019808a02cc05a8019008e006c33284150816083403bc62f00e707fc2c4401b81ea03cc03c801b0d361fa403983830f9a01aa039c69b08920b241ff80c90d29006e03c80f300360af402d847509f6121c038806b070501c622280670592060c0c48199039e1ea40a98682803701e4079801b07060e1c18e806b091213b4240864701120e42035c3890211006e22280670036060c0c481990566054c343404781ea112c07080d900ce0e0c1c38389063a011c332867508b617f4038806b0c5d011e079807900e6180406a804680e703cc02380d50c260af40394047888a01f200cc04501e201ec3ec807700fe008407c80f300f203d415e805b08ea13ec24c848706ca03ec00c803d02a204240e8838907de1db200cc2bd01e61b941f88019008d03ee1d586d881f30d9437540f1889603843ec8365093a184205ac0f501e600042f4868b0cd2072c35d83650d7203c4010807f01f20e1c18e80fb0c6e207401e808902a21ef405a40fb888a042c0868185033219ea07cc2d307561aca078c60500de03640338387063a01ac31b40d9889211143dc81828167011422481c71022015c02080b300fe01a416483ff043a034e35786a701930fc42db40b38896038410e866700b31274301404580b206fc22281870226060c0c480f501e6011434986b50d0219bc0a9807903721ea2022c44500b206fc3fd8449088a06fc0c181870226068c0c480f501e600040dc804505ae01a403f80c90bd1011607a80f30166032403f8069059601dc07980f5008a11d427d8499088a0f9c1f783650ce61a1403c815303a1032600085e50fbe178c3d440b386ca1ae202cc44500b201942384059819a016402b821d05960e0c1c480f50d3a199c03c80f3018a041c0c7848a80fb041c28f848b0522201a03dc0010ee101de1b2869880e701ac2fc40598896015c16b838301a60e1a02bc21d0cf1011602186b70ce21b9403c881e80870ac402d807d00f619a2020c001043a179a00ec7af008900660a8803c800b07dc0fc863280030064059801900021114002801d019e004414e8067059e08e40fa8042803b0074002c0190002111400280cf001e17d4002801900ae05e402087dd0bfe0eec3fc4057803200040e2823903ea010c16b80d88087000406780850196034402080430faa03e433940438c5e03bc32140058082015c02c8019000a0004222864d0ca2056c0218139037a061c0c4823902161f42021c0050082015c02c801900021114160864f038a08e40fa861707de06ec1f4404180320104234804300ee05f2021c0410002111406480cf00220a7403382af05a2010c03940c9808200762228781003200143268657003a0eac0bc404180320104059c0010f9501062348019000210542058041034a1972020c04100321f7405983e102f102ce02082af01b20062020c01900821edc039c001019e021406580d1003208e40fa805b08ea11e427d84ed090e120408180af0c5d010600c822f000a194432c864d00820af40da404182b6001400c800100b61efc23c82c10c9e13b40e284910f9e08e200cc0050002111400c86530c72033c234800f0022021402086c10f020a7435f8067055e0b4416282cf030e18ec36380f90165010600280190c72194c00080cf010a003c23487ff0fba0104346880b0d3e069c1dd813f0386031c03980f90d8e0b5c040407380e6016a063c2af010101ce23a847909f613b423184810f5600da020c0190c720104075866a8083006435880050c72194c00080cf0116188c23487d708c613ec23f84750352021402d80b1055e0aec18e83870d8d006600c80731016069c03b8233088a1e0414680050002102c224841300821b4c078865700ea033c008829d05360abc16282cf053e016c36b83ff04020cd423a83f109f61734258837705cd010622280010082033c2348011010a0a7415782c5059e02ce02d847909da120413d864107be1b9203bc2d1010101ce11980f5088a00643c0828d00e603c43488075036501ce00c84450f02000420a840b08260104067820d00220a7413d82c5059e190434a86e5066a07fc191858c8083)) (q (ReplayFast.packedGroup 6 0xe461b98390845308a42aa43ab85ea01121d4c5ad0422161a1c8c35d07210e5e20784f88723027402b40d187a203421c4c2290aa50e061b9809d00850d9e3b3843a85cf0b9c28241cb8396133a1a7c123069d0c5618a851486cb08ac114851084c30904130436384ae054a1a9c229062d0c661b6831886170c2c267434f824214aa19cc4f701160eb2194c1d5085e01c2191c437065d0c761748396863710d400e431985d20e4a00ec3b300390c5e0918778862b08b42a043138b460b161628560861702cc1874309885216aa173c0c903fd01e603c830e85c3095c3c142d9885210ac2c642d589b603241d042cf81fa08d2166c2150a7104d60068134858b08442c242c1861e0c2c0f581f2857f02cc26742bd8456148215dc4e107e50ae612982b582a613c2130c03104c10ace129878482fb05f41d142b189e210ea157c2270a290ab62b0822b0a350a461a383390aed04661a8811884770b6c11d40ff81fe0a4210cc3750431053e0e1814e855701b4281408d81fe0232015c02b026d0aa616b81bf00d10a9e170838a82ab04440a5414188360822086c10d02aa0502152c10107050a8e01680ac853b089c28d429b86d6016a11dc27b04750a6621b8208811b023406740f180fe03c2148c2cf07050a3e1e6839d052600fa10ec36f043909c6088814e84d30f9403383e684c70dc4021425d85f20c2a11ec25306761d0211dc74305021d32119c4610875046621b8118843b0f4c227421b88461daa10cc3d5009e0ab2083c1fd020d02d621680b50f15083620b841b0235082e1b9804484070bfc12f420184a60e820ffc251074107f6129815283e70c241d2419f87aa013c0cf41f1849a01420f7c71b03f61cca0e8c35f097d073e1a9815a839b095c1d0407380e6072e059830a83930dd415441c786d60d34089403785f20c3200bc017006d071603b8087074106ee03c830a82330bf4022832f06620b4c1c04117822e046420e41b9813e007a0dac2d504dd06ce0d986f902ba1cb20d9c15902ca1bca0d8c1bd00d106be169826e83070b340c141ad86ea013c07241ab86be110a0d4c1f90e21069e17b83390619069604084c68333026c01140f986e603e20cbc4110146008a0c9c36b0089063e1e5844e8307090c135417d8192136a0bcc11d03d9058612e800d04c501e6059807882b710cc25f415389920e820a3c445089d04fe21b833482730bf4028411385fa016a087c1db00d5042621b8206820f130c1c54105886e0d441974103837a08d207dc12b01cd03e604e805a81ef02a400f40f589e6136a079c36f01c903c6010805281db0f541554019873e0062075c3710f2503a616a826a81cf076c0f640e3879a016206cc10101b1036e012803c81b307143bb40d786e2016a06ac3fb089d034e009825e81a3107c22740cd838a0faa05ac0b500e5032e10184110415032627a84ca818f12a425340b5898a12f2059c4c5097102c626284ae815f139426e408b89ca1352044c4e50959021e27284cc80e3143403840858a1a135a040c50d09a101f6260848c80f7142c22340798a12111a03bc507088d01ce275840480e3139c202400788b2001a037c433069d01ae21181f080c711141e2405b88420c5202cc445078d015e210831a80a3108418b404588420c4a021c4210631010622283c8807f11141e14023884607ba00fc42303e5007620f843e8037020c3224001800217c200cc39d002900261e6844e800b001420a840b040e18fc24a8588800b00643ee801f0012054400286390cd61ac4075801b0d1a202c0b381a70d3e19f41dd818b027e031c3d8401b8c7203ac3ee81a905221ec40c4817b10021a7a002c00902a2006400f84150816081c3ee844905220a3c002880b02ce069c0ce8045007e033c031801b003a198c33381f90316151200ec0f7034e1f7400e80db0045006e34e81f9003500fe07b81a70fba021404580410046198c01f8618804703dc0fc8022808303dc33d8621007f07e424b4005882a102c10380050b11008e03c87a900b611e40bd84ed0c3e120401140098032007c00c8009007e017401e403f8032002422580cb019e022c3cb80e4803f10542058207000217ac2f485dd008606ac0fc803f0a5e202c0ac85e4803b010406c801d032e1ea200ec6050cf61a740c9801f0039011631786370c6203b403c87a90312062c4008634808705443ee80010bd617a42ee81ab01ee1f7c01f880103120a443d4403f800217a43ef85dd0bc203dc01f85db010e010c07f85f30576016c23a847909f613b424384810f820422021c0010bba032c06881030912122c27684df090211ec058805b063a0abc15d83870be500fe00085e70bd2112406d85d9033e1a3a011c087015d0026011844b0011006e0bd85448033000422480191016006c2ef864f03fa070c328803f02ce1e64325403f8ca2194c20a840b0c5a081c0fc81470a5e04440af864a8037006440580010892111400d85eb0d821ac434f803f027e0eec0218083008a00f401180250042038c0ce819701ae144a022c0010bd605ac364404380361b0400c880b0d3e00fc09f83bb0d62112422283ff0d860fc42d8403f81020b5c021401b8032202c0668019003600fc10e8044808f044409940458106202c0228021007a05ac35640458cce112c0708058807f0064405803f043a) (ReplayFast.packedGroup 6 0x84072432f860a0cba1c2c76307260a6a1a0c3410b4e0cf42cf432f886e0cba196c22706590e0e02e8061070502ae02e8384813302ac04c447786e211d402d804504b20e4a23ac37105fe1d8c1c9825b00ad0a0e141847488e711cc02d447584be11da04cc0990029078e0f1820884c30ba424d81c904c208621e8c3d108e913761a6847689b708b422e44a985d209f210ec0f3043a1284254421b87a2086a26bc44d0345043e051810e89ab028c28040fd81fa037a046c37301f202741ad8395011a037a12bc11d0745072e12b81cb0561100e0b286f08397100c0e583a085630d8c15841a187aa013c0d0437b86f60e8a0c7c421031d134612c84ac812f029404b44cb849a1dea263c253098d126e027849a892302a42238470890f07e40fb871487e7132c39a42c385861c5c0fb870e87170cf43c142778f8a170202cc03f00b206fc1c5423b84ee08ec243870684ef1c2c3a382770e990a8608e877883370dcc02b416787b60a841f941498922066a012c02502ce00f402f814884e71d243a782730ea5010e3b18042840f076c10344cd8a1e145c109852082af021c044808b074a0a240ab83b0873f10d427c422b8abe08ac28c417f879e0e7c0bf8062877b04ac00f43bb873a0e7c1c942a185420ef207ac79101ea0eea265c1fb0e390d3e1a7852d023e04842a140cf803e04ac06d805d019d126612b830b0399114e0bf839f08a502d619f82fb06ee02d2135c26b027d0c8e1be8322866710dc24c43318b12084c29c429786660a5c1984499866212640e0814080db049c0968014802f01b400b447785fa064a23ac2e908010f8e2368598822f104420484150836045a1dfc22308b90e4e04a80a100290db61b883be850b0d4423b428385fa11d2140c3cb07c509f61b6839a8283103c0a0427b850209ec13e827904ea1bf2140c281050a0a0c13f8702850b1cfc14286fa85030a043a0435986d60d641c9443184ae0d1c0a941138146044a09ec43104ce04f41d844c7857e0aca262c09d018503e61ad80f8898309cc1d644bd84da1d3a18ec36d06390a06140874a897306442dc44b18bae0f6c2ea40918b4a024429144af80b200fc0df83ea895b0dc402243e987d207b2254c02101710dee08e8404808f1404073809f008d0cb61128510858f0dec1cc82c706590ce61a1826706721e420c2c013030206140df828e894f0d1c3c744a187a21d9224fc3d3025a068a0c7c445031d12760ed829889370f540d14499881e106c103428184f60a043824497849a054a089c351022512561ed83f285c30cf41704455849a1152249c411033107261ea81c88923124408a434186820d1c2ce42f186d60582177c2ef06da0bc2248c3cf0345045e08b8186891b019402e82f0829304440b3814884f7123437f827b0e89123613982770e1112061e9848084e3053413881748917105c084445b804e00f20f7c45b03dd12260918554890f09ec1398700861b0bdc19e830c824b0f543b5407d816e008a003c00700fa0492242c12b0809120e2148152890304ac0ce447f82da02e2155c80f055511f63d983a0858b0d24162447b83a607b20a9c1530561034e00580d288f307740f6447785fa01fe21b83308043008403f410585fa04121b3c20106920d9a23ac1c706d60d34239c02f008911c61b98042840b103c102446f858e09ba230c3b308850e2e08b8180858707ec23042b785860adc1c5446d8b0608442af444b806204da049c41d002a024c011444183b6112c22044698146007a233c253069211961b383a688c71d840b84369818a0da2192c2f7064911860fc872e88b707e40fb871288b31064206820887c3074c03842af84460aba15ec2bd0ad103b602780ec86cb0dcc1f0431586ca0c520e8c43503a1115e09581ec88ab04741d3429b86b60a6a21fc22708b90cbe198843f065d01fe03f805487530ea42b244538286046a228c0b702e5113e08082348897044414c43f586920fd2224c24100290a5e1248296888f106c01143e580ba0f92220c299021207040a4443f85a609aa217c41d0331107e11f8014842b158c10a853487870f0c2b043e380b20f8c0c04097812e005220ec1dd03be005220bc1e103c60052209c44100090ffe17683fe859b15ac16685b886070c8c196830304d5072602781c8880b026c00f4205883608121fdc3fb078b0d241e243fb8b8e0d142e940ed86ea03b20a3c3cf028d0fe61a185aa86a70d4c2c043f5868616721f8c30908750a360bb828c87df103c02243c186de113a146c28d07810fb602f805d046d0fa620884be87cf08fc1364229845207b21ebc3d7089d0b560bb82d487cb01841c3408587b602121d5c24d07550efe12c8042826700c412f8013026508a6094812f002906462b582110b11062e114856a82fb1ecc1d1408582fa117427f877909c202141fa818b077d05f60be84e1099213641d18191077d0b5616a83be832b10ec0c6c767074501ae26484b5074601ac1864107868a041a068c37501a101ae047811d00d505f61fa818d032a05f41df43e1813a0d7402d410785c6041a15dc2e303fa0aea15fc2bf07410f7e15f83a687bb0cbc19882d307050e160308384879310a41198784875f13dc04583ae878f100c0dd4389871215a21e2c34b0b3d0f0e10a8532872f0dcc04e835d072e016a1ddc3db077d)))) (q (q (ReplayFast.packedGroup 6 0xa4c134412f81360392031c493003900ee031803b005e06e40cc841b08320d940b0824b085d04a602f806107d5018e01781990832121401d81dd00c607c404f4063876a00bc04d8485033200ec094809909be018a094c4190836092c04b40ff873a07c2031c0a5038605ca01dc02f0332104401d84bf00760d5c017809704821244031403b805e101404d809704820b4407f812905da00ec06140ff866e00bc202811d012e0904248812e81bb008406e80ff066904be2dc85a504a606d2094c27b02da02ca071c5c507b6170a063c03b018102ce13980b30e8e09e43a140b384fe09d43a6402f805e04ac23483bd018e032404780b281930d7c1f440b38b4a094c1d084cf019202cc187834507c21412063c02f025611a41de808f0b4a024c05dc253018d027e00385b8812716e41a485a4805f00bc19685050192016e10085a4803f04741968778801f003c222801f03da027c20d84110832016a031c0bb099e02cc2d282b30b55003e0978129001e018c1ce809280c70f340718063007d016e211800f079a0162017c0a30046104401784f90b7100be05184690252001c017833706a20cb40fb402f8046106420884150836108c02d817d089a00bc02c41f785b21e3a0e5c4e7039608b2004c445001107c61e58281007d077e14980e283b30e7402041cd8ba60ddc2e741bf869a137411f8282836b109c23241a9838208e20cdc1610475064616f85bf05ba174204cc37306ea0582017c02f048202620bec44700a1003e149800e80c706fc0c040198032018a0bdc17b03f607dc38c417b83521cc20b3c1b50495045e1f28398806310e41da402f805e00c400f411385920e52085c4190495020604084b280cf019c3f040cf84a60f7c15940c786160e82024c09d0091001e2c480070b6501ae19e82b0800f0644003806b015e16942158366815f0dc4089407b86aa12a2035c00700f605ec03580af04e20cb4062c077010e02ee2d281cd0b3502be1aa809b01e6008405d406b818e045c062807b0856042c3c7845d0a0a01dc10984e1019202bc0be806b08ae033c0e981c50ed20c1c0b3859282fb14cc0e6853082f708442b54117822e0314215817b09da10ea0bdc42b09e213241b38448822f031c085c4850661033e2d081cd0b2d031e21c83e3018a10ac162825102a50316062807b000e05e426e40c580f6001c3c48271055d01ee0858117019e0cb41a5851d0a9a01ec06380c4822f033c00387890789042e0858117000e033c21c83fb066e028c09c8179849a0712085c1170216033c0bc829d068e0f820bcc43901460ef411384cc822f033c21c834b0751042e067810b090a045c1a382130a6d045e24280070f12084c299410b800e1e24067843907520d1c18940f984ba164a067c42b0f1e042c00380f9085610ec2788195023a13941a880ce821703e4215843b09e213241bd40f981f210ac21c83a9062610c423640f988561e3c0038789085610ec27884c90455033e051847b019d01ae24f806a81eb1fd40d140df85f60ca2035c42307a60ef409584570942027c0d1811700a5001e215800700d6037c07a84f107ea10ea07ac4c908d60e8c0e9817881bf0be4114406b800e107406f4007885610e400383670625001e108856300d6145410980df06d60d6c215843906860a340ca843b049a094412a824f09e213bc02283e3099211d407a810b03b2136c00340f587420eac03840df80d610ac06f821302f61d7421d84f1099205f407a8481040208b207ac75d087613c426480f9096a03d4240417d840214ca0bdc0df0eba10ac231846881f308042ce40f5877a023c186829c81bf01ac215875d0422145421d843f09e1033e264846b07420bd40f8406b885601ac1b7817d0846026c01180df083610540ef821d01f202f405c8337019e0d9c0bd80f50b4105f6108806b0856158c1a1843906ce0c4c04e835b092e066a024c36f01ca01240d680f906b6080c0cd40f7823a126a035c42b01ee0d040be843b09e2132425a806b06c6095a0bec4390b3e169c1d482f70136008c00f81d3023a05f212bc42b0872129c1898257003d01ae21580f7068210ec27884d9099201ac1d184c5023a10140c5406b885603dc1a0843b09e2086421c80f7042611542158341087613c425a84ef042201ac1704455862614cc04d83bd09d511260ff859286c7023c04d82110ac2069c2b142198b2a0d8c2ce40f78eba10ac3c7842b087613c426c84c9087206541d080f7023a09340c581a103fe0f8a07bc45501ed072610c84490391045e1e9805f022e0672170c5630abe0b842b0417b82f61522115c1ff045513160ca8153023a09340d044c184da0914022449587b6130424a448386b613121b6c2ff06d90a361a184828343068414680ec89db0d2414e44eb844a15221f0c2270a3901ae17b83e100d513a6112854e845b1524116851a89cf1464116854689cb1394158829c89cb089c28c449f882a115a240c75d0f1d012e025803288ab11542484463823a065220ec0a3088e0a6a114c2fb0b39003e20e800e8447088c2b3400f8126003c11442718146071a0dcc12f03710886024849e814b09c40b94097814a04bc0948096814b07b400f80a50839025e20e80970045075e240812b08c503160eb817b018a0882075c3d501d5026620e80990045138e112855089bf) (q (ReplayFast.packedGroup 6 0xf4420082cb052e0c0c20980d9071e1024084401d801a00d41aa80c7000201ac3c482c706060df4034814501220ccc0658459023a09940c180cd03620104213801d010a0652035c00d006a026403f806b056a1e42035c093038900d60068035009201ac07b807080d7003401a804907ea0c240354035861200340008035042a0d0c21d84f1096a026c13380a70786094c1c540a786b602cc25e409b88c6039201ac0e3006a016e1fa83f109e2132402d407f84a61692038c30908ce169201ac035009f04b40194035800200341ad80b3070a050c0938170802b0504256400f833e003c0a281bd0195003e0278375001e042420a84090249003601a800d0f120f14213843b09e213241d1845d03fa079c2b9400d88720b34000803500fe01c41ea800d012205d40b8819d007204ec08a801507b2109c1d78790812305140b8401582fe0a3c2458015060a08d4227806504d501c601a8071078901fe01a807101ca04741e280f280e3038401bc0e5004b041414282d306a20a940658025018100d60318037006a0d04184843b01fe03ea01bc091006b0c2404d809d06e600d4110875d087613c426481130742050c053403586e6027421083090eba10ec27884f709de132426c808b08be051c2d983a30742047412681a1049a094423882f500e207942be84950ad900ce01c803280631e74104401786120d0401b400188720ee4000801700620f4c1aa8011018e01fc04c803501ca0674203880506320c8c154407f86aa04ac060816b053100d61e98005025a05a40b6829900fe04ac05640178216005c0b583c50b4a094c3c884f1096a0c3c04780b8802f000400b8031000a042c1e283d501960a6411781d301aa126c0ce82af02ee169412980350956129410f40d5853207842048415086e078c096811906ea03540e44119886e00140b4816d03c60a8c05c410b802e0004070c3710231005e00b83c5084e10ec27884b50216038201ac0cb028205bc0de8035089e04fc132828882170f1421382b10b49005e08587890001003608e82af0ef10006094800d087204e41fa800104c200c2000c139029e013c14f815103120d8400081250c1e005c2f7414f82da126a09cc09d035904d608180ca825f094c128859281fb0dcc04e80fd019504ae20a8409078104a6094800507ea0c2421d84f1014a0ac41df85608253003421c83b507a602341b9818f022605a40a28143030e0672089c75d0612054c12681410701003608983f508720ed418483d3025204ac402800d02d602e404780378b4a08cc01b400d801a0c72095c005022602461fa8309087613c425a809082530014184811307ea039408e80a50ef20ac4156411388720ed40858113009b0ba41ad827c80670134050825b0065046e12c828f0526059a089c00501371d74184809a8217001415782a101c903fe27884c901ee0e8a07dc309068201ae21d84f104321694035859a81c70014071403f881e1034022811b049a0b52003c007007d03e6009813481e706343c840918b5e169404881a70b550386070859304a603e2076c0d3089503a60a1829881cb031407380e280d710a403540e3855e037204bc253012d02962c980a50b2903861a4859281bb0b9c2cd40d1837e0a12062c331087202f600284b8814b094c052401180220cba05bc005088102ce17f84d0815310a419c40a7849a010a052c3490791027e089839a81370abc3c7409986d6046204bc45d09e20f1c21d409386920ab2048c0910ad502161a480e280ff0d5405f406388720b3202cc373014e039202ac2fd06a210dc1ee403b817e01fc013841e802f0aac00b402f84ce16aa010c3510271007e002814b02aa11e200cc2270a41003e16780e080130b9c2e04005801203ec002400d87ca03640654009801200143c6801e8013039c002400785ae12ba002c007000a00bc04d835f0179001e04f8005005e025c00684850136001c00780f300aa00840524007813611fc2024005805e025c0178005001200ec00c800700c616e200cc1d7003100ee0178005001200ea00cc00d0022004c14783cb01fe006414a818100be0ffa01dc3b30b72001c1e5839d007e090424880930b4a0ae43c8401d875a06941d14005805e0014004828f025600ec126801c807700bc0048005051e04ac24885a504a600762aa83a1010e007403b808509d100762718076800b00bc242802f000a08fc248803a800b00bc02c8231003a001405484230131029602f80a48153007401780b30331026604c816101520ef41eb40b38836042a02cc00d00260024017839d00b200fc0ec844d079e060402f8055025d016601782410922121401dc555044a031200ec241003a00bc24887870b4a131c2d5401d84820924017849105d60ed40cd80b306c202dc0cc848508220372004c231005e002401d8005003a025c11f80ed043609a200ec00901d200bc004803b0026091c0a7805901a2027c230801d07661044228802281a312140f8405984d200bc04d800d090a108c004803b048e091411880050332104402c844d02520154072403b8486025a004c231005e00ec0688005043600220b9c07700f206ec04381f2825704ac24d40ed81da025c1ce818503bd0026017803b06ea108c004826881a300ec017817302fa0344205801c82fb00bc04b803b0526027a0b9c02f012e) (ReplayFast.packedGroup 6 0x1044011802b05ce0042018c0a3003100ae06282bc804b0c4405f401d803a1bd40ae872a803b05642014019800212e200ac0010189004600083e2801708c4005817b0b11002e29c800b02ca058c0aa8724801700440a5814d0016017c01e40118dee057c0aa86ee801f00042c8400d890e0fca003c0010179000e0b681a28003001c073800300021e3408e80190ef1001e00382cd0007074400180e7086a001c0ed8031040d000e21a8007073e12fc3c383370006167c0068253001e004c2ba400d898e14f2001c011000610d425f83370f0e00342bc825300270acc25b8267085a055a006c787001a16aa008c39f0b49000e1cf8787086a12fc19b8011000e07d42968253006e12ac25d84d30a7e0bdc133842d064a0a1c1448327075a0ec41bc82e5036e000a008c0070a75003e2e4800d8242033a004c0d704be0142003c001000e07442dc400780020014006831b0026001c2d182bd07120024007856903d20fec24c85988013000400280070026003418d8011057e0022009c01304a60052009c001001a0c6c2e98001000e003418d80130636171a009c0050026160200ac007001a0c6c00a401184a6168a006c00d000e01fa006c00d0f0e07140038005003a062c0c48010803b0014111401785ee10b4039400d800e00040e285b50b4600342d640098b5a168c00b80090f0615da00bc1e9034e16a2006c005071206240a8800c802b00042e34013868a01e40f58172802305442d284c70b920036171810703fa0aec1a284ab0986138415b828b071a0fdc03a80ef0c3500262bd82910ae1001e003835b001a12a400381d1000a000404682bd0011003600380010022004c027835b0166105c23b8043002e050c09381d106d609a425883b504da1d443ac80350536003401f87230642172a009c001000e00440e8835b06d6001402482bd002a0284009876302f2064a009c01301a60fbc006401586b60dac0bc80568023001c000801103a20d6c23b8143000a0e241da82a102e10046000800703a200141c4801c800f00e4003400d814200941c94007801a0044003801501420004019835d086a02cc23b8025882e010200ac0e1077600ec17f811a800f004400680150002001c002831b057a0284015810500aa0174080802500a605240654007800200540068011000e0e7c13482eb076a12c40c88756800f0f3c1dd8047050a04140c18006808f0014157839f005500ee04a80a1072601b420b84528023004401cc31b000216e2015c4ff05e60b9c01c4011801a0004008802b007600ce13483b509621bb4075402b801a00441b6803304b600ac20b835d08ee010e093845280670db41b8826308360c04036803308a6010a015c001002a001415e817880230054008800500020e7c17582bd076a0dfc0e687550e1a0b7c3bc81eb0afd0036000800d063600141a9855a801b00ac000801501c2001418a839f0ef20474006855a80770d7406b803508ed00e62dd85bd06d21492015c39f00020054002802a8023005c17e83510042004401d402b862a007603b8087038a0e8c00e82510aad007609181ff0add005600a8139002a0074093812d0ec602741b2811d0f120dcc021824d00020e9426780b1049a174c2e7875f0b8100761cb80150f120dcc210800106fe073400e83d3033a0dcc0c7811501fa04d200ec3b5028e12c4134875a802b000400a801d0072106c2078005005601060a18208805700ac02c8762807300140c5811d013a132c131401d8072007401a87628073027401c825b009500d60a18140803b00740028389013a05e4131401d86ba0d9423b8143041a03f40818204801b0dfc0064015800a000400e80150ab60e44126818b03890076002811d003a0e2413b401d800a03b41c84015813a0dcc0028001002a0cdc02b824d003a0c6c1c481c4803b00041cb878906fe0014006c1cd001a15a200ac0050002005418d8581000a0c6c1c48316802b0e5c3c4800506fe0e240e6845d098600342bf857b054e15ba006c123076a1ca2000c00d0002005424e8005008d005621c82cd001a00740008439006a005201bc4c9096a0b0201ac01706aa031c03d82c701820ed4181803906fa04dc0488068802b00340008015078a062c3bc8489012e15ca00ec0010316037200bc1e101d10056070878901a200da006c00d002a0c243c683f5000a000421d84f10a72005c08f877903fa08b200bc1fd0a91005626a800d80b60054006804d0039005600a801700020c541a78778802b003421c801d06b611dc0a183b502e204741fc8309087613c426483a7049a005200ec75d061210ec2788001002e0c5422e4017801a000421c809d06da005c0988215069e0ee413682670e4d005e046875d000207d40a88309087613c426483a30eba0c2421d84f70116005c2b1821704ce02a425183b1036e123c0864017824607942a580b50a990036000800d002e1e341fa80e5023a072c3bc4017801a0004052818b05cd0036000800d06b60dac00b8005021e028c0998056802f0034000801701ca0dac1ad80ed0326015c17f83930222050200bc36b013a137c241400d89aa0c243ae843b0f1e13c426483a303fe079c2af40018002039c05b800d023a01c2006c00d083a0002006c0010a02028c073808f016e005a000c063001a00d41aa84370002031c00e83d307fa))) (q (q (ReplayFast.packedGroup 4 0x3d405f4003876e004c00f84bf081e0074188837306e2113405f80f10005007e009837100220dcc18a839f09fe07140098011000e09442d5855f01be160a00ec045041612b4004801308860304078816d09ad006625f8012801f11cc00c800f00a1006623980270049003e016802909ad001e03787890032047400380af001e1de200cc46900de006200dc395013e0e1a00ac5ab005e08f42d24013802a16e2007c0150579003613e82f10735002600485388017040411b40098016000400f80088017002c0a883b7001e0004118800c8017002c00782130b71002e004801b0822002c221807d00160024000801f0365002e0a880090016004c00d840b002200242118001003e128409781610039002e00d843d001200040a884110866002c008800f003e07b401080db00c20fb4055826f03de0b0c18f859d068a169a010c01b087a030200dc4bf06ae16ac00480110b4a003c09e808105650026004856a802706ac064801b06be073c1f4811701b5003e00781510002004c00a85b9039e0d7c008858d0b160cec0054013800200242ae400f800200242ae8001001e163c008858b068a1e1c12980130b19003e00a800e8023065c27c4009841e00042c440078062071c3c4800105fa0d4401080c3004e002411f80110706001c22d40118656) (ReplayFast.packedGroup 3 0x4c006802107320e6c0d780030029003600982db001a00862d782e30b6d007e39081f903f61cf40d4873880271184009401d82b6004a008c3570025003e221801280170d7400940078026001c1ab80110b55001e00580050ad6001c2d582670e960f9c007807f0e89001e00385a504a602ec0f481c48017004c0058007039e16941a285ae801700bc00985ab067616940078001003a0d6438f8589000207ec0fc87370e760704005401d867e16ba008c013066e0d742d282530f0612dc0448286801f000c00383e70981001600280088007004c221801306e21134008801f00060ecc25f840f001e007412f831101f2)) (q (ReplayFast.packedGroup 2 0x2c2d28253002d000e0048001003a16ac133800d0006001c009848d0b5611bc2d78589067e007a006c5ab0006001c00980050032103c212800d00ba019417782fb0b1215ac0ea847d049a094c02285a4801b16ac133800f018205ac0018007010611bc0098589001a019c161400d85de006a001c01d05b6) (ReplayFast.packedGroup 0 0x40018005002216aa002c003066e00142c4856b03aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15111 : (runProg 6 (evenMask 217) (s15111,get4 s15111 0) p15111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h75 h76 h80 h88 h93 h94 h100 h109 h114 h115 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u69 := (R (R (R (R Z4468 u32 32) u63 63) u96 96) u127 127)
  have u29 := (R (R (R (R (R Z5520 u32 32) u63 63) u93 93) u96 96) u127 127)
  have u45 := (R (R (R (R (R Z5631 u32 32) u63 63) u96 96) u109 109) u127 127)
  have u50 := (R (R (R (R (R Z5642 u32 32) u63 63) u96 96) u114 114) u127 127)
  have u51 := (R (R (R (R (R Z5646 u32 32) u63 63) u96 96) u115 115) u127 127)
  have u49 := (R u57 (R u51 (R u50 Z2509 50) 51) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s15111 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1360,(R (R Z2930 u88 88) u128 128),Z6052⟩,⟨(R u71 Z364 71),(R u36 Z1831 36),Z3425,Z6380⟩,⟨(R u71 Z751 71),(R u121 Z2119 121),Z3874,(R Z6861 u52 52)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z2450 u109 109) u127 127),(R (R Z5417 u63 63) u127 127),(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z62 65),(R (R u29 Z1472 29) u61 61),(R u126 (R u121 Z2997 121) 126),(R Z6128 u88 88)⟩,⟨(R u76 Z481 76),Z1925,Z3550,Z6464⟩,⟨(R u50 Z879 50),Z2198,(R (R Z4989 u32 32) u96 96),(R Z7274 u75 75)⟩,⟨(R Z1127 u94 94),(R (R (R (R u50 (R Z2581 u49 49) 50) u52 52) u54 54) u58 58),(R (R Z5614 u32 32) u96 96),(R Z1127 u94 94)⟩⟩,⟨⟨(R Z268 u5 5),(R u65 Z1692 65),(R (R Z3120 u92 92) u128 128),(R Z6216 u75 75)⟩,⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u92 92),(R u7 Z1996 7),Z3756,Z6580⟩,⟨(R Z938 u3 3),Z2248,(R (R Z5195 u32 32) u96 96),Z7799⟩,⟨(R u71 Z1172 71),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z5752 u63 63) u127 127),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1762 u100 100) u114 114),Z3337,Z6292⟩,⟨(R (R Z702 u80 80) u94 94),Z2044,Z3827,Z6664⟩,⟨Z982,(R Z2289 u100 100),(R (R Z5342 u32 32) u96 96),Z982⟩,⟨(R u121 Z1276 121),(R u51 Z2837 51),(R Z5972 u80 80),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1391 u75 75) u92 92),(R u121 Z2953 121),Z6076⟩,⟨(R u1 Z398 1),(R (R u36 Z1842 36) u52 52),Z3471,Z6404⟩,⟨(R (R Z783 u12 12) u32 32),Z2145,Z3878,Z6874⟩,⟨Z1076,Z2454,(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127),Z1076⟩⟩,⟨⟨(R u65 Z66 65),(R u62 Z1518 62),(R u57 Z3021 57),Z6152⟩,⟨Z485,Z1974,Z3620,Z6480⟩,⟨Z892,Z2220,(R (R Z5055 u63 63) u127 127),(R Z7564 u52 52)⟩,⟨(R u7 Z1135 7),(R u51 Z2631 51),(R (R Z5623 u32 32) u96 96),(R u7 Z1135 7)⟩⟩,⟨⟨Z290,(R u65 Z1703 65),(R u126 Z3197 126),(R Z6236 u80 80)⟩,⟨(R u45 (R u29 Z618 29) 45),(R u71 Z2012 71),Z3776,(R Z6596 u52 52)⟩,⟨(R (R Z966 u67 67) u115 115),(R u36 Z2256 36),(R (R Z5237 u32 32) u96 96),(R Z7813 u52 52)⟩,⟨Z1195,Z2771,(R (R Z5801 u63 63) u127 127),Z1195⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1813 u67 67) u100 100),Z3355,(R (R Z6308 u80 80) u88 88)⟩,⟨(R u7 Z707 7),Z2070,Z3835,(R Z6704 u52 52)⟩,⟨Z1000,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R Z5350 u32 32) u96 96),Z1000⟩,⟨(R u28 Z1300 28),(R Z2875 u127 127),(R Z5988 u88 88),(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1398 28),(R u121 Z2957 121),Z6092⟩,⟨Z459,(R u45 Z1885 45),Z3501,Z6424⟩,⟨(R u65 Z840 65),Z2180,(R (R Z4924 u32 32) u96 96),(R Z7223 u75 75)⟩,⟨Z1081,Z2485,(R (R Z5508 u63 63) u127 127),Z1081⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1601 u93 93) u96 96) u127 127),(R u57 Z3034 57),(R Z6180 u75 75)⟩,⟨(R (R Z515 u3 3) u12 12),(R u7 Z1981 7),Z3689,(R Z6500 u88 88)⟩,⟨(R Z912 u114 114),(R Z2239 u75 75),(R (R Z5116 u32 32) u96 96),Z7601⟩,⟨(R u7 Z1143 7),(R (R u51 (R Z2637 u49 49) 51) u52 52),(R (R Z5647 u32 32) u96 96),(R u7 Z1143 7)⟩⟩,⟨⟨(R Z294 u69 69),(R u50 (R u36 Z1724 36) 50),Z3318,(R Z6252 u88 88)⟩,⟨Z652,(R u71 Z2019 71),Z3784,Z6620⟩,⟨Z970,(R u76 Z2272 76),(R (R Z5244 u32 32) u96 96),(R Z7832 u52 52)⟩,⟨(R Z1207 u32 32),(R u126 Z2812 126),Z5850,(R Z1207 u32 32)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1817 u67 67) u115 115),Z3375,(R Z6332 u80 80)⟩,⟨(R u7 Z716 7),(R Z2081 u100 100),Z3859,Z6810⟩,⟨(R (R Z1018 u88 88) u92 92),(R u126 Z2391 126),Z5380,(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z1339 u94 94),Z2888,Z6016,(R Z1339 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u29 Z1450 29),(R u121 Z2962 121),(R Z6112 u80 80)⟩,⟨Z476,(R (R Z1921 u69 69) u109 109),Z3545,Z6440⟩,⟨(R u65 Z856 65),Z2187,(R (R Z4980 u32 32) u96 96),(R Z7261 u75 75)⟩,⟨Z1108,(R (R Z2505 u80 80) u128 128),(R (R Z5606 u32 32) u96 96),Z1108⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1605 u93 93) u127 127),Z3071,(R Z6200 u75 75)⟩,⟨(R (R (R u76 (R Z593 u75 75) 76) u80 80) u92 92),(R u7 Z1990 7),Z3713,(R Z6524 u88 88)⟩,⟨(R Z916 u114 114),Z2243,(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127),Z7614⟩,⟨(R u7 Z1149 7),(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R (R Z5652 u32 32) u63 63) u96 96) u127 127),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z314 7),Z1743,Z3325,Z6272⟩,⟨Z663,Z2024,Z3803,Z6644⟩,⟨(R u28 Z975 28),Z2280,(R (R Z5284 u63 63) u127 127),(R Z7851 u52 52)⟩,⟨(R u57 Z1251 57),Z2825,Z5956,(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z342 7),(R u36 Z1823 36),Z3385,Z6356⟩,⟨(R u7 Z723 7),(R u57 (R u45 Z2089 45) 57),Z3863,(R (R Z6837 u52 52) u88 88)⟩,⟨(R u29 Z1025 29),Z2408,(R (R Z5389 u63 63) u127 127),(R u29 Z1025 29)⟩,⟨(R u28 Z1347 28),Z2910,(R Z6036 u75 75),(R u28 Z1347 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1388 u75 75) u92 92),(R u57 Z2940 57),Z6056⟩,⟨(R u71 Z367 71),(R u36 Z1833 36),Z3427,Z6384⟩,⟨(R (R Z779 u12 12) u32 32),(R u121 Z2123 121),Z3875,Z6864⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R Z2451 u109 109) u127 127),(R (R Z5432 u32 32) u96 96),(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z63 65),(R u62 (R u29 Z1507 29) 62),(R u126 (R u121 Z2998 121) 126),Z6136⟩,⟨(R u76 Z482 76),Z1951,Z3581,Z6468⟩,⟨(R u50 Z882 50),Z2207,(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127),(R (R Z7292 u52 52) u75 75)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R (R u50 (R Z2582 u49 49) 50) u52 52) u54 54) u58 58),(R (R Z5615 u32 32) u96 96),(R (R Z1128 u88 88) u94 94)⟩⟩,⟨⟨(R Z269 u5 5),(R u65 Z1698 65),(R (R Z3123 u92 92) u128 128),(R Z6224 u75 75)⟩,⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R u7 Z1997 7),Z3759,Z6584⟩,⟨Z945,(R u36 Z2250 36),(R (R Z5207 u63 63) u127 127),(R Z7801 u52 52)⟩,⟨(R u71 Z1174 71),Z2766,(R (R Z5785 u63 63) u127 127),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1764 u100 100) u114 114),Z3351,(R Z6296 u80 80)⟩,⟨(R Z703 u94 94),(R u36 Z2047 36),Z3829,Z6672⟩,⟨(R u28 Z984 28),(R u45 Z2308 45),(R (R Z5343 u32 32) u96 96),(R u28 Z984 28)⟩,⟨(R u121 Z1277 121),Z2855,Z5976,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1392 u75 75) u92 92),(R u121 Z2954 121),Z6080⟩,⟨(R u65 Z418 65),(R (R u36 Z1844 36) u52 52),Z3472,(R Z6408 u88 88)⟩,⟨Z811,(R (R Z2157 u46 46) u58 58),Z3879,(R Z6876 u52 52)⟩,⟨Z1077,(R (R Z2475 u46 46) u64 64),(R (R Z5472 u63 63) u127 127),Z1077⟩⟩,⟨⟨(R u65 Z67 65),(R u62 Z1519 62),(R u57 Z3022 57),Z6168⟩,⟨Z486,Z1975,Z3653,Z6484⟩,⟨Z901,Z2236,(R (R Z5072 u63 63) u127 127),(R Z7580 u88 88)⟩,⟨(R u7 Z1137 7),(R u51 Z2632 51),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127),(R u7 Z1137 7)⟩⟩,⟨⟨Z291,Z1706,(R u126 Z3198 126),Z6240⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u71 Z2013 71),Z3778,Z6600⟩,⟨(R (R Z967 u67 67) u115 115),(R u36 Z2259 36),(R (R Z5238 u32 32) u96 96),Z7823⟩,⟨(R Z1203 u32 32),(R u126 Z2800 126),Z5812,(R Z1203 u32 32)⟩⟩,⟨⟨Z334,(R (R (R Z1814 u67 67) u100 100) u115 115),Z3357,(R Z6316 u80 80)⟩,⟨(R u7 Z710 7),(R Z2077 u100 100),Z3840,Z6708⟩,⟨Z1006,(R u126 Z2386 126),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127),Z1006⟩,⟨(R u28 Z1302 28),(R (R Z2876 u115 115) u127 127),Z5996,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1403 28),(R u121 Z2959 121),Z6100⟩,⟨(R u76 Z469 76),Z1903,Z3503,Z6428⟩,⟨(R u65 Z843 65),Z2183,Z4933,(R Z7224 u75 75)⟩,⟨Z1082,(R Z2501 u128 128),(R (R Z5598 u32 32) u96 96),Z1082⟩⟩,⟨⟨Z87,(R (R (R Z1602 u93 93) u96 96) u127 127),(R u121 Z3047 121),(R Z6184 u75 75)⟩,⟨(R (R Z518 u3 3) u12 12),(R u7 Z1984 7),Z3707,(R Z6508 u88 88)⟩,⟨(R Z913 u114 114),(R Z2240 u75 75),(R (R Z5117 u32 32) u96 96),Z7602⟩,⟨(R u7 Z1145 7),Z2710,(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127),(R u7 Z1145 7)⟩⟩,⟨⟨(R Z295 u69 69),(R u50 (R u36 Z1726 36) 50),Z3319,Z6260⟩,⟨Z653,(R u71 Z2021 71),Z3786,Z6628⟩,⟨Z971,Z2274,(R (R Z5245 u32 32) u96 96),(R Z7844 u52 52)⟩,⟨Z1235,(R u126 Z2813 126),(R (R Z5852 u63 63) u127 127),Z1235⟩⟩,⟨⟨(R u7 Z339 7),(R u36 Z1819 36),Z3376,(R Z6340 u80 80)⟩,⟨(R u7 Z719 7),(R Z2082 u100 100),Z3860,(R Z6816 u52 52)⟩,⟨(R (R Z1021 u88 88) u92 92),(R u126 Z2393 126),(R (R Z5381 u63 63) u127 127),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z2899 u52 52) u54 54) u64 64),Z6020,(R (R Z1340 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u29 Z1459 29),(R u121 Z2963 121),Z6116⟩,⟨(R u76 Z478 76),(R (R Z1922 u69 69) u109 109),Z3546,Z6448⟩,⟨Z859,Z2188,(R (R Z4981 u32 32) u96 96),(R Z7262 u75 75)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z2506 u80 80) u128 128),(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127),(R (R Z1123 u88 88) u94 94)⟩⟩,⟨⟨(R u76 Z184 76),Z1659,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6204 u75 75)⟩,⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R u7 Z1992 7),Z3718,(R Z6532 u88 88)⟩,⟨Z917,(R u36 Z2244 36),(R (R Z5156 u63 63) u127 127),Z7777⟩,⟨(R u71 Z1167 71),Z2735,Z5723,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1756,Z3326,Z6276⟩,⟨Z683,Z2030,Z3805,Z6652⟩,⟨Z976,(R u76 Z2281 76),(R (R Z5312 u63 63) u127 127),(R Z7852 u52 52)⟩,⟨(R u121 Z1265 121),(R u51 Z2826 51),Z5960,(R u121 Z1265 121)⟩⟩,⟨⟨(R u7 Z343 7),(R u36 Z1825 36),Z3386,(R Z6360 u88 88)⟩,⟨(R u7 Z725 7),(R u57 (R u45 Z2095 45) 57),Z3866,Z6856⟩,⟨(R u29 Z1032 29),Z2432,Z5401,(R u29 Z1032 29)⟩,⟨(R u28 Z1349 28),Z2916,Z6040,(R u28 Z1349 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1389 u92 92),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R Z6060 u88 88)⟩,⟨Z387,(R u36 Z1836 36),Z3428,Z6392⟩,⟨(R Z780 u12 12),(R u121 Z2125 121),Z3876,Z6865⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z2452 u127 127),(R (R Z5433 u32 32) u96 96),(R (R Z1074 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z64 65),(R u62 (R u29 Z1509 29) 62),Z3018,Z6144⟩,⟨Z483,Z1954,Z3591,Z6472⟩,⟨Z885,Z2210,Z5010,(R Z7518 u88 88)⟩,⟨Z1129,(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127),Z1129⟩⟩,⟨⟨(R Z270 u5 5),(R u65 Z1700 65),(R u126 (R u121 Z3155 121) 126),(R (R Z6228 u52 52) u75 75)⟩,⟨(R u45 (R u29 Z609 29) 45),(R u71 Z2007 71),Z3763,Z6588⟩,⟨Z948,(R u36 Z2253 36),(R (R Z5209 u32 32) u96 96),Z7808⟩,⟨(R u71 Z1175 71),Z2767,(R (R Z5787 u63 63) u127 127),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1765,Z3352,(R Z6300 u80 80)⟩,⟨(R (R Z704 u80 80) u94 94),(R u36 Z2048 36),Z3830,Z6680⟩,⟨(R u28 Z987 28),(R u45 Z2310 45),(R (R Z5345 u32 32) u96 96),(R u28 Z987 28)⟩,⟨(R u28 Z1290 28),(R (R Z2872 u115 115) u127 127),Z5980,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1393 u75 75),(R u121 Z2955 121),Z6084⟩,⟨(R u65 Z431 65),Z1871,Z3495,Z6416⟩,⟨(R u1 Z814 1),(R (R Z2159 u46 46) u58 58),Z3881,(R Z7170 u52 52)⟩,⟨Z1078,(R (R Z2480 u46 46) u64 64),(R (R Z5480 u63 63) u127 127),Z1078⟩⟩,⟨⟨(R u65 Z69 65),(R u62 Z1520 62),(R u57 (R u51 Z3032 51) 57),(R Z6172 u75 75)⟩,⟨Z491,Z1976,Z3656,(R Z6488 u52 52)⟩,⟨Z902,(R Z2237 u75 75),(R (R Z5087 u63 63) u127 127),(R (R Z7586 u52 52) u88 88)⟩,⟨(R u7 Z1139 7),(R (R u51 (R Z2634 u49 49) 51) u52 52),(R (R Z5636 u32 32) u96 96),(R u7 Z1139 7)⟩⟩,⟨⟨Z292,Z1712,(R u126 Z3207 126),Z6244⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u71 Z2016 71),Z3780,Z6604⟩,⟨(R (R Z968 u67 67) u115 115),Z2269,(R (R Z5240 u32 32) u96 96),(R Z7825 u52 52)⟩,⟨Z1205,(R u126 Z2806 126),(R (R Z5815 u63 63) u127 127),Z1205⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z1815 u67 67) u100 100) u115 115),Z3372,(R Z6324 u80 80)⟩,⟨(R u7 Z713 7),(R Z2078 u100 100),Z3854,(R Z6712 u52 52)⟩,⟨Z1012,(R u126 Z2388 126),Z5370,Z1012⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z2877 u115 115) u127 127),Z6008,(R (R Z1336 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u28 Z1409 28),(R u121 Z2960 121),(R Z6104 u75 75)⟩,⟨(R u76 Z470 76),Z1909,Z3505,Z6432⟩,⟨(R u65 Z849 65),Z2185,(R (R Z4939 u32 32) u96 96),(R (R Z7225 u52 52) u75 75)⟩,⟨Z1087,(R (R Z2503 u80 80) u128 128),(R (R Z5599 u32 32) u96 96),Z1087⟩⟩,⟨⟨Z141,(R (R (R Z1603 u93 93) u96 96) u127 127),(R u121 Z3048 121),(R Z6188 u75 75)⟩,⟨(R Z519 u3 3),(R u7 Z1986 7),Z3708,(R Z6512 u88 88)⟩,⟨(R Z914 u114 114),(R Z2241 u75 75),(R (R Z5118 u32 32) u96 96),(R Z7603 u52 52)⟩,⟨(R u7 Z1146 7),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R Z5650 u32 32) u96 96),(R u7 Z1146 7)⟩⟩,⟨⟨(R Z296 u69 69),(R u50 (R u36 Z1728 36) 50),Z3320,Z6264⟩,⟨Z654,(R u71 Z2022 71),Z3789,Z6632⟩,⟨(R u28 Z972 28),(R u76 Z2275 76),(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),(R Z7846 u52 52)⟩,⟨(R u57 Z1239 57),(R u126 Z2818 126),(R (R Z5871 u63 63) u127 127),(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z340 7),(R u36 Z1820 36),Z3382,(R Z6348 u80 80)⟩,⟨(R u7 Z720 7),Z2083,Z3861,(R Z6831 u88 88)⟩,⟨(R (R Z1022 u88 88) u92 92),(R u126 Z2394 126),Z5383,(R (R Z1022 u88 88) u92 92)⟩,⟨Z1341,(R (R (R Z2900 u52 52) u54 54) u64 64),Z6028,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u29 Z1461 29),(R u121 Z2964 121),Z6120⟩,⟨(R u76 Z479 76),(R (R Z1923 u69 69) u109 109),Z3547,(R Z6452 u88 88)⟩,⟨Z864,Z2189,(R (R Z4984 u32 32) u96 96),(R (R Z7263 u52 52) u75 75)⟩,⟨(R (R Z1124 u88 88) u94 94),(R u121 Z2550 121),(R (R Z5608 u32 32) u96 96),(R (R Z1124 u88 88) u94 94)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u1 Z1672 1),Z3105,(R Z6208 u75 75)⟩,⟨(R (R (R u76 (R Z595 u75 75) 76) u80 80) u92 92),(R u7 Z1993 7),Z3722,Z6572⟩,⟨(R u51 Z926 51),Z2245,Z5158,Z7778⟩,⟨(R u71 Z1169 71),(R (R (R Z2740 u49 49) u54 54) u61 61),Z5736,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1759 u100 100) u114 114),Z3331,Z6284⟩,⟨(R (R Z699 u80 80) u94 94),(R u36 Z2041 36),Z3806,Z6656⟩,⟨(R u28 Z978 28),(R u76 Z2284 76),(R (R Z5326 u63 63) u127 127),(R u28 Z978 28)⟩,⟨(R u121 Z1270 121),Z2828,(R Z5964 u75 75),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z344 7),(R u36 Z1827 36),Z3388,Z6368⟩,⟨(R u71 Z745 71),(R u121 Z2112 121),Z3868,Z6858⟩,⟨(R Z1046 u5 5),Z2434,(R (R Z5414 u63 63) u127 127),(R Z1046 u5 5)⟩,⟨Z1353,(R (R Z2926 u88 88) u128 128),(R Z6044 u80 80),Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1390 u75 75) u92 92),(R u121 Z2952 121),Z6068⟩,⟨(R u1 Z389 1),(R (R u36 Z1839 36) u52 52),Z3469,Z6400⟩,⟨(R Z782 u32 32),Z2138,Z3877,(R Z6867 u52 52)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z2453 u109 109) u127 127),(R (R Z5436 u32 32) u96 96),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u65 Z65 65),(R u62 (R u29 Z1510 29) 62),(R u57 (R u51 Z3020 51) 57),Z6148⟩,⟨Z484,Z1957,Z3596,Z6476⟩,⟨Z891,Z2213,(R (R Z5053 u63 63) u127 127),(R Z7550 u52 52)⟩,⟨(R u7 Z1132 7),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R Z5618 u32 32) u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨(R Z271 u5 5),(R u65 Z1701 65),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R Z6232 u75 75)⟩,⟨(R u45 (R u29 Z615 29) 45),(R u71 Z2010 71),Z3775,Z6592⟩,⟨(R Z964 u67 67),Z2254,(R (R Z5236 u32 32) u96 96),(R Z7810 u52 52)⟩,⟨(R Z1177 u88 88),Z2770,(R (R Z5788 u63 63) u127 127),(R Z1177 u88 88)⟩⟩,⟨⟨(R u71 Z332 71),(R u51 (R u36 Z1773 36) 51),Z3353,(R Z6304 u80 80)⟩,⟨Z705,Z2054,Z3833,Z6688⟩,⟨Z999,(R u45 Z2313 45),(R (R Z5349 u32 32) u96 96),Z999⟩,⟨(R u28 Z1299 28),(R (R Z2873 u115 115) u127 127),Z5984,(R u28 Z1299 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1396 28),(R u121 Z2956 121),Z6086⟩,⟨Z440,(R u45 Z1879 45),Z3498,Z6420⟩,⟨(R u1 Z823 1),(R (R Z2162 u46 46) u58 58),(R (R Z4908 u32 32) u96 96),(R Z7220 u75 75)⟩,⟨Z1079,Z2482,(R (R Z5493 u63 63) u127 127),Z1079⟩⟩,⟨⟨(R u65 Z70 65),Z1553,(R u57 (R u51 Z3033 51) 57),(R (R Z6176 u75 75) u80 80)⟩,⟨(R (R Z514 u3 3) u12 12),Z1977,Z3658,Z6492⟩,⟨Z904,(R Z2238 u75 75),(R (R Z5089 u32 32) u96 96),Z7598⟩,⟨(R u7 Z1141 7),(R (R u51 (R Z2635 u49 49) 51) u52 52),(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127),(R u7 Z1141 7)⟩⟩,⟨⟨Z293,(R u50 (R u36 Z1715 36) 50),(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6248⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u71 Z2018 71),Z3782,Z6608⟩,⟨(R (R Z969 u67 67) u115 115),Z2271,(R (R Z5243 u32 32) u96 96),(R Z7828 u52 52)⟩,⟨(R Z1206 u32 32),(R u126 Z2807 126),(R (R Z5816 u63 63) u127 127),(R Z1206 u32 32)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z1816 u67 67) u100 100) u115 115),Z3373,(R Z6328 u80 80)⟩,⟨(R u7 Z714 7),(R Z2079 u100 100),Z3858,Z6802⟩,⟨(R (R Z1017 u88 88) u92 92),(R u126 Z2390 126),Z5371,(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z1337 u92 92) u94 94),Z2878,Z6014,(R (R Z1337 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R u121 Z2961 121),Z6108⟩,⟨Z472,(R (R Z1919 u69 69) u109 109),Z3519,Z6436⟩,⟨(R u65 Z854 65),Z2186,(R (R Z4953 u32 32) u96 96),(R Z7258 u75 75)⟩,⟨Z1088,(R (R Z2504 u80 80) u128 128),(R (R Z5605 u32 32) u96 96),Z1088⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z1604 u96 96) u127 127),(R u121 Z3060 121),(R (R Z6192 u75 75) u88 88)⟩,⟨(R u76 Z587 76),(R u7 Z1987 7),Z3712,(R Z6516 u88 88)⟩,⟨(R Z915 u114 114),Z2242,(R (R Z5120 u32 32) u96 96),Z7613⟩,⟨(R u7 Z1148 7),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z304 7),(R u50 Z1729 50),Z3322,Z6268⟩,⟨Z657,(R u71 Z2023 71),Z3801,Z6636⟩,⟨Z973,(R u76 Z2278 76),Z5266,(R Z7848 u52 52)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z2821 u114 114),(R (R Z5872 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R u36 Z1822 36),Z3384,Z6352⟩,⟨(R u7 Z722 7),(R u57 Z2086 57),Z3862,(R Z6835 u88 88)⟩,⟨Z1023,(R u45 Z2402 45),Z5388,Z1023⟩,⟨(R u28 Z1346 28),(R (R (R Z2904 u52 52) u54 54) u64 64),Z6032,(R u28 Z1346 28)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u29 Z1469 29) u61 61),(R u126 (R u121 Z2992 121) 126),Z6124⟩,⟨(R u76 Z480 76),Z1924,Z3548,Z6460⟩,⟨(R u50 Z877 50),Z2194,(R (R Z4987 u32 32) u96 96),(R Z7273 u75 75)⟩,⟨(R (R Z1126 u88 88) u94 94),(R u121 Z2551 121),(R (R Z5610 u32 32) u96 96),(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨Z247,(R u65 Z1689 65),(R (R Z3119 u92 92) u128 128),(R Z6212 u75 75)⟩,⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R u7 Z1995 7),Z3733,Z6576⟩,⟨(R u51 Z932 51),(R u36 Z2247 36),(R (R Z5164 u63 63) u127 127),Z7798⟩,⟨(R u71 Z1171 71),(R (R (R Z2741 u49 49) u54 54) u61 61),Z5750,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1761 u100 100) u114 114),Z3335,(R Z6288 u52 52)⟩,⟨(R (R Z701 u80 80) u94 94),(R u36 Z2042 36),Z3823,Z6660⟩,⟨(R u28 Z981 28),(R u76 Z2287 76),(R (R Z5341 u32 32) u96 96),(R u28 Z981 28)⟩,⟨(R u121 Z1271 121),Z2829,Z5968,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z361 71),(R u36 Z1829 36),Z3422,Z6376⟩,⟨(R u71 Z746 71),(R u121 Z2117 121),Z3873,Z6859⟩,⟨Z1056,(R (R Z2448 u109 109) u127 127),Z5415,Z1056⟩,⟨Z1358,(R (R Z2928 u88 88) u128 128),Z6048,Z1358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15111 ok15111)
