import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29813 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634058110177997701172) (lf 155653) (lf 155653)) (node (lf 10994736881380318609451) (lf 1103492970118201376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 9003002017000365523092) (lf 7674737324360576057356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 8191327250706466537534) (lf 3293463) (lf 3293463))) (node (node (lf 5435957257) (lf 119859250413626) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1130534361507938372) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 7674755344256643710998) (lf 1843297) (lf 1843297)) (lf 3342667)) (node (node (lf 10404369013426501156891) (lf 9150666041026793046100) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 5033746499) (lf 8781343808202534502408) (lf 5033746499) (lf 5033746499)) (node (lf 9224444023324234498250) (lf 7674737335355692335136) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506559)) (node (node (lf 12013838499) (lf 1130534357481406472) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 1044949471886704648) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007157) (lf 1044949473899970598) (lf 2007157) (lf 2007157)) (lf 8633995053186144632872))) (node (node (node (lf 1409359877) (lf 128655343566906) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458380) (lf 1130500274633703462) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510288981) (lf 7453232284685629177876) (lf 6510288981) (lf 6510288981)) (node (lf 3293473) (lf 1044957172494745668) (lf 3293473) (lf 3293473))) (node (node (lf 14161207443) (lf 112163071557696) (lf 14161207443) (lf 14161207443)) (node (lf 8120705077) (lf 1130525566220091472) (lf 8120705077) (lf 8120705077)) (node (lf 1013431976714698912) (lf 7674593216869081333786) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490139)) (node (node (lf 1279039888305635348) (lf 136354475212896) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412128323) (lf 6272640657369000624136) (lf 46734412128323) (lf 46734412128323)) (node (lf 7584210991) (lf 1071984265401319456) (lf 7584210991) (lf 7584210991)) (lf 128653330300956)) (node (node (lf 99517413499013) (lf 1130534357749841932) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707800064226900869260) (lf 7305577262904345001996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905574121688) (lf 1044943976610185258) (lf 136905574121688) (lf 136905574121688)) (lf 8633886968994110799916))) (node (node (node (lf 11074183301) (lf 128656551526476) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1103492970789290026) (lf 3288719403) (lf 3288719403)) (node (lf 1558295504352788506) (lf 7010456384819777716246) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 8191327260602071187536) (lf 3309867) (lf 3309867))) (node (node (lf 12147925125) (lf 8634112159970596012096) (lf 12147925125) (lf 12147925125)) (node (lf 105015911211163) (lf 6124949611188743929864) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805726957799) (lf 8191264180520473935898) (lf 135805726957799) (lf 135805726957799)) (lf 3309935)) (node (node (lf 990879889489035404) (lf 137999447662624) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5973270597) (lf 7305703361494888349704) (lf 5973270597) (lf 5973270597)) (node (lf 132507192107185) (lf 7674755351953225105444) (lf 132507192107185) (lf 132507192107185)) (lf 8634058096983858167836)) (node (node (lf 15436406946) (lf 1130493676490096662) (lf 15436406946) (lf 15436406946)) (node (lf 6510223437) (lf 7305631306099873546252) (lf 6510223437) (lf 6510223437)) (node (lf 3219847) (lf 1044942877501194288) (lf 3219847) (lf 3219847)) (lf 136350985551916))) (node (node (node (lf 112711552966797) (lf 1917034) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695639569) (lf 138004279984176) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832853149) (lf 8781397859094644441110) (lf 14832853149) (lf 14832853149)) (lf 3473723)) (node (node (lf 14563942549) (lf 9150666036628746534988) (lf 14563942549) (lf 14563942549)) (node (lf 1564858) (lf 6493929528659879837704) (lf 1564858) (lf 1564858)) (node (lf 132506789404841) (lf 7453277327278972731424) (lf 132506789404841) (lf 132506789404841)) (lf 3449251)) (node (node (lf 10625756967207516225564) (lf 1130494775062216712) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1486246157188948034) (lf 8191237149027105013768) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2023669) (lf 7305793449980110340134) (lf 2023669) (lf 2023669)) (lf 98967321215016)) (node (node (lf 128104984289447) (lf 1130496975293464602) (lf 128104984289447) (lf 128104984289447)) (node (lf 745555) (lf 7969759128750899150860) (lf 745555) (lf 745555)) (node (lf 3260685) (lf 1044942878440718398) (lf 3260685) (lf 3260685)) (lf 8043645206227906461748)))) (node (node (node (node (lf 548883) (lf 128654940913716) (lf 548883) (lf 548883)) (node (lf 129205167022243) (lf 1130534359092019232) (lf 129205167022243) (lf 129205167022243)) (node (lf 5973270551) (lf 7969903243938975268876) (lf 5973270551) (lf 5973270551)) (node (lf 3277083) (lf 1071984267414585406) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 9150566947541339553850) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 134705745281094) (lf 12550824099) (lf 12550824099)) (node (lf 53332287299617) (lf 8191291199919214952470) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 120409073885339) (lf 9150593986731289870426) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644392003) (lf 7231844327605877866504) (lf 6644392003) (lf 6644392003)) (node (lf 9224444022773874507946) (lf 8781541979780278698016) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 7822176177757792567324)) (node (node (lf 15235080355) (lf 1130488178260787212) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 8781623031379431981064) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 7453277332776530870314) (lf 2040053) (lf 2040053)) (lf 119858042454056))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 1103492970520854566) (lf 130304007577771) (lf 130304007577771)) (node (lf 136904298930389) (lf 7453340371076686266388) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227941) (lf 7969930297422576746566) (lf 3227941) (lf 3227941))) (node (node (lf 46732801187861) (lf 8634031095177303195712) (lf 46732801187861) (lf 46732801187861)) (node (lf 171531867521076) (lf 1130534362313244752) (lf 171531867521076) (lf 171531867521076)) (node (lf 7181492323) (lf 7453340374375221149722) (lf 7181492323) (lf 7181492323)) (lf 3408225)) (node (node (lf 88521223397525) (lf 128658296356966) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924366530) (lf 7674593206973476683784) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507192090855) (lf 7969759141945038684196) (lf 132507192090855) (lf 132507192090855)) (lf 8043618171436002656284)) (node (node (lf 810740302977712260) (lf 1130496974890811412) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1712331) (lf 8191020978444014092300) (lf 1712331) (lf 1712331)) (node (lf 3113076) (lf 8191264189316566958122) (lf 3113076) (lf 3113076)) (lf 1409068))) (node (node (node (lf 2751602697) (lf 126458065109076) (lf 2751602697) (lf 2751602697)) (node (lf 3154468903) (lf 1130525563669954602) (lf 3154468903) (lf 3154468903)) (node (lf 121510733439131) (lf 6125039690877872898070) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522861) (lf 8781650092559614853200) (lf 3522861) (lf 3522861))) (node (node (lf 117110136348821) (lf 9150666030031676768320) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126002723126591642) (lf 7674476113383164837896) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 128108608413863) (lf 1044953871141240858) (lf 128108608413863) (lf 128108608413863)) (lf 3441009)) (node (node (lf 6375612447) (lf 138001460928574) (lf 6375612447) (lf 6375612447)) (node (lf 5973270537) (lf 7231979435594699227144) (lf 5973270537) (lf 5973270537)) (node (lf 132507057856721) (lf 8191327236412815376420) (lf 132507057856721) (lf 132507057856721)) (lf 9150593952646429409308)) (node (node (lf 22542605918217) (lf 1130507970141470742) (lf 22542605918217) (lf 22542605918217)) (node (lf 7584096337) (lf 7231862344203410636812) (lf 7584096337) (lf 7584096337)) (node (lf 3318163) (lf 8191246178216592326704) (lf 3318163) (lf 3318163)) (lf 112162266251316))) (node (node (node (lf 112161730035853) (lf 131956831289446) (lf 112161730035853) (lf 112161730035853)) (node (lf 91882494649641645491191824) (lf 1103492972131467326) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832804045) (lf 7453277321781414592534) (lf 14832804045) (lf 14832804045)) (lf 3244351)) (node (node (lf 118757994446996) (lf 9150566961834990714964) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738356162593) (lf 7674521149379438624776) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957033582760) (lf 7453340377673756033056) (lf 131957033582760) (lf 131957033582760)) (lf 3375485)) (node (node (lf 15100813469) (lf 1130507969201946632) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221763) (lf 7674737322161552801800) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 1044942876830105638) (lf 2007219) (lf 2007219)) (lf 116559507521576)) (node (node (lf 128104447385737) (lf 1103492969715548186) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698569923) (lf 7969786150348663422988) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7969885257028256448574) (lf 3244303) (lf 3244303)) (lf 8633995059783214399540)))) (node (node (node (node (lf 1335429) (lf 9150620987438333214772) (lf 1335429) (lf 1335429)) (node (lf 1053944578930204834) (lf 1130507971080994852) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1540282755513466902) (lf 1044953870201716748) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3391773) (lf 1044946177378304068) (lf 3391773) (lf 3391773))) (node (node (lf 3422773267) (lf 128655343566906) (lf 3422773267) (lf 3422773267)) (node (lf 3557072917) (lf 1130517869235929162) (lf 3557072917) (lf 3557072917)) (node (lf 123710025212121) (lf 1071984264730230806) (lf 123710025212121) (lf 123710025212121)) (lf 3490133)) (node (node (lf 119859250954395) (lf 136354072559706) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235326147) (lf 1044923083607244808) (lf 15235326147) (lf 15235326147)) (node (lf 16175177933) (lf 8781559994178788212768) (lf 16175177933) (lf 16175177933)) (lf 8633850931400998748188)) (node (node (lf 88253503491431971867082756) (lf 1130496974353940492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 5682263784414951669772) (lf 130306155323589) (lf 130306155323589)) (node (lf 16645021926) (lf 7969849217236121141290) (lf 16645021926) (lf 16645021926)) (lf 126455112319016))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 134705745018918) (lf 130304007577765) (lf 130304007577765)) (node (lf 136354476007636) (lf 7969876226739257507860) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 8191327255104513048646) (lf 3227943) (lf 3227943))) (node (node (lf 10537312403) (lf 8486484164185122619456) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 138004280361054) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 7453367395972985421850) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 121506572230797) (lf 136355146301546) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 7231889363602151653384) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436268774) (lf 7453340379872779288612) (lf 131957436268774) (lf 131957436268774)) (lf 105563585773596)) (node (node (lf 10847144907794660253730) (lf 1130514567077117972) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1663175) (lf 7453160222693544607756) (lf 1663175) (lf 1663175)) (node (lf 137455329968348) (lf 7231979457584931782704) (lf 137455329968348) (lf 137455329968348)) (lf 8043618180232095678508))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1130507971886301232) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 1044923084546768918) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260721) (lf 1071984269562069086) (lf 3260721) (lf 3260721))) (node (node (lf 1237138) (lf 123158993305676) (lf 1237138) (lf 1237138)) (node (lf 4362592287) (lf 8781280757807751200776) (lf 4362592287) (lf 4362592287)) (node (lf 135805189808295) (lf 1044925284241145888) (lf 135805189808295) (lf 135805189808295)) (lf 3359091)) (node (node (lf 4228112407) (lf 138003608412254) (lf 4228112407) (lf 4228112407)) (node (lf 5973352457) (lf 7969849198544423469064) (lf 5973352457) (lf 5973352457)) (node (lf 1085498367919587536) (lf 7231916401692590342182) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 136349911810076)) (node (node (lf 3288670245) (lf 1130517865746268182) (lf 3288670245) (lf 3288670245)) (node (lf 12396716473473078755344) (lf 7969732107153134878732) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3178761) (lf 8781560002974881234992) (lf 3178761) (lf 3178761)) (lf 1474612))) (node (node (node (lf 385055) (lf 105565599039546) (lf 385055) (lf 385055)) (node (lf 132504104607917) (lf 972881980969123902) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 8191210135125922136086) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 1269787) (lf 9150593983432754987092) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 5903651732698609958920) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076801099) (lf 1044939577892519968) (lf 61030076801099) (lf 61030076801099)) (lf 3473789)) (node (node (lf 1335331) (lf 1130514566271811592) (lf 1335331) (lf 1335331)) (node (lf 15772246211) (lf 8781541966586139164680) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 1044943976341749798) (lf 2023603) (lf 2023603)) (lf 128654135607336)) (node (node (lf 1044931881915957384) (lf 138004279803930) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933972254741) (lf 8191210129628363997196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 7674755366246876266558) (lf 3178773) (lf 3178773)) (lf 8265096207105371308084)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1130525563267301412) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901717) (lf 7010483405318030360596) (lf 8120901717) (lf 8120901717)) (node (lf 3178785) (lf 8781587035567761784900) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 8855473085556978401338) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751380) (lf 134705745313866) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890896033) (lf 7674566195271317061658) (lf 123709890896033) (lf 123709890896033)) (lf 3490135)) (node (node (lf 18143888236565) (lf 9150639022727563657306) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 7305649318299359805448) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 8781587015776552484896) (lf 1957999) (lf 1957999)) (lf 8633886960198017777692)) (node (node (lf 99517145063587) (lf 1130514566540247052) (lf 99517145063587) (lf 99517145063587)) (node (lf 121509793800333) (lf 6272559594774731063308) (lf 121509793800333) (lf 121509793800333)) (node (lf 1121531563521933528) (lf 7674728333653995716650) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 98967589650476))) (node (node (node (lf 13221568645) (lf 116561923440716) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 855777395541000234) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 50033349713947) (lf 7969903248337021779988) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 8781650087062056714310) (lf 3162411) (lf 3162411))) (node (node (lf 117110136283283) (lf 9150593972437638709312) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 5460866824533992112136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1612349146651181126) (lf 7969885237237047148570) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3441003)) (node (node (lf 720662262378037388) (lf 9150666053121420951658) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 843847) (lf 7969759126551875895304) (lf 843847) (lf 843847)) (node (lf 202317723713584) (lf 1044942876695887908) (lf 202317723713584) (lf 202317723713584)) (lf 9150503880653881835548)) (node (node (lf 11275657378) (lf 134705744871444) (lf 11275657378) (lf 11275657378)) (node (lf 1958087) (lf 7453178237092054122508) (lf 1958087) (lf 1958087)) (node (lf 25636356158) (lf 1044939578966261808) (lf 25636356158) (lf 25636356158)) (lf 123156845821996))) (node (node (node (lf 9887797121270329483268) (lf 128657893703776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055115281) (lf 1130517867491098672) (lf 26941055115281) (lf 26941055115281)) (node (lf 9224371956382669815962) (lf 6272640665065582018582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211577)) (node (node (lf 10805764233) (lf 128656551526476) (lf 10805764233) (lf 10805764233)) (node (lf 12886466746) (lf 5682272789415183171592) (lf 12886466746) (lf 12886466746)) (node (lf 9076843046387410583718) (lf 7674593220167616217120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619)) (node (node (lf 35736342732817) (lf 1130485978969063432) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829979607107) (lf 7305793433487435923464) (lf 58829979607107) (lf 58829979607107)) (node (lf 1085497268139327664) (lf 1044931881713664038) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 7822194198753371848744)) (node (node (lf 97318121824421) (lf 1130534358420930582) (lf 97318121824421) (lf 97318121824421)) (node (lf 131956429430988) (lf 1044926382410612748) (lf 131956429430988) (lf 131956429430988)) (node (lf 3293449) (lf 7305793463174249873470) (lf 3293449) (lf 3293449)) (lf 136351522422836))) (node (node (node (lf 3288473613) (lf 8043699252721969889338) (lf 3288473613) (lf 3288473613)) (node (lf 131954281685164) (lf 138004280098878) (lf 131954281685164) (lf 131954281685164)) (node (lf 778331) (lf 7674728322658879438870) (lf 778331) (lf 778331)) (lf 3162443)) (node (node (lf 32437673615379) (lf 136353669906516) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953452704) (lf 7453178234893030866952) (lf 12953452704) (lf 12953452704)) (node (lf 1630363545429098538) (lf 7969876233336327274528) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)) (node (node (lf 3422904355) (lf 1130522262853320712) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921925) (lf 1044946173351772168) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 1044946175365038118) (lf 1859795) (lf 1859795)) (lf 105564391079976)) (node (node (lf 58827831877675) (lf 1130496975696117792) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486509076) (lf 7969876222341210996748) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162391) (lf 7969930293024530235454) (lf 3162391) (lf 3162391)) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 286725) (lf 123157382692916) (lf 286725) (lf 286725)) (node (lf 10994736881380318601250) (lf 1130514567882424352) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9003002018649834291348) (lf 7969885229540465754124) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162395) (lf 1044953873557159998) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 8486484160886587736122) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1130514570432561222) (lf 12550840499) (lf 12550840499)) (node (lf 53332690018385) (lf 7969903249436533407766) (lf 53332690018385) (lf 53332690018385)) (lf 3457357)) (node (node (lf 10404369013426366930962) (lf 123159932829786) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 5570617411) (lf 6051252706886319079432) (lf 5570617411) (lf 5570617411)) (node (lf 9224444023324234498218) (lf 7969885240535582031904) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 6641584557038233780252)) (node (node (lf 15235063971) (lf 1103463281961631756) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 8781587002582412951560) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 991349) (lf 1044953871946547238) (lf 991349) (lf 991349)) (lf 9150503887250951602216))) (node (node (node (lf 2483101701) (lf 131953878499386) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 1130507971215212582) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526963769429) (lf 7453250299084138692628) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 1071984267817238596) (lf 3326241) (lf 3326241))) (node (node (lf 12013756563) (lf 8043735284817523802176) (lf 12013756563) (lf 12013756563)) (node (lf 8120606761) (lf 134705745363024) (lf 8120606761) (lf 8120606761)) (node (lf 1013431976446263456) (lf 7453250302382673575962) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539291)) (node (node (lf 1279039888305635340) (lf 8855491120846208843872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5704884293) (lf 7231871349203642138632) (lf 5704884293) (lf 5704884293)) (node (lf 7449960551) (lf 7453232293481722200100) (lf 7449960551) (lf 7449960551)) (lf 136349911810076)) (node (node (lf 6641602578041397330052) (lf 1130488178797658132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854109071898132620) (lf 7453151215494289850380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056427) (lf 8781541985277836836906) (lf 2056427) (lf 2056427)) (lf 9150395803058917769260))) (node (node (node (lf 13221666949) (lf 131955086458956) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1130514568553513002) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287405265141786) (lf 7305604289999667413014) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326251) (lf 1044953874765119568) (lf 3326251) (lf 3326251))) (node (node (lf 14295408773) (lf 8855473088855513284672) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 7231754255613330292744) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 131407277777095) (lf 1044946174559731738) (lf 131407277777095) (lf 131407277777095)) (lf 3342703)) (node (node (lf 2214846491) (lf 137999716098084) (lf 2214846491) (lf 2214846491)) (node (lf 4765294601) (lf 7453277314084833198088) (lf 4765294601) (lf 4765294601)) (node (lf 132507192074449) (lf 8191264186018032074788) (lf 132507192074449) (lf 132507192074449)) (lf 9150566931048665137180)) (node (node (lf 1384489) (lf 1130494776001740822) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 7453205258689818394636) (lf 7583965261) (lf 7583965261)) (node (lf 3227907) (lf 7453376415266868084784) (lf 3227907) (lf 3227907)) (lf 9150638997438796218412))) (node (node (node (lf 94568470126724) (lf 1966192) (lf 94568470126724) (lf 94568470126724)) (node (lf 91880723694654925561987088) (lf 1130534360165761072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101305045) (lf 7453250300183650320406) (lf 15101305045) (lf 15101305045)) (lf 3506491)) (node (node (lf 14563844233) (lf 8265123246295321624660) (lf 14563844233) (lf 14563844233)) (node (lf 1581121) (lf 7231799291609604079624) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 7969786161343779700768) (lf 136904835915945) (lf 136904835915945)) (lf 3506553)) (node (node (lf 10625756967207516225552) (lf 1130496974085505032) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758980291) (lf 1044942874816839688) (lf 13758980291) (lf 13758980291)) (node (lf 2056437) (lf 7453367402570055188518) (lf 2056437) (lf 2056437)) (lf 98967321215016)) (node (node (lf 128104447402121) (lf 1130500273828397082) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698586323) (lf 1044928581433901068) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 8781532989073698357310) (lf 3293453) (lf 3293453)) (lf 105565196386356)))) (node (node (node (node (lf 548899) (lf 131953475846196) (lf 548899) (lf 548899)) (node (lf 102266125508770) (lf 1130494776941264932) (lf 102266125508770) (lf 102266125508770)) (node (lf 6376022087) (lf 1044946173620207628) (lf 6376022087) (lf 6376022087)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 138004280164422) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401457315920) (lf 1044949472826228758) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375445)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 7305631303900850290696) (lf 13356277955) (lf 13356277955)) (node (lf 16175177963) (lf 7674755349754201849888) (lf 16175177963) (lf 16175177963)) (lf 92369446043676)) (node (node (lf 12013887651) (lf 1130491476795719692) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 1044957168468213768) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7969786166841337839658) (lf 2007253) (lf 2007253)) (lf 8486484150990983086120))) (node (node (node (lf 4630618117) (lf 119859653066816) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1130514568285077542) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 7969849205141493235732) (lf 15101272277) (lf 15101272277)) (node (lf 3309861) (lf 8191291226307494019142) (lf 3309861) (lf 3309861))) (node (node (lf 10182836931262867980292) (lf 9150539929242110165056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 171531867422760) (lf 1130525566756962392) (lf 171531867422760) (lf 171531867422760)) (node (lf 15772475619) (lf 7969849208440028119066) (lf 15772475619) (lf 15772475619)) (lf 3440993)) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (node (lf 954875284410613892) (lf 7969741112153366380552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194347) (lf 7453277329477995986980) (lf 16175194347) (lf 16175194347)) (lf 102265050841116)) (node (node (lf 810742502000967812) (lf 1130500273425743892) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 1044916486805815308) (lf 1712327) (lf 1712327)) (node (lf 2056429) (lf 1044946175633473578) (lf 2056429) (lf 2056429)) (lf 126455380754476))) (node (node (node (lf 1188972292932182020) (lf 128657088397396) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 4228243499) (lf 134705745051690) (lf 4228243499) (lf 4228243499)) (node (lf 121510733373595) (lf 7010483406417541988374) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178801) (lf 1071984268622544976) (lf 3178801) (lf 3178801))) (node (node (lf 117110136283269) (lf 116561923440716) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 7969624018563054534664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 127008828350631) (lf 7305649331493499338784) (lf 127008828350631) (lf 127008828350631)) (lf 3457393)) (node (node (lf 2080595991) (lf 138001997799494) (lf 2080595991) (lf 2080595991)) (node (lf 5973352517) (lf 7305766411889671651336) (lf 5973352517) (lf 5973352517)) (node (lf 132507057856689) (lf 1044953871812329508) (lf 132507057856689) (lf 132507057856689)) (lf 126454307012636)) (node (node (lf 3288670247) (lf 1130512368188047382) (lf 3288670247) (lf 3288670247)) (node (lf 6510223377) (lf 7305649320498383061004) (lf 6510223377) (lf 6510223377)) (node (lf 3416479) (lf 7674755358550294872112) (lf 3416479) (lf 3416479)) (lf 116560312827956))) (node (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91882494649641645491159056) (lf 1130514569895690302) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832803997) (lf 7969786155846221561878) (lf 14832803997) (lf 14832803997)) (lf 3277119)) (node (node (lf 118757323341960) (lf 123159530176596) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362477601) (lf 7969669054559328321544) (lf 4362477601) (lf 4362477601)) (node (lf 136355080093864) (lf 7674701306558673305632) (lf 136355080093864) (lf 136355080093864)) (lf 3391869)) (node (node (lf 123708011454621) (lf 1130511267736879112) (lf 123708011454621) (lf 123708011454621)) (node (lf 129206375243971) (lf 7969885227341442498568) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056439) (lf 7453376409769309945894) (lf 2056439) (lf 2056439)) (lf 123156577386536)) (node (node (lf 128104984289417) (lf 1130514567479771162) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698569875) (lf 7231979437793722482700) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 8191246185913173721150) (lf 3260687) (lf 3260687)) (lf 8855355988668131672116)))) (node (node (node (node (lf 1597573) (lf 9150639001836842729524) (lf 1597573) (lf 1597573)) (node (lf 128655344099490) (lf 1130512369127571492) (lf 128655344099490) (lf 128655344099490)) (node (lf 1777753) (lf 7453160227091591118868) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 7969930296323065118788) (lf 3440925) (lf 3440925))) (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (node (lf 11363716796102272647188) (lf 999910175803162698) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025179345) (lf 6125039693076896153626) (lf 123710025179345) (lf 123710025179345)) (lf 3359063)) (node (node (lf 981886983818403986) (lf 8634112174264247173210) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13624729795) (lf 8781370829800298774536) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 7969930276531855818784) (lf 16175177901) (lf 16175177901)) (lf 7822230220953321111580)) (node (node (lf 10773096719422698307588) (lf 1130500272888872972) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114912724033677) (lf 5903624713299868942348) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 1044939578563608618) (lf 2039929) (lf 2039929)) (lf 128654135607336))) (node (node (node (lf 9463472261) (lf 128655746220096) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 138004279902246) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 7453376399873705295892) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 1044953874094030918) (lf 3260711) (lf 3260711))) (node (node (lf 12147925139) (lf 8634058116775067467840) (lf 12147925139) (lf 12147925139)) (node (lf 34638576115739) (lf 1130534363252768862) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772442787) (lf 1044942876024799258) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 88521223348365) (lf 136355548954736) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561924366468) (lf 7305676339897124077576) (lf 116561924366468) (lf 116561924366468)) (node (lf 1974385) (lf 7969849213937586257956) (lf 1974385) (lf 1974385)) (lf 8633941003393546321948)) (node (node (lf 1324114368224616482) (lf 1130517865612050452) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1827019) (lf 7674521151578461880332) (lf 1827019) (lf 1827019)) (node (lf 7449862207) (lf 7305766433879904206896) (lf 7449862207) (lf 7449862207)) (lf 8043645201829859950636))) (node (node (node (lf 42334217805837) (lf 128657491050586) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1130512369932877872) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675162) (lf 7305649325995941199894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309873)) (node (node (lf 10805764245) (lf 8634085144969901506636) (lf 10805764245) (lf 10805764245)) (node (lf 4228341807) (lf 7453151213295266594824) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 7231871362397781671968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 6375596055) (lf 138004682154094) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 8191210127429340741640) (lf 1663051) (lf 1663051)) (node (lf 1085498367919587504) (lf 7305703377987562766374) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8634112140179386712092)) (node (node (lf 26940786647049) (lf 1130522263792844822) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206733) (lf 7231871351402665394188) (lf 15101206733) (lf 15101206733)) (node (lf 3211529) (lf 7969930285327948841008) (lf 3211529) (lf 3211529)) (lf 126455917625396))) (node (node (node (lf 148437157003280) (lf 8486367067296275890234) (lf 148437157003280) (lf 148437157003280)) (node (lf 132504104607913) (lf 1130522266477199422) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510338139) (lf 1044939577221431318) (lf 6510338139) (lf 6510338139)) (lf 3440961)) (node (node (lf 32437673631771) (lf 126458065109076) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953567408) (lf 6125012661583527231496) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 7305793446681575456800) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 2617548835) (lf 936823497136144392) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 7674755336560062316552) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056419) (lf 7674755353052736733222) (lf 2056419) (lf 2056419)) (lf 131952670539816)) (node (node (lf 1044931881915941000) (lf 1130534358689366042) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12544308436063486623812) (lf 1044939576550342668) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195157) (lf 7969903271426765963326) (lf 3195157) (lf 3195157)) (lf 116560312827956)))) (node (node (node (node (lf 106663500726404) (lf 119859250413626) (lf 106663500726404) (lf 106663500726404)) (node (lf 24741897609229) (lf 134705745002532) (lf 24741897609229) (lf 24741897609229)) (node (lf 794713) (lf 7453205263087864905748) (lf 794713) (lf 794713)) (node (lf 3211553) (lf 8191327254005001420868) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 8855491099955487916090) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 138004280197194) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622460577) (lf 7453223280784909303834) (lf 123709622460577) (lf 123709622460577)) (lf 3359067)) (node (node (lf 18143888236557) (lf 126458870415456) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 7453223270889304653832) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 8191327234213792120864) (lf 62129856929895) (lf 62129856929895)) (lf 9150395794262824747036)) (node (node (lf 99517413499043) (lf 1130517865075179532) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886822541) (lf 6493920523659648335884) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905708437736) (lf 1044942877098541098) (lf 136905708437736) (lf 136905708437736)) (lf 7084360466799689891884))) (node (node (node (lf 10000375941) (lf 119860458373196) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1130507971483648042) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1558297154224275530) (lf 8781559987581718446100) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 1071984267951456326) (lf 3195179) (lf 3195179))) (node (node (lf 10537312389) (lf 128655746220096) (lf 10537312389) (lf 10537312389)) (node (lf 1414162721943142426) (lf 5534653800828964536328) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1612349146651181094) (lf 1044943975536443418) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3457387)) (node (node (lf 990879889489084564) (lf 137997837049864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503777987) (lf 1044928581165465608) (lf 15503777987) (lf 15503777987)) (node (lf 1657386792661942320) (lf 7453376408669798318116) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 116558702215196)) (node (node (lf 126455112851618) (lf 1130534358286712852) (lf 126455112851618) (lf 126455112851618)) (node (lf 1958111) (lf 7674539165976971395084) (lf 1958111) (lf 1958111)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371)) (lf 8634085127377715462188))) (node (node (node (lf 9887797121271134789636) (lf 131956428636256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62125695672361) (lf 1130522265537675312) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305051) (lf 7453232285785140805654) (lf 15101305051) (lf 15101305051)) (lf 3227961)) (node (node (lf 14563942551) (lf 131955086458956) (lf 14563942551) (lf 14563942551)) (node (lf 12886466746) (lf 5903633718300100444168) (lf 12886466746) (lf 12886466746)) (node (lf 9076870068535266164902) (lf 1044926383752790048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375481)) (node (node (lf 53330676293661) (lf 1130488177992351752) (lf 53330676293661) (lf 53330676293661)) (node (lf 1486237360156401730) (lf 7453367386077380771848) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 811091) (lf 7231979452087373643814) (lf 811091) (lf 811091)) (lf 8043555127638289121320)) (node (node (lf 92919941079177) (lf 1130491477735243802) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 7231889365801174908940) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7453367415764194721854) (lf 3178765) (lf 3178765)) (lf 102266661453876))) (node (node (node (lf 5435957261) (lf 116560715481146) (lf 5435957261) (lf 5435957261)) (node (lf 131954281685160) (lf 1130534361105285182) (lf 131954281685160) (lf 131954281685160)) (node (lf 6376087583) (lf 7674737329858134196246) (lf 6376087583) (lf 6376087583)) (lf 3195211)) (node (node (lf 50031738740763) (lf 8634112170965712289876) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 7674539163777948139528) (lf 1597507) (lf 1597507)) (node (lf 1630363545428901930) (lf 8191237162221244547104) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408255)) (node (node (lf 6644129827) (lf 1130525561388253192) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921869) (lf 8781559980984648679432) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 8781559997477323096102) (lf 1859763) (lf 1859763)) (lf 8633941009990616088616)) (node (node (lf 58827831894059) (lf 1130500274231050272) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406084) (lf 1044942875085275148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211543) (lf 8191291221909447508030) (lf 3211543) (lf 3211543)) (lf 8265123228703135580212))))) (node (node (node (node (node (lf 548869) (lf 8634085131775761973300) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 1130517866417356832) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376071239) (lf 1044943974596919308) (lf 6376071239) (lf 6376071239)) (node (lf 3195163) (lf 8781623061066245931070) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 8634058113476532584506) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1130517868967493702) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 1044946174291296278) (lf 53332690018337) (lf 53332690018337)) (lf 3490125)) (node (node (lf 10404369013426501148690) (lf 8634085152666482901082) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 6644359235) (lf 6125039683181291503624) (lf 6644359235) (lf 6644359235)) (node (lf 9224444023324234301610) (lf 8191246169420499304480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 92369446043676)) (node (node (lf 11476983971) (lf 1130484879725854732) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 8191327221019652587528) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958549) (lf 1044957170481479718) (lf 958549) (lf 958549)) (lf 116559507521576))) (node (node (node (lf 4630585349) (lf 136351925076026) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1130512369261789222) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120901717) (lf 7453277320681902964756) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 7674755370644922777670) (lf 3178789) (lf 3178789))) (node (node (lf 14161240211) (lf 8265096213702441074752) (lf 14161240211) (lf 14161240211)) (node (lf 8120705065) (lf 138004280246352) (lf 8120705065) (lf 8120705065)) (node (lf 1013430876934635680) (lf 7453277323980437848090) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 9150639026026098540640) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 7305658325498614562824) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927727) (lf 1044926384021225508) (lf 7449927727) (lf 7449927727)) (lf 7084387479601361141788)) (node (node (lf 810742502202319010) (lf 1130491477332590612) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8707854107422429315212) (lf 7674512144379207122956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056411) (lf 7674755355251759988778) (lf 2056411) (lf 2056411)) (lf 102266124582956))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1130517867088445482) (lf 4228259887) (lf 4228259887)) (node (lf 122610379350171) (lf 7453178242589612261398) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375405) (lf 8781623070961850581072) (lf 3375405) (lf 3375405))) (node (node (lf 14295670933) (lf 8855491103254022799424) (lf 14295670933) (lf 14295670933)) (node (lf 1126004372998078618) (lf 7305541231908302716936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777063) (lf 8781559990880253329434) (lf 131407277777063) (lf 131407277777063)) (lf 3375473)) (node (node (lf 2214846487) (lf 138000118751274) (lf 2214846487) (lf 2214846487)) (node (lf 5973352519) (lf 7969786148149640167432) (lf 5973352519) (lf 5973352519)) (node (lf 132507192074417) (lf 8191291207615796346916) (lf 132507192074417) (lf 132507192074417)) (lf 123155772080156)) (node (node (lf 26940786663461) (lf 1130496975025029142) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448785) (lf 7674566187574735667212) (lf 5436448785) (lf 5436448785)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619)) (lf 102266661453876))) (node (node (node (lf 112160656171140) (lf 2031736) (lf 112160656171140) (lf 112160656171140)) (node (lf 91882494649641645491191848) (lf 882809988421550142) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101305037) (lf 7010555464011580047382) (lf 15101305037) (lf 15101305037)) (lf 3522875)) (node (node (lf 14563942537) (lf 119860995244116) (lf 14563942537) (lf 14563942537)) (node (lf 4362592305) (lf 7305586267904576503816) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803241) (lf 7231979448788838760480) (lf 136905372803241) (lf 136905372803241)) (lf 3187075)) (node (node (lf 10625756967207516209168) (lf 1130500272620437512) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14698520779) (lf 8781532959386884407304) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 7674728331454972461094) (lf 2007267) (lf 2007267)) (lf 102265856147496)) (node (node (lf 97318121808009) (lf 1130507970409906202) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916739) (lf 7453277316283856453644) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7453376422963449479230) (lf 3162383) (lf 3162383)) (lf 8633941016587685855284)))) (node (node (node (node (lf 1161964990027153412) (lf 136351522422836) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 128654404575394) (lf 1130496975964553252) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375923735) (lf 7969930265536739541004) (lf 6375923735) (lf 6375923735)) (node (lf 3326235) (lf 7969885260326791331908) (lf 3326235) (lf 3326235))) (node (node (lf 1812111379) (lf 8634085135074296856634) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1130534361642156102) (lf 1482805) (lf 1482805)) (node (lf 1585320401457315872) (lf 8781587010278994346006) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391829)) (node (node (lf 102265051635858) (lf 128657491050586) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624713411) (lf 7453205256490795139080) (lf 13624713411) (lf 13624713411)) (node (lf 15906726093) (lf 8191264183819008819232) (lf 15906726093) (lf 15906726093)) (lf 8633832917002489233436)) (node (node (lf 15235113123) (lf 1130493675819008012) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 1071984263790706696) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007221) (lf 7231979454286396899370) (lf 2007221) (lf 2007221)) (lf 8634058103580927934504))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 1130517866820010022) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885013) (lf 8191210134026410508308) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 1044949476047454278) (lf 3162407) (lf 3162407))) (node (node (lf 10182981046450943836164) (lf 8265123235300205346880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 171531867521064) (lf 134705745428568) (lf 171531867521064) (lf 171531867521064)) (node (lf 15504007363) (lf 8191210137324945391642) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (node (lf 112163408068740) (lf 1044926382142177288) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175194343) (lf 7969786163542802956324) (lf 16175194343) (lf 16175194343)) (lf 8633913981795782049820)) (node (node (lf 810742502202318980) (lf 1130507970007253012) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1827025) (lf 8781316788803793485836) (lf 1827025) (lf 1827025)) (node (lf 2056413) (lf 8781559999676346351658) (lf 2056413) (lf 2056413)) (lf 7084387488397454164012))) (node (node (node (lf 11342520453) (lf 131955623329876) (lf 11342520453) (lf 11342520453)) (node (lf 7449468971) (lf 138004279935018) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 7453205264187376533526) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 1044957173836922968) (lf 3211569) (lf 3211569))) (node (node (lf 7822230220957683957892) (lf 119860458373196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 8190984947447971807240) (lf 1564735) (lf 1564735)) (node (lf 135805726941383) (lf 7453223284083444187168) (lf 135805726941383) (lf 135805726941383)) (lf 3482023)) (node (node (lf 4228112411) (lf 138002266234954) (lf 4228112411) (lf 4228112411)) (node (lf 5436383241) (lf 7453340364479616499720) (lf 5436383241) (lf 5436383241)) (node (lf 132507057660081) (lf 7453250308979743342630) (lf 132507057660081) (lf 132507057660081)) (lf 128653330300956)) (node (node (lf 26940786663433) (lf 1103492969447112726) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 7453223273088327909388) (lf 7583965201) (lf 7583965201)) (node (lf 3482023) (lf 8191264192615101841456) (lf 3482023) (lf 3482023)) (lf 119858847760436))) (node (node (node (lf 253969) (lf 131957099724906) (lf 253969) (lf 253969)) (node (lf 106114751766697) (lf 936853183950094398) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738461) (lf 7453340372176197894166) (lf 14832738461) (lf 14832738461)) (lf 3309887)) (node (node (lf 118757994446984) (lf 8634085149367948017748) (lf 118757994446984) (lf 118757994446984)) (node (lf 1441187619047604256) (lf 1044917586049024008) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136355549880488) (lf 7969849211738563002400) (lf 136355549880488) (lf 136355549880488)) (lf 3416479)) (node (node (lf 15101075617) (lf 1130512367248523272) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 8191246156226359771144) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023651) (lf 7674737338654227218470) (lf 2023651) (lf 2023651)) (lf 1376296)) (node (node (lf 792726454291169416) (lf 1130517866014703642) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 981901281160872082) (lf 7453340366678639755276) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 1044943977952362558) (lf 3293455) (lf 3293455)) (lf 9150503893848021368884)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1130514568150859812) (lf 1417261) (lf 1417261)) (node (lf 6510288981) (lf 7010456383720266088468) (lf 6510288981) (lf 6510288981)) (node (lf 3490077) (lf 8191291225207982391364) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1103503968053215306) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025179297) (lf 7010483408616565243930) (lf 123710025179297) (lf 123710025179297)) (lf 3408215)) (node (node (lf 119859250946194) (lf 8855473103149164445786) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161600707) (lf 6125057697579801018376) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 8191291205416773091360) (lf 15906480301) (lf 15906480301)) (lf 8043591149838238384156)) (node (node (lf 10773132748219717271556) (lf 1130507969470382092) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121510062301325) (lf 6051198665889813790732) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307144792) (lf 8781505956480817807402) (lf 206716307144792) (lf 206716307144792)) (lf 136350717116456))) (node (node (node (lf 10000343173) (lf 131954281152576) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1130534359494672422) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905995) (lf 7969885233938512265236) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 8781623065464292442182) (lf 3309863) (lf 3309863))) (node (node (lf 14295408787) (lf 123158187999296) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 134706148212846) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 7453376403172240179226) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 121506840682637) (lf 9150639029324633423974) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 1044939578160955428) (lf 62129856716849) (lf 62129856716849)) (lf 9150449837458353291292)) (node (node (lf 1324114368627277863) (lf 1103503964429336596) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1958091) (lf 1044917586317459468) (lf 1958091) (lf 1958091)) (node (lf 25636487262) (lf 7453340386469849055280) (lf 25636487262) (lf 25636487262)) (lf 116559775957036))) (node (node (node (lf 9887652997286160605188) (lf 1835104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1450033) (lf 909823889604427824) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029609626) (lf 7453223278585886048278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424565)) (node (node (lf 10134659209) (lf 9150593979034708475980) (lf 10134659209) (lf 10134659209)) (node (lf 4228341791) (lf 7674512142180183867400) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 7305658338692754096160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)) (node (node (lf 6375858207) (lf 1130480481410842632) (lf 6375858207) (lf 6375858207)) (node (lf 50032947060803) (lf 1044939576281907208) (lf 50032947060803) (lf 50032947060803)) (node (lf 1085498367919390896) (lf 7453277330577507614758) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9150638988642703196188)) (node (node (lf 2751766537) (lf 1130525562327777302) (lf 2751766537) (lf 2751766537)) (node (lf 16174948557) (lf 7453232280287582666764) (lf 16174948557) (lf 16174948557)) (node (lf 3227913) (lf 8191327243009885143088) (lf 3227913) (lf 3227913)) (lf 128654940913716))) (node (node (node (lf 1140957193) (lf 8633941019886220738618) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944616) (lf 999903578733396030) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510338139) (lf 7305793441184017317910) (lf 6510338139) (lf 6510338139)) (lf 3522881)) (node (node (lf 50029725442067) (lf 128657088397396) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953567392) (lf 7231817306008113594376) (lf 12953567392) (lf 12953567392)) (node (lf 58830516477995) (lf 7453367399271520305184) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 2885984291) (lf 1103496267042521096) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173263995074) (lf 7969903241739952013320) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2056403) (lf 7969903258232626429990) (lf 2056403) (lf 2056403)) (lf 8043618178033072422952)) (node (node (lf 1400875) (lf 1130493677161185312) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 7453367388276404027404) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227925) (lf 8191264200311683235902) (lf 3227925) (lf 3227925)) (lf 8634031088580233429044)))) (node (node (node (node (lf 1089541) (lf 1523770) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1130534359360454692) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120967257) (lf 1044923084412551188) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 1044953873959813188) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 9150639005135377612858) (lf 10403111059) (lf 10403111059)) (node (lf 134152566636692) (lf 1130534361910591562) (lf 134152566636692) (lf 134152566636692)) (node (lf 1013431976714764496) (lf 7231871359099246788634) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391835)) (node (node (lf 15944730714125) (lf 128657893703776) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 7674584199774221926408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584211051) (lf 1044953871543894048) (lf 7584211051) (lf 7584211051)) (lf 105563585773596)) (node (node (lf 99517413531813) (lf 1130522263121756172) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 7010429357724455305228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905708437720) (lf 7453376411968333201450) (lf 136905708437720) (lf 136905708437720)) (lf 8043591158634331406380))) (node (node (node (lf 11074117765) (lf 1671244) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1130512369530224682) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224275482) (lf 5903651740395191353366) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 8191291228506517274698) (lf 3244331) (lf 3244331))) (node (node (lf 12147990677) (lf 131954281152576) (lf 12147990677) (lf 12147990677)) (node (lf 105015911276715) (lf 5682227753418909384712) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407277777123) (lf 7674755346455666966554) (lf 131407277777123) (lf 131407277777123)) (lf 3506539)) (node (node (lf 990879889489084556) (lf 137998105485324) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15436669122) (lf 8781415865796572561416) (lf 15436669122) (lf 15436669122)) (node (lf 202317723467824) (lf 7969885242734605287460) (lf 202317723467824) (lf 202317723467824)) (lf 8634031075386093895708)) (node (node (lf 126455112851618) (lf 1130488178931875862) (lf 126455112851618) (lf 126455112851618)) (node (lf 1071978771065159878) (lf 6272613637970259607564) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 3187075) (lf 7453367408067613327408) (lf 3187075) (lf 3187075)) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446957) (lf 999895882152001584) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853205) (lf 7674593214670058078230) (lf 14832853205) (lf 14832853205)) (lf 3277113)) (node (node (lf 14563860617) (lf 136353133035596) (lf 14563860617) (lf 14563860617)) (node (lf 12886466746) (lf 6051207670890045292552) (lf 12886466746) (lf 12886466746)) (node (lf 9076870067985174806694) (lf 7453250305681208459296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)) (node (node (lf 10625612834976808796176) (lf 1130491476527284232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1486246156249423938) (lf 7674728314962298044424) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 811059) (lf 7453340380972290916390) (lf 811059) (lf 811059)) (lf 8633850937998068514856)) (node (node (lf 128104447402149) (lf 1130493676758532122) (lf 128104447402149) (lf 128104447402149)) (node (lf 696403) (lf 7453250294686092181516) (lf 696403) (lf 696403)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149)) (lf 8633913994989921583156))) (node (node (node (lf 2214731785) (lf 8634031091878768312378) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564863656) (lf 1130512371275055172) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101321435) (lf 7969885235038023893014) (lf 15101321435) (lf 15101321435)) (lf 3244363)) (node (node (lf 10404224882845128286226) (lf 8855491114249139077204) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4765294659) (lf 8191047997842755108872) (lf 4765294659) (lf 4765294659)) (node (lf 1630361895557480490) (lf 1044942876427452448) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441023)) (node (node (lf 11208532131) (lf 134705744773128) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 7969930263337716285448) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7969930279830390702118) (lf 1728691) (lf 1728691)) (lf 8265060171711282511912)) (node (node (lf 10994520702001000833058) (lf 1130507970812559392) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9003002018649834406036) (lf 8781532961585907662860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227927) (lf 1044949475510583358) (lf 3227927) (lf 3227927)) (lf 119858847760436))))) (node (node (node (node (node (lf 286739) (lf 126455917625396) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 1130525562998865952) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376071191) (lf 7674755338759085572108) (lf 6376071191) (lf 6376071191)) (node (lf 3244315) (lf 1044957172092092478) (lf 3244315) (lf 3244315))) (node (node (lf 5436219409) (lf 8855419042361449857082) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1130525565549002822) (lf 12148170899) (lf 12148170899)) (node (lf 53332689952801) (lf 7969930271034297679894) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 102814874558611) (lf 8855446081551400173658) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570650179) (lf 6272613635771236352008) (lf 5570650179) (lf 5570650179)) (node (lf 9224435015574619766954) (lf 1044943975939096608) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 7084306414808068325404)) (node (node (lf 12013854883) (lf 1130485979237498892) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 1044953869933281288) (lf 121510062301387) (lf 121510062301387)) (node (lf 958517) (lf 1071984265803972646) (lf 958517) (lf 958517)) (lf 8634031081983163662376))) (node (node (node (lf 1409392645) (lf 112163071557696) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 909818392046288934) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120967257) (lf 7969786154746709934100) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 1044946177512521798) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (node (lf 171528109326376) (lf 1071971068376105040) (lf 171528109326376) (lf 171528109326376)) (node (lf 1859683) (lf 7231979445490303877146) (lf 1859683) (lf 1859683)) (lf 3375457)) (node (node (lf 1279039888305586188) (lf 9150666047623862812768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 7453232278088559411208) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503521126143666995246) (lf 7453250307880231714852) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 7527109337371195686940)) (node (node (lf 774711505958748292) (lf 1130494775867523092) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898083468) (lf 7969660049559096819724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056379) (lf 7969903260431649685546) (lf 2056379) (lf 2056379)) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 1736788) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1130522265135022122) (lf 7449485359) (lf 7449485359)) (node (lf 121510733439179) (lf 8191048005539336503318) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457325) (lf 1044957173300052048) (lf 3457325) (lf 3457325))) (node (node (lf 99516339626117) (lf 9150639008433912496192) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 7453115184498247565320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135805324288199) (lf 1044949473094664218) (lf 135805324288199) (lf 135805324288199)) (lf 3408241)) (node (node (lf 4228128799) (lf 138000521404464) (lf 4228128799) (lf 4228128799)) (node (lf 5436399625) (lf 1044931879700398088) (lf 5436399625) (lf 5436399625)) (node (lf 132507191877809) (lf 1044949473765752868) (lf 132507191877809) (lf 132507191877809)) (lf 8634085118581622439964)) (node (node (lf 2751782949) (lf 1130500273559961622) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 8191075021639542636556) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 7969885249331675054128) (lf 3293443) (lf 3293443)) (lf 105565196386356))) (node (node (node (lf 112161729912964) (lf 128658296356966) (lf 112161729912964) (lf 112161729912964)) (node (lf 91882494582086001678942224) (lf 1130512370872401982) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101304989) (lf 7305703369191469744150) (lf 15101304989) (lf 15101304989)) (lf 3211583)) (node (node (lf 87970997764232) (lf 8634058127770183745620) (lf 87970997764232) (lf 87970997764232)) (node (lf 4362592289) (lf 7453160220494521352200) (lf 4362592289) (lf 4362592289)) (node (lf 136355549880550) (lf 7305766425083811184672) (lf 136355549880550) (lf 136355549880550)) (lf 3219847)) (node (node (lf 12953329821) (lf 855758703843328008) (lf 12953329821) (lf 12953329821)) (node (lf 15772262603) (lf 7453376393276635529224) (lf 15772262603) (lf 15772262603)) (node (lf 2007251) (lf 7969876236634862157862) (lf 2007251) (lf 2007251)) (lf 105564391079976)) (node (node (lf 128104984289445) (lf 1130512368456482842) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295916691) (lf 7674638245168773726220) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7674737351848366751806) (lf 3211535) (lf 3211535)) (lf 112162266251316)))) (node (node (node (node (lf 1204357) (lf 8634112153373526245428) (lf 1204357) (lf 1204357)) (node (lf 128655344107691) (lf 1130500274499485732) (lf 128655344107691) (lf 128655344107691)) (node (lf 1540282755513466950) (lf 1044949472155140108) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3375389) (lf 1044943978355015748) (lf 3375389) (lf 3375389))) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 1103496271471706186) (lf 3557187605) (lf 3557187605)) (node (lf 1585320401054597152) (lf 1044953870872805398) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424597)) (node (node (lf 119857237680274) (lf 131956025983066) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161584323) (lf 7674566185375712411656) (lf 14161584323) (lf 14161584323)) (node (lf 15906726061) (lf 1044946174962384928) (lf 15906726061) (lf 15906726061)) (lf 9150341751067296202780)) (node (node (lf 29140078370853) (lf 1130494775330652172) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301381) (lf 5534689831825006821388) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130791) (lf 7453340383171314171946) (lf 16712130791) (lf 16712130791)) (lf 8634085125178692206632))) (node (node (node (lf 4630683653) (lf 1572928) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1130525563401519142) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950553) (lf 7453367392674450538516) (lf 16711950553) (lf 16711950553)) (node (lf 3211559) (lf 8781587036667273412678) (lf 3211559) (lf 3211559))) (node (node (lf 10182981059645083369476) (lf 119859653066816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405189058732654632) (lf 138004280311896) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15504007331) (lf 1044939577489866778) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 121506572230805) (lf 131957099724906) (lf 121506572230805) (lf 121506572230805)) (node (lf 116561454579844) (lf 8781397851398063046664) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943847) (lf 7231979450987862016036) (lf 16040943847) (lf 16040943847)) (lf 8043645193033766928412)) (node (node (lf 1324083581899038754) (lf 1130512368053829652) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1958097) (lf 7305586270103599759372) (lf 1958097) (lf 1958097)) (node (lf 1941725) (lf 1044953872214982698) (lf 1941725) (lf 1941725)) (lf 7527109346167288709164))) (node (node (node (lf 11275411588) (lf 1785946) (lf 11275411588) (lf 11275411588)) (node (lf 4228243495) (lf 1130534359763107882) (lf 4228243495) (lf 4228243495)) (node (lf 120410684874907) (lf 8191075027137100775446) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 8781650096957661364312) (lf 3244337) (lf 3244337))) (node (node (lf 152834129715218) (lf 9150566957436944203852) (lf 152834129715218) (lf 152834129715218)) (node (lf 4362592315) (lf 1044912088490803208) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 7674584212968361459744) (lf 131407143297191) (lf 131407143297191)) (lf 3506545)) (node (node (lf 6375596059) (lf 138002668888144) (lf 6375596059) (lf 6375596059)) (node (lf 5973254153) (lf 7674701293364533772296) (lf 5973254153) (lf 5973254153)) (node (lf 132506789224625) (lf 1044928583178731558) (lf 132506789224625) (lf 132506789224625)) (lf 131951865233436)) (node (node (lf 2751782921) (lf 1130514567211335702) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192721) (lf 7674584201973245181964) (lf 62128917192721) (lf 62128917192721)) (node (lf 3383707) (lf 1044946176036126768) (lf 3383707) (lf 3383707)) (lf 123157382692916))) (node (node (node (lf 385041) (lf 8043645209526441345082) (lf 385041) (lf 385041)) (node (lf 132503030833321) (lf 1130517868430622782) (lf 132503030833321) (lf 132503030833321)) (node (lf 8265136760400524181660) (lf 7969849206241004863510) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3350935)) (node (node (lf 118757994430600) (lf 8855446078252865290324) (lf 118757994430600) (lf 118757994430600)) (node (lf 106115691323553) (lf 8781325793804024987656) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 8191210140623480274976) (lf 1925227) (lf 1925227)) (lf 3441021)) (node (node (lf 123158188531868) (lf 1103492968507588616) (lf 123158188531868) (lf 123158188531868)) (node (lf 14698504387) (lf 1044943974328483848) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 7969885243834116915238) (lf 2023635) (lf 2023635)) (lf 126455112319016)) (node (node (lf 1044928033423917192) (lf 1130525562596212762) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 7969849200743446724620) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 8781541996272953114686) (lf 3326223) (lf 3326223)) (lf 8043735278220454035508)))) (node (node (node (node (lf 1597587) (lf 112162668904506) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1130517866685792292) (lf 26941055131685) (lf 26941055131685)) (node (lf 729173) (lf 7453178241490100633620) (lf 729173) (lf 729173)) (node (lf 3522845) (lf 1044949475913236548) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 8634112156672061128762) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751396) (lf 1130525565817438282) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709890961617) (lf 7453205266386399789082) (lf 123709890961617) (lf 123709890961617)) (lf 3424599)) (node (node (lf 1286173) (lf 8855491117547673960538) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 7231862342004387381256) (lf 15235342531) (lf 15235342531)) (node (lf 1080994218401956012) (lf 1044949473497317408) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 98966515908636)) (node (node (lf 95119098552483) (lf 1130512367516958732) (lf 95119098552483) (lf 95119098552483)) (node (lf 130306155323533) (lf 6124985642184786214924) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456473) (lf 7453367404769078444074) (lf 136905775456473) (lf 136905775456473)) (lf 8634112146776456478760))) (node (node (node (lf 11074084997) (lf 136352327729216) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 1130500274902138922) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232909840411) (lf 7674755343157132083220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 1044957172628963398) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 8634085138372831739968) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 138004683096174) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 7674737332057157451802) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 121506572181645) (lf 9150666050922397696102) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912794691) (lf 7674611221371986198536) (lf 6912794691) (lf 6912794691)) (node (lf 202317723713616) (lf 7674728330355460833316) (lf 202317723713616) (lf 202317723713616)) (lf 8633995046589074866204)) (node (node (lf 1324114368627269666) (lf 1130525562193559572) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1827015) (lf 7010456379322219577356) (lf 1827015) (lf 1827015)) (node (lf 25636487230) (lf 7969849220534656024624) (lf 25636487230) (lf 25636487230)) (lf 9150566939844758159404))) (node (node (node (lf 9887797112474236461060) (lf 126458870415456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35737416605737) (lf 1130514568956166192) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224362949183415074970) (lf 7674584207470803320854) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178809)) (node (node (lf 14563860629) (lf 126457528238156) (lf 14563860629) (lf 14563860629)) (node (lf 11732417495893935505438) (lf 8781316786604770230280) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8781695141208057757862) (lf 7453232291282698944544) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473779)) (node (node (lf 1318945) (lf 1130484879457419272) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 8781505937789120135176) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367650955440) (lf 7969786164642314584102) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 9150666010240467468316)) (node (node (lf 3288670217) (lf 134705744887830) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353741) (lf 7674593209172499939340) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260681) (lf 1044953872617635888) (lf 3260681) (lf 3260681)) (lf 131953475846196))) (node (node (node (lf 2214731789) (lf 8855301948771138011194) (lf 2214731789) (lf 2214731789)) (node (lf 131953275011240) (lf 1130525565012131902) (lf 131953275011240) (lf 131953275011240)) (node (lf 794719) (lf 7453367393773962166294) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624206496) (lf 7305604282303086018568) (lf 106115624206496) (lf 106115624206496)) (node (lf 1630363545429098570) (lf 7674728328156437577760) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359103)) (node (node (lf 2886000675) (lf 1130517864806744072) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 8191264170624869285896) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 8191264187117543702566) (lf 2056371) (lf 2056371)) (lf 8633913988392851816488)) (node (node (lf 32438747504683) (lf 1130494776672829472) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308434414017740820) (lf 7674728317161321299980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293461) (lf 1044946176975650878) (lf 3293461) (lf 3293461)) (lf 8855392017465150701620)))) (node (node (node (node (lf 872488965) (lf 126456320278586) (lf 872488965) (lf 872488965)) (node (lf 1351106279510458404) (lf 1130496976098770982) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 991321) (lf 7453223277486374420500) (lf 991321) (lf 991321)) (node (lf 3277089) (lf 8781623064364780814404) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 8265060184905422045248) (lf 12013723795) (lf 12013723795)) (node (lf 4362510377) (lf 1130522267685158992) (lf 4362510377) (lf 4362510377)) (node (lf 1013431976714764448) (lf 7453232287984164061210) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440987)) (node (node (lf 18143888187405) (lf 131956428636256) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1044925282630533128) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 8781650066171335786528) (lf 7584211047) (lf 7584211047)) (lf 1277980)) (node (node (lf 99517145063557) (lf 1130525561656688652) (lf 99517145063557) (lf 99517145063557)) (node (lf 8117504253868195217548) (lf 7231790286609372577804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1121531563521933528) (lf 7674737340853250474026) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 98967589650476))) (node (node (node (lf 13221601413) (lf 126457528238156) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 909820591069544490) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224209946) (lf 6125012669280108625942) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 1044949476315889738) (lf 3260715) (lf 3260715))) (node (node (lf 14295474325) (lf 136352327729216) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276699) (lf 5903588682303826657288) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608643271) (lf 7969903251635556663322) (lf 128108608643271) (lf 128108608643271)) (lf 3285391)) (node (node (lf 990878240020267148) (lf 137999045009434) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436399685) (lf 7231916385199915925512) (lf 5436399685) (lf 5436399685)) (node (lf 132507192107241) (lf 1044943976207532068) (lf 132507192107241) (lf 132507192107241)) (lf 119857237147676)) (node (node (lf 15436415143) (lf 1130491477466808342) (lf 15436415143) (lf 15436415143)) (node (lf 1712209) (lf 7010483400919983849484) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139)) (lf 128654404042796))) (node (node (node (lf 112710479093893) (lf 1884262) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672337) (lf 1130525564072607792) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832853197) (lf 7969741119849947774998) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 10805747849) (lf 9150639015030982262860) (lf 10805747849) (lf 10805747849)) (node (lf 1573055) (lf 6124994647185017716744) (lf 1573055) (lf 1573055)) (node (lf 136905372803303) (lf 7305703374689027883040) (lf 136905372803303) (lf 136905372803303)) (lf 3424633)) (node (node (lf 10625756950164884652048) (lf 1130493675550572552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1486246157188956235) (lf 7969876220142187741192) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1666395640378834994) (lf 7969849215037097885734) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 9150359772062875484200)) (node (node (lf 97318121824393) (lf 1130494776270176282) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107603027) (lf 7674611223571009454092) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 7969876249829001691198) (lf 3244301) (lf 3244301)) (lf 7822284277342989189172))) (node (node (node (lf 3288473609) (lf 8265123232001670463546) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 138004280148036) (lf 1466419) (lf 1466419)) (node (lf 15034212570) (lf 1044943975268007958) (lf 15034212570) (lf 15034212570)) (lf 3293515)) (node (node (lf 10404368998033204142098) (lf 9150639019429028773972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5033730115) (lf 1044919785072312328) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 7453376406470775062560) (lf 131407411765419) (lf 131407411765419)) (lf 3473791)) (node (node (lf 11476967587) (lf 138004279656456) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 8191291192222633558024) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 8191291208715307974694) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112161460944936)) (node (node (lf 10994736874783114616866) (lf 1130512368859136032) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9002984002601856041108) (lf 7453376395475658784780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 8781587032269226901566) (lf 3277079) (lf 3277079)) (lf 8486484157588052852788))))))
set_option maxRecDepth 524288 in
private def p29813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15142985015a02a27ca805c17f2015405615a8a4e8cdb0534336501382fe08ea808c5a30b4e089c107466d85ae03f433686a50c15403e7b980729387023404589df035a270a806ca37056a2942805c5a30b4e089410850099f4605727e6c5730ad63f32803cfa10bbd401604780cea0070ad40fe500187c23ffe239843c9ffb14b42b9856b0b56134c1d585509ff716ac2d185a71ff3084c11e4ff78b46169c7994ff580fa05140ae80cf1fe7231430e4ff18d7e18fa7f7c035009d3fb602a8feb8c823fa635285e29fcf08bc13a418988ea06227f2c22f1f0d171e35285c69fc727b41a389e69fc3003c019814102253f7e28c84dc8d3b1bb434e46df8dc21b7a7eec5ed00e53f6e4f281ad13911a36376868c9fb3168c2d382129fa30b8c2d185a71fa22082743c6391d0e098a7eac5a30b4e3f527ebc53511353f567e888749fa7168c2d38ed7035e3da44f04fd18b460b3c4194fcf83c229e27e6c4d5077213627e5c51f125d3f2623b85b89f8f168c4304fc5812e045216ec16705b93f0e10d8219142207945284fbf8b4a169c7df4fc18b4a169c00f8021132a26b47dfc097025a044a32fc1670281173e2e7865e8def1be437b85b89f7b278427989ea9f77072c5154fb98396277a738ce7112b53ede0e58a2e9f6b0a440c84fb3812e3b0a4d1cfb31346261408c89889347047c08d89a29f6726944ed811d13153ec65018145139d3ebe0ff8f1380e63c4c31d4fa58dca18e27cacfa51f2a26427d6c177096e06da7d5c6d90c613ea606789c49f4f01fc03c89549f4b087410c8a0c9f4718747d0c6d90ba93e7e0e68f229f3b021c0394f9b8a3a09aa7ccc6f90cbd2a2e25b8a8a9f2f020c03f895c9f2b085c4c64f938b4621b428f88669f2328ac25b8a829f1f1b9c2ee42679d9a099a7c6c3a90aa939a61d48a848da3157c2d48e690da13e2e2c18f769f132a141db8aa08ddf1bbc2d44f87807a018a7c2cef91edd3e0e0bb8f6703fe18bc7c0c6e70c753dfe06c89709efb3b647b34f479e8e18c27bdc3ab15213de61d689ee9eef16e47bac5cf0ded3dce2f286e50bb53dc61c9803f00cd3dbe01980629edb169c2d1851d112d3be62d680d91df13dae2d68033006a04fa523ca45068a03745234f6982e2084a7b3c17703613d0e7a186329ecb3b0c7b1c01504253d8679289fa9ebf0ec45434f5d80963d6e00080ce9eb300dc73b4653810e194a7abc037009d3d5602a82630bba3d4e373864c9ea3023c78b4f4f82ce3bd2462c6d90bf9230e2d188c50a46230a7a6c08305d63b3a7a5c2eb140d3d262fe8f478db217a27a2c5eb1e873a0c067465380e614d42f682690b9317243294f4182663b2279fc291054e033c32b8f3d8dca17e279dc04b1da701cc76985d09e731afc3044f3782ce018a79ac16705f13cce0c282129e630b8c0ae4e899d12098a797c26d009d3cb617182da9e57070c0dc4eeb9dd618b2794c0d513753c9e0a580ce9e4b04ac77a4f238042012a790c03d1e3f076c0274f1d8dca18b278dc6e70c093c6611f817f04253c5e06785c58bfa171478ac5e900e53c4e37385e69e230edc54645c18b823c3e2f380729e1b169c785c2ef05b93c2612082eb01063bfa783c1cb05d606bc0ae8f058c5a1b9430c4f0385ba3c061718eff82ba3bf60398efb9da6186277cc0d502753bde019804e9deb169c2d281109de706bc778c5ff0d7e18ca777c0cf00963bb62fc8eeb8dca17422f9c6e70be53ba60f08ab69dcf169c2d1820e9dcb02145544ee38b9218d2770c5cf0d693b7e37d86b78dda1ada76ec08502b93b6e2d382e09db318d403985c90bd906b62d385a51da906960d2801103593b5e0bb81ae9dab027408a4ed38dca1792768c0871d9f098c766c64b0b7b16f42f280729d97045c08c811b13762684764c03b00c53b1e54683b115391d6e2d284790eb51b2e0be81b88b9b17343654e638b6e398c2ca4ec58072013a761c5a70b4a0452749c16d05f1062621383c91d25061e0c381890afd3b0621686d49d7f0c7c1d34ebd8b2a160c75dc5cb0db9173e2e786e98dd216a275cc4e504e93ade375848a9d6b0ce42074eb3891a1bae35485cb8b961bac2d44ea99d5212322ccc5890b313ac60c0801a9d5f02f4756c58905060a62755c48b1d531a3437686a89d4f162c14180c505313a9628f83391c5d3a8e20d83391c691b562c4859c8d371b542af46138c261a3e370868e8c1f1a6c37c860e9d43162426f858f0b353a7e35086af0cc51a2e3458e9d8df21a6a74dc69b0df21b6a2ccc4df0b313a66207868b0d271be43494e978b4e0b1416382890419195637086549d2b16d429b86f70df21b12749c59509161b7c37086aa9d23161420b83dd07e53a3e1648e8d82fe0832745c58d052d3a263168e878dca192a164c5a705913a161a28b6e9d071afc2ff4e8185060a5a0c0c181030615fa73fc3bb0aa10fb604d83ec9cfb163c2cf4e7b8a2a16c22d0c5890b4139e60f2804e9cef07a40274e758166066c00d4e73893216c2738c971086e25ea737c46d0b6139b61ab843b1cd716a434d8e698df21ba2733c21f0b52191c36686f09ccb11942d844cf899e3962731c6db1cc31be437b4e5f814a043a72ec3e507ce006a72dc25d0a7939660c281c09caf11cc1f0843a9cab10743b54e53883622e22cac5830b2923561e183c911a9) (q (ReplayFast.packedGroup 6 0x179c373863b0c0a053476390bd20ca2a0286aca2f0b6628d2540c5e70dce19ec302814d01ea3b1c85e835b056a0ddc1bc837b02022a044d0811721a700fc03250d1829a168c2d383b507722a0c512824f00e617942f386e50dce176c302863b0cf629f41ad800520ca410e51e9011041e265c10a805894fb093c1bb837906f629f44cb9011007e28f48218066a19f287c808898ea15f26548088a3aa0f303440a685a30b4e005404480950426041407f82b520f1417e1d68a6e9edb169c0a182e113f9226e1d68f0d14dd03d62d380f520be0edc44d82e114cd226e2d380f520be0eb41a390ae91331ddc28f889a8eef169c7b6889881eb417c07a80810eee432a866c4f31041432e1d683b715091dde82f83b30eed250e5488aa909e6250a85fc3ad2143266c8088a44a133293c80889a08eef03d4040807500fe417c1d683bb1e222a4452c899b2022291415a84f3128601fc0408a590b46169c024877703c22a920bcc6050c7619ec0bc4943866a15cc2b585a30b4e428451640f581ea0ecc82f417b85d221d207ac0f50496053482f80730bce1b9c302863b0cf605ec4a181792195250e0bd905f127b0edc1dd8a8c82f703d4125814d00e6179c37386050c7619ec85f817920be0eb484c4179856a092c0a6843920ca13cc1ae820304020ddc003817502f605e410a80fd022e014c368893d1286431e01e806aa17f417c1a38f11875a0eec55440f5a0be0ecc82f80f51fee43041aacff7217d03d67888253029a417c86180f506aa431a865c3b71505431e82f814d218e43261db8a24a18f094c03985a30b4e084c0b883b70bd21b64318825314a607340d7435584a605341aa50a78006012a1aac07306aa2884509c5e50dca17442d185a7042605fc505898d8046074c02543558b46169c25b8347075a084c52c8171214d03d6039905f0b46169c8059011041e084c10a817101ea0edc54185e70dce16fc2f286e50bb6284c4cb802306a903d603985e70dce16fc2f286e50bb6263401190c51456263c18080f4a18b12dc0e4904e931b179c37385bf0bca1b942ed8a15131a0c0400f80f581ea0152861d0bf21830edc51e50bf868e0eb45224f11a0be0eec7888347075a2aa285ec5e50dca17445278ff7146a40fc81c50bb848a093c51050b78b46169c5128a3d14a6084c0e68171036141ce10a81a6a0bf417c839909b87622a1c1a383a9154141ce84d905f15662a5c839807d00fe01d40408a0714be267c5508f0d14ee404452484f3056a42dc55885a30b4e07842a7877704ee07541178a18a16f168c2d3807f14be01d44cf901114920204550806f156628bc0bb82030c7a1b6431890b70a3e226c85cc54f156142de03780491ecd42d65178ab30ae615ac2d185a7150e428626e9093896e225a839d05f152e169c850909b20be2acc0a6825300e6179c373863b21263fdc8398a48a163080c00380fca127426c82f8ab3029a094c03985e70dce18ec5179093149213cc15a81770405424e82f8a2f21362acc0a6825300e6424c52f81cd215a14d48588aa0a16713c436850b194be07342d185a7042605c41d5904f096e2a1a856c25300e617a436c86310b46169c133909d842a08440b881aea127179c37385bf0bca1b942ed905f0b46169c808820f0426267c10a8171003e0d56856805506aa03d607a800ca0bf426c84e90931db641fc1a3905ea15f0b8453750938b660ec45468347212529ee76d8a7aa0af415c54650ad803e016284ed09b086e169c835909ca1370ebc84d8aa107720d1c54350ab80fe01d44c950a9868e29ba853c1cd209d42964cc823b2147086482e50a185c229da84fc3af154142761708a6aa13710dc84d83b507722a0a84dc3af086e0ed484cc3471521425e2a78a78a1173fdc8455095956610344ec509387522aa2848d0891539417e53b8a6f086e417a847ca49148a10dc1d48a42a06b16cc81a508d941229ec76582b5042a041400381fca11741ec51d45ef8bde01ca844c5b3152d41ce15a84f3086e10e4101895120e5421e4ea8437139d421655984371d8d420e54685b3150d420636c85c2a0fb40cc83e507f94ce29dc1d8843714d541f651d824d14f541ee8348a4ea0f327e408c89a8a0ef1b6483ac5fd200941ce0bd81790da141c67e38fbd13e541be4cc89a1086e41b62798360a0d716cc54e50698b662922819c24b2065419e1a38aa4a0cb092c15a8009001604141ac8202a0c716cc52f5061856e1b4282fc3a914d5417617482b50f59416e81b82451475416682c825104a6288a82cca35049e29ea82bc34315013d7e7af8a968817102c36850558b6628ea829c34714cd413615b904ca0a313cc442504f9db206c2826c30706121b42825c1cf036141262a289f08da71bb4369855ea08f01fc7774fe980aa3fa431a5045859e1d92821c177056a08540fe50418a9e09ea415c5a5105540fe0e48023009540f615a82d6a0773e843275039949e402c50e503784960904528503589e62a5a819c253149d40c6174826aa05f0b8c13d4eef9eba1a9431a81af000e000c7774f5d8bb218047ae502d9e863b5a7a3cf47036940ae2d285a7059e206a814c5b3149d409e35f866aa04b08bc811c54f04ed3bee0398efb02c54086171901f842a09d280ec08f02960ad407e9005118a181a80dcfd110e940663528640a02f) (ReplayFast.packedGroup 6 0x45c0fe82150432085c1d789b31336285c0208062922b3fdc1d78a449107220c48a80f5110e07d484d49159106221c86888831eda245451a90c921b9245644390631eda416448a88831eda03d452790c321ad24564a585a30b4e2a7a441c88720c63db482c80730bd21b6431885e70dce18ec302894b066a245444182b5144629ec0e684b71ecd220e2b5857309ba03d42d285a30b4e221408281011106001c04681170a4607f44dd9057042a08640218063134124562b58f6d0ae60cd426e9059110e418c4a580f50b4a168c2d38915144628ec53d81cd096e244c82781710a3a099e108821504cd24564438f6d20c64164039894b122a284c50f491581ea00144438f6d122a418c82c80730bce1b9c33d894b0b46169c1d69065153f2a7c1075065949e415484b49158ad615cc19a84dd0b4a16ac2d18a2d0aaa2aa425b90d91229418e0a6905f1ed13db67b683af000a221c07a85a50b4e29bc15a82f3205621ba7b6c3af1296221c2d185a7145a2914537824f041e053454fc21521b5252e76d80051296221c540ca59075a3db24a5c005110e0ebc52c4917856a206a443cedb153e0efc00285ab129615541a380f5122e3fdc83e8a81029a221a540c5a50b4629ec5338a3b0a6a0ec4540488780e6179c373867b0c7618147fb83bf000a16ac4a58555068e03d407885a50b4e221c1db9064910f16942d38a8d147a14d415a8886922f2a7c1df80050b56252c2aa834701ea418c1db8f690b46169407a834712960efc00285ab0aaa2a7c83183b120b2169c85b8a7b144629ac29a81cd122e099c279821521ab083c51d50b781ea0d1c4a583bf000a16ac2aa9063076e168c2d390b7041e085486d90d4a1bb16cc51750db81ea07348158ecea16f01cc2f386e70cf618ec30283bf000a16ac4a58555068e03d407885a50b4e419682885b31d8e293c80a9065110e0f0c1ad50638ae615ac54684dd21952a7e002894b068e29445298a63000a0edc831494b8b4e0b841a3800501ea16942d185a721b642dc7fb905b07760ed41dc8f6912962a0c5338a3d00e60ad42f388850dce13d454f50b7868e436c00280f50b460eec1dc8f69144a299c12781cd00e617942f486e50db2192c31890b7096a14c4299902b04d542de5128f67216d436e00283b914a5436628e8912a19714d40484f6d94a2418c5314a8194d613cc48b489b8a3a221a048c5a50b46245c2918914800b2a04002814d1eda3c3444d8f68800b169c1708091150200147fb80f52137432c84d90bd21a2435e2d99050a1a329bc1d58a66a17b426c55483ab1519427e52283ab1479426e1d783b9150902462d382e101210d560398a7d0bcd024654080051fee02444a7907d00e6179c373867b1502253c0028ff701ea0d5484b83ad07663c448368a90929f0eec84f4091950200147fb80f5129e41f403985e70dce19ec0488a3b12a729bc53d83a920da29aa048c0730bce1b9c3028a8101ea16942d185a7217a0ad444281050b66024c048895315520ea483584f50da1418615990b2929f16942d185a7076a0ebc5488a6f129e418452250518b4a168c2d38a8714922acc1d882b520a22a5a84bc0f51566292484d906d152d2a062d382e1150142267f98162a0db0c04836504d8b4a169c23b887e95030d1c540814d1ed20edc5334a81868e00147fb909720fa03d42d285a30b4e01cc2f386e70cf62a044a48a3b14ce29ec1d88a6b09e642248268884950300147fb909720fa01cc1a383bf01ea16942d585a30b4e2a042d990c1056a2214279851d0a46221c441855109922a1c1d98a82a183430452443559fee0d5452450bd8b6642f284bc0051fee03d42d285a30b4e0eec1da83b91ed20d1c533894b147a2a0c830c2b50496221403984f50bce1b9c54fc605153e04127b4c14d029e29da0fdc3bf0b5a055c24384a103f50b4e4fe824b13f107ee2d285a30b4e21fc48281fb05a628ea002cedb00093d1e7a38072860f092476b4005800a0c1c5378a2301ea16942b9856b0b460eac1d78a6709ba29ec25b89130a3a425c48a4307860e001407a85a50ae615ac2d185a7075a0edc1dd83b31e22432c5168a9109ba12dc489888309e60b3c28e90c311622454138820e860f001418390591ed2420c1d5904b954216cc5544f698ae615ac19a84dd21aa053403985e90db218c407a85a50b46169c82584b711060ad42d98a491ed206da825c14d00e6179c373860501ea16942d185a71566254c55490bd075241ac15a88852087041427a8a9f812602443684307829a001407a83af07722a845168a85049e01cc2f386e70c0a10344e8834921ae2a7a002c005060e0edc8294a7d8dce19ea002c307076e0eec82c8005068e2892002c14d00e6179c373867b0c76179437285db07660edc07a85a30b4e0d1c49e8a8314fa0d7c1ad84f3000a410a184c54514f10c1e1a380f5209629dc4a48a67029e0ec41dc8a6b20b229ec03985e50bce1b9437385db0c0a19ec844800500120c1c184810521a2418451d50d18b46169c808820f132a08541bd8058a11341b41ad8a3b06f640444ca504b868e03d40a690d120b201cc2f386e70cf6420c1d88a81209643648369088a1b316cc54b8a4906b640441bd899ea0970d1c07a90d1029a4164039908321aa17a436c863105f6002c19e84b52095435e06d90789503))) (q (q (ReplayFast.packedGroup 6 0x20aa2eec3bb04f609d42a282150bba0ad453c45dd83fa001c0bb8105145610dc51742679f9a14c207ac5e70dce181451d8a4313c2292421b9078800b3b6c002826713ca06b407a8a6b0762245453340f5800a099c7ed89e50b4a169c08a801501ea252c7e08fc70bba288c7fb8a3b1cd213cc53d895302a626261dd8a768bbb00141338fdb13ca16942d38115012e26b477a811701ea252c7e08a511f3e174c37385dd1312054c0a28a7713fa417c792899506f6015a4c4c0f504ce294400289e50b4a169c08a8097135a252c16acf9f0ba21b942f2824300e5099e13383b506a60b5476383b31ebd24561d483b3068e27442068aa085ab0d1c1d483b32095099e7e3891504ce3fdc4c481ad1eda24541338ff7131216942d38115012e005407a894b20660b544d8802112a701cc2f286e50ba2254a16ac91504ce3fdc4c485a50b4e045404b8017002a03d44a5903305aa01cc7e38ff70bca1b942e8899b09e627544d4499b951a2adc264833c84cf0b5448a80f5000a416413381ad1336054402483b71395266e48a905901ea0b544cd8267800a27cc4c489e313ce277c13383b70091099e0e6807f1f8e168c2d380730bd21b643188f47035e146c0b8826685ab245416a8ff7135e26240d68fc71e563d147a484f321293d262068a489e8b3d144ec4f2b939e3ba62068a96944b295c51b84f314c50b5600282d5009226be1a38ee885ab03d448a905905aa266e2d285a7022a022400a81ad1296168c2d382131e910b5619a856b0ae6137400285ab13e6277c25b899b00920eb42aa82d50eed266e25b800513c6073403f8f46929701f403f8f612155245607a80050b4a168c2d383af07760ee44cd8049122a045400a8097042639a44a58a53135e008403985e50dca17447cf804b1e5628924a5c5a70b4a245408a8015075e252c0e084c520cd39a681b905b146d252e2d385a501ea245408a8097000a0eec02483af133642ec03985e50dca17441a3899b145a26cc7cf8a58922b00141d783b91fc503d67e3891501ea29ec4a584f314d60ec453383a92151252e07a894a94270edc5094989800a41c207acfc701ea26247fb8f73217a427c2798e691ef62a0a7b9c9151fee3dcc2d285a7022a00540e085730ad60cd47cd4f73800a3f1c4f689f307523ef24c4c00501ea3ba402489151f8e16942d185a720b2262485e8f73035a045400a80890426427c2798fa91cd30ec47344fa99e92266c1d58a829ee727b41d589e69dd300147e385a50b46169c1d68f11076627b4548811509e600541098a449313245407a89890752412a4c4c0050092245482c8fc70b4a168c2d38989035a045400a808904263d2403e807520f63ba42798a031e4a26624c4c0051f8e168c2d389f313be3ef48059011042627744c4817100ea431207ac915000a16942b9856b0b4e0d1c07a80491f523fdc8198f73022a00540e08fcf07623e6a7e7cff7077e3f1c1de84c920f62adc2798f5f8b663d7a7d4c005068e03d4024891520b23ea207acfc7127a0edc1d980f509e62a0a7d4c0810b4a168c2d38f73035a045400a808904263d241d88f1713953d267e38f4900e617a436c85fd1f5213cc06789ce9f53033c4ec4f4980e63d247d44f73810200147e385a30b4e279c4f983b11f7a27ac8059011041e27744c4821500e6008c1bd8f7300b13e6e26981e103713db60a889d9139e3d1627989c49dd3282479289a0953f293c25b8a1e942716cc4f74915875e284c1d78005122a00141dd804907720ebc4cd85a50b4e03d44f3824b035a045403989cb01123d12540c24f143d284e53783b920a5266e002807d00ea0204502899b1e4a27b24eac02112a73cac025494b800a16942d185a713ca024451d4915868e27b44a781ad081a274207ac0050b4a168c2d389e7147a02467b18114809305440aa89d5035a27ba002cedb000a020403f894b1502024407a800500fe01d4040894b12a616942d189150752284c53d8a6b09e601247e7878c942703d4002807f00ea02044a58953075202442d285a30b4e0ad444283ad206a03d44a589150b4e16940248ee90ee9245604880f5000a01fc03a80811296254c48a8a7b075229ac27983ab1227288c53d85a50ae615ac2d184dd14ce12dc489491581ea2454048c00500fe02044a58a81000a01d4040894b217e42bc845800500ea433c04090bf1296426407a800500fe01d4040894b12a616942b9856b0b460eac26e9083096e244c28e85b3217202424a9c5a50b46169c52c8a6f1552428415a85b3110a2a8427983b31521252e1d78005010201d403f80f514b229bc8508915856a226a024c0490009226e2d285a71035221e174886e91070bcc415d02b105500261d884dc800b3b6c44380f511063fdc84d8a13122a221c831894b000a220c7fb905b00e6179c373867b01ea254c5098915110e418c4a5800511063fdc82d80730bce1b9c33d863b0c0a03d415a810502020024003808d022e07f410a8219042e226c1d683a9212e41bc2d980631376010450e489b8b4e16942d188850b56155444d8aa8942724544439063129600144418ff720b601cc2f286e50c9603d45278a3b20b616942d182f305ca075c7cd88b2922b221c831894b000a220c7fb905b00e6179c373863b0c0a245450983af14dd284e44380f5056a04140808007011a) (ReplayFast.packedGroup 6 0x227e2d684a1146e26444fc8a49148a0dec1748487113d244e85d814d000a25844bb896312ca021c15a817700e6179c37386050c7607f410a8219042e25544af803d12263d044ab8063011a245e08b80fc92270ad41dd881a8e6f29bc53585ad0b56168c4ca83a3027a0dec08d873691370044027485189e6406a3a9c4370b661d4a410c5a7133e281c550811b06f61c9a40dc5ad094200142d285a71ce225ec4bb895d102f121c43f40f58b4a168c2d3882110360d5c40b4059913601644f289f3142603d402c889b13e6277c4f589e5202216b42b9856b0b5613744f384b7135e0e8c2d98f7880b3169c07a85a30426001402c8969122e29e202cc89b0b4e03d42d182130022083c10a9011201607d40a68059066a0edc1d5893d1226245c4288f5f153921462d585510b5a0e8c42889af129b148c7c949178022291a489c5730ad62752428c5a515524264842883a80b3226c07a85a3202216b42d285730ad616ac26e8917122611c41d683a300b2253454e8f9110a2219c41fc83f07c239b202cc5ab0b5a40441d185a30b4e083c10a82130ad615cc26e817103ea016480881f50b4626bc4cb90cf13b228b24d7c5a50b4626bc42849978b4612dc542899713b30dec2918840935f219c1ab883e80b32764554909920722a3404780589227226c84885a701ea168c8059011041e085444d814d122615ac2b984dd077a26bc48b856b0ae6137451985a515062144545909515192a0e2d185a7086e10e455989511516219c830881e85670acc3684913800a25c448983ad1501245e2d380f50b46245c1094a81800a26044c3c5b312f5226e2d380f50b46084c1dd83b9113627bc4f38917081a26f244dc0f507720eec2d385a30426226c53b8a67122e2a0a44dc89b075e168c07a85a7041e0854109901120160eec49e8917130e274654089ce930f0eec80883af0b4e168c10981710022083c10a900b130e023c4e884371e5e20aa4e8caa1150e28644cf8059860200a41bd807b00b2003484085de930f16ac2d683a30b4a421c4e8898710770dec41d493d800a244c4b84917802a0342489c00512c225dc4af8955049e00a41bd807b112f403c02c40f58ae615ac2d185a701ea226c838814d1ed229ac5118a3b14f60edc27984dd14ce244c25b80fb112d226e44d89e50776012244dc3bb1ed103d607a9071122e226c49e8a6b14f613cc54f4aab800a25a419a85a50b4641fc027803500663dac4d18740953f0cd42d285a310a60edc83f4a3d8386013a49ec93d153a16cc1db8a96927b0cd415a85a50b46169c40d8821086e13cc49e8ab29137245c07a856b0ae6168c26e889b14d6288c5338a7b096e13cc433489b8ad603d42b984dd122e41c42d382b511362a747c8881e9137245c07a907111360eb415a8a3d0b4a169c40d85ad0b56168c2d3882109e60d5c40b83a3156e00cc523c1eb009d28f600285a30b4e43344c0489b856a226c21b8a471565245e07a90711476290c5278917076e41a24eac04f03d6135248bca4f128a16942b9856b0b46169c51e84dd153e207c42888670b830acc21c90b281eb03d42e083b9137a0eec4f3840d13dd170607a85c1077217741dd891713aa299c53b8a83881a27224eac3bb056a275444d90871502421c21b8a870812039455549d59136421c4ea8a819dd22a0a4eac437210e281c4a7894b811e021478b4917800a16942d389691ce2245a2e0c3b9138a0eec7a48a3c81eb03d42e09070922b29dc4fe85ad0b4a168c2508a6f090e24123a9cab30b5a12847638aa88b8303d44a5891501b2252c07a89150bba17041db83ad0ea628ac54189cb153a01cc2f486d90c623eb23a9c56b01ea15cc4a589150b820edc26e83ad08e217742d185a713aa288c5338a7b096e13cc489889701ee3be43a949d58b4a168c2d382b51502275444284f31412021403985e70dce181431d908d02012a064a18f8893ab0ad42b5857309ba168c2d389d509e605e444b86e70bce01cc04289f7096e27fa4eaca35141205dc04280730bce1b9c302863b03fa085476580fd011a3ca22e0c9d5066a0eac54085ad094217747958a771566281c5509051010a17040bc4f2b8b4a168c21b909b1d8e27f453d848709e62412763c5a50b4e0ad42d9887f090e28224eac5730ad613741de89af13aa2a068488a6a93ab275453b8ab3056a291e27990b493ab10dc4ea891309e629ea4eac5b3156d26be0f5893b8a9e13a248ac0050b4a15cc2b585a30b4e25844b4897113020ad427988851ce20edc26e909312d903d607a8005122a03644ad4915877603d4002893b122a03644bd493b800a3dfa48ac0f51296177448a86e70bce01cc06c843707760ebc00285ad0b4a169c4b48977056a0f2c43f80db0939245606c863b0c0a10dc002896112d224ec0bb82b52086080a07ac3af0bba03d44f6891513b503d61d7894b0bba0eec07a899b139626bc5038085129d272e5488085140526be15a85ad094210dc826499b94de02144fe4953800a257404289769297252c527800512c6415452490c1075a291a4a5c00512c603641d78a450bba27e448ac08501e917762ee824b0492288a2eeca81147503d61dd807301ea0bd403985e90db218c42ee89df1fa6070c824827a8bbb01cc2f486d90c62179c373863b0c0a0eec2ee81c31dae288c5158a2f086e)) (q (ReplayFast.packedGroup 6 0x283450c89f5056a10dc40b41fd800a258c15a881a80b301640fe82b30872278c1d689ed000a256c4f290bb04563e740a880d9137908ae2f486d90c6208aa21cc1fd00b227bc4f28479110508ae11589de856701640fe89e313b6020c4f2814713be42ec03985e90db218c4115cfb91fa507f602c80050b5607f44b48a6b14462944121822b0872194c1d6905f0aaa0acc53d8a230ae615ac1db84dd14ce432c25b80fb0eed194e00289690ac616942bb8a77086e29e47ac80df14220a5c4d682910f9910e61dd8a5114460ebc7b4800512d2090c53782b39f3a17a436c85fd01b240144e4422b83fa288c02c8a51048629ac4fe814301060acc53d80730bca1b94325822b05d6072c135853520bd08ae4fe814314a2020c511824300e61794372864b14f60bdc535800512d216942d18a77086e29e47ac822b142205cc175904f04d6146c45942b394a227f4041814305ee288c12182eb039626242d285a30b4e10dc767886f116608540fc90d4845700144b481c3038a013c01b8a1083fb0164002814d217608ac32983ad03fa25c452b8a91010e01cc2f486d90bfa036480289ce83fb1ebc02c85ab0456194c1d6855505e607f415982e5106a14747ea42b385e616ac1d685550b4e251c1598fd1059e10e207ac2cf01e920862d185a7056a21420fed0bb029a168c2d38a63146a2aa404380730bce17a437386d90c0a18ec31881fd05ca072c84e8ece83fb00144c0814d149e40540bb81fd042a08644d08f6f1e82045c4cb89ba8f632534434466b800a168c2d3896312ee0ad42798fd68ca71ebc848866b0f5e016449e89af10f225443294753800a261a335c05905e5194e17282b28873147441142b3905610e42d382b31fa917062d185a7144a403480d44f18b4a168c2d3886f10ea10dc2798ab2845701643d790bb029a13c45158a57153a280c17480830b8241ac54b822b0e65170652b8a0305d22a7417b85ab0b46169c52182b510ea275428e83ad0aaa21da278c05905ee1ebc33587b110421ccc32982e5076e1702159c4f1056620522e0ca09128227dc2d285730ad6168c2d384dd13fe12dc45888730b822302329d0bb05d2194c51a85730ad616ac1d683b70aaa28b426e87528ca7020c174814d118608ae2d185a7075a083c10a822b0ca63b3c0e28a1691870ba40a685a30b4e3c44107821504563b440e28a1c904301643d788c31502244c4108033127a220c04182f710f20ba44a183ab029a2a8429a8a3d2159250e21c89510ae615ac2d185a709ba2a1c25b887320c2230249ec8791565230e17b85ad027a230c489c879140d230e2d285a30b4e0ba4461887912a21c944cf48c38b4a2acc4d0843702361cba3d8d0bb029a00144b28a2114c621e452f8733006600144b289fb0b46169c1d683b7042629645298171010a12dc51e904e8e6716ac2d185a71e32083a335c05905ee1ebc85d814d0ae615ac2d5894f0cd605ec39983ad076e155426e87b1056a244c7ce85e70dce181431d88c3000e05dc08281791469230e01981fd0406085c2798a1d1cee2ada3d8ca4f13f2291417487538a6a230a399c0590f5e0bdc4a785ad0b56169c11d813d0e66263c33583ad00b21ebc17b894f0b5a04f439982b50b5608ec3d8866b02ee0ad485d814d076e1d4c37385e7127a244e4a18a848ea70ad431d817903fa08644d047338b4a168c2d38a4f128a27e44c882e90e4b046c39787250b821cca0bdc0050b46169c4c0896312ba13cc15a817a8cd701643d782f7122619ac4c588872176257c3a98a2e929f42ec2d285a30b4e28945108a37201a298c44285b302f2297c373862f076e3eb452947af80b242ec0a685a30b4e1ebc1078213042a05fc4a783af1456295c50a8a91038a27ca4a7c0590b461ebc2d3820f042a42ec0a683bb135e220c21b894f1f6e27ce04382e51d9d279e2d685a50b4e27ec52f8437075e128452c8487115a0b3c43f498f93ee428c4c749d989c2013a489c05905ee19ac44f47af80b2169c3d78a571226290a4eac5a50b4e21bc23c8a96936f290c52b85ab0b4e42923d7c3af0f5d264e2f580728cd7016485d814d132626bc4418437140e0ba404180730bd61afc335903c935f21e452f4993877e423c441498b8b5a16ac2d3823b027a26bc15a89930f6210dc50390a3133d1ec62d285a710de1ec417482191315264e2d285a713f6264c52f811b086e1ca24d7c5a5146e26444fc8a4902360ba421b872e910f00142d285a712c625944ae8e71056a221a3d7c0590b4e1ebc50f8a2112270ad4179883b85ca2052410c879145d1ebe02c891310420eec85d814d0f5e20ec15a817710f22a8452f808700e6179c37386050c7607f410a8f6f1e82045c4db8997811a03f241dc87914911ebe2d685a50b56169c11d83a310760ad44cb87af14b22a8410c84370f61265e4cf8879886e220a3d7c5a50b4e0dec3d78879043210dc52f483b8b4a26445248a45086e20ea410c059122642ec17b88210776257e0a6889f056a05dc4af85e70dce181431d81fd042a3dbc7c28117020203f4047908692bf24f452c8a05010601ca49ec073010e02144fd489f8b5a12842d28a3713f2292452282e9086e121c456482180b20bdc2d685ab074604f41dd85ab047616b42d285a70942227c15a8821086e1ca443c887f10de1ec4029815b1315) (ReplayFast.packedGroup 6 0xe8c1dd83b9052e274207ac167105600142d685ab12e2258c1ab84f301ea26040bdc3af074505e602c817914d6168c2d38f6513fa03c47ed81451f8e177451d84f314f60ebc4cd80730bd21b642fe817b019d05e602c85a30b4e3d942b18059035a15ac0bc81fb03d6166c13381e505ea070c169840b1f6603a454d8fc70b5a158c2ba829707ae3bd40a08393080210c2205c5730ad605e40f584d51f8e102c21a8a9c88173ecc7e385ad052e3bd40a0806104f10b4e82c8059035a3f1c2d582d3047a3efc2058fb1140628544e789b105ce022c79f44f5809e13c601a85ad0b4a169c7f044358a3a1ec214bc2971055102e7a28151149a13cc4dd84f101163c5c7a2426780b205e41d781fb038607940f5826704de3b9c169c2f500b23f1c2d385dd0816280c1698a42881720ac0d68fc70b5a16ac1ab8a4d0816054407a83a31f7e13d476b86350d4a10d227ac15113ee269c50589c308730b9c79f44358bda180403980cf0116269404289b28817169c4df82d385ce20540fc87a684cf168c13341fb80b2168c2d38f6500b205e42d581fb05ea19ec13a429786ae03d607a882683f701640bc81b7806e39e20bdc0891d8505e67e380050b46169c4b0897112ba093c0a38179130213cc7b2896282f300142d185a7075e254c03985e90db218c40bc81b702e205dc109896282f300142d184b50a6215144bf4059800a158c2d285770ad616ac2d380591fee05e47e3893f13ca27ac4ad89e120e213d40bd89e303f6078c0ed83bb0b360bcc4ee8239052e27bc172821708161e6c21a87ad05021b420fdc9e313ca0bcc17281b90ece05f40e889dc82f705e402c8ff720e207ec4f8417980b205e4169817a88171e743db82a10f6505ee0bc805902f629447fb8a3b14d616ac2d1840b14f613cc21c8a110472085c0e8875c887300147ab8968881729447fb8a3b0b5606e40be8a1104720eec10b81d10eb629da0bdc00512d2102c0ef85ab1fee179a0bcc05902f205ec15a85c10872078c179867f14c117060bd82b502f201647fb86530cd6170433fc5a7107519ae2d3882b037e13141dd866b1076295a335c4371561194e0bc82f2887305ec15a817900b23fdc00285a50b4e259421c82f30ca60b944374653800a0eec7384439800a25944b885ab13021d4c1d685550cd505ee02c8ff7000a258c329817b000a01647fb896302f228dc2b185770ad60bcc17280e501be167414c88370ece0a8c3e3417980b210e47fb907d029a1c9c0bc81df081616ac2f3c5e70cf73bdc11e45e783be09dc33d871082f30ad40a680050b4a15cc2b585ab0b46169c4b889810ea613cc1d6888502f20edc373896d0bce199c18080730cfe07842a884d3113119fe0028977130213cc3948275042a080432086a50cfe0f141ae472985c60b5a393c17b00b23fdc00285630b4a15dc2d389630816283406c89c501be023c8028297135217e401682910dca1f143e685f101ee02aa388c1df037e27647fe443980b20acc115433180320cc2205c1df0d9508ae002897f03f7168c262901682f701647fb80050b56168c0fd817b12d229ac5288a3b045629ec27982d3009e00d401b80331ed608e47ca89a30e210b4e002896903c629e2115c3af13fa3fdc1dc8a67147625242d685a50b4e29bc1dd84a114ee10dc243891510fe13d415b840a82f707ec17b80591fee00142d585a30b4e05ec4b88a571406290c4db82e9056a00cc43a89d507762a7428e852310ee21cc4ec855282f707ec17b80591fee16ac2d3817b045610e415a82d3009e076c11c85c11042282450e821720b91c960be81a688730bdc7fb8a37149e27e417484390066013c329c1e3149910e64fc89450b5a16942d185a7027a1c944c8422b875e08aa169c5ad0b4a16ac2d185a7006a00cc7b5803913460e94394872d06ae1c9a115c05903f60bdc0bd8ff71cd20eec4c5889f13ce00cc2d684a11fee053402781c303b620ac169822b086e021c10b8f4b1d9d05ee7fb800512ca221c1dd817a83f7016400285730ad610e40fd896903be194c0fd8a6b00b23fdc51d843914f613cc002896903be27f477b873683f710e402c80050ae615ac0fd897103be1dd4329c3ab0ca6153c40b477583f600144b8805908721dd2278cee5141107ee02c81fb087213c43bb83ab03be206c2a78652903715cc2b5881789a61ebe44d81ba8eef01640fd843909e21dd62d586530aa2077c0df89d90cf700440dc465383be0bd413d44f1829a3fdc83e80050b4a168c2d3898112c613cc15a888502f21b9c2f38073075a254a21cc3bb03f50ace0ef889b037107f6002897e83f701647fb80051ed207ec4b48a6b147627f453b81df086e07f453d907d09e62aac533906d0cf61b9c2f3807300ee3bdc4ca41fd94ee00144b483b914ce103420289c901ba29ca0fdc0591fee07ec54b8a43056a41ac54b8a030b5a16942d383af09422a44243847910fd07ee02c8ff703f60bd40fe8a0714920ad417384f083fb40a415a85b309e20b9c50441fb9ed201647fb85630b4a15ac2d383af03fa07ec0ef82f504ea09ec10a85450b360b4c159808513f2281c15a8437111221bc152877485a716942d38a051542291421b82b505ce21ba159c0730bce1b9c31d8605156210dc52682b52006001c08241fb84960b4c5248a45086e07ea115c5a50b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x36aa2e0c515047113d6122817701b2170427a8bb9192e08640ff863b0dce19340e586088c8301e410c811b0c8119ae335811b02322e8a335cbc3023a306a320c2b50406190435285e30bfa000402a4609848a18222e0c177048a13d464b814701061702329c63d0db218c41228ed68c13020c17482628bfb053415a8309861203f22f5c2451a9a327c0a682b501b2335c04185fd17aa086408d82010c821a942f1860b0bd517f61748083056a053412285fd042a3dbc08b85ff8bfe0572302c4871aed17fe30f861b0d7e1b9c31f8605216117f612282b501060ba40a682010c761b9c30d80d502ba046461045e99ea618ea169cfed040105ee0bd82d31aba36d46c78c6d1952179e047814b0486072c81642d385a632946aa8d8918d20ad412781770bcb080c31e86d90bfa1352169c2d30bce17a42f245f9829a13547f9815c8bdb3b640d745eb80aa000407e45e982ee091427a8bb909e308640ff84f10c79179e1228d4d193e316c5ea814d056a023c10c82010c821a9430580fd0236047466b857581be3082169c2d30aea17966518c6309aa17fc35f8633048a072c2eec1af02e6171e6938f591b5515d612284f5188a05442ba85c70106325a2e3c15102ee09142ba8c970b830ba42d684f18db218c427845ad8c3a18f40ae81ff0b3b045c10a8f6e8aeb05dc0e58ed70c6a18c435286d90c0218f406781ff011608542b1cf41182d13d60bb8245056a080c31e86d90c620914278c1cb1dad13560a6900485a7327c62d814d1a9a0ad412282d3022e095c83b863c85a7407462d417b82f60b4c654422b80fe012c0128ddb042a019c1bb83931be208ac1a38df5076e379221cc019035508ae7ce84870bca1b9430c868702c609741e8417b82f635546a68b27193e08ac62d4257840608040ba82151f0e348a115c14d00fe0ad412290050bf217fc2fe86e50d7e1b642e8822b0c7e19a41008257207908ae7ae86a50c82429c101417b849e08ac57c8ca5188a01fc0e6817a8457093c0a68439056a05dc101863d0c761b6437386310cce3b5c115903c88733624127814d18c62cd41acc1cd208d0c2610182f79fe218220fdc1cb03f50b4e6ae8db5169a31b4121807f039a0a5e0a58eee84570b940fdc1cf168506b617282e719c105ee0a88eee81eb3b6c02440738cde1a0202cc6e50c05012600285ab0b4e03d41798fc7009225c45358a5705ca205402c8ff7148607e4169823b1e4208e202cc059035a03d417985a70092273c52b8a6b05ca054400289710b4a28ac7dd835900e6280c77a8115025202244d88f3f142a07a454d4073809203d452b8fbb14560bcc02c81ad139e29ac17285a7102a05441228fc7010601cc5218ee7042a3d32039ced703f23a22024c05901e23f1c0248fdb00e63fdc51d84f314f60ee453383bb081a29da039c05903f63c9402489951dea04a44d6802701ea294400289690b4a169c08a8015022e288c0e5807302f628ec7738ffb03d229e20bdc24300f23b5c10c8fe880e7012402c800502f625a2024c1fb00b23c9407a82f30b5608ac0248ff7047601cc14b81db1f2a0b4e2d387a7059e1e9214bc05901ea07ec115817b8b4a169c08a800f009d01ce02c80f505e607ec7928fc700923fdc2d685ab144a05ec14b404980b203c42b581ad1f8e03d417981fb045616942d3811501123bd479285ad0ac616ac85d829707460eb407280490b3a05a417b80cf0bfe1afc2f58073061201e4169899c8613297c2038a5a85ef15ac2b1859d138e274c169c2e5083e394a0fdc05901e203d417981fb0612070c1698fdb13fa29440a282f714463fdc0ed8e691476284410b8f4c85ef0bac0788fdb028a3f1c2d38243102a3d3410a81f91dce28ea169c3090386016407a81fb05ee3fdc0ed8e6905a63b0c0a88e691f8e0bcc0448097087213544fa89a505ca3cfa26ac15109e110e60a889fb141e10e44d542f780b203d4179830903f6135417b44f18b4e020c1748ecf00e620542f481f90db226a42fe817889ab3f1c14b84f10b5a158c2d285770b4e3bd408a8015012e050414c806103550d660e587668613016407a81fb09ea01620fdc00512d207ec4b242f785ee070c7e3882b06b242ec16985a50b4e04540448097061227dc4fa89a502e600b40d7800d0b8e18d2184c5a50b4e045404b8ef5022e054485d8309010610d61748efe861328844d58a0f02e63bcc0bc42d3835a26fc4e389c1028e020c1748ecf042a085c77389c483f709140fd422b9dea04a408b8f25035a00144b289591f4e25544ab824502a2009c1158267a01e0152115c005042a0864773896283f706b400289651f2e25644ae815105d23bd408b8efe82f3022c06740f581ea07ec7e381df02f107ee07a8fc70372226c0bcc0f51fee00144b88963045613cc4c040f580b200142b185a50aee169c0bc8f251dea045409480151fb2177416980f512d226544d68a3b03ca3f0c14c8a111ff60c2207ac5a50b4e045400a8fd901123bd40948f251f8e06b42d685630b5615d407a8f4f03f6099c1d680e507fa102c1d282972121102e00b800f065d0c26148879885a701640bc8ef51f8e0b4c5358a3b09e6059c53d830904f50b4e2d285a7022a003c77a8f251f8e013c07a42678b5a16ac1d18297139e2a444cc8151019e01ec2e241fb9f8e06b42d685ab075e) (ReplayFast.packedGroup 6 0x1e9a41dc14302320084329483386160cba415c17500461eb2169c22b19ae020c169882797aa046c175821904823d54001862c904700a40ba80551fd607fa169ccd7010600cc17582d30f67085c0ba862c845708ac5ea821900f21ecc40d80df1842047401388228f672f5403c82190f66308408e802700aa177c7d0882700962c9a413cbd51842009c03c811d104701542ef88c501b220863cc8c5a8f672f5403c80df164e007c06987b318b5206e0eb8b268c070194301816e902b08d42d8431186220c3c2bf4235807a08d41cd80668f6f08d42d847b380963bb43cc422b84562c9c0eb822b164e01fc0bd87b11a4600f43d98c21026601943db80e1009635d401283511ac60e4c6b947b39a4600f403f8a2b14520234010804b0ba2174c7d285f30f6e045c09a8167015a1ecc62d80db1aea0fc46b18815042a019c40bc39b0b61205612086408f6f17642e4803d145628a4120806300ca085411a826305c639940b747b3804201fc02585d10482052c2de47b180fe0904011821702ea1eb60ff863d0f4f3e8402547a583a235e47ac8d22845728ac06c8c5b0456021c6b980e51aea101c1d68d768f3b182407e46f98482085c37ac02d0de705d414881ff032218a431e417b809205ea378cf750b691bb608e86d88dcf1ab424546e59f560c1a370c21503451b6604685fc8d9b020c783462d848218b221cc01308711b0e0608e748bfb092c2fe46c1848a40c235fc14502f11ac61248f828d5f0d4474242938b0e0a4a1fcc58507f10fde2c283f687eb16141fa43f38b0a0fca34dc6e10d351a5e37086b08cf31b8434b46118dda1842006c6d90019196e36c865a8c531b6431445f58db217d22ddc6e50b7519de37286788ceb19dc33a46658cee1992324c6770c91185e33b86168d5b1abc35646a18d5e1a8234cc6af0d311a4635786908d0b1abc34246158d5e185235dc6cd0d751ace36686b28d071b3434146b58df21ad2337c66f0d851a2633786888d4b1a94360462b8d4a18aa32ec6bf0cb9187e35f861e8b7f1b9c2df46278dce189a2d4c6f50b511b5e37985a88b871bc42d4455f8dae157a006c5c3001916fe2df800c8b7716ec006465380fa194a3cdc2b5029a092c16b471182861c423ccc08f1e4d0bc60a182f08eef162473e4775808a39da14dc58d0535140e2d18502858b169c16243fd8b160ff2229c5a508a5141e2d1850688ab169422a44578b4a115a228c5a508a1100e2c5840287ff162c1ff43fb8b160fea200c58b080114162d185048a13168c28445018b46140214cc58d05310a762c6829c8b3716242cd459f8b12167a165c5a705950b1e2d382c68587169c16144598b4a11623adc35301e916662c785988ea716347404737800a25ea396c00512f11ca600289768da300144b84687800a25aa340c00512b508ae0198a3d02f6327c0198d551a9a08ac10b82d28bab0e5c2d8422b9aaa090411582e30baa1906100860985620b622eac63d032f1b640cb42d39a4639dc6bc422b829635541208ece832f052c83a417b82f6065c6ae8db51b1e090c0bb82d319d2020c1158bed0432072c175862c845736d41698ce9010632a40a18d8f02ee090c3048b4d039a06b4614803b05d618b410a822b00c6175408b86d90c3a0572316ce8703fd06b60e68083048606b2304cdb505a633a40418ca90286363c0bb82430066035461482eb0232057430f86bf0c7e07fc2f5c2150bd33dbc17bc06705d311b409d42d381a630a46c78db5048603645a6807f039a06b67cf85d10dca18b476b419782f606b40cb85eb048a0bdc1698c9f15f22ee46518c97039a08640bb81ff0bd21822169c14d05a6190459a8bdd19ba01fc0e6801f05d2046c329d0090095190612282b502ee080c32081cd0ca519061228b0d0c822b1a169c2451a9a2c9c66b8bd5056a01fc08d801f04320b4a17bc2f71946034c6118d4d166a01fc0a686d085ef034c12282f7182e327c57c8bb902ee08640ff863d0db2175431c42f781a609140a682b505ee05dc101863d0db21a02318cad3023a2b1a17bcbd518420864046811d04020bdc07e4197835a065c2f5cca51aaa362415a824f02ee18c2178c08d023203f20cbc1ad02f609142f58ca31a9a2cd40a6807f039a1a1c66e82e90e22308c01d809505e21d9c41981ed032e018c03381170a1a3c1c28381710e4d065e11a81970a0e1c9e258801a8e2301fc08c90091f3d1a1e6a6807f029a091433dc0d30d0e308a323c50d0b6118d636686468bd709140d6817b0bd61c9c3948af9192e01fc0e6814705d21c4460b80d7197e19ec31a862d0d4a1b94310865702c6109c156472982ee091415a8631840618f436c86308e4f2c9c64f8cd703ae091403f814d056a1c9c10180031e751c9e17482450c7718ec373866705ad1c460a3807f0da30914343ced31f3d17ae12281ad02f617ac0bb80d30d021b6431e8203056a2be460b86391dd619ea340c2450c6318c433dc1fb1dad18e603f8f9e8c070e5c73945eb848a06b40bd8b27193e01fc0a682b501a630840eb8021011a012c2e886e50c0618e427ac0fd022e095a0d6c17b09ea32946aa8d89049e05dc15a82030c761b9c333814d01b206b481e44f582f617ac27a80d90cf519fe06a81388cf7337417480831946053412282f103961d9c06a8c2302323c1c0b98d2703d2)) (q (ReplayFast.packedGroup 6 0xbec1f78377064236f43d3c045065518860bb82490c421e9c6e683bb076e374425b8dc28f4f053c78785bd1f0217440ff804b042a00847a08c248c4309243588f67042a3b8c7a085d91e4630922e4c1ad1aaa18840d685c919c235546c48177194a09240bd887518d21e9c03b808517ca372c01980d5184a023408c83ab1b861eb401686f3045608542f880670b760e4c17e8dbc8f5b34ac7ac8dce8f4f3554652887518d233840a1817704920354612808d02320c2415882491e051c46796815c8cf7057c02b86399f1e186a2e4c1ad1aaa1724310c1c3038e3d5c69545c9835a36246aa8ca510ea036463442dd84361bca115c02d052202aa0dac311065d06b611581ad0396328c0da8cdd02860bac16e8b350b922f742eec01f0236194a2e4c2430396020c0a182eb052e318c3888c230bba369436685c88bbb0d4406b8da68b93020c2ee811702ba194c31080250b92365c13183930f5917760318065042a0e4c1318d970c9e00943d342dd99ba0b7465145cf8b9e0ae216ec24303960bac16e879918c6050c04180d51846046477f42dd8286020c3008f3d0b921864131815d042a045c08d8f6f17b906d611581ad0396328c12181b500fe2cd416a87990c023b8c2ee41b5835a08ac1218ca303960b7459a829718c619ec0a78da9077636b40698c230c72174478e81b5096e0edc6ce46cd803a00ec01e804b1846349c2e981730522189c0ca467b8486072c14b867b18c518b61488055015617d42ef44f18f323bc40da42dd845606b4651824305ba052c16a42dd81be308c0468f15118a033c16ac0d918c506b61158177048613c411581ad03962ee40bb82dd02ae020c17587b30c5a326c10a803d05aa051462286cd15f221bc4f489eb00c6019c09b88730baa32f2439c0d712f121be0e5817701060bac31682150f66326c01e815711611b3606a862d042a3dbc3d98c9b007a0bda16ac08303960bac0bb862d042a1b3457c82d510de305a16ac08305a91b360e5817701060bac316821504863dbc08b86cc85bb08ac0d681cb177205dc1218c9705ba21cc7a042dd835a2ee464b822b039605ec16e8af912ee305a4bcc351197d0b760e5803302ee090c183862f1f0207fc101821505620b7403149778c7225a62e887b19e3a0c1a37cc0d9188906b611586f90f62072c4618969158e06b45d180d718120d44603897186920eac5ff49698396230c0a181571e12251606a866a8f631be4115894512d207340a1808302ee1ec4175862d042a21ba4b6c5d11f4a25ae10182b105c121be01d886e8f6307343d88143010605dc17587110c5a307c10a803d10dd25a604181cb05d61ecc58d803d02ee18b410a814310dd244e4898306928b1be44a281431e11251637c822b022e3dbc10a81cb1289208e10d882292cb0a0415c496386fe015a115cc9f045635324b0c24902ee00740128dbd0726019c4afc2151f5d2576244815e92b3008441d82e312b115262a485b092b3020412489590095256e09b839500c925664a885d092af0c2c195495580320cb24a9c5890b612516041817705d618b237cc22b03961be2428cbcd1eb2302a3d6c21500cd1be6115817704821be403f8851128a1eb45e1495182ee3e944a6c6090405251642886f900fe08ac0bb8241128a034c46187ad8432007c3d6494590a21be41158177048221d44a28219129a2e8a4a2c177048207fc31e8fa112a12146428822b128a21d4626894f812a03424a2c8510df208ac0bb8241129a306a458c2f700c5214637c822b00fe00144a7803d11623d0409980d301c2085442882e310ea2734641860306a224f2458c94f007a05dc12089530c5e3b8c7c085d903fe18e44a2821500ce21d41c98c13186e036c458495382ee09040d749518c72254406d8c1292a318e461c8351069230dc1d58c32929f1ec40bb824110ea31540698c1f129b18e44a4c5d1128f3c740d7494580fe18e40258025185d22c61a88c388dcb1b9431e46f9845622c403c86f917862b1c4a1c0d9118525060698ba2927f33347ac8d0e872f0e5c033488390ea220a43cc39510ea21e249ec875190122c6115817704821be44588bc3161a08640ff90190bc6226c5e1866b1132306a458c177048222c4563821903fe40642f1893d01a62b9c0a58fdc927b2b1c318889915a5245633a85a89163037c45849138c66197415348b181b2230c10c88b0918721d45d848b182ee09040ff90190bc621d46098bb1113f009c08e80549133009c02a46f984561be444c8b0d11370354413489981be2226069887f90ea2b9a37cc22b0df22c3401985e902ee0904439c2151035209e43a8c4c8df308ac43986d112de2b4c43a86f915ce2c6c01e8827042a018c033813510fe036c2d88b7515a608d4286851116b6100c1f888fc90ff2b4c37c8b1b007a21d45738827042a019c031813504ba21fc06d8b7511122dcc1cb839316b6100c1f888a9075e1412444c53516f60ee4443c34516cd21fe01e8f3690e708ac439821701b221d443f8c54910727344e785b090ff3d646424879939e27342ea8c8090ef304c43ac3071de21e62439c22b104f05dc120881b83fe18f43d2cfab035d0b4e06c8c12845708ac3d2881a845708ac66b808305a62c9c413808302860bac3d98d23007a214410a886f9e12045c03148518482098c316864f0006) (ReplayFast.packedGroup 6 0x70c18345ad822e01c4124817703ee2d3415a814d04cf3c4c10141f780e209240bb817b03ee2fb415a82030c7a231426a820181b22ec20fbc24902ee3f947b7821503fe18f44628fab01b206b426a8c55038e0c1a0d6c79918d9065e5f6866b056a080c31e88c509aa03545d84193829a050c6744101822e3dbc0318b0d007604645694093856a053431d820280e305ec64f8d4d032e2c9c0c98bd5035a08040388cd70b5a099c1268d7b028601d400f8a270bfe17442e985d700b23e3c30f805502be08540fb827901fa0404374854701263a746b984870875099e6a6817b193e065c593819317aa06b403a807119ae050c76985ad0286080403a801f0096070c13a821504cd16b60a1820100ea007c171865302ba070c30d861f1f1e35e402a8215132609346bd82b78a8a09da038c17b193e35340cb8b2703262f540d6820100ea007c17785ad056e01c41268d7b0bfe17442e980591f1e01540fb80fd011e182a15bc17b1a9a065c0c98bd5056e06b2314c54d0b61182e0698c5a8b5b0bbc64f8b27040201d400f8c21011a0adc038824d1af616b42ffc04b038618b215bcc9f164e0bbc1008075003e208c69182b70bfd181602c879c8bff080403a82ef003e012c0e18275042a01542ed8fa50c8116b62e885d300b23e3c07e81f700a90ade2e98f8f00aa08542d642018236095c66b41ad832e2c9c6a68d5d0496064c5ea80750402007c64f82b70aea070c2ed8055042a05340bd82751326409c0d64201993e35740a68d4d056a092c0cb8b2703262f5403a801f02f617fc02581c303aa348c3028275042a3c4c1004605993e2f5408e8c210082070c6a68d5d056a092c0d686671f02080c100817120e517fe6ae814d049601d476945ad8bfe09d20d6c2e30f35064e0cb8b27145628a40bd8193038607546918fe5007a16b20c9c17b032e2c9c64f8a2b1a9a28a40d68cd70326181401180250042348c6b18c211fca08d611a81370b61181603e81430096175c7d0861f02be3c541268d7b075e0eec3028d728bd711a42d84575856e17440258001000617f215bc2b5049601647d285eb000e080a0c9c07d022e04647f28c211a4600ec0ba802300c6012c10a85d30c4e064a0d6c17b032e353464f8575035a0ada27ac2ef1fca00f411784f4860b0c1413c41ad964e06b40998c21011a00842fe85eb02e205d43038d230bea00f411780ab051a068c2ffc1e71af117ae15a814d01f915d60bd81971a9a327c08b81ad056f357412bc2ef05bd06b65938fe51a46008c5158a2904960ad412b863d1f42012c0408d73035a30847a0803b12b608cc2d841ad84ae18f4314802302ea0a440ca419782f635340d682b717aa327c0cb8cd70286046c2f585748bc3177c2f085f50c3e02ac14f815c8bd701dc0e180290436208c02a8d79049a17846bd861f0a8a40bc0ae430384960ad41738302832f2f540e18d4d01be3084046811d0bd6357417780d918b6052c0cb86070f3917ae08e8027011a092c15a814d0dda03f40b881750c0e182c69185f5203200dc0558201051a1b8215bc1ad03863bda0fdc2310a0e15ec0c18299035106b664f8d4d056e335c0d68bd502f615d403b811b0052086c41180550cda177c61088c501aa20820d6c17b193e353415b8cd7035a35740fd806f010a35cc1d68d770bd603540718c5b080e35d22f5ca291456188469180331842172601685eb0de507ee5148a2b0c42348c2ff81fb049a35ec3368c2101aa038c62d85c91ae919b60ba808d005a0a4411585f10bee016431582f103ee0642310c03303ca3f942d6c22f04ee019c2888e6e83f717fc0ba85ad184203540fd8c5a8b5b05d40a1808d005a08ac37985f5042a16b4171827503d635e22ffc143022e04647b78fe51842085469180d501c605d462d8d751f5e09346bd85c9880e0eec6bb41fb8286023c2de83090c320ac438841ad84960ad417381ad17aa046c03b8302835b0b9c15a824b0b9206b461080d518b6023c33641ad80660ad404682f103f617f43038d2302e2000c2fa81e50359172617382b50496045c12b863f204e1e6a181c1430bfd0ade0bd8d4d193e0adc177830317aa036406f8c5b18421724037857505bb009c16e45c9823a023c2e4824d1af6188469181e50c5b09ec2a28d788c43009c10d862c8b93208c2bac1b71a450c0e1778a2b1452037c610830300de15d4691859d83ca3f9a2bac03305de00b42afc6f3042a3dbc27ac06704f204d4182c5110b610c0e0728d75060609346bd83af077235cc1a28d6a8607327c06c8c5b011e052c4c98fdd1e720b6480c82b109e90ade6a68c9f02f6357415a82b717aa0c0c69181e5058e1d92181c1750dda15d215bcc9f1aba05346a682b502f6036406f8c5b1842023c06781fb0bf6348c78d89171fc907ee0ba824b011a00b42fe859d0de506b6055822f051a068a0bdc1ad194a36246aa824902f617245a181fb10ea31a415b8ce1028601f41818be5003e3cea181c07d028609241818dcb12c23cea181c959129e309215bcd8910ea31a40bb824914aa188404080751b962f941d78dd10756370c25b86b11ece085431786371e823e043378c250406149c0468021056e16fc18283030a7a17342af462182ee09243108be5003e012c2e885d31f4a3e3c2f981ff0436034c6958c25011a04742dd80ad00ae))) (q (q (ReplayFast.packedGroup 6 0x328c0cb83ef0b3a349a1f7c14d049e05cc2f64267836e349a11ac08d0455065e6c78ca305c6064c69385e105e9064e1278173035e18cc741865d09aa0a9c631829101aa308a07cc95d1b4903ce038817b032e03cc07c8193039e03e44f480050f62174481f804b193600940108fe5196208d460b40f9839e099c0a1824902ee0fbc07c8bc3003e25b402540f981f20fbe133814f000a0fbc2b182ef0c160eb41db8575068e17147f38d3a8c17350c54a84f48bff206c4e684f48b8b00141a385c509ea079c54c45c59a860edc69d45759a822a3c27a4563829e050c68683ad076e342c1a38cfe87df09240bb896d207d099e0bb82490eca25aa07cc24905de25442e8804b003e00844a088c281e7065c079817b00e203e40c9c1cf0c162ee207ccca901f2073c0a38c970f62174481f804b193600847f28133182d03e665480f9192e073c124817705ce0c1c31786331dc63e0430f85d903fe05740258215022e007403140f9849205dc0e783070c5e3b8c7c085d903fe012c10a80210ac503ce0cb8071039e065c038824902ee05ec2ba8267029a064c2e28bed003e012c2e885d31f4a3e3c2f9820303fe03cc07c821b01a6015c2dd8d3118520ddc17d80ad07de0c843d38dda8b8b05340c982490b8a3d042ff8c288d7f04d42d8426780e2065c124817704ce1d9410182b50d7d1d961248f1284cf05ec03881970492099c2e285ff185200ec03181370eca3b4c53480050096009440a8dda8ecb01c40cb82671a6225a481f45ff804217fa37cc50d0a0d099e124817704cd1afe5f6860b803e17fe4b4804a8bc3059c7f24575849205dc2ff8c6d056a15d410181170c7a3e8481f804b18aa007c2f045ff84920a5a2f0cfe51761171610a822f105634c20cbc07102f6065c2f08af90eca182c62285c505be09241778c970292330435f83bb076e331465a84b70d623d9c10a86370bfe09da35fc1eb1985171635f824902ee0bbc64b80d5182e1be408b811f0b8a2ee2305c60b0ecb071c0db8c9a8c1709240bb8765028a325c17783070c1618ba3b2c2491db20c1a305cf81129917862f08257161a050c3058ac702361be2305c143049205dc37c895f020117fe33785330a4d0fc61778249022e034c06d8ad30c622dd40468fe51636071c016829112a21bcc2f88215015e018c1f8803f16b5178612485ff00a21eb430587651046208406a85e1028606dc66645e18492208c0db81c30492333460f808d004e178402a82151e0209d2410c86f199a050c410486f83ca00dc06a81390e1a07ec13b850b0a561412410c6f919991d9602889448c171eb4124860b104620840e186ed049205dc2de8f0f0c323e040ff82150eca09d47988c4c904306dc40dc87518a9182e028811b0cd6313401a860a8f5b0364177824902ee1eb40e180df04ea08540ff863d203223142f1889f0f671e6460947ad85de09244a885db0dea208c3048c5503ca037c13a8c13042a226237ac11d01be21da2ffc5ff0dea17fc3d68bc30286251437c47ad849205dc3d981c30f5a050c2e28fdd1326045c80c861f02ba40840ff47b384921ecc0a1814f1a1a0eec1db8d1119fe12dc3588f67042a18dc33785270a6609dc0f58d0e8f6700cc12481770b8a3f7408b90190df207fc10a806708da226c09d46f58dea230c0e381b717991bd637686f50eca27344e786210e211eb65008a030c421e760e38ccc8ecb09247a84711838e315237ac6ed0dea21d462686f984923c0435f46f58dda09240bb81170b891bb60a1814b189917fe06c85fe8d7f09240bb8fdd203225322ffc2ef1e1a09242ff81170c122ec44e6813309ea304c62a808d045625442f8460985de09240bb814b011e182418445ff85de092406f85ff1762304c7f28f6f18aa08540e386f48bff09240bb814b0b8a230c3cc81c30bf609d47c0821503fd17164af8f6e832f01c4124817b032e32a457c85ff192e051c3768bb90b8a3114370811f01aa305a2e2c5ff192e051c12486f9182e171435f46f98dda2ee401a8667049205dc10d81ff0c7a3eac51e83068ddb17fc64b8147049207dc08b86e185ce3bfa336c6f90266305c08b81510116033c2fd85f30456199e64d8f59198517fe37c81510bfe190606f8c168bff09242d6c08b1e2d07de12481771fca3dbc64d8215038e206a0cbc071049205dc0bd819703ee064c10085ff0492208c2d681b71a6116b60bb86ed203a16b2100c051049205dc08d866b161a33a415a82030c7a231426a80d5189907de0bb862d03ee2d34376901d040107de124882303ee34c401b864083ef05dc376901d03ed18b6028824902ee04741818b4d0c620ad4101863d118a13540698ae686070c0c06f8c28860709240bb82b5040618f446284d503ef036406f8c12832f01c41248177032e07dc0c985ff0c5a2fb41818bc28c5b01c40bd8667006618b4027466782ee17f480e808d0b5b16b406a8303183516b61818c4c83ef065c038817703ee2d342fe901d011a080657380d315a507de0cb81f717da407410041f7832e01c40fb813305a616b431d824902963c52320c60b0c770364636462d83d637da305ca3d10e916b646280d903590b4e0bb85fd203a0234169419780e209240bb85ad0326065c2ffcb4d04cf0ad41334197849205dc0cb81171ede0854019804f02ee09240ff863d1f56) (ReplayFast.packedGroup 6 0xd4080409380da305c0498bb900ee325c05681c70ccd02b618386331d0603640bc8c448127305c02d8c97036e326c1738291038e244a02dc66d03ed0166001807102f6016402d8093015a2b1c03d807716e62c3417780ff00b6024c0568ac700ee222458640ad815a037c07940ad81be0354056409380b6024c368896f0402040c0e38b731636021427a8b0c840325bc368803b10ea2b9c0698b0d010a2dcc0acc95b020302542d84093807628f406a80930076209c042893d12b6220c04ac233072d024e099809280b705dc036806f012a016c5698631158e023403b8309161a0ac478540ff838641045bc405b80de016c33583ef01e602b443780ff00ee2f3411a87b10be103fe5e182dd199903ce0798077038e2142079c1c7127d02b64618077104d016e06c82ef02ee01bc07981c304ea08540ff863d203217d446285e30f66023407f811d004e1824056800d00b60c847628c7681ff1e645d840f380de230c37a860918260b740db8c54812b01b4037809515a6023408080f3161a02145b98103075e0eb41d58b7b16ee2d9c25b8f670c5e3c6c23c80fe8207070c0e38b1b204a2de2080c96f0da20bbc27a8b1b038e254443a85f115ce0fc411a4095806628f4037809502ee04040428159075e0eac0d6821503fe1ac431f8f3904020b6415882f1020508060198f2e835b00cc2f44159806601bc4e58c37151e18842e48d40820730ec25b8c32820300cc5018a01183618842e48ccc812b0bbc04981170c1202540e180d91fce1c4204ac093022e182417789510be2036478685ff046a304a049c2ef006603640b78f6f00ca0394232823307a6291c44181c304f639fc24e4059800601c402c8093012a040c2b18101158e01dc5864103812a024c02c807102ee000c0378103169a2c3415a82030bc218fa081c03b020228f443a80d518d904060bb806f056a4074101863f204e03542e28c4c812b0164038800300de037c069810281270164053807102ee000c037817b035a080404a8bc317da0564049409582f601c4001806f00b2045c7f280951636071c10f409580de029c0d68101042a05dc0ff863d1f56029c0d68201022e035404a8306835b045c3168303158e040c0d6821e80b301c40bb800300de05ec02c828f057216742f28c2919d202340428df1036e34c40e3803302ee00b4379822b042a17c403385bb0726376c1d582fd1bc917960bb82b50bfa080c046863f1836178681385c585ce1e6a2cec3ef011a17f42b1cbed00ee33a21f7cc1b00ee2e8a15cc07102ee05ec001806f00b20ae414742d382ee065a15cc2d3057221d431d42b9838e37dc7ac8d30851f2d3436c8ad280b3045c02c828f0cd63f9415c81190f390ae60e38c1e851f016408b862d012a06b406c8ac6835b3f9406c81c7163502560bb8103012a05dc7f28f6f042a07fc31e88c5035a1354388409597da02545d8410382ee2d345738095856a179202cc117043e025431680591fca250a04ac177032e025202cc21f022e18b402c80d90205087e0bb8b4d032f0ad437282028207206c43f88c3005a3dbc07cc2150de503ce569811916190256614811919d101661818ad2800703cc0bd807101f2000c02c8c231946073c04a8bdd003e012c2e88f3d0f32318c08180d3032e337204ac10300b2308c0e78ca31486290404a8133026e33740cb903f0096349c01288151b2d065e0a185d71f42187c0af8f1504a236b41d783bb1b4a121c6d4410380b2308c0e78ca3022e02545ee801f0236012c66e85d11e7a034c2f0409580b2308c0e78ca3148629043668fe500c601946938215046605cc011903f0ba2174c79e86270f320644631828d012a17ac0664059839e0b346518255011a008402585d10ba601647c785f3032e08d405580ad051e0fbc5ee8055043e19147cc8e9d057203f4081814f07be10ea1f7cca3039e008402585d30be6065c11a8d271486290427a8cdd10760b8c16f4197839e008402585d30c4e045c08e8bdd0d9a3f940318d27042a05cc7da400381f203cc6518a3f00e205ec12a8d8f049e05340e782970326318c6938dab03ce000c12781cf0326349c51f82550042012c2e885d31e3a3e3c0d78171032e2f7408e83ee832f073c010804b0ba617cc04686cd045e3f940d18117051a02aa001cc2300062f7400f804b0ba63e3c0cb83ef9cce01520cbc11b01a63372001c24f039e064c693822f1fca3d0408b8cdd05ce194c0ae80030f4a18720c9c173129240fa07cc0f300e205ec59a8193032e2cd4651856317ba0fbc2ce827504f6144c2e2823d0bda037c06a80e319ba1bb46318da70f32101c79e8da90c320eb407c45ed806e328c5ee85c5042a308c0fd80270e1a015409c85df01b223142f0c79918c5171608e811b1846037c66e459d99462f7417182ef19ba050c08d815d0c3a17d4462879918c603544378c23046a349a2b1c5631dee2cd22b1cb3507df07ac6d5419382f603cc59a80710326065e0e38266832703cc6c7817b166a328c038819717ba064c69381e507de09d42b18575806e079406f81fb0ee10fbe0bd80f300e2328c6c781931a4e07945ee82e307de337408d85f918c6035409c87048327093c0b981af0c663a0c26a8c6303260b9c06c8cdc8ac7337408d82e70bf21c1c33f8c6287df059c06f8c23023a1c120cbcb351b1e)) (q (ReplayFast.packedGroup 6 0x4923d3c3df07e91e9600f804a8f3b12f42bf479b8b86173429b44f983f20aec27c86bb0cc11d960298bba8db73dd42db411982321b6a388c4751cd9046608c8c19023a2efa36dc6db19291bde0db82f88deb32ac676811b17dd1bce0b382f48ddb05a409e46e586061bba36dcc15023e2eda08cc11902362e7236cc18503751b360be81d90375062e0c5818d0afd1afe72b841d08e61a7435ac6a9091919fe672811b194d19de64f837d193919b60e48173032119ae060829c8ccf0b040864645844a05fc10545db8bb62d1c0e78d588bb7072c0eb8b2c84071bdc36d40fb886e0d6a005c4f3049a01ec1bd80570bb63e9433b835d06be002c2de80fb0405190680380548c7f14d4135463d813a034231dc2c1041518e635087010a3a16d2318c46d00c20502316ce610b6918a621785a08c4305b423185e08c170eb4252460988ee3ad2302c3dd082a0fd22fcc3dd0bf118061ee841508ee3aa41fa45ff882a17f623b8fc9091a17ee35687008bf310547e483f50d1e1bf21c0c323070117de05e8298857311ac15c45f38ae217c606282988bdb15c414c45eb88c60fea2f4c0970219179635d843e8bc7142c2d845e1894a0eb424f45d58b0a16ec1fc433380860cb2194c32900260cca2e4caaf0b61171e1e485c58b86173429e45bb8d221b5a2cec683070515d622e83e307f9110e23c84428ac70a0c14d42d980c20b622afc283053113ee37486b509f513d62e186bb09f913562c685b0889b0fd434886e30b2910fe28e84fa884b117c1b6845087df11841f743f18d1a11dc354848a87df0424229439788ea10fa19bc20106430f7c184c69f06071a3c1fa42fd88461652178c27305f10b7621183f507e6029c18f82d982820e9c0ab83bf091d0b562b085b085a7032414d42b9817e0ff2148c0a902490a3e13882f884fb081c281427b8dd20a047cc82ba84cf3aec2ca423585060b0a115c2710aa9087e14082ba8247056c091420187be11020fbc2c105c106b622f84568347057431c8054832f068c0a581968347068c62081531959068e0a8814d02aa311a0cbc14f029a31c20cac08100ea01fc5f3417b895614020afc467028105660ac8dc7069e36ea0acc343069236fa09ac03300c904ce04e810c820714541d24101889a397a07fc1e7204503e602a863902bd02be0518283021902b601c8a46814b025c094810c812b06940d382850531024e0868111014a1142038c3b9063901be2598726804f0c5c18a857e800b0e442d8400382f601c4001806f00da00145208a43004e2cd403e808100ea33746d28bdd0202328c5218a41012603e469340939846290c520809505de36ac2a782790466024c739811702dd02560e48173184600840468d8f00b6318c14881af0c5e18cc2f9865d015e0aac21280db1b4d016e77984d4804f0014001806f00e205ec0138cdd00b602146d2807717ba29040198095148603fa02dccdd1946308c0db81191a4e08d42f88f1d00b3071c0b981ae804f037c0388003000a01645ee805b194601b40bd8c23023a009c17782670127023411a86050be1016e0e385c6804f0014651805917ba308c08e8027000601bc038817b05aa363c04684d50bf618042f98ee3015606bc146817102e6349c0f280370aea068a02cc0df02f601c400280591946290c5208c230c42349c016829100b6045c11a85f11e7a1e6416a405b82e603647b78c63042a016c3cc40598066290c52081c3038e349c6d58fe5045e01643ba813502ce09f4033854b0739016e0c8862b0c010166019809501590016001806d00de01c40bd8059000a01f4040807500b627a464b8cbd1772024c60b81018076056207fc95b0b61024e0e789e9000a05dc0498c45060e18bc7c081ff042a03fc08081350c5209e2080c06301b600fc65f834f196103fe4f482e312260a4464d80f99fca00f409a81008127022c7a1830680b7000c02c8075010201f4037807102f6016c5e18093180d03ce0e783068127024c5f682ef01e6070c8208c0a81e7230c06d89711811024e0e782d280b7000c02c808100fa0014038817b00b600ec0e78093140205646854093807604cc069806510f224f202dc00300b201c40bd805b039e020403e817700de095c60d8d0b011a00841d783ab1a2233fc25b8f670d6218bc10a85bf05fa3dc467a405b80060164040807d00e205dc036806f02f6016c6748c1b1a160ad4046802104060c2431e81171f5600347f28ccd03923d9c19b83ab19fd016e02c8071039e000c02c8081000a01bc038817b00b6024c046802105a629a407980f9007a34c4379821502061afc2a6816704f903e6534806f012a1afc7f2806301f234c2079c02102ee03cc01e8d3105221bcc10a80ff020729a40028069072a1752079c02102ee03cc0f38d3105221bcc10a806301ff045c11585f70c560652079c09514d2001402381ef015b1afc7f2409382ee065c614405b82ee065c6f84059800601b4038817b00b22be402d8ca901262ee403d8077197a325c17780f3015a1902079c1c32082330a049c9e913d600cc04980df192e02140ac8cbc8127016c654803300de305c0498a3d13d627a43108c9b182e00b403786f3042a06b2049c9eb13d2188464d802d00660bbc0e3855e80b7024c02d8bb900ee037c64b405b8126016c64b8085197a07dc09b89e913d6) (ReplayFast.packedGroup 6 0x163c48e85c7044a161c17c86d502ae104c3bdc4771d651d8e054874c8b8f08fc12a85c68bff169c2c485b108ca21641d884e904da0bcc17c82cd02ae24bc2ff89ca8e6b07c411281ee8e07163c26945c78b0e171c4974363867238e219bc36506a628341ea83b5066e11941c485550aa209bc1b1870313b20a84383c29f0f291c0e3f988030ffa0e9c406467387be21e21d3c3df10f2108c507436384de05bc1da83b106a6137c1d3860f105e19cc39d88e511e60d8c47546738c26104c42a884f07be11d443c869f0d3a1a3c33c86a9081f0fcc207833f0915184e30989031022246a309c42108ee38c4720833f1c35183e3c988ba874f1f8c3fe87171006201c1b1c47502b60ce46824337876a0d8c1ea8a0d0b4e07d41a989530aaa0954113826f074e0c7c19b849d094216c420981570ad20384197800f021e0b14166860f0c260bb433886730d1a1b7c381859511f11c0e1fc83f30152284a309c77b114e184c39a8a050b29184e05489b508f222ba307c7630fc50cde2aa8227074e09bc2d38953141a0d4c4e4860f063e0cdc4ee89e70516184c16282cd0e05184e07884150c261cfc1ef89e104010cde453828b0e0e0b1445283368e0f0b34383433781e20cda307c26f0b4e254c30787e293e32004402881307be108c43c89e18d160fca4e4ca0d021e169c2d88569133b0b7c1624811882e11e42918e4e8fff10843ff89c910211ffe2ca8e630dba148c34e8e570ffd1c1e4f08707133a229a381c2a113e1183e307870287170e2c11f8045065d1afe40088050d7e204a509c3df0e7d1d8e40682a50ec51c0e38d82a50e050cde19b870694230a844544a0f9d3616523fcc0a906110cde0548337115d183e3fe88030c1e2032389c7130fe21fe4307c15b0d7d0a4645a8731114e22bc1cb860f052128361388a0b87aa28261da85548f270a7c3c94a07933e03b248ac91505d928164e986dc93d727ac4e14a0393ee23e2500c339097127b64f684fa93ff104c36a45cf8502173a4fec5850dae1bac34883bf1d7e0fca4fdc96f126527e64b788f693ef0a8445349f58b0e27ce05486e493e326743a84721909627944ce872093df10642ca49ed8a3a202a4f5c69b0d7127a628f85b68bcb170c2f2891e93cf0a8449049e5924a278e15088b693c324844efc2a11169277615088f8857716a42e186650d760aea4edc785054623e2383c73505461c1a4ecc779054622fa3bdc8c705461dea4eac96f1179274e34686b707e6156c27e46138152274430983f893a3056c09049cf84e20bca4e5c9cb11f5273604b80cc9193056c46449cb87923a924e4c5231d45271e2c3827b10f91eb615087508abb161405487ac857713f42ae82bb0fb525be770843e84b3090412c489b88ce226a07cc07701f10a5e0e782968c7f021c31f405b849e016a1acc24306b125ae1df896a92db25b44b746398a3a18e2082c14f020919b6011866c92c701ec4b1444387c2110a360c0830d81270623089c0932b11744ca4999808a26624a2c46d1289256e01d895a938b367c6cc8343166d01a6289850b0a2226dc0348067137e004c1ba49c3895213f24e0c10908a926fe2d789bd821226ee229857d059126de03389b3802208324d8c4a909e926be215849c935b05ac4414995821226522cec59d0b8526ae21486d49353138c41549a7802a003c0d4417d82fa06f24d2c57b09b1268e14182c493430764365499f929e03ba4bcc46307f925ae1a3897892a30b241128e8e8d5f25445c086af170d25464b58950933b02a42fc4641803e19024cdc173049e06ba4ccc1e7044a265e0bf81a6932b0f8c22944af895e006a4c8c2c905c1190603a86410095263e03e804a92bf1434258836b0a0122e6233895e914b263c45284191171263e20a841d1155262e0be81c08cdf12dc337498988da05024c3c469080126061ef83f2916305cc45841b18c5e06c24bfc68d1d211bae375848e92f7125c2d841a380ee068a4bcce0f069a38b22dfc1770b7d25de5848b0f067e2c2a4b8cb6f16c60cfc5c0496f9c1e0d3c719496d86860d2470e496b86920d1c721496984923d9a0c9c1c903251936313864c92c30d045a0495f8a2616c2458c1c5116125760a281628eb71d6c368437d96e60df4564495999e60d1c67b49519c5a0d4471944db8b1a39ba26bc4db0ada135a4a6c145192525261cc85b0928b145403083a69287117c26a4941868e2e2a49fc3471c6124f61ee83f28d4f38dc25b8e508c5b18b435346e78b721b9c380491788c2042409d48c3844a09d2349c3dd1d6a122c34986a69163090c82747b188c20502370c1730cdf09440d84643828e1b820c3c1870371041621b81048c6f054c7ee412b8256018a0bcc15102f109860c2820c84bf02840684259896e13cc0bb8259209e06c4358863704be19bc293425984b207fc3218f810cde3c3c130852684b3096c12c87b10a4d227e2c68e7a913704f47e2815e913312a446b48898b4e16c2441c467094118e623a86390ab613dc76f85b48c7311d431c887890ff04f409d803b00cd21e623a843a90ef00fc035487385e6095429c486f8afa3a2a428c29d1077037c17c45dd82861772415c58f0b3516ee2dd8604904f0f041918e14904710bc36a482184e63a4a40dc16d05e9205623683a28f67059c09e47b18d4a3f723d6c5a90c2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8213dc06105ba07d41a9843f0b0a0184236866304f6223221fc5850bfe241216cc2d90b0a07d4221889d087e231a221c46d1f8e254a21fc2cf0b9d0b6603082d905bb05ac44d42d983ea0d4c2c2806105b2161448e85c708da254c2b583df00c227fc290815713f90b66236888504f709ec07887b2850305a444d421f8b0a07d41a989ed101102460c48205141a02443f989f705ba23e2048c365040a06245068281012201841a9873d097502461a9821f012211b450682d905ba195449042dd88da10fa16cc8af076a24444408953059e1f6c53d84df0577148c485428180c2087c1a9828105ba1ff2140c46d087e203210fc46d050102460488a0d00c20d4c10f86a705270a8416c88b6843f2834236821f0526283410f846d03ea0d4c15d843f92a61f6c03082130e66004400c854f065e251215dc89d124a0b3c3398e9f12c90a4e1da8f330762231c45b895308ea1f6c559829309be230210fc91911661f6c272829f0f190246506806108da0d4c3ee87e5059e0aec10f80910dd90aee40083b51e6611b41d889530fb629ec26f880f08f20a4e54384b7145d0626102836503ea0d4c15d86bd03120a4c17ec58713f10a4e17e844303120aec0fa83530526198421f82a1117912e6150882e85fb110c0c481f506a612e417e88e511ee18e447542fd897201841a982fd0cc210fc31846638846059c290463185b2247a17ec90f087e1ae436f82fd1205110e0c482bb0b0e07d41a9844313f10a4e2c38292888706240fa84428a430f7c030846d0c6204f405380f107ea1a2c10044438b4e11b44a983530cc6198421f893283130aec395818914220aec395818900c20d4c29082d913c605a422145218e560aec19081898972148447e88e7031223b2290c90d00c211b41a981670a4204f2395c2bb0b4e11b4395878912a623fa3c4c3df0b0e0d4c3fc472b88da254c48c46bd86ca081415d8a0d0d7a1cac4fb8a0d00c20d4c39ec2d9054211b414088b48e5711b42d3895311f2169c236895306a6195414089208cab0f7c32a46bd8976198e23685a712a6244232ac47510f21a7c34e868f0d52105424683f502ae029c31842bb83ea0d4c15d86550ffa198c33087f28cc710fc405466187be018423683530d721af434786a1040203c409f80a707ee0c7c1d489448cab169c030846d06a620043fa89531026087c376852181e2080434f86df13dd12e60b584438752220a15dc1f505761f2c23685a712a60d4c22183d7128a127418f841313a61b742ca880c888711b42d3895300c20d4c3fe880d05bb0b6440142bb90020aec3fa421f9002087c3fa42d987be11b4339869f0d3a1a3c35482dc8577169c236835312a6087c140c3d702d2128210fc81308da20144f884230ce6148418f869d014e1aa416c420586ca08140fa835305760a0410f84430b0e25bc47b874f112e224a221c58703ea0d4c149c96f121d087e10282bb06a60a4c10f873d07be161c3fc421f83ea0d4c44880f7043e198c3508201138d0a4e1b2890c85030ed479983b103ea0d4c2218293050221ec39d80f7043e198435d89c311e6135c27084df13b50a06221835303ea161c14983b51e660ec41ef84b90e560a0432a874b09ae138426f870b05461d4232ac4a913d512e61a981f50152225c1ef83b506a612e444a852111160f5c11582a110e112e60fa83530fb6137c44784a90a4612e44e1429391ca1cfc0548293122212ee1508a0d115d0a4e440828103ea0d4c3ed84e509be1e2448584a90a46270c35c86550d2e0a4c0e384ba888707d41a9890d114a21f439e80f7043e198c3508442914b24340fa83530e9a224444bc0f704023a7c10f47db876a0ea42a846a78542283445942bb840a0d9415d43a79cd6080215dc1f506a61fcc2c286e91d3a0e9c15d87db0ffa03dc38b43a78fba200438c80f704010cde3f786a70fe90c8615088b2840b081419b836506a607d419084650b4e16c42c083a7112e22942c0896e860713d418186ee914b07d44fd89f90e9e02a420c890f07be113244bc465112e23fc13384130542127c0b688a6912f204448c83df0ff31ba474e847908750e9e4f6881310221fd2190c3a70b0e1fe44fc85870bca0c8444b86390e7d225e2c380a913f613d437784230607156c18143218e9e161c05489fb08460c8448747f98b0e1fe447688ff083a099a3fcc5870ff22494408c41904cd1fe62c385c70bff108c13345c78fe22462290c67307be108c18443a78b8e204c4008805074e1fd21e7c7ad0e610e2607882c4840b0ed41d483650b120cdc2d3835306ee16c4232838d071208141e74321864219ca1e7c1f50bfe05bc10a87f90b0e204447e88ed11ce1cf4454847502b6345468f8cfb178e0f3c29085350056225c168891490231fe448e8587125e1d343f888b302b61084375c3c90dd51fe640187f310021fde2c287f19cd619ca102c3b507520d9419b820489731ae4347869707ee0fd41a084b886c711e41b147938a3e16d2102c5a70b1216c423281f506a617fc102476381ca0be2353c7f70c721fc22ffc5c70b0e27e42c385e50b0e25bc487874f0ce60f7c21087f88b8f200c40586390ff908162d385890b62119410283b10b8e20ac40481c110b217fc47e88e711f611d41e486a71afd17fe2c387630b75171e2d385890b6211941c688090bfe) (ReplayFast.packedGroup 6 0xe0e028835306420e0a290c84f0fee2152225c2cd04fe0b0a221c521088601442ae81170b0a0d4c22583370dd23a7442c867310a515762218521087e0c84498452187520ed411584431012087c137860e821707d408544438642159a1ebc5550aa209cc290433788ca0f5c44484a1141615a41778e9705860cdc08743838b0a24843f8891084471c1c45f422185460a843bc410b81e209fc1644069821e0b7c1634051908e0144288851306a616a4034874d0a22144c2d7858511b220243df80530152170c36b86830c2a1a441c18127077e055c30284a1123901a602885130a2216a438f85cf0886171c02885130a2216a403485af00a602a42c2810b06a6170c36b855d0c6a1a0c30a80f10706049c4dd8143010a07d413089b31362088411180cd11622e5a2e7c0510a2220f22e3c0510a261ea2221c0510a2614442d483530b8e1f9c38b80530b0a110a2e3c0510a261e7a2ddc4770b6916a62d78363137d166625485231401099e2c382668b0309cc179440f8d5a1a6434883dd08ee103a227c44f0afd159e2c283530b861aec43284a71d42217a290c4df0f2101461b28050874f104c1334205877e14642a84051908e081402883a70e3d13ee1508730897715c42cd43a788c226f2028c051074e112e2c283530f7e2104029844287ef170c35d84a6874f1f4410280510b0a0d4c36b8685074e112c25d805307ed13de272859a897716142e186bb06a6129c46e8ea111ad112e2c285c30d760d4c3e084a71d421ef21d3c5850dae1a142d4861701520d4c1d3845b08960b1c16687a9107a21547c580530706121c09343a78f5220f44dd8053074d129e254852309ed110e36b868507ef0c8c1c24363936e042409e8e9702ce0b7a17ec5891111081617e8363040a1cea1b1c2fd00a20fdc47a858704c207d41d8835306c50fde17e87f286c7232c3da8053136213ec2d488f30a32192426b822309c2063c3c242fd840a0bf4028826107621d340fa835306c6118438f43638b0a22242b385610aca114c08489b109f63f7c3a542fd80a20cdc4d989b703ea0ec408b80cd06420d8c17e80a90b0a110a17ec1f506a602a42c286d709ea13ec348855b0a320fdc1fa84bb08b60c8c25382fd0606226225dc5a712a622243e088dd00a6260a1b1c8090b0a0ec41a984fb09ea1464253836306062032221c3530f7e236402985a90dae2ea44c186170d0a2224093838308b6121c48e443f87520ed410f8eb90aa10cde00a820c812300f403240518b4e0244028895308960b1c21f82de80a3014421f8a030fe50146102843f00a21cc43d6871680a302442c2805108b626ec0788337015216a430b812102ae0ea4250405180a210fe138821e80a3014449088b50542200a1d3c0f10ab901460488205087e1d4445f858502b620342d480a90cea185c4e8812701e20144163823b059a0e9a21fc423079f161413343a784aa0bb21c0c1f3026a08fa10fc3a91411042e1f5810b08a502464308847043e0e9c0fa8091107a161c1a98380874f087c0fa809106a61fcc2c287e710120e0627d86d70a321a1411583bf07010d8e40489b1100d0bf646e842311a1087e17e81f507620d4c10f88a70b0e23d44d888f309ea13ec253851913ba0c0e26f8702843f0bf42c381f5040a169c1a9836312a6116c10f84130b320c0c4d8841512390c0e20a891a843f0c0c45d891d0e9a056c23b821f0d690c0e0fa871f0b0e02a4181436385fa08141b1845b074e104c16c43a78b0e0e9c39883dd13e50e9e1d380a90f590e9e2c3838b87ba1b921b1c587079e02a41b185bb11690d8e150886485fb08142d387f306c6254c22d85850fc6200c20a82fc86c71fcc19bc80d0643161440842fd8e2e200c0ad877a852337e46f4833f1bbd087e2c385ca840b118408484530ace2222048c45f012226f4091c09106ca2834091838d047608f413782df05860b1c14482050351048e0488365141a169c1a9895302460f5c250849d1112055c20985810ad20b2416180f1059a0ed42aa8255043e245413388aa843f24541d388ae8247024409182c90ad22222091c5a712a602441b28a0d06a603c4102810f05160b0c1668123043e0a4447188f108f23e2a148c58705220a8419b88e885230cdc451421f8fde1c4c3ef4123876a0f5400a83b101220d4c2c2821f0246279414882fd04de06a411e8051054215743a4429184f622b2091c35301220ec41ea83b5043e0054390829105fa095413781a9047a014409182a1053e1c3a17ec0170472155c1c589a709c210c430942918b0a0a4413781a9047a014436b855d0d420804397429184760144148421f8b0a087c13d87fa843f087c2c280150642095413781a9047a01441b18123066e1c52091c15b02460bf417643638b0a1f8419bc4751eed0c8611c8557134e138421887fe85fb184433842dd8b1e137216cc3a909390a4e2c588888503148c1b1421f843e1f9213dc4791eed087e402871902b61afa102c00f021d06262c1880c81230d940fa8353040a11b4030818901223d8c08a813d02ce05a410f827b05fa0d4c19b427b83ea0d4c3fa887d115223b44738e570d4619941678964843f01842368f63022a04f40b48167043e09ec030846d1ec6045409f80a703ea0d4c2c2896f0b0a27542f28893059e17e213dc06105b209ec14083530526)) (q (ReplayFast.packedGroup 6 0x1a4244884707ea213a21ec28307c312e43e8406980d221921c4c4ad095d0d8e1f086d704f61a84166838908790b1e1928400853700640d3426788e23aca0fac199033e006a055c1f5216613ea046c19f053501a642a80691d5e023423b85870155023623b8167011a0bd43f982cd0b0a3dda055c4431eed01a61b180ab08fe213c7578477107a0b1c2c3880906ae099c549806910150b1e163886089fb010439244fb88ea161437843058c5a123212ece6b200102ae1b185a708da02ac2c4847f1d5e11dc12e88610b0e11dc2e586fb0b6a1474431425d88da1f8c3cf880b1012097428e85b50df6172c1828a5c894f02fc21683fc86c7129c08483ef0afa0d8c16444a78212129c2be899c86c711841b143ef88c204241f783b308ad129e08483650359122608484a68897112c2454423850617da07ec6a90df603f220ec44b091d0fd623a83df0506108c1fa869f0dfa10742dc80f1059a268a1fac68f09120fd2253ce8f0ea50fc621083f11d211226053829888f70c8c1e084211d56260207ec47701f9112e35686ce88870b34379444186463a4221fc011066110761ef8ffe879f1d8415287c6874f0f2412dc25b0b890e5e1d6836507390c6e20d831a866f390c68e84871c990c6e20b841f11e1023623580bf085a02341fe430381920a62163c35703e90a8631e80e685270a04162428b851637ec2448cee851712142418cea851333b46fc84871c010a06144828b0035099e1ab8638821711ac085422b817e197a0fac6e91d3a170c35d8475072e21e4078855b09fa3ddc0fa82c6831303c4220410b885a042a092c4e30eed048e07082f4811b15bc760402f805e11ec0468069101102362c3808d00d20d4c48e81231219042e05f8402811b00bc22e8337005e0234115808d005e11742d380ab8a22254a046c02f08ba0f8c22980f1132a01a42c5835308862224289808d0e321fa43d08189024902362c3845d07c6114c2c588890a2603c44ca8353011a02ac46f8755024a1f0a055c41d04cd02364698747024a1eea034c02f00d20234231842905b10236034802f011a0ec421f8375076a0c6c18183a9076a0d4c055828108ee042c2c3883f12150a0648d8281120502360178069011a08ae21683a6811b00bc22e829280d300bc23d82a10fb200bc04680690a26162c235888880d30f3c22183b507520234102858706ea005c150835312222374490806908ea112a046c3cf088600bc046837506320c34253408d879e110c1508375002e043c00c831b076a0ec41a9808d12222484115892c854300bc23d83cf05420d4c27d408d8a4215c40464521841a0b2227dc5830dd23a743fe8e5710050a861e7802f054210fc1ba830d063214842d784fb043d148620083fb01c20be427dc27309eb0a8c3b642a1879e110c1ba830d06320a8401784fb094f11ac05f840080d301a40fa84f48527144414942c7859a0b1a150c3cf005e110c1ba82a108f7118c19b42a1822e005c03481f50b060d4c4ef82a1115e228423a84f50897156c7364443805e10fe2c5851108d222221fbc57b05850f3e017858b06a60f8c22e899508a603c444485130a220f3c1fb81890e361fb409287a287ef0f3c01789950e4600bc1e7858708ba162c44485110a261f0446e805311ba0d4c1d3842b12420f042ce43cf805e11742c588890a220f3a1d3c45d07c60e9a1f9c42b0c410f5e3088120879f0f8c22e8383074f0fec2ba8385861a0cca1c1c583074d049636b80530c2a1a140924337875226ba092c385024a0c7c0538400805f00bc423422b88ea042a102c5130455048e36b86a11cad042e2538edf0acd0146098823c805f014401785130a220dd400c820d075216bc08584a102da005c0b4806882170d4c0288520811b134c26e84e1037100be085802f0b120234221888908ce1d32085c051011a00bc2c4844306a6048c100810a824716143a387f10e81042e1ba83a9061a243448e88d908ea209a07ec5b5040a122a046c02f088601441d88353024603f41d4843f011a26b41ba83b500320c6c181820d0e7e042c3a540fd8b1203f410083530b0a1d143f8873e8403169c73740fd87620d4c1ba83a9076a10fc00c801306360c3418181ab041a02ac07e820102160f5c3de891b031e0f0423a8d4482170f7c2c284a90a46129c08586b90df61a6c22585b6824700bc2c484430b0a01441d883531112048c1ba83a9076a005c18d822b06060cdc233806903ea26c43a5412388da048a19bc3b106a60dd41d483b506360c34181858501fa080419b83f712350cde1ef85850e210806481855d121503f646688d111ae11d408586fb0acd02ae40187e70ffa201c23a83c10a463922046c3a9135a0cda017c05107060ea4221808d005e02ac23284a101fa05a43a840fd854205a419b873081570dd410f8019002e083412a80ab01fa26b43a840fd8b0a169c3a88467110616c40ab856905860b3448a88be8157161405589ad021e0b1c17783a7094502ae1e78413093a119c034408d8706110c01783a9076a087c137822b04460f3c209849d08ce13ea017c383088601441a983a90e2e119c24e8413101a1ff41ef82b10b2a1b74346869d07ea0fcc21d8201011a00bc23d80fd0c0e17d4055410b89520f7c2c2869d0d6e1b4c100810b1385159e29185b48abb148c19183c11c31) (ReplayFast.packedGroup 6 0x2e6c1278b9d0112005c00782b105020b045c88437020a181c306807306c213bc4a88b9502e6003401186dd8dba2ae241fc251075e2eb2183c0190679092e40681cf060e3eac125814702a21fde5c98b8f01b60d445d347e797421f9c5cb8ba102e619bc7d5825101b22e4c1d68ba5101a20fc5d387f71e2920fe1a28ba0904f02b45cf882707562e82413c3ad17520d045d380dd081a2e3a412c1eb03be135a3a4c2e3101a0bbc5c981491dfa1d2240fcb9902e207fe12681fe902f0344074480d81020214406481382fe089410640ff844a03fa408c18b0425203e041807f101b2e4c06c8ab8901301fc4c6480783c22eaa0ddc4c903751ffe11282768fbb07545ca474981021d22328cbab03c22e6a0e8c1c703a22e5c1598b9a835f197432840d9975603640d7463787562e920d7c7dd1741036606c8b9703c61eba06cc3ab174a0edc1dc8bad01b21ffc5cd40d984a23d645d48ba50396021c5ca817301b22e3c0d78ee30c6d20161a38ba490070d1c55c47ed881a1fb2262c4c51755200627782128fff02b40728b9f06962e9a3d7c4c90f5d1ff60a382450b79092e1258f148ff70d345cf426981b60d245d341db810a0cfc1a28b9f174e00e40568b9b030a1fdc2de86190c961fe41e482eb04d609a40e581d1042a2e5c0ed8b948fef051406e8b8e8fcf1fdc5d446dd97560cfc5cf80ad173606143f38b93010a05242de87fa830b0904121824717322e5c5d6818503c61b723fdc7e71726121c0a4833f173e2eac0568b9b010a18643fcc2eb02c51fde2068405171e1fd606e8ba68fe310145c787ef81b62e9a3f6c0d1171d1fa63f38ba48fcb078c5d547dd8fba10243f247e7868e0d1455c87e581ca2e9a3f1c33f173d1f7e1d68ba8838b07140e68bab0fbe2e523f0cbab068e1f7e7ac8ab88fbb03645c747db86b22e3a3ecc985130616c20edc1db0e491f0e3df8ab901ba2e9c1a287bc8f7f0d1c3dec3ad17491e760db81c717291306260879c8f771eec5af83471c251eee19f834316f908e6289826f04711ece41782cf10391eb641882cf103d0e76236839c80b705cc02d47a3861a0cba21dcd2503aa2cb2184c3df061210ea3d0c0a3021903e608d80f88f3f0d1c19f8b628f2310bc23f40118022006419744f9895203dc27c461584e607ca090c6d70c2a04823c6c5151cdd1e262b8857b09a51de62b889a48bdb168407185ed0b351dde59084f3165d1d860ce84888eab144c4a941ad802e0fa408681ac8473067411c474d8ea6157c020872e8d9f1b3c0b245618aca15842c484ed09ce078426e474b844e3dba3a4c4870292058a3a3c4dd09cd1d060b684308e7f137427541c982e607240d9473d8b121634110473b82d6127a1c9c39321a51cce7c780568e6307040f646bd810e1af2397c2070412069a16ec3b105b91cae0c384dc8e43026400d471b8022255238cc2851d1519361b689c0842f052c0a18ada83a701fc12081750046085c0e982630c9a064238bc5af02791c5622d8467021d1c4e2d7823a806700cc033471180860fea387c93d07ba3a62227c5a7089e0b22200c46b08011c1e28f8e948e0714a40bd46fd89ca16820c7c7d1031e1ea2376cc6b15c20d2463346df8316082a049c2c101251b7626281ba8da710cc08742198432090413146cf9f46012a35fc14718811aee00786ba8d7b091c76684a6836309240d846bb802e0cb235cc1452112033a35bc02900ad0a2e01f8f7100ce1ca440b428985160a222dfc185037106c62df81b08d6b144c11c42d988fa0b642284331808a0cc40d546ad808a06aa25dc4bb1d151a9e2ad801b01660a6220cc3dd08321132351c2cd0d8e21ca350c0c505391a7e10f852b0a011a6e35986fe8d170dcc22846858b4a250a149c0450c1d083e149809d00350636107820b031a14021edc3db0dc91a0e28982710aa518fe032823e87ef09f410383f684fb143c13e44a7848e18fa081c06102050e8623584a683f708940fd439f874216bc1cf4675833a3a2a195c043065519ce06882870531199621589788cc706743a9420384061652330c0e50281110e2218db705d633b2150c2a10271197e0b5815e8cab14a4109464988f211dc48446398036041c1494635878218c623b8eb68c5b04a44ce46218c42377a10ec21d1b162fa410d8d2c843b18b410b821d17c118b65e882191a51188670d85b31c3d185e01589628c2705fc108460f861a006a2ffc271047d07fe27981fe8beb15f414c45e58ab20ebc2a9409b813620da2e7c55b0bed171e185855a8b6b41143b345a981a2039a2cece371282391a2aec20b0a0d02de05b801a8ab70a14143801a8a432bb42068b6e856b36bc70182b5199113ee08a813e8973038c09c44af80c22052244c0bd0539110e17282e719c510f606880ea81370b3c41240998132026c2bf410388da040a1e7c46108a1088e1e083ce8443088411143cf86461084709422384461f62110c221079d0fd663c8ae3068e31d21f7c63d02750f8623385b086c715c436a430386160cf212ec1f51d15042628d8a008157145c2d8406990aa218418181090afa01a41f780ab08d6160c42780bf02ce04ec078825c815704242be83ef00d2213c13f8583108e0f740554109821201a423b858306c6213a084c06902120b1416684771f150c0e034843d00d20f84181806907c2))) (q (q (ReplayFast.packedGroup 6 0x3fe21cbc45f072d1cee1dc85008dcf010475846e588ca1292082c097025e0412114c2290f760d241a2834116b908a611486e5069e0d2c5b446e59c160d445ac422984523832214c46308521272268c56d0af615cc26846e188ee1b9a36ec0690a2a08020d4c51304e206a42ff46d98b0a1b9212fc25f129e0ff2305c4670c151ac6233873a8d4b163c36a4229845238a22edc5db126e148c49c45db8a3a147c49a4179838e05e4778899a8363070c2a985db0db214a4799417782ee06c21b1c3631d15194628682008c730b3c7e441a9834a06a42899012889b0f74226463780ee01d4583462b828a194a306c5410b61181e5ae837b16b517be2f7877e8057007c014802b162d17be19187848bc7010c0da45d99c8638741a68b868ba3342c65e811b180d156604b810e8a4f00ec03244d1804e0cf2182c475060910ee21d81cf038e2c7a262c019041512be00a800f034d0fbe1e3853686bf144473242bb8576243219ac5a30bc50c1e28982710ab10bfe193898685ef010401b80ea850311dc483424b970a2e242d98b5084531eec1a68b6a840f146c29b41ff84da0be20edc2f7027106ee1f780e6830b15c42fb40ff8a1e081c28340d986da1be2050c50d0a2a01a204ec515095d02262988073876a141a02fc05f0c7101661b3850d02f5003602c8ab900e62e840508ba5001a0edc5d4814902a61fda039c0d901fd003600680d100e602745cb805901110416222810e813b02740828ba0813b027431b4105813a03fe5d287df001a1fb204ecbab020a132418381c080e72e6c5d58073013a2e5c26481ba813b016455c81cf1736061407f8b9504522e644b4862f1f0205dc12481db013a2e945cd807300b22ae41db83b10772092c5d48ba3175a2e740ff8749203d08a604e8ba517362eac02c8ab913321fea07fc09d174a2e6c039818501fd076e04e8ba5173601cc0c28bab0386079c0f08b95172e03fe07f85d11e3a1b841dc8bac81ff016455c880d207d02765cd83ab00e72e840c28bab00b22ae404e807301fe410440240ff81fe09c406c8ba500b22ae41a18b9f071e0f640e8c463065103fe0c2809d1756016455c82770a9e2012039c185174202745d580591572261403980ff04ee152c26a81d5034a2e5207fc05915721f6411887dc80e72e8402c8ab9100a061404e8bab00b22ae44c283af0a9e0eb41d48bad04ee2ea45d1807300462e54118895309d901ce10a854f00e62e5c0e88b9501fe2e6427986b080e701cc2e88fa5037216fc40f407380b22ae42068b8f00e6263c5c941d1842a261437081730c5e3e0427681ff12a608a45cc409d9756016455c81c303ce07845ca8b97004602745d686e11e3a17444c78b93068e2e941d68ba9081a1fc20c2c059157206145cb81d1174212dc5d683af1009074631b8059157212d41a68303173d071631585d8830b12d45d581e1030a24ec5d24185896a06ec082cba101b3200c02ccbab01b22e4c0828b8f028a02845d2880d038a07ac0f181e917362e5c5ca818500b107160e88b9b03b62e840508ba505fe2e5c0e2828083b702845d281d11736061440680d9172604145c78145076e2ea42438efd06bd074606c8b9301422e944068105171e05140ed8bad036e2e540e88ba10f5e2e5c12880599db201620e8c0a1174a0cd417f81d10fcd076e0508ba501b22e4c1dc81db174102861d58105171e0eb40508ba886bf203c3fc42ff8fca3b143f1428197422e5c3f08b9502e613445d683470cde2ae47d580d90c9e2e4c17584a683772eac0f08307037509a626184e6820b003406840898fb62ae2039c4050fdd00360828ba904d202245d08073171e04145d4800d028a2e4c1d687e8801b01cc0068b8e84d320343de410580e62e3c04480a1881a2e82044c3b7175201cc5c7815307562e94406800d8112003478b4073898a2e5c2938072813b0ebc1dd8281174901ce0508105173202745c8800d04d22e841db83b107722ea45d18bad029e10dc27985ef00e60bfa134c26906bd13461dd828084d302840828b99098a2e5c04e8b91001a0eac1d783ad17422eb45d484b7029e3df2050c4c5172e0274050880d09a22e941d583ad07522e8422c85270c0e2ae403e82691725181e5c8880d174a0ea45d183ad175210dc1d58bad01b22e4c0418b9b0c0e209c26b460781b22e4c0418b9b172e20345d283ab174212dc3c581e50fce2e52293c1c51736073c3ce8ab8820b02745c88105029e050c5d48b93076e0eb43f48ba0820b04141d883a917420d7e5d28347068a1fd455c4105813a2e4400684c5172e264c79c85ef00e6181c044801517460d7c10982b1020a2ea41db87c317410d7e5d18bad001a17bc0398fdd0d4a13bc17f843717520edc1d68ba1174a12dc180852707860d7217fc017001e0d841af82ff06ee0cb45cf4607811200541dc83bb076a2e845d48ba3086e0414180860689a320341d78ba489970b1410944c58142027c00a8985130607042628ba1099613442bf44c5802a06e404e8b91001a1f9455c860d098a053c3df8ba88c1b01fc328460786c20ac440044c58fca2ae40e18f3b00462eac0ee8b94801b181c5d68015001a13140e04607848e2e6c0068015100e06e2140cba9068e1b72006cb97049e2e741708251175a0ed45d183b917420c041dd8ba9107e2e941248b990486) (ReplayFast.packedGroup 6 0x21f649185f911f921e61e4891c90ef0ebc1d5872a8d8b0f2429e86c51cc23f221c3c3d907560e1c18e437f8c72223a1bcc37906fe30223fdc2e50a711d2628e852310d104fe0328748818f1e9c4c080a7027d02be05780c68c7f1fec2c685130f760674137835f018218fa439c8a70882228217fc2ff05311fae1e087ea878f232c1e388ea8597132c165410990c6217c08488608fcb0cf418a83fa85ff15f417f442b8856182a3aec2830eb9191e2d286468e73168c39c416588d6059213ec02304f9160e2c187e4857b0af42b442c787ca0b1a367c07d0d9d1ff604187fc8b8319d4331819d04da15a42e04871863a15bc26c485d9c4238dc1a18b8a90a737b45aa83431bc108f6109823c899313240f1883f863a0ea4114483b8af615c42be831d076a13723fdc5770ce906d61f5836f075a1142046c58d0bc602340da47b9883e3af22fac0c50bea19923c1c39b02bd02e605c81f50539158e141858d036a178c0cf856285ff0a1405c82fe8f0336bc4898d8284bb156c12e475182ce1d420ddc1bb08da1e0209fc31f027d06ee0b381ba8f03059c03382a084bb1a9c00a825c845f08bc033475d8f06157a3a2c16d140d19ae0cf866a831b11dc0c640918a26024435a470d85061fec2af44f98e8a1ee448e890309f2246a029c70d0eba014c3c043538ea60a0c1a9482784e607ce0f9898b03e117a615f80c78bd20a6205bc0c7033e066405b40c79d160a74063855a8aaf155c4d084d6816f156c05b829885870b7c14187531d1a0b0a40fc0170d4d203e16f8234901b116c22b47f98b1a17dc05e85770ff1201e19188da900b00f402081408d071284070849c8bd7118c1dd89ae8123024411d45058d060ebc183432d88b616c2193c5510b5e11420c6c4791205032e0c685048173032c05c40c388d20c9c1fe83fb064a030a193c46907ca3974061832708050456388832d0bd50176007805d0229200e2d784970aa11c4638883fc8aa716bc2a94801812e044a05cc0b900351fee3618e8a8ff30a1c0b4815f11720d7c01985a88d630184236813c8c1705ac30586b0827f11b409f47f788ce05a409d8ed501d11fd6194831c8fdf119444f418b831608423f6c0451cb90d4e1a98e8e8c0f39741fe437d8c0e0df41bc837f158d1ebe026832c8a2b07a40dd4353821e15642578562831314544a9413f80c2040c09f8353031108f628a8061047919360ce826d053a20ec0f944259c42384421b8cb281271094326857908be0db406c809308a91a2e1f5868b00351e0e059825c8eeb06640fa84b10fbd1d960b78a068c8f117c3234751820e1eba088c2c1022102de06380b68c0f181c56144a986863592084c4a902111d1e011862a8e731434169c46509a9059606482d30afa0ff20b0c2e105e901b60b2806d02c117c61a18d00880303242fa8400871716141c5458b89da15d635284e88907144c26a40f781ee10b4432838301ed0ffe0228094857306dc78580e683f7176c70441b19a9e073c59d40f7818a0a742f8857d07fe01142e383fd08d216bc75382b9050e15d408986650fde15c476087ed0b160a4c07b81b107b2120c3dd81fa890715ec2b885770afa0e4c1088045012a027c0758037036e07a420f84828dbf07743a343938dbe141a0fdc5af008a069c276839303f6195617082f287270e4c17981b70d5d0e4e2b48393036e0bbc0774393a1a608ea0d8c0450362069c17089ce836309cc2f28775087903de14e8287052601142e381130af615c42bb857d10ba06c407b83d906af0b842c040f78f7621dc143811310ba23743a889110f820f0407b8764836301140d38357119e1e0c39c80f703620e4c27688e10792331a1c9d0d30ca90d5e1e0875112221e5407b835703630e4c0d84357997a331c1ab84ed09d61c0c49847f18fe21e7e4b5879f16dd1fc65c08e17068638b232ac2710a260c1c102823b0caa13aa0d8c3d91d8a09c4289823b075e06c439584ea8fdf3a9c40e47ed850a17c23f4c0e51d8a100a3f3c58b06362ab235cc5b31bf100de01b8f1e848f3874719833f1c85090612082471b45023e047808305d61ae229ace290a6a371a3f2c58511f11f8e20484071b911f8617382eb18c91f7e2d2857f07d70fac1f4801a8fbb2194152c76d054a20ba391c7050e3a0a9439147db811e1ae213ec1d5131d03fe07f83b504f91f6672c81ec8f8711dc48f47bf8a422e2a35fc6bf0286052c62446bf929a30fa10bc21715e2051456c414d829a052c0a281511929053635f8143029a312a35fc6bf18791ef624983d88f77067414e42bf857e1e823d8c33910ad179e25884b3018512167118d9b09e63842241c5e719910cde2428d1709060cda390c0350e41121624283368f5f02c409c45e7991e375c6d785e71b051e963d28138822b04e40a0846102291e963d88ed48f3714743cd40cd802e004c066479d808a20ca3abc0750f491b7649388c90ead15a62b885690db9109e21387ce813f027c06846dd8aee15f4408469f838e13c222bc10d08ad19462d785008147028c08942ff85fe156a061c0b50186006a207c6510db9086620b840e835b0da40d6407980f2086216cc45b05b11596285869e89a31594268478b8a2a1a12163c469058d1ad613886b48eff071c4cd45ff8a2617fa094c1290ab11c0e28587028abb142c2ae47498a26)) (q (ReplayFast.packedGroup 6 0x14004853b1eae05b418d8431170e1d3c17787ff046a02bc15a88948a773d5c2e087a11d261d144098fe5000a09dc36681fd05c6163414682310fde25ec19487f107620ee429d47a180123d5c18745c1801200142e08e93063610c45c3874f9bae075c3ca45c1800a00240fe8fe513420c3c3a288a310260a5402080b304ee1fbc19481fd05c61634146819b046225ec2e084cd8fe20ec4266853b8a7609fa2e0c0fb0fe1132618d8431064b38745c3834d1c860eac4b64005864a0014335825d053a3a2c2bd857d0ea60024273874f1d260c6c21882f901be07b479984c90f823d0410e44c98b820ca4264474f800a002427383250cd6097414e80a71d16078436f816d06360cec41d831f0baa23e236fc1eb09831d4c187831185c2206a187c431140d0016004832509ce06740f4819f03ce070c171858d051a3a4c157831b0862196c32e872d0c9e175c00280630dbe20cc1978017061e0344075829509820c4236fc195098608a2002c009064a079c749843103d20c6c39684e7033e16341ec83af07560ea412e84ad0dbe15bc18e838f00091c4e7f7829c864b002427641b1898e03ee013801a80130b8c07d84f90012166c2b88e8b05320104415817d0a62168443780e102460be47f2853903620c943d1881304fd0c963f883b10ffe09fa0d8c0410a620a341928e8d036115ce0e78d71068e3602192c28d044a06c629d8303065e0c3419281b1003e112a29dc7f1076206c43a784a68363073c0d88d8709e635e229cc3d905c209dc4a8878b0ab113e67ab87a0893709dc24d82f8897b12f459440098012107614e836301c21d4c0b040099136163c36a80fb0b1a21bc389800905ea048c7568299015e15f42bb857b050e0a144d0887708b2130c15b81a102ae09542c786d50826146400d883b063e218c20e83c90a71107629d841d0a7111667f2858f09ba0ec43ce83b7073e116423785b10462145a25ecb23067e2c92004c89b0b1e1c4c17788a3052a03ec3ff82770336068400484bd1db616342bf87df1cbe2642004c71301f60bbc45180b311360a5413b81a10336163c36584f90ae600243ad44f98b1e163400d8389004e13e2451c299013e039a389c89b0b1e174436a43998652227c1cc8712913703ec274419796ae2b5c5688b3d15de226c580400d832e0034449c893113b073c254c4a9069a0d1c6b044a9895235b2010cbd7069a2f4a006c021003e00320cbc1971132227403d82a90b7a195a44ec9c515d22bec5a78ad51137047480e489995862b2419f8ac4912f2ce45c484f316e91dde3bb8b268e5707040f846eb875621bc33586eb07b21b541d4856f0ad615b412e872b063903ee43780fa82c701f40b1489196622d942798b5a87eb22441fa4893855e19742eb804b0eae0204600834317ed22461a6834318f5112e157865d0bae263c3ab844a8ec7085c15786571e7a146c2b1807702c51d3e2eb865d055d0d6e0218045053903ee07d89a903860b8c146866b055e196432d865d14fa193c2eb835b0b42166c32685310ade15c42b6806304ba3a2c14c80e31d1a1d3c253827f076225c2253c757181e0d345fd435b8cd626a40e1888b0dd61d8c36a83630ade15c42b681e7033a14c412e829905e6018c17d8e8d0e9e08a41d889910ab210cc1ad834f06a21d5c5fb435b86fa129c1ad834b16b5222e0f487a186c6038c14e47638cd626a40e182e30dd61b541b1856f0ada079c0ce853104ba018c0ca874f87560ea418e4195850206543ab804b0e6f00945fc46eb8ba2079c368c753053a1a0617081228ba30be417980e10b573ab4170456395760e8e3cc8abc81f726a4181832903860b8c146866b0b820abc031832f0cb2195c32d865d00320c3453e8f3d0c3a193c2eb83a301f6104c36a83630ad6079c0f485311d1a1cac2b1834906a21d5c6004563894e0d145628b4100f22cca253cb8316e613cc59b43a38b8226a40e185a10b3614c42b585710532038c106872b04fe1d5c192c325068e303a13fcb79167613cc5c640fb81f607a40f5876306c503ee335832f061a0ca44d4830301f6117c1c7847f0a620ef207dc66b065e0c3417d832906ee09fc1c883ad12a61cdc77a868101f61b4213fc3290b8219ac03189a90606070c171827f06c6079c298831185021d5c606834718050a065be8b45094e2e2213fc66b065e0c3419485c100c60e8c2d5830f05f6005c4d48303038616342cb83110ac61e8422b827f053a038406b82f904aa0a043ab844b04fa2f3c1a38bca88972f141a38bc085030ca41bb82e3042e146c225874f050211fc57e811b1599112e375816302ba0f2422585d101f62bea375c3cd00ee2b2228dcadb0f322bc2225c3c9089509fe335832f06521e8418685c100c626a40e181e7052a0be40ab888b08fe218c448851b0dd609fa448c91b0dd70f244b986ea911706543ab8f23001921ee28b8063073d0c9671d8e2709e6368217fc32505fd1ed62bd831c83f321ec0fc87b490df3a4c2178363036e1d12395c391071e254a29ec0a71d5914e629c86c712fe23aa140c479050113e62c684dd0e562684437444b889614f213fc2990afa09fc22c84f911151b6607b86d911fd223e20980f70daa0d8c2b88299110a1d14446c417083623b2442c0df0ded220e217888181c2048c17c82cd04aa21b4362c6c51239) (ReplayFast.packedGroup 6 0x9c4048888f09be01040d381fd00320cf41388041034e0064257854f0a9608a42cb8123109605c476d858d09aa1b9c22383ec82e316141388041034e006405384af0b1a1d6c1ed86e68123000c26f85930122104c36a86cb0ae20a6402081af0342069c0fe8997003205c419e8196848312dc46b4197882614cc171828d0452150c1d481970482090c0e582af128e195a120c41302b22584448419788261ddc0cb8349048205620d0c4130daa15c414c82f901a6164c29982e3051a085428986c3043e02bc10283b90776098c0d084130fc61bb2131c26316520d14592426386920d446b641af88261b542b882990082137c138854f034e07f400c833d0451024600180910daa1b2c2b882990082099450381a703fa265c00c81ae847708ec0e581cf168908ee59581d71aad06be36a85710532034c26f833d04d60bcc39685930a660b8c2c6828d0452150c2a481d505c23a3c1d48105112e08ec131807f048606ba0eac1d5165509ae2a7822884cb1b542b882990d96164c29982e3051a0854138828f0a261b0c069821f015e08141dc83bb03a608ec0d0c24303960684132423b98d6371c2068dd483a72cac6b783471af902be2b6856f07aa0eac3fa4091815e3ab40488654839b01fc0e6826b2076012a0cbc777032e01fc0eb81af84d606860d782ae832f35441a18d528123000c26f8005015e0254009833d007a0ffc75686130d9612bc171828d0a9615142a782b905ea036c08685930622060c006879107660e5c048837d032e148c46b4183849209441278d94815f000c2cb80050b1a010407082950246069c17c81830a960b842d388891d1e0d4c224857e8123224c00f8025015d00160018271051e066c0d08513139e038435382990afa15dc2bd82bd0eaa02441cc823b072a0e3403882048007000c00282e3051a0a040e982b51d2606dc7458753053a15a4159803501c6013c0e181eb0f01074e0018281000a0b8c146888d08620a6c1ad81c303a63a2c3a9829d050a037c326821105f2077c3c041d3800a000c140829b03a624c21adcf570e250a6e001829b03d207ac428429b80061c4c7ab8002850313e444585ec8007000c437816d1146029c00282b50535000e00280030b06223475e86d711fe086449240038502000c00285a10b3620ac2b88e8b05320664053812307121caa188c4a909790a060018281062221bc749816d0dbd0c46140829d000a0c441b187b912610c46002888308610a063dc800512620c4400181c305c60a3400287b9055e19742eb865b0c9e079c749888d033a067c37586d50d4a0bcc2b8853100c60b3414c8281014e1d5c43e887918190c4600181e71d261744218429b9d7a23fc1ee86d8830319cc075400380060a340c0829b1d160a743a98745050a13b402d830e856b107c20b88fe8537000c0c084ed0012281a0c0c5750b41000e001829d0302000c7458285000a06e421d8770830313b407082f904aa0bd41668005085e029c15a400383020d6c00181fd85360cba001c00303020ca4188843103fa1fba188c391000706041ad800505c60a343dc84e909da0ca419783770032005c17d830d034e0c443c581130d96084c001835d0cfa0e0e32d82a883030e0c002893103020e46002842f0b3615c4440829887130b3412a82b58d8a21f20c0c2b509da13a42c7842f095e16341c885a71d5a0a0c747804101c2048c1a98667034e0e2417c844f030214e443d844911110e46170827705e50ad627484ed056a0c462c781a10b1a169c75682830166038438683890afe0be41f48e5f12a10ad615a857705ef1a0414c42b589da13a4365858f0342066c2c682b5097e130c16982990afa21dc32a8299050e15f4217858d021a116215cc0d105710b4e2c68295016606c215ac68105320a1c41d801a84c705640e681d59ace0d0c6b741d38b260b8c14681b7006e3a4c18d84311b06375c0e58f57033a3a343c0405b85c605b407080a501a60c6c6648c8f170e352c0a581d500b6375c0e983591b5e16fc6c1405b85de06e4701805b1b0501e644e8079054d02be5ed8bf509e62ff203cc3f50cb6187432b8f3d12ba1e644ac834d193100260b6843106362e1c171828d0012375c0eb8079095e034417b8725132e1e0203ccdd700fe075c171828d042a066c0dc8d830486098c327865b054d00260b68277086207f42c681a1046213242d8832f06520e3c18586ae800b1ee403c8753062201e4745829d018202bc3a980df009e038c004800506360be40e185710aee15f4171858d051a077c4088780815f01e4004829d01823a2c1428005015e05b4070831b056a07bc35381c106761bdc3c442b59a962e1c0ea8794815f01e400484c080f302bc0cf8199033a01e4749816d036e07644518e8d052a1d14171816d1146120414681c3055e196c30e80050012035c15a85db0a6234846488b8d00fa257215ac16d114602cc031801b000a07f4171858d051a12b426c82b506520c2c169846509ae0e441dd84a0856b15bc26683ab0b8101e6171828d015e070c157865d0bae196c3278009033a067c002831b086214ec03182b501be06dc2af861300f10ad6218831b03860ad23a7c1d90676135c37bc3af0d5d14ee37b853a8b8312b426b83b50639136607d84d880f330446d780791bad14ee004830e856b2e1c3ab8c10815f)))) (q (q (q (ReplayFast.packedGroup 6 0x18c21d830d0121016e0048093001a02cc06080030a161414295805a81b3142c2a883a90a01024e001858d00120cd428580931d160a743a9857b050e0a1406086a701b205b4295850112be03ce1b9846e81b3142c14782f90a8a082c0a9409381b2024c3a08181008202cc07984eb0a1614a47c6870281e7142c138854500b5036628580d91d160a743a983630af60a1407082f9051e1514105850281b3142c04980f301c21b542b6852b0a0614043a680d881e7142c14c8ead0af614ac280850301b30ea432285548127142c17c88a3051e151402080b300b7265c0a940098012000c171828d1d160a743a982850182024c06c805b037210ec187873910360ca403285ef0bd2023206cc4ed0127002474585710b3613a40048e8b0ae2166c142857b0ea6000c04983b10986140428480af8a1e082a049c0091d160a140dc85710af6000c29784dc8043071433640098042024c079855f01c21684004409381e6000c2af8041016601bc04983b10e9a02661dc85088127024c07980030abe0104059806f00420a0c2d1858d0e9a0b2450385590862036422d83290b62143c24d87f0812703cc001855f008202cc037802110561d3404c850f034e006419e802101e6000c43780928133022428140938abe0a0c2c6874d05921564323832907b21fc2010c0f30506000c2d182e30b1a0a3427684e90956163c2af874d0afe010404c85e3046a0b24080810f0d96024c43780af089e01ac1ec8509077200841be883c8043008418840f382c203cc07d800882b3054c393808882a701bc28140fb8b42166c2b882f681e7058432a80030c8a13b407980e10ae903ce14c89a10af603cc15b850905ba13a2079c50f0a0614bc27440af8956143c36183190a0d014e06f829c80870c1c2ff895b09050016021832e8007000c002805300f306dc44282f30abe0b82002c00500061634006807901823a2c2b882850b3602bc30a80db9d160a1400687530ae2166c146805a815f15dc171828f05e20bd450381b9057e10c4031843b06be0ca4048c5ef011b33f46598bfb0bba2d8a03cc003000a003403c827303321cac13982f103320a5433a804101660d5c0fa8e8f067614b409485570aa606d2006c2990ae2166c451816d001901e60028003008201e40b680e10b420c6c28281fd064901e6503800305f23f9417a828f011a035c03c8541077214642c6800509fa024420982cd00820b8c14687f10f461d6c26a84910f7e398c04a40798b1a000c17c808d000a0a3c0488041100612841db8078812315344bd83a90eb5023606b843100060be4002882b0d9a166c2b785931fca0a3c746804105c60a340468559012201e41d883b9076e0c9a04ac5730896007c2ce8bb5081a3012048c5590866151c1d683ab07aa0ea4048832b05f61efc04a81cf055e195c32e8f1d0bae1d5c0798be2812b2f646c28cdb1af2353c6c38075029213cc1b0824d06a90246048827f165a212c5b18b6f171a0c8c12040918122073c2f784851c1e388c25b8796812335a41a18d70811b000c17a828f1d1a0a544c8407983fa1fc2002c003000a3d64029c29d006a037c178804e800b000c002882104e6138427284310302014c74582850e61014e001800505e2034c14a80b30cd606740318e8d03ba0664272882108620c6c39684e104e614cc171858d00a604a40fa836f0b22023407d81d5045202442a183ad168a2bac5b58b7517122ce45c2815304b1014e0018005052a06742c08e8d1321002e1c78328800b000c2c6800500163a2c14e857d0aee15c405380c100a63a4c179831b0862061c15e823b0d6a018c10e875f089a1d62029c00b00060a740608e8b050a1a9c2bd8571000a15140dc873f067613aa00ec24d00f1002e002800b1d2610c40c0800500163a4c218831b0e5a000c17c82e3051a0104365823b003a3d0474681fd00a608a41d8839f0bde2d7c0108d6680a714cc2a183a907560f540ea8091112e014c565409182b2090c0e6801f0e6d007614a80b3008216340cd85130d8613ac296821f095a06c410280af09b9002e002800b0abe0a6414382b91036003621881808017000c13880b31d1a152c00280d10016003417782350219003607680910861002e00280030a8a153c4d08271008207f400683b11fca3a3429982e3051a002c0b682ef01c20c6c1db824b00420252005c0ed086212040058021003902566b3834d1af9007610b801d012a01e456d8af1161e01ec7a84095842e2afc55e8abb12962b22010c1cf12260a9c32e85d70eae2f6c1a68bde8017002c5828ac115be2bcc03b87da80171afc010800b19a60d3466c400b80ea007c0b1861d0c46231434480950f32046c62c8c5d18c2002c62d4095994219dc1e8400d800609c402081fd016626847f2854f0a8a152c002828d045210c409180d7001a024677a871509a90036188848105de09c474682e3001a085c44c801d12ee01e603b8efa803b09241288b3c801b0c440e78079122601d403e8bbc800b1074002886f0122223c00682f905e60b342d580a700820384392823b0f0e17e43c740058122223c001800504c90036048800309be0b8c14682710a9615142a78fe50d9a12bc74681711d5a0a6404a82b90ae20ffc009801d05ea1b5419e80db021a164c1888183001a1e441d9839711260df442041718006) (ReplayFast.packedGroup 6 0x21920c5c0a30bea000c16d87b302ca058c21783630b4207a4194818b14e2259c1a78a6483171ba473080030f66217c4f4886282cb028c0b1842f0249058e05185f5108e105c75e886481f7176c04d86da81e709741f5801702c5031641482cf1031028e05180c501e61bf427b84130ae20a64053838b108d03ce05180c501e6218c00187b30cd603ec0cf81250a620b6c0b281990c2606b40d888550792211c2108e051d6e11d415d41658f660b6c2c6829d1d16029c059857d0aee15c41428165031606c442a86ef0b860f2434785cd0a6e211c15d84210f4d067e05180f310c6000c3d980fb08260b6c0da8199033e184c0d681a6836b028c079886300061ecc07d841305b6163414e8e8b016603042be85770ae20a140b2818b034f21541e481a70363161451c81f911e9069e0c68eb681f70314051832901f61bf41ec8855108e088c41e40fb800603143d980fb09ee15c414c80e309ca028c19482db034e0eac42941a78f660ca416d811914ca29b41a6896681f7028c00182db07b21ecc07d886310aa069c37786e90d1e398443989e906fd069e2c283c714d90466377868f108e110441e4113838207ba07dc9a9018903ce07980b9834e168c14e8e8b018215f42b8857b017103ce08980f3035e028c1948019096206040d88119018a1bf41ec80a30652000c16d847f045207a42cf85710532381c6f080df066e03ea0d8c0c506c603ce0798113836206640cf86a681e706bc05183290006163400c8017002612c4079806b0302044c08cc37307d20c72089c3d905b6044c03c80e301ca046438f41b1853a3a2c05980c1050a006a079c4b1003215740798334835f000c3d941ad835a1a9a0d3c19f033201bc0d384b10d4d069e10586f8823b0c8c46e40c58146219418d8ebc81731634037850d0725028e00182db018a1a8414c81990afa15c414387b91d82026c05c82c7034e431c051864908fe29d46568c2d17e2047413d8742834f11741b78456834300dc3bc419b867e37820cbcdf31b2213cc70241958b4a0cb20c3cdf916a20d1c6f4410f821e26720c1cb51068637a20c0c20b008505c64778309120d05960d6801a82c70dcc406414f86d61be2091c4b10a11046e11b823f0a1e2042088c33f1c45040640388f681f723ac19188d081ef23d419188d881eb0ca43f84045808a07f206dc43716f1026668b83471a0d01e604c807906860d346f340999bba2d241a38dd8811b0f0c3be400381320234001829d036e3cd204cc0bd0005025606482fe81270244194871b019205943f683fc812311ac2368328811b000c0b380bd114501e65a5833f169d000e07b800280870ec404c4009876203d40d840038b1a0a3400185a30012010c03c8e8b0ea60a742be85710af60a1406f872105e20a04071808d012602441b883928123070c17185af05f2178427381df04160242049c043001201e414e8e8b01be024c1d882f903d6077c3bc4093808602340048079053a1634745857b0006168c2b880e305021d4c06f82850afa070c171828d072616bc17c81eb03be082c2f0809186361e02046c00900f20a7402180df03fd01e603c804280df0dac12e405b875e257c12e40438012010c3a9835700861d4c32a80090cd6010c745855b050a000c02d809103dd016e00180090cd6010c745857b050e0a143a9826d041601bc2ad809309ce02343a2805b04520ec426185088127010c1b1808d80861b42037c3290c1e1be2021c0090006010c28582730bca2084139866b09ca10c40c080b300de1592021c009033219ac0018043011a07c412e809189620704297833b06e2134c4af856f0fe9023602180090cd6000c048808d012605b418d825d00b61abc3a783030649024e503808d8012024402181990cd6070c00184310e821ce445183290166035c03782e3011a1fc41d883b707721944250408d9fca0eac3de849710ba1a2c2ac808d0a420d0c6838cbb0bba3012048c00310de0024335804304ba016c2d0859b0ae20a6406b812301c20bec2b689a90b2607647f2819d0332070c27782e3051a024419487a306060ddc286895f0d0a1be41dd8111012a0abc32c86570cb629f479e861d06ba146c3b18b77090e2dca048c4ef0fe20ec41dc82af0a12196432b865b0cba18ec53e8f3d0c3a175c253851b06fa158c10b807706ba057408d8af880b70f641d7895e808700240cc866b0006168c0f38e930086139c218805b03020b4c12e852f12be0ca4114405b8012079c749804309ce19ac00183d904ba14bc4af40438012079c74981dd033a066433581c3000613bc171828d0b261bac17c82f304ba005c17d80d10086060402d879d06521e8c1bb850d0d0a11fc0948091055e196453e835d01260d4444340939c7a32042068e248123074c048809316d62bac2068b8481270d1c65c8c7d1c62371c0a783588123321c714840d1c81016e25882fb00c6164c27782e300b608a41d883b70772142431d809106a20d2c57a8b6516c22cfc0a786bc81230abc32c865d14fa175c048837d06ba2dca048c757069e2fda02dc59304520ee4157865b0cba193c2eb8194808700240f385d080130d6c004400d91aa23844808223124d002600480030a16168c171858d01260034060805b01b63a2c3a984bb0086281c17a857d0ae215ec14285e9086206e41c986a70e72)) (q (ReplayFast.packedGroup 6 0xc5c00c85010a1e0602013c00900b6000c16d8027009201e42c6807080f3009c00480650bed01c6048832901921eec05540658afa1ed202dc019001a12c40138501015e048a013c027061a0f6400182db0f6637b40cd8dfc804f009c00481e90911009e18683d900060b6c013400d87720032018c313016d003600182db076a0124004800d08da136c02d839b0bee02f42be8287006213ea02dc00900ca17da01bc18509ed00c61dd83ce801b00341da80090cd617dc2be857b07420ca418e85ce801b000c16d8009091200343dc809b0062024c01b805a8063000c00483b5001a1ee404d82db0bee1d8414287b9091202f4024858d0062016c048860d00de07c429681c080b7100408e8de0806314fc01b80910b610036004848900620f64049800c806300c40018009017a1d842fb82db076a01242c68065012216c428b805b00df00cc330405b8a5e016a032c57b0afa0c7405b40318012122400187610bee0b6c1da80490b1a139c01880910b6214bc28b403180061004018405b84f207ca01bc54303d201e2018c3d90062068407a403185b607a4013c7b300f1003611481e900d500260138009001a1d743318003002e0a0c087845f07d211441dd895f0585009e004800d0cc619ac001806f0585002600680310012016c01b85a10506169c2c6875d004e0cec2c840378062002400682830b4e16343ae8027067600da02dc00d0506169c2c6875d004e0c5400b8003098e00dc16c810e806f10bc2c8400980620024006875d002e0a0c001810f07d20b62004c03700620024006855f0eba006475386630006163407180f5092e0cd4106880e806f00c40048109001a3a9c19487530eba005c2af8283000616340f480370452169c2a4845b021d00de053841300b500260068ea7065200c42af866b00121d7400b80190cc60a0c001858d00ca00dc035c247011e385c1a28e0e80cb169c07187f1092e25ec24985170d16043a004c00d1d4e0ca401887530eba07a4004842f0daa15bc2b6883e801300343a98ea7065200c4335875d002e00642af8283000616342738065001200de4ce810f0e2a0fa41d683a908a100c6006875d1d4e198c001858d006200dc27b84e50ade15b419482c3066a11bc06c837300e100de0068031006e1d7400b87530cc60a0c33580030b1a043c2c887750585016e423805b07f21a44371859510c900de3a9875d1d4e198c00184e1086201ac19d84d7006e1d92035c529058500c600686630cd61d7400b80190abe3a9c1418003006201ac051831707620edc161810f0e7616bc34540a387b20ca407a80e3108e0f6420b8246811f0d2c1a08e2c80d7000c3a9875d0506169c2c681e900d6009c2cb876480d70f64753832904523a9c2af8065814e104c03285d5108d0196423805b864620f2018c3d9001a3a9c331866b00d600c4218831b0652091c7218e1d07620de441e403189ce0034753855f0eba0a0c2d3858d0062138c2c7812506520f6401380e30fe100c6006875d0cd6005c00c87531d4e0a0c2c6832907b210c418d80090bb200dc19d84ad10e20ed426b400983d20024114400d814606740068363014619d42b8800d09ee00c402d866b00ca09743dd8285033a03cc0d685770006038c3c8889f0f6614c42bd857d05b6023c2e383ab01f2218c070c51d10c1023e047830d071e0ef2047c38700f1016e33580a304ba1eec33a800d0006138c09280e306761e241d787b305b62d546fe83471bd900c633580a300ca09743dd8675050a067400680f3035a200435080030ae215ec16d814f00b6257c047883302de0eec4a780e10b3e03b405687b3051200c420b884481c3038c3d982db031a2d4c6f583471bf50196051819d001a0d8c00180a3033a1a843dd86750ae2003427b80f300ca26a414380e301c208540e185270f660ca416d810d01f61ecc29883d906520b6c07b80f881f72d245f5867f0c8103de07b851d020103e65ab8de3069a37fa079c42f06c5019633580a3033a1a8412e832900c9023e2bd857d09fe01c2032c50f0cea15ec2bb857d09aa11bc1b980710a0100c66558ced18de023c6db400d8146003433a85770fde0034051863f01460674350800305b60ca43d980310f72047403284e70bb614c471140658cea0a142b885770afa1eec0ce866b0b1a0a3425a80f300ca34ba079c5270235019610a81c300ca084c5f58d8d005205d40c886250c4e3c742e989690eae356c1598b488063000c051819d0d421eec3d98329001a120433a828505b619ac12e80f3100203ec10a84e7022634d46578de10a4e037c06a803117e633c40a680f881f7143c07d8527047d03ee287857b0ae214bc0bd831309ba07843c4400d814619d400680030cd60a140d6819d0d420b6c3d987b901f504fe27381fa81f710c418d847f0c923802006c0a3033a1a8433a82850f76000c16d866b01f61ee409f809b06520f64006811d823a23e2006cddd001a235407086dd19c903ee051819d0a1e03ec1378239070208fc27081350fb103ee33580a304ba067435086750af6143c2bb800309aa11bc1b985070a021eec2be8329063a09a4267873501c60c6c16d8e031d7a026a051c0a301f6058c084c42f0df903ee051818b017217d4001816501f610bc1b1861305b61ecc0d886ef0d2e042207dc0030f72160c07d41998f72) (ReplayFast.packedGroup 6 0x1e0c381a1030100060b383bb075a0edc00381eb03c2079c000801d1a0234245858cd5199602041288192803b001c0f5816704da064407380bf04e60eb41db83bb0ac2000404781e103ce045c00e83471a32333c66c8329004612dc1bb846d02fa0a2c5e2401d800e07ac0b3826d05ea064407380bf04e60eb41db83bb0ac2000404783b303c21d6c0f3811703862c4c5868b03160a2b6c194830102e619bc12884b706ee11b4317869f0b62001453e8f8f15e20e6c00c835d157e18ec27986370d6d001e0b383ad00020edc1dd8d071a2e02641a28b111a3a077c0db80dd01c6001c66d8cd118a230740bc8cf080030eec1d6800103d60edc136801d00d600b401980ab065100b600081eb075a0edc00e860b0b42077c41281b7022e0b8c016805900ae01bc2368aa3154a37f42d880a105c101be139860b031901666b88d81068a360a02bc0571c5a392c72184b7083e21aa02bc147031500b66a58d47068a34fa00ec16700020bd4003c27302ce0eb402681eb076e06dc13683b3104a077c003801d00ae3b0c071898908da037423881c3059a0b8448b82c10f2201642d88a8913722a644eb8a1b1462292c55a8301096e022c016817680b3104c1cd850d00b238ec0888e4a80b3080c2ed405782ce09b402681eb076e0eb4003810702c100760378467088a11fa003c167015e001c07181da800f059c074806b017e0ca430585a108da04f41cd831b01721722000c3b704da06441dd8167075a045c0e182e301ce01f4003862b00023fd2003c2e302ce0eb437983bb01ce01f40a280bf01da3b6c13681c3000e2e0c5b4897500ae2c7402c8b2903c21fc40088113135210c4240846707c20b84145871705822b2400e8b3680b305140b98251096e413c278807703362bea02bc1e71701001e1718167075a0eec073807d028a045c0e180851dba187430c88c51f56015c02c8007025a07640f08b1e800f033c19c8007036504b658a81e7165901665b88b190b7a09444d08b2480af0b8c08b8167075a0eec073807d028a3b7430c8085017e09b402b8b710b7a09441268b251666078472c82610fe20164194405785c6045c0b383b3075a1bcc1dd80e700fa051476e861b1f1e18744628619010a03b420980bf0176029c76d826d02863d6c0968056828709cc0a1833f04da019c09b85bd0b620e6c3cf8b6503c2094418841438ac225f202bc47102ce045c139813d08ce11841d1805707860f041bd8170825b045c76e8619010a04b40a18acf15a207842de82511581050e76e861b1f1e021402b81a306ee0dec1be821b087e18ec59a407d822e070c03e8aef15d22b940428aed03ce078456e8adf02e6094433784b7209e18bc31982171f1e187c096806d15760f0435b407d822e070c03e81a7068e0674011827d0ca61b3c2e9814307823e3c6218057025a2eba0d3c1c3191a31ec64581e703c2315c62e827d02e63bac33741a186a20d246f3419f84c6074a0cec34718a6079c63f419b825a2b220c8c0d1129e003c0dd418d90aa0f24431418b8efe3c1476e4189886611fa057c0d505d203540574185885e208c2d0858f09d1060e217860a81cb1bf427282f101ca209a0bfc17f035600244cb418196960d145a7417d839201d4399862e823b0c8c08e417b8b4a117c0c4417588ee05920a7c4770792053a091c417024505962b3869b0b31058e20d863482a7086438086388237108423b821902361a4c38086950cf20f2c2dd8fc90d1a1aac2928605091a02a4321414f891617ec3c9414d8786247a09fc5850b0e1fca09dc5f905ce180201bc03707b1046636386fb0231048e1ee89f48233147c08c411d87820fc208dc42107ba182208cc7fb13d1043e23b8706821310b4092407380e6054a082cec501d500e601c832e820301dc33d40fb87761402065c50d06ce032c07cc50d06ce0ebc1ce40f784da3cd207ac56b05a9038628c86f08147038400180a31d7903ce27a87d081c30fcc19088468193052c7a840b98b121f9a05bc0df0fd102be0198138815711ac115406f81c601ba051c4270546395204dc3390f59025676280ec81270c8c387403d807a08ba048c009037a05f438c408f92ee25641a685f080f304144ce404389a2010a038c42d0df901960388065030501c66ec8b490692377a032c34f06822d2a02dcce705d636ca01bc3a9074900c614880311bba0d146ec403186820d2c6f3400d809a07b2004c009001a1fe401882830bee0022018c009016e016c00680090b1a00dc03883e9032a00c403c87bb0532145c2b883690daa0f3c03284950f0501e605e8008806300c41db83ce80e300dc0068009017a10bc3fb4037806e016c29880030f720b6c04d813e80b7003400480b700261d8405e81690172019c0af40378012108c00182db001a26a40048467022e00dc3b080bd091205a405b813b0c7a039c0f284c50f72026c6788d9318e636e40a28f08806f00240068467017a12240b48514801b00242118009016e002400687b9006e2192013c4e5033100360138009003200344af805b098a000c16d81af00f202540384079801210040d78027003200344af805b098a000c16d80718362218c42a85c30b9a0f24070853680b7067411e40498f72138c432402780121d84004800d004e00c418584010006012400c821105b61ecc0d881188093))) (q (q (ReplayFast.packedGroup 6 0x43a0bac5870b961b1c4318855107a02a41f7417380b60d0422141718daa06620b5ce2b1c820d245bf4121825a0542030c12100c205ac0a3415180c205420b6c52b07ed05ae19983fa82cb331c72384371c7d02560b78094828b05145628351180105161a283491591050e0a18cb706a22bda0a1c34506922bea039c1450766049c0a1401b802a0064259801b041201ca094c1290939025e04b86d281bb10bc0cc405785f20374119805681b72e2c06d8afe82a7345c6838347162105460908054828f018409083fc828b10cc1ba414388a6213a09ec455109d04ce1b2884e825b0db4427412988fa213a093c461109d048622e884e8227116c42740f7803a21d2041c01d0105030611980c081e30ce43b740d58ed201ac3b540a3803a1db2049cef701aa0502041c7b9055901b6051809280c30f8c42740418106010202ac451109d00b60b385a702c100a621580f700c200a400e85ee805310ac0308329000603dc0c1816b08ce120410a811705c600b42768cfd14fe01b406e861d0c363e847c780f10cbe2fec03b80550052007c69c888516c503c653f8ef701e208cc5b18d3910123702016c113005a3bdc343411d9b620bac672411b8dca074425240c181822522089c0c111710446060840e81fb03041af40f381820802078c0c10f6d03be060854881bb03042d84061818205ac030878d1f661ac2061c4070b7102be057884681831ee42c48864800b05a406680048153147c43140a38a463f2a049c9290a3a24aa048c46705f900be01787ce80df1c7405487c68003000479a405b80b60b941738cde808f172c07e4041828e091421a402f87921faa010c2c10f4900760208481003a028c0788823085e15bc2c780350fa61f1c01087d50a4616640b286b30d2e11c402386ff0d92116c2db849d08a20b3c1df87c5040e00bc3eb40218082120405180f1003a208c2c787d306720084023806f08ca118c3e487cb082e024a037c0410146070c2c483350309008602080a3085e208c2b782d8803b070c00e886500060a9200ec0410006070c411842f021a163c03a806f1092105c010809101de1eb400e406f867201ba048c1c300ea000c16f88230ae20a64060842f06c6163411a82c50c7a03b409480c3032901be0e1804100ea208c2c7809100dd01d62178f5706c501be02088230b1e15c42b7842f0006070c03783b706060eac16c8299109e008423c807480df01042178629038601bc0eb81cf033e354c2a7818480df0104086842f0006070c5b58b25082e072c0e38b41163201bc16d80c51695033e00187d08147070c43280a303861f72020c1c30082000c07980cf0fa101060e187dd0082037402087d1021b17cc76041078836215207fc8550842211a06ec8550fa220bc4238153027614f440e40cf90ca010607880ff018e0374078828d01fe01040638863108e033c08e87a902f620f207fc29f105d03c614f882f01cb00d42178854819f161c1d340c7885a00d2020c1c3008200d40634041909e104c067842d085e2154072813f08e6211c43183c908f6096c245883d0f521aa43468041015e1e9a072c7d101bb211c750811b10bd033e0e180c781e62192061c22d02fd0186030865e817310bc01ac0030fa200d4061886280eb01d41a7834b16fd01d670a835116c100d605c8035018e1b542b680cf051a168427281a500ea00d405c8855067211dc20d8d3d076e3522067c9cf01fe0b82063c85502ea2182061c0b90a3e161c061409981321aea061c6db0b961a8a05cc6a510bd00d62d084e502da00d2057c7d101521c7a055c0d1002a003c40f40a5883618c2028c5af00a1026600a80c30815023e1d785ea806b10bc01a8a0680831a3434e8040810b1dac416829f0f9d01fe6838cfd06862c4203ec3b7045101d60c7876c80d711dc1ee84150b0a1dec1c586310dae1bc47bb8147010a1a6412985ad0821011e23c87cc80830f7c063401d803a0b7c5a8802105320a1c023843c804302f416f806b008201d42da8d5f00422d4406f80d5011e31bc38280b3021a32ac37a88750e963642010c2df00d6010403a85b51abe00846db807f00f9008602080750b6a029c16f82550042055c06980a518de32ac3b387050f320bb474186710bae18443ab81268043011c16f806b008201d42da8d5f051a33b401080990b261c8c07681330de9026603a80410b6a0b7c146806b1abe33b40108bef0eae175c32e82aa80433f947648d33042a008413e407f80fe090c06980a518de0a5c655408f85be037c03ec4430ecd01d602082df00d63fbc3d98d5f039e2d42020c2df046a1d4c2af804100ea1cbc40940758abe1d4c02082df0506169c035873d00fa36dc6ab824f011e1d9c22182d101be034c3168b4518d63bbc04080751ba6180c5f4408f85be01f46db806b1aae093c2af80a705620a3411d80df0886338c0a382d70cd23a9c32d882908320aa203ec2df134603c42af80a70506023c0e5876705ca110c1758a710c5a01f2047c55f05be0ac4146806b1abe0b94122808f0f7220da047c593129e0b7c0358d5f18be054416b83830cd1022e06a80d3133d01f6090870480df230c4074035809e003c01a881680d701ac36582210e3206e2035c6a5037d01664d480e480af09dc17c40538d821ff4325402d82d6119c2ff8805035100760048f5700a5) (ReplayFast.packedGroup 6 0x94c06f80b516d601c404080c9197101fe017825e80fb105c42340799c6235bc63e8dc7186a055412780870b5901de001833d002e033421e40738a620cfc1a5806d1c6901c638a86d3025101be02b8030808330c46df8cf917f2047c020404382d6010c5b683451709010e1a8893e806b010c19180348003000404a406b800201ba033c8230331018600082de80bb000403c40598dfa066202bc0010f6501460928198809f00044ce404b8b420662022c58f0331010e0008828806b00044504033800205ba00fc00110690076000882c803310b40cc4013800209e2004c033108e0664004802b085a01c4084802f0032004c2bc856d07fa208c2f3801e8033000c3e885870b86172c2e6886302321e6c72d88670a1e1eaa009c19900120424216802f00e200ac001801d0086006400983e50c0e0fec1c287d10b0e00d42148151003e11e40708500806b11c407d8f770de20b943a4803480870664216802f0086208c2b7811480870664216800900c20424010818908f200247208e2b06920d045bf87af1c2900760cc8009085a04240108043003e00740c484790095007e0cc8009085a042401080710056000c2988045009e026c00f851f02322a9c2e5404f83320024084842d0042012e7208e2b08361ec2022c4710fa2161c3788749014a2162021c199085a00bc07a8822806b1714436401d825a03ec0904009800206640018033001201140428429076e208c2c7801d0ede0ce401a81bf1ad900d600081990056000c0198009008600d4216802f008a021425280d308520edc411858f003a1dbc19c8c7b016e2da4382804b02ae029c0278dc505ca0d64061814b07ae1bea027c1990002000c0198009085a00bc0228085094a10a41db88230b1e00743b7833904ae0eec6f38e2f0b6a147c29187730ee205b413a404b803a03c47144045833200040158033001200d4216848108361b84173816f1a25010e0cc842d005e100c1fe83e71d8a10f201ac199085a00bc05f810b07420f9c21e80b70126041200fc01f10b500ce05181991352066401a8033085e105c42f814f10a900ce20b80331c5200f619c885e806b007401a81990c5200ee0358854806b1db40cc84e510c500ce00083b9076e391472082df0d7100b6000841b105900ae000882e805300044184025875a0242011c59b0331008601783030fc9007e19c841b1c51006e4d58198801300743b44001803606640048001006a104c42f814f10c5006e07281988013066402c8199003a02e405e40018332033c4d48001003a1c2c02281230f0900060b380b3018e02ac1ec801b05f2031c01e80ab036e02cc00e80010ee600241508199006a000c06b81a503321ca44d0801d022e0854118822512a604bc045864117762f5c5d980f717bd00060cc82f9003606dc063803d0156019c001801d05ea02cc08b8045006a0b8c4d4826d03ce00040dd859b0162035c2b7856d003e21fc17081f700d2010c198807f0f3e2e040118020803f045c00185af024e04bc00f817f011a0224281843900e5007e02282e3087e0a4c4ab815301b6008c03e8c05003e18aa010c0211801008e1a38c0f0043007c03b401b804602cc00d82f904da00b4010822700ae04c409b80e7013e0b240b04021833200d417a801b0046008406b80b3018e00a417c826d022e0074022832907b20b8c0124021828204e4073802100a1008e0cc82f9003609b417a803501c63bdc02780c50282017416080508037066406382f505f202cc01a80230066038c13b815f028204e44d485af009a0b840fb875100d2006c0ac402381660be40118276804b1dcc2f780090175008e03380b3018e02ac1ec82f9007601141948199000202ac0e18255022e033c2c3803505c606ec06b8023009600ac01280771a2a17143e140778ca618ac0a48c8880572dfc5648b0f029201dc0ae802b0c39012e05582e3069a012c30b8abf159a121c42a404b8bbe00ae32d808280470b8c05d802315862d84584802b0292121c0a681008047012c011801f1791012e040804b0bae197404140bb96ba33dc63c87471a6d019e00780bb0b5100ee033800f007616a2063c199017204440b040c59dee12e2059c199016602e4272801d017b011406a40b3833214142cd856d01721bcc17080690a560362055c0b9033102461d48150811b036c212834d02c9022e59b8b2915d203dc57d4045818e0662004c3c90119000e05580b302ae000c209809101d9000e0cc8157008a007408680030116024407380a7017a00241c58844801300242fc882902b61c22059c0450012007404580b30332002400e810d008a1dac20a8768816717f43b5409b88ee215a022c08b033202440018823085e011416d801d0ad60434004818501fa0ca42f78ddf16920d241a88dd90756377204ac0c50136105c387409180120d6a045c1af008b011404a407d98fe0d1c64540458332011431440758332024407983d8808b011409d808b0abd011609d855f0506169c00180090166011404a8075133a1c542c580ef00fa1a0a03ac199001201d204ac1990abe0434053810e808b0664757810d02760a0c74585a70006002402283290fde025209dc1990abe029c2cb8199104610b4087c01d000600243b3876b02761da2017c1990b42028c0cc810d08c611a427284e310be05d43e7880b005e)) (q (ReplayFast.packedGroup 5 0x4383847108f2044c24f400b80c20014004800b075a0042005c00d009a001400483ab0002003c0b98059000616bc01781710ae2002c08e8057058a01d431e89cd01d10046002800900020eac007805b0886004420484050fc2313a008c001093e097c07f400f801a07ac025400d8002281a003c05910c500161df800100a2016400280070946129402586e502e20edc01784670ae208a409a81eb00fa0184018806f0886017401a8040800f215400383bf07920ce420d8477001e018400682e7003d003e68183b71a35003601883b7051100161df800100a2016408d80050672001e42b83c910d100160e18051077e000408d8303020e340c0028a07015a38ca002cdc705d6001471a83bb1c62121c00e40059b8e0efc29a805300c237a2000c05100b200040198005063e003429883af01f2001c004400d800a0c7c000803300c2014402c800d07520eac1ec8103002201b4034800f00ae0d046f7401187b211b41d481030a1a14044af80cb006e12cc02f400f80da01a402b8e04801b0014000803300c2014402c80090696001c00683b106ce01ca003c0070002001441e832307822112006c31f073a0284286805700da3812002c0010066001c02c806100a2000c002800f077e21541e083c9108600541d883b9076e0274310801300221ab441981c1001900560008033000601640078051000e21541e083c9108611b41df800500c2055c00a85190a620ed41dd80f90a1a027440a803f02560c1409e4015827e099c1de862106520c3401c813308ea010a007c0050002001c0ab8855091e1aa4346893d108d0016003807c800305c42b88061000e0144423807d000a05a40078099063e0044194843d08ca0f4c0268039093a01c430784710776257c26582cb0e1e000419c819710cd003e0b480050006012c003807d108e01840078323002a07ac057802b184e0b946154015800e014403b822907a620f2007c169000a012c003807d108e01846ef801b01a200540078017041e015a00dcc31000603ac0f58dbf05ca01aa002c003000e001406f81710ae215bc030805102d201dc1148065075a12641d4805700aa025c0274007800e014401e400780a20084017805900ce00941df835100c201fc083801b02d2023c2b7856b07fa0fec388809901be01c40038ae516e2050c12980c9079a0f1403d8087108605145a080c100c500960048025075e01641d680510042217c23c80a91c71019e028802100c237a40338009075a0ebc71885b31c69019e0258051004201fc0308de900ce05a405f80eb028e07ac0f1818900f1019e1df807f18fa01846f4803300ce023c2b78e350cca) (ReplayFast.packedGroup 2 0x1000a00ea000c0050012028c4228007004e000c09f80010826011c0b185111071001e0048005108a001c00084131092053c426400980320002003c04501460124011400581ba0006051800b00a200a400280090002002c1d580070672147c1d7802d1c690006000800b00a200a2000c005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29813 : (runProg 6 (evenMask 217) (s29813,get4 s29813 0) p29813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h91 h94 h100 h103 h107 h114 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4345 u27 27) u50 50) u91 91) u114 114)
  have u5 := (R (R (R (R Z4347 u27 27) u50 50) u91 91) u114 114)
  have u43 := (R (R (R (R (R Z5475 u27 27) u50 50) u91 91) u107 107) u114 114)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29813 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5393,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1047 u5 5),Z6326,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2187,Z7017,Z2187,Z2187⟩,⟨Z3428,Z7791,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5560 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z6628,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z7278,Z2454,Z2454⟩,Z3670⟩,⟨⟨(R Z623 u5 5),Z5786,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u1 Z1672 1),Z6778,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2766,Z7469,Z2766,Z2766⟩,Z3885⟩,⟨⟨(R u65 Z845 65),Z6028,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6876 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2965,(R Z7625 u52 52),Z2965,Z2965⟩,Z5144⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5427 u27 27) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6408,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u36 Z2253 36),Z7101,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3473,(R Z7815 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5602 u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1407 28),Z6680,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2504 u128 128),Z7327,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3739⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5841 u50 50) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1717,Z6806,Z1717,Z1717⟩,⟨(R u63 Z2834 63),(R Z7488 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4962 u27 27) u91 91)⟩,⟨⟨Z907,Z6100,Z907,Z907⟩,⟨Z1973,Z6894,Z1973,Z1973⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7671 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z5204⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5460 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z6470,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7179,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z7843,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z480 76),Z5643,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1487,Z6718,Z1487,Z1487⟩,⟨Z2644,Z7385,Z2644,Z2644⟩,Z3824⟩,⟨⟨(R Z704 u94 94),Z5894,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1820 36),Z6832,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2908,Z7552,Z2908,Z2908⟩,Z5032⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z6180,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u36 Z2041 36),Z6939,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3320,(R Z7710 u52 52),Z3320,Z3320⟩,(R (R Z5301 u50 50) u114 114)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z5495 u27 27) u50 50) u91 91) u114 114),Z293,Z293⟩,⟨Z1201,(R Z6528 u52 52),Z1201,Z1201⟩,⟨(R u126 Z2384 126),Z7226,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3594⟩,⟨⟨(R u76 Z585 76),Z5750,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6753,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2699,Z7438,Z2699,Z2699⟩,Z3861⟩,⟨⟨(R Z781 u12 12),Z5980,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6860,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2949 121),Z7605,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z5073 u27 27) u91 91)⟩,⟨⟨Z1003,Z6248,Z1003,Z1003⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6978,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3376,(R Z7774 u52 52),Z3376,Z3376⟩,Z5344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5404 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1067,Z6348,Z1067,Z1067⟩,⟨(R u43 Z2198 43),Z7023,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3446,(R Z7796 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z387,Z5564,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z6646 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2472,Z7284,Z2472,Z2472⟩,Z3696⟩,⟨⟨Z635,Z5821,Z635,Z635⟩,⟨(R u1 Z1678 1),Z6785,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2771,Z7473,Z2771,Z2771⟩,Z4911⟩,⟨⟨(R u65 Z853 65),Z6040,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,Z6880,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7637,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z5166 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5433 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,Z6426,Z1106,Z1106⟩,⟨Z2280,Z7139,Z2280,Z2280⟩,⟨Z3491,Z7823,Z3491,Z3491⟩⟩,⟨⟨Z459,Z5613,Z459,Z459⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z6688,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u57 Z2518 57),Z7364,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩,⟨⟨Z679,(R (R Z5853 u50 50) u114 114),Z679,Z679⟩,⟨(R (R Z1759 u100 100) u114 114),Z6813,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2852,Z7508,Z2852,Z2852⟩,Z4971⟩,⟨⟨(R Z914 u114 114),Z6124,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6898,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7675,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R (R (R (R Z5216 u27 27) u50 50) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5468 u27 27) u91 91),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u7 Z1141 7),Z6484,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2328,Z7189,Z2328,Z2328⟩,⟨Z3534,Z7847,Z3534,Z3534⟩⟩,⟨⟨Z485,Z5650,Z485,Z485⟩,⟨(R Z1498 u94 94),Z6726,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2649,(R Z7393 u52 52),Z2649,Z2649⟩,Z3828⟩,⟨⟨(R u7 Z714 7),Z5918,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1827 36),Z6848,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2916,Z7561,Z2916,Z2916⟩,Z5040⟩,⟨⟨Z973,Z6200,Z973,Z973⟩,⟨(R u36 Z2047 36),Z6951,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3326,Z7715,Z3326,Z3326⟩,(R (R Z5316 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5500 u27 27) u91 91),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1206,Z6578,Z1206,Z1206⟩,⟨(R u126 Z2391 126),Z7242,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5766,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1614,Z6759,Z1614,Z1614⟩,⟨(R (R Z2715 u100 100) u114 114),Z7455,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3873⟩,⟨⟨(R u76 Z797 76),Z5996,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1902,Z6864,Z1902,Z1902⟩,⟨(R u121 Z2953 121),(R Z7610 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z5092 u27 27) u91 91)⟩,⟨⟨Z1012,Z6270,Z1012,Z1012⟩,⟨(R u121 Z2126 121),Z6988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7778,Z3385,Z3385⟩,Z5369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u69 69),Z6368,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z7032 u52 52),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3452,(R Z7806 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5573 u50 50) u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1302 28),Z6656,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2481,(R Z7292 u52 52),Z2481,Z2481⟩,Z3713⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5826 u50 50) u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),(R Z6791 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2812 126),Z7478,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4933⟩,⟨⟨Z885,Z6056,Z885,Z885⟩,⟨Z1962,Z6885,Z1962,Z1962⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7656,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z5178 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5438 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R Z6442 u52 52),Z1115,Z1115⟩,⟨(R (R Z2289 u100 100) u107 107),Z7148,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3501,Z7827,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z467 76),Z5627,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1447,(R Z6704 u52 52),Z1447,Z1447⟩,⟨(R u121 Z2550 121),Z7371,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨Z687,(R (R Z5858 u50 50) u114 114),Z687,Z687⟩,⟨(R Z1763 u114 114),Z6821,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7533,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4985 u50 50) u114 114)⟩,⟨⟨(R Z940 u3 3),Z6148,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6911,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7697,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z5227⟩⟩,⟨⟨⟨Z247,(R (R Z5483 u27 27) u91 91),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6500,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,(R Z7200 u52 52),Z2342,Z2342⟩,⟨Z3548,(R Z7852 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R Z5732 u50 50) u114 114),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R u63 Z1563 63),Z6730,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2659,(R Z7409 u52 52),Z2659,Z2659⟩,Z3833⟩,⟨⟨(R u7 Z722 7),Z5942,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1836 36),Z6852,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2925 u128 128),Z7580,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z5045 u50 50) u114 114)⟩,⟨⟨(R u28 Z981 28),Z6216,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2054 u39 39),Z6955,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3351,Z7722,Z3351,Z3351⟩,(R (R (R (R Z5321 u27 27) u50 50) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5515 u50 50) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1223,Z6585,Z1223,Z1223⟩,⟨Z2401,Z7262,Z2401,Z2401⟩,Z3615⟩,⟨⟨Z599,Z5772,Z599,Z599⟩,⟨(R (R Z1653 u92 92) u94 94),Z6764,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2731,(R Z7459 u52 52),Z2731,Z2731⟩,Z3877⟩,⟨⟨Z811,Z6008,Z811,Z811⟩,⟨(R u103 Z1909 103),Z6868,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u121 Z2957 121),(R Z7616 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z5098 u27 27) u91 91)⟩,⟨⟨(R Z1021 u92 92),(R Z6288 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2151,Z7006,Z2151,Z2151⟩,⟨Z3412,Z7782,Z3412,Z3412⟩,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5421 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z6392,Z1079,Z1079⟩,⟨(R u43 Z2245 43),Z7073,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3469,Z7811,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),Z5578,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6666 u52 52),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2495,Z7302,Z2495,Z2495⟩,Z3722⟩,⟨⟨Z653,Z5833,Z653,Z653⟩,⟨(R u65 Z1703 65),Z6799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7482,Z2825,Z2825⟩,Z4948⟩,⟨⟨Z892,Z6080,Z892,Z892⟩,⟨Z1968,Z6889,Z1968,Z1968⟩,⟨(R Z3118 u128 128),Z7662,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z5193 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5454 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),Z6457,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2313,Z7159,Z2313,Z2313⟩,⟨Z3517,Z7831,Z3517,Z3517⟩⟩,⟨⟨Z476,Z5636,Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z6713,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2634 u52 52) u59 59),Z7379,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3805⟩,⟨⟨(R Z699 u94 94),Z5869,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z6825,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7544 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z5010⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z6162 u52 52),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6926,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7703 u52 52),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,(R (R Z5292 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5490 u27 27) u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1194,Z6516,Z1194,Z1194⟩,⟨Z2347,Z7215,Z2347,Z2347⟩,Z3582⟩,⟨⟨(R u76 Z577 76),(R (R Z5739 u50 50) u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z6748,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2663,Z7418,Z2663,Z2663⟩,Z3854⟩,⟨⟨Z772,Z5964,Z772,Z772⟩,⟨Z1888,Z6856,Z1888,Z1888⟩,⟨(R Z2930 u128 128),(R Z7586 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z5063⟩,⟨⟨Z997,Z6232,Z997,Z997⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6969 u52 52),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3357,Z7769,Z3357,Z3357⟩,(R (R Z5325 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5534,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z6596 u52 52),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7267,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3661⟩,⟨⟨Z611,(R (R Z5777 u50 50) u114 114),Z611,Z611⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6773,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7464,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u1 Z828 1),Z6016,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1925,(R Z6872 u52 52),Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z7621 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z5121 u50 50) u114 114)⟩,⟨⟨Z1032,Z6304,Z1032,Z1032⟩,⟨(R Z2162 u46 46),Z7012,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3422,Z7787,Z3422,Z3422⟩,Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5397 u50 50) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1049 u5 5),Z6328,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2188,Z7018,Z2188,Z2188⟩,⟨Z3441,(R Z7792 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),Z5561,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),Z6632,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2459,Z7279,Z2459,Z2459⟩,Z3675⟩,⟨⟨(R Z624 u5 5),(R (R Z5817 u50 50) u114 114),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u1 Z1674 1),Z6779,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2767,Z7470,Z2767,Z2767⟩,Z4905⟩,⟨⟨(R u65 Z847 65),Z6030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6877,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7628 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z5146⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5428 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6416,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2254,Z7112,Z2254,Z2254⟩,⟨Z3475,(R Z7817 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z430 65),Z5609,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1409 28),(R Z6682 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2505 u128 128),Z7337,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3741⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5847,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u36 Z1723 36),Z6810,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2836 63),Z7495,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4964 u27 27) u91 91)⟩,⟨⟨Z911,Z6108,Z911,Z911⟩,⟨Z1974,Z6895,Z1974,Z1974⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7672,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z5206⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5461 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z6472,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2321 u61 61),Z7181,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3525,(R Z7844 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z481 76),Z5644,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1495 u94 94),Z6723,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,(R Z7386 u52 52),Z2645,Z2645⟩,Z3825⟩,⟨⟨(R u7 Z707 7),Z5898,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1822 36),Z6833,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2910,Z7554,Z2910,Z2910⟩,Z5034⟩,⟨⟨Z970,Z6184,Z970,Z970⟩,⟨(R u36 Z2042 36),Z6940,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3321,Z7712,Z3321,Z3321⟩,Z5308⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z5496 u27 27) u50 50) u91 91) u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1203,Z6532,Z1203,Z1203⟩,⟨(R u126 Z2386 126),Z7232,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3595⟩,⟨⟨(R u76 Z587 76),Z5761,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1606,Z6756,Z1606,Z1606⟩,⟨Z2701,Z7440,Z2701,Z2701⟩,Z3863⟩,⟨⟨(R Z783 u12 12),Z5984,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u103 Z1898 103),(R Z6861 u52 52),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u121 Z2950 121),Z7606,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z5082 u50 50) u114 114)⟩,⟨⟨Z1006,Z6252,Z1006,Z1006⟩,⟨(R u121 Z2115 121),(R Z6980 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,Z7775,Z3378,Z3378⟩,(R (R Z5346 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5405 u50 50) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6352,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u43 Z2200 43),(R Z7025 u52 52),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5566 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z6648 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7285 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3707⟩,⟨⟨Z644,(R (R Z5823 u50 50) u114 114),Z644,Z644⟩,⟨(R u65 Z1689 65),Z6786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2800 126),Z7474,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4915 u50 50) u114 114)⟩,⟨⟨(R u65 Z854 65),Z6044,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z6881 u52 52),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7639,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z5167⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5435 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z6428,Z1108,Z1108⟩,⟨(R u76 Z2281 76),Z7141,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3495,Z7824,Z3495,Z3495⟩⟩,⟨⟨(R Z461 u12 12),Z5615,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z6692,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R u121 Z2544 121),Z7366,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3760⟩,⟨⟨Z680,(R (R Z5854 u50 50) u114 114),Z680,Z680⟩,⟨(R Z1760 u100 100),Z6814,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u103 Z2854 103),Z7516,(R u103 Z2854 103),(R u103 Z2854 103)⟩,(R (R Z4973 u50 50) u114 114)⟩,⟨⟨(R Z915 u114 114),Z6128,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z6899 u52 52),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u126 Z3197 126),(R Z7676 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z5217 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z5469 u27 27) u91 91),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u7 Z1143 7),(R Z6486 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2330,Z7193,Z2330,Z2330⟩,⟨Z3545,(R Z7848 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z486,(R (R Z5711 u50 50) u114 114),Z486,Z486⟩,⟨Z1499,Z6727,Z1499,Z1499⟩,⟨Z2655,Z7404,Z2655,Z2655⟩,Z3829⟩,⟨⟨(R u7 Z716 7),Z5926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1829 36),Z6849,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2917,(R Z7562 u52 52),Z2917,Z2917⟩,(R (R Z5042 u50 50) u114 114)⟩,⟨⟨(R u28 Z975 28),Z6208,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2048 36),Z6952,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3331,Z7718,Z3331,Z3331⟩,(R (R Z5317 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5501 u27 27) u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1207,Z6580,Z1207,Z1207⟩,⟨(R u126 Z2393 126),Z7244,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3610⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5768 u50 50) u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1623 28),Z6760,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7456,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3874⟩,⟨⟨Z800,Z6000,Z800,Z800⟩,⟨Z1903,Z6865,Z1903,Z1903⟩,⟨(R u121 Z2954 121),Z7612,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z5095 u27 27) u91 91)⟩,⟨⟨Z1015,Z6272,Z1015,Z1015⟩,⟨(R u121 Z2128 121),Z7001,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7779,Z3386,Z3386⟩,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6376,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2242,Z7047,Z2242,Z2242⟩,⟨Z3454,Z7808,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5574 u50 50) u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1313 u30 30),Z6661,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2485,Z7294,Z2485,Z2485⟩,Z3716⟩,⟨⟨(R Z650 u69 69),Z5828,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1698 65),Z6792,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),Z7479,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4942⟩,⟨⟨(R Z887 u50 50),Z6060,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1963,Z6886,Z1963,Z1963⟩,⟨Z3071,(R Z7658 u52 52),Z3071,Z3071⟩,(R (R Z5179 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5439 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R Z6444 u52 52),Z1118,Z1118⟩,⟨Z2295,Z7152,Z2295,Z2295⟩,⟨Z3503,(R Z7828 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z469 76),Z5628,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1459,Z6708,Z1459,Z1459⟩,⟨(R u121 Z2551 121),(R Z7375 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨Z689,(R (R Z5860 u50 50) u114 114),Z689,Z689⟩,⟨(R (R Z1764 u100 100) u114 114),Z6822,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2878,Z7535,Z2878,Z2878⟩,Z4987⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z6152,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6912,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u63 Z3231 63),Z7698,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z5239⟩⟩,⟨⟨⟨Z267,(R (R Z5484 u27 27) u91 91),Z267,Z267⟩,⟨(R u7 Z1149 7),Z6508,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2344,Z7208,Z2344,Z2344⟩,Z3550⟩,⟨⟨(R u76 Z573 76),Z5734,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 Z1568 63),Z6742,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2660,Z7415,Z2660,Z2660⟩,Z3835⟩,⟨⟨(R u7 Z723 7),Z5950,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6853,Z1871,Z1871⟩,⟨(R Z2926 u128 128),Z7581,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z5047⟩,⟨⟨Z982,Z6220,Z982,Z982⟩,⟨(R u103 Z2058 103),Z6963,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3352,Z7723,Z3352,Z3352⟩,(R (R Z5322 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z5516,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z1226,Z6588,Z1226,Z1226⟩,⟨(R u43 Z2402 43),(R Z7263 u52 52),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3616⟩,⟨⟨Z602,(R (R Z5774 u50 50) u114 114),Z602,Z602⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6766,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2735,Z7461,Z2735,Z2735⟩,Z3878⟩,⟨⟨(R u1 Z814 1),Z6009,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,Z6869,Z1914,Z1914⟩,⟨(R u121 Z2958 121),Z7618,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z5099 u27 27) u91 91)⟩,⟨⟨(R Z1022 u92 92),Z6292,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2157 u46 46),(R Z7007 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3413,Z7783,Z3413,Z3413⟩,(R (R Z5376 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5423 u27 27) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1082,(R Z6394 u52 52),Z1082,Z1082⟩,⟨(R u43 (R u36 Z2247 36) 43),Z7076,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨Z3470,Z7812,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),Z5581,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R Z6668 u52 52),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2498,Z7314,Z2498,Z2498⟩,Z3733⟩,⟨⟨Z654,(R (R Z5838 u50 50) u114 114),Z654,Z654⟩,⟨(R u65 Z1704 65),Z6800,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,Z7483,Z2826,Z2826⟩,Z4950⟩,⟨⟨Z895,Z6084,Z895,Z895⟩,⟨Z1969,Z6890,Z1969,Z1969⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7665 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z5195⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5456 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),Z6460,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7162,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,(R Z7832 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5639 u50 50) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6714,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z7381 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3806⟩,⟨⟨(R Z701 u94 94),Z5874,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u103 Z1803 103),(R Z6827 u52 52),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7546,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z5015 u50 50) u114 114)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6168,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6927,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩,Z5294⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z5491 u27 27) u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1195,Z6520,Z1195,Z1195⟩,⟨(R u126 Z2377 126),Z7221,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3583⟩,⟨⟨(R u76 Z579 76),(R (R Z5740 u50 50) u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6749,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2664,(R Z7421 u52 52),Z2664,Z2664⟩,Z3858⟩,⟨⟨Z774,Z5968,Z774,Z774⟩,⟨(R (R Z1893 u5 5) u39 39),Z6857,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z2945 57),Z7597,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z5065⟩,⟨⟨Z999,Z6236,Z999,Z999⟩,⟨Z2083,Z6974,Z2083,Z2083⟩,⟨Z3372,Z7770,Z3372,Z3372⟩,(R (R Z5334 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5545 u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u72 72) u87 87),Z6600,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u63 Z2417 63),Z7273,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3663⟩,⟨⟨Z615,Z5779,Z615,Z615⟩,⟨Z1659,Z6774,Z1659,Z1659⟩,⟨(R (R Z2743 u54 54) u61 61),Z7465,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3882⟩,⟨⟨(R u1 Z830 1),Z6020,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1928,Z6873,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z7622,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5123⟩,⟨⟨Z1038,Z6308,Z1038,Z1038⟩,⟨Z2183,(R Z7014 u52 52),Z2183,Z2183⟩,⟨Z3424,Z7788,Z3424,Z3424⟩,Z5390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5399,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,Z6332,Z1054,Z1054⟩,⟨(R u43 Z2194 43),(R Z7020 u52 52),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3443,Z7793,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),Z5562,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z6636,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,(R Z7281 u52 52),Z2461,Z2461⟩,Z3677⟩,⟨⟨(R Z625 u5 5),Z5819,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u1 Z1675 1),Z6780,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2769,Z7471,Z2769,Z2769⟩,(R (R Z4906 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),Z6032,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6878,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7630 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z5151 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5429 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z6424,Z1103,Z1103⟩,⟨(R u36 Z2256 36),Z7122,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3488,Z7818,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z431 65),Z5610,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1412 28),(R Z6684 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2506 u128 128),Z7347,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3756⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5848,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,Z6811,Z1743,Z1743⟩,⟨(R u63 Z2843 63),(R Z7499 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4966⟩,⟨⟨(R Z912 u114 114),Z6112,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1975,Z6896,Z1975,Z1975⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7673,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5466 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z6476,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2325,Z7182,Z2325,Z2325⟩,⟨Z3527,Z7845,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z482 76),Z5647,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1496 u94 94),Z6724,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2646,Z7387,Z2646,Z2646⟩,Z3826⟩,⟨⟨(R u7 Z710 7),Z5906,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1823 36),Z6835,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2911,Z7558,Z2911,Z2911⟩,(R (R Z5036 u50 50) u114 114)⟩,⟨⟨Z971,Z6188,Z971,Z971⟩,⟨(R u36 Z2043 36),Z6941,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3322,Z7713,Z3322,Z3322⟩,(R (R Z5313 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R (R Z5497 u27 27) u50 50) u91 91) u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1204,Z6569,Z1204,Z1204⟩,⟨(R u126 Z2388 126),Z7239,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3596⟩,⟨⟨(R u76 Z590 76),(R (R Z5762 u50 50) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1611 28),Z6757,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2710,Z7453,Z2710,Z2710⟩,Z3866⟩,⟨⟨(R Z784 u12 12),Z5988,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u103 Z1899 103),Z6862,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u121 Z2951 121),Z7607,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z5088 u27 27) u91 91)⟩,⟨⟨Z1008,Z6260,Z1008,Z1008⟩,⟨(R u121 Z2117 121),Z6986,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7776,Z3382,Z3382⟩,Z5348⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5406 u50 50) u114 114),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6356,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u43 Z2207 43),Z7027,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3449,Z7799,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z392 1),Z5568,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6652,Z1288,Z1288⟩,⟨(R (R Z2477 u46 46) u64 64),Z7286,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5824 u50 50) u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),Z6787,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2806 126),Z7476,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4917⟩,⟨⟨(R u65 Z856 65),Z6048,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,(R Z6883 u52 52),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7652,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z5168⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5436 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,Z6432,Z1109,Z1109⟩,⟨(R u76 Z2284 76),Z7142,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3498,(R Z7825 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z462 u12 12),Z5625,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z6694 u52 52),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u121 Z2547 121),Z7367,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨Z683,(R (R Z5855 u50 50) u114 114),Z683,Z683⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6816 u52 52),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u103 Z2857 103),Z7518,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4975⟩,⟨⟨(R Z916 u114 114),Z6136,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6900,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 Z3198 126),Z7677,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z5222⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5470 u27 27) u91 91),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1145 7),(R Z6488 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,Z7196,Z2334,Z2334⟩,⟨Z3546,(R Z7849 u52 52),Z3546,Z3546⟩⟩,⟨⟨Z491,(R (R Z5726 u50 50) u114 114),Z491,Z491⟩,⟨Z1553,Z6728,Z1553,Z1553⟩,⟨Z2656,Z7405,Z2656,Z2656⟩,Z3830⟩,⟨⟨(R u7 Z719 7),Z5930,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1831 36),Z6850,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2920,Z7572,Z2920,Z2920⟩,(R (R Z5043 u50 50) u114 114)⟩,⟨⟨Z976,Z6210,Z976,Z976⟩,⟨(R u36 Z2049 36),Z6953,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3335,Z7720,Z3335,Z3335⟩,(R (R Z5319 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5503 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1219,Z6581,Z1219,Z1219⟩,⟨(R u126 Z2394 126),Z7259,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3611⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5770,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6762 u52 52),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7457,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3875⟩,⟨⟨(R u76 Z803 76),Z6004,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1905,Z6866,Z1905,Z1905⟩,⟨(R u121 Z2955 121),Z7613,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R (R Z5096 u27 27) u50 50) u91 91) u114 114)⟩,⟨⟨(R Z1017 u92 92),Z6276,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2131 u107 107),Z7003,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,(R Z7780 u52 52),Z3388,Z3388⟩,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5418 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z6380,Z1076,Z1076⟩,⟨(R u43 Z2243 43),Z7059,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3456,Z7809,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5575 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z6662,Z1322,Z1322⟩,⟨Z2487,Z7298,Z2487,Z2487⟩,Z3718⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5829,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),Z6793,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),Z7480,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4944⟩,⟨⟨(R Z888 u50 50),Z6068,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1965,Z6887,Z1965,Z1965⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z7659,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩,(R (R Z5181 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5440 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z6448,Z1121,Z1121⟩,⟨Z2306,Z7154,Z2306,Z2306⟩,⟨Z3505,Z7829,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5632 u50 50) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1461,(R Z6710 u52 52),Z1461,Z1461⟩,⟨Z2613,Z7377,Z2613,Z2613⟩,Z3801⟩,⟨⟨Z693,Z5864,Z693,Z693⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨Z2888,(R Z7537 u52 52),Z2888,Z2888⟩,Z4989⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z6158,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6915 u52 52),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7699,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,(R (R Z5271 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z5488 u27 27) u50 50) u91 91) u114 114),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1182,Z6509,Z1182,Z1182⟩,⟨Z2345,Z7209,Z2345,Z2345⟩,Z3566⟩,⟨⟨(R u76 Z574 76),Z5736,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1569 63),Z6743,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2661,Z7416,Z2661,Z2661⟩,Z3837⟩,⟨⟨(R u7 Z725 7),Z5956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1876,(R Z6854 u52 52),Z1876,Z1876⟩,⟨(R Z2928 u128 128),Z7582,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z5052⟩,⟨⟨(R u28 Z984 28),Z6224,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u103 Z2059 103),Z6965,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z3353,Z7727,Z3353,Z3353⟩,(R (R Z5323 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5517,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1229 u72 72) u87 87),Z6589,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨(R u63 Z2404 63),Z7265,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3619⟩,⟨⟨Z606,(R (R Z5775 u50 50) u114 114),Z606,Z606⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6771,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2738,Z7462,Z2738,Z2738⟩,Z3879⟩,⟨⟨(R u1 Z817 1),Z6010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u69 69),Z6870,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2959 121),Z7619,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z5107⟩,⟨⟨Z1023,Z6296,Z1023,Z1023⟩,⟨(R Z2159 u46 46),Z7010,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3415,Z7784,Z3415,Z3415⟩,Z5378⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5425 u27 27) u50 50) u91 91) u114 114),Z35,Z35⟩,⟨Z1088,Z6400,Z1088,Z1088⟩,⟨(R u43 Z2248 43),(R Z7080 u52 52),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3471,(R Z7813 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z5582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6672,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2501 u128 128),Z7324,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3735⟩,⟨⟨Z657,(R (R Z5839 u50 50) u114 114),Z657,Z657⟩,⟨Z1706,Z6801,Z1706,Z1706⟩,⟨(R u63 Z2827 63),(R Z7484 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4953 u27 27) u91 91)⟩,⟨⟨Z901,Z6088,Z901,Z901⟩,⟨Z1971,Z6892,Z1971,Z1971⟩,⟨(R (R Z3120 u92 92) u128 128),Z7667,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z5200⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5458 u27 27) u50 50) u91 91) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),Z6468,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7173,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z7834,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5640 u50 50) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1484,Z6715,Z1484,Z1484⟩,⟨Z2640,Z7383,Z2640,Z2640⟩,Z3808⟩,⟨⟨(R Z702 u94 94),Z5878,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z6828,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7548,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z5017⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6172,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u103 Z2024 103),Z6934,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3318,Z7706,Z3318,Z3318⟩,(R (R Z5298 u50 50) u114 114)⟩⟩,⟨⟨⟨Z290,(R (R Z5492 u27 27) u91 91),Z290,Z290⟩,⟨Z1197,Z6521,Z1197,Z1197⟩,⟨(R u126 Z2380 126),Z7222,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3585⟩,⟨⟨(R u76 Z581 76),(R (R Z5741 u50 50) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6750,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2665,Z7428,Z2665,Z2665⟩,Z3859⟩,⟨⟨(R Z779 u12 12),Z5972,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6858,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z2946 57),Z7599,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z5069⟩,⟨⟨Z1000,Z6240,Z1000,Z1000⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6976,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3373,Z7771,Z3373,Z3373⟩,Z5336⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5547,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1234 u72 72),Z6604,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u103 Z2429 103),Z7274,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3665⟩,⟨⟨(R Z620 u5 5),Z5783,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u1 Z1663 1),Z6776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7466 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R u65 Z840 65),(R Z6022 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z6874,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z7623,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5141⟩,⟨⟨(R Z1044 u5 5),Z6316,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2185,Z7015,Z2185,Z2185⟩,⟨Z3425,(R Z7789 u52 52),Z3425,Z3425⟩,(R (R Z5391 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5403 u50 50) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1058,Z6340,Z1058,Z1058⟩,⟨(R u43 Z2196 43),Z7022,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3445,(R Z7794 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z344 7),Z5563,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z6644,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2463,Z7283,Z2463,Z2463⟩,Z3689⟩,⟨⟨Z631,Z5820,Z631,Z631⟩,⟨(R u1 Z1677 1),Z6781,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2770,(R Z7472 u52 52),Z2770,Z2770⟩,Z4908⟩,⟨⟨(R u65 Z851 65),Z6036,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,(R Z6879 u52 52),Z1952,Z1952⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7632 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z5153⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5432 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z6425,Z1105,Z1105⟩,⟨(R u36 Z2259 36),Z7124,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3489,(R Z7821 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z440,(R (R Z5611 u50 50) u114 114),Z440,Z440⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z6685,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2507,Z7362,Z2507,Z2507⟩,Z3758⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5850,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,Z6812,Z1756,Z1756⟩,⟨(R Z2848 u39 39),Z7506,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4968⟩,⟨⟨(R Z913 u114 114),Z6120,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1976,Z6897,Z1976,Z1976⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7674,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z5209 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5467 u27 27) u50 50) u91 91) u114 114),Z141,Z141⟩,⟨(R u7 Z1139 7),Z6480,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2326,Z7185,Z2326,Z2326⟩,⟨Z3531,(R Z7846 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z483,Z5648,Z483,Z483⟩,⟨(R Z1497 u94 94),Z6725,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2647,(R Z7390 u52 52),Z2647,Z2647⟩,Z3827⟩,⟨⟨(R u7 Z713 7),Z5910,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1825 36),(R Z6837 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2914,(R Z7559 u52 52),Z2914,Z2914⟩,Z5038⟩,⟨⟨(R u28 Z972 28),Z6192,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2044,Z6943,Z2044,Z2044⟩,⟨Z3325,Z7714,Z3325,Z3325⟩,(R (R Z5314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5499 u27 27) u91 91),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1205,Z6576,Z1205,Z1205⟩,⟨(R u126 Z2390 126),Z7241,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3608⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5764,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1612 28),Z6758,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7454,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3868⟩,⟨⟨(R u76 Z796 76),Z5993,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u103 Z1900 103),Z6863,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u121 Z2952 121),Z7608,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z5089 u27 27) u91 91)⟩,⟨⟨Z1009,Z6268,Z1009,Z1009⟩,⟨(R u121 Z2119 121),Z6987,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7777,Z3384,Z3384⟩,(R (R Z5367 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6360,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z7029 u52 52),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3451,(R Z7801 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5572 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1291 28),Z6654,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7288 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5825 u50 50) u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z6788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2807 126),(R Z7477 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4919⟩,⟨⟨Z875,Z6052,Z875,Z875⟩,⟨Z1961,Z6884,Z1961,Z1961⟩,⟨(R u121 Z3046 121),Z7654,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5174⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5437 u27 27) u50 50) u91 91) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z6440,Z1114,Z1114⟩,⟨(R u76 Z2287 76),Z7146,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3500,Z7826,Z3500,Z3500⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5626 u50 50) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z6696 u52 52),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u121 Z2548 121),(R Z7368 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨Z685,(R (R Z5857 u50 50) u114 114),Z685,Z685⟩,⟨(R (R Z1762 u100 100) u114 114),Z6817,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u103 Z2863 103),Z7531,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z4983⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6144,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6910,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 Z3207 126),(R Z7683 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z5224⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R (R Z5482 u27 27) u50 50) u91 91) u114 114),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1146 7),Z6492,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2339,Z7199,Z2339,Z2339⟩,⟨Z3547,Z7850,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5730,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u63 Z1557 63),(R Z6729 u52 52),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2658,Z7406,Z2658,Z2658⟩,Z3831⟩,⟨⟨(R u7 Z720 7),Z5934,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1833 36),Z6851,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2923,(R Z7576 u52 52),Z2923,Z2923⟩,(R (R Z5044 u50 50) u114 114)⟩,⟨⟨(R u28 Z978 28),Z6212,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2050,Z6954,Z2050,Z2050⟩,⟨Z3341,(R Z7721 u52 52),Z3341,Z3341⟩,(R (R Z5320 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5513,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1221,Z6584,Z1221,Z1221⟩,⟨Z2396,Z7261,Z2396,Z2396⟩,Z3613⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5771,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1640,Z6763,Z1640,Z1640⟩,⟨Z2719,Z7458,Z2719,Z2719⟩,Z3876⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6006,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u103 Z1908 103),(R Z6867 u52 52),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u121 Z2956 121),Z7614,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z5097 u27 27) u91 91)⟩,⟨⟨(R Z1020 u92 92),Z6284,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2136,Z7005,Z2136,Z2136⟩,⟨Z3390,Z7781,Z3390,Z3390⟩,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5420 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z6384,Z1077,Z1077⟩,⟨(R u43 (R u36 Z2244 36) 43),Z7062,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3458,(R Z7810 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z418 65),Z5577,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6664,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2491,Z7301,Z2491,Z2491⟩,Z3719⟩,⟨⟨Z652,Z5832,Z652,Z652⟩,⟨(R u65 Z1701 65),Z6798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2821 u114 114),(R Z7481 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R (R Z4946 u50 50) u114 114)⟩,⟨⟨Z891,Z6076,Z891,Z891⟩,⟨Z1966,Z6888,Z1966,Z1966⟩,⟨Z3105,Z7661,Z3105,Z3105⟩,Z5183⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5441 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),Z6452,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2310,Z7158,Z2310,Z2310⟩,⟨Z3506,(R Z7830 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z472,Z5634,Z472,Z472⟩,⟨Z1464,(R Z6712 u52 52),Z1464,Z1464⟩,⟨Z2632,Z7378,Z2632,Z2632⟩,Z3803⟩,⟨⟨Z696,Z5866,Z696,Z696⟩,⟨(R u36 Z1768 36),Z6824,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7541,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z5008⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6160,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6923,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7701,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z5290⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5489 u27 27) u91 91),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1193,Z6512,Z1193,Z1193⟩,⟨Z2346,Z7210,Z2346,Z2346⟩,Z3581⟩,⟨⟨(R u76 Z576 76),(R (R Z5738 u50 50) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1574 u27 27),Z6747,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2662,Z7417,Z2662,Z2662⟩,Z3839⟩,⟨⟨Z758,Z5960,Z758,Z758⟩,⟨Z1879,Z6855,Z1879,Z1879⟩,⟨(R Z2929 u128 128),Z7584,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z5054⟩,⟨⟨(R u28 Z987 28),(R Z6226 u52 52),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2070,Z6966,Z2070,Z2070⟩,⟨Z3355,(R Z7728 u52 52),Z3355,Z3355⟩,(R (R Z5324 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5518,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z6592,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7266,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3620⟩,⟨⟨Z609,(R (R Z5776 u50 50) u114 114),Z609,Z609⟩,⟨(R (R Z1656 u94 94) u128 128),Z6772,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7463,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3880⟩,⟨⟨(R u1 Z823 1),Z6012,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6871,Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z7620,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z5111⟩,⟨⟨Z1025,Z6300,Z1025,Z1025⟩,⟨(R Z2161 u46 46),Z7011,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3418,(R Z7785 u52 52),Z3418,Z3418⟩,Z5379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5426 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6404,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z7089,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3472,Z7814,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z5601,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1405 28),Z6676,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2503 u128 128),Z7326,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3737⟩,⟨⟨Z663,(R (R Z5840 u50 50) u114 114),Z663,Z663⟩,⟨Z1712,(R Z6804 u52 52),Z1712,Z1712⟩,⟨(R u63 Z2830 63),Z7487,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R (R (R Z4960 u27 27) u50 50) u91 91) u114 114)⟩,⟨⟨Z904,Z6092,Z904,Z904⟩,⟨Z1972,Z6893,Z1972,Z1972⟩,⟨(R Z3121 u92 92),Z7668,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z5202 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5459 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z6469,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7175,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,(R Z7835 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5641 u50 50) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1485,Z6716,Z1485,Z1485⟩,⟨Z2642,Z7384,Z2642,Z2642⟩,Z3823⟩,⟨⟨(R Z703 u94 94),Z5890,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1819 36),Z6831,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2905,(R Z7550 u52 52),Z2905,Z2905⟩,(R (R Z5030 u50 50) u114 114)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z6176,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z2030,Z6937,Z2030,Z2030⟩,⟨Z3319,Z7708,Z3319,Z3319⟩,(R (R Z5299 u50 50) u114 114)⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z5494 u27 27) u50 50) u91 91) u114 114),Z291,Z291⟩,⟨Z1198,Z6524,Z1198,Z1198⟩,⟨(R u126 Z2382 126),Z7223,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨(R u76 Z583 76),Z5748,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),Z6751,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2697,Z7437,Z2697,Z2697⟩,Z3860⟩,⟨⟨(R Z780 u12 12),Z5976,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6859,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7601,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,Z5071⟩,⟨⟨Z1002,Z6244,Z1002,Z1002⟩,⟨(R u57 Z2089 57),Z6977,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩,Z5342⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5559,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z6624 u52 52),Z1235,Z1235⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7276 u52 52),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3668⟩,⟨⟨(R Z621 u5 5),Z5784,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u1 Z1666 1),(R Z6777 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z7468,Z2761,Z2761⟩,Z3884⟩,⟨⟨(R u65 Z843 65),(R Z6024 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6875,Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z7624,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z5142 u50 50) u114 114)⟩,⟨⟨(R Z1046 u5 5),Z6324,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2186,Z7016,Z2186,Z2186⟩,⟨Z3427,Z7790,Z3427,Z3427⟩,Z5392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29813 ok29813)
