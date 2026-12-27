import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s40237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 864776896133988380) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691405495) (lf 1053962167626055770) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155211) (lf 954848888546885643) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 8043600165833586163756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 1103496267982045206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 7305793441184017317910) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 100064887078966) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 981884780365398070) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027648652) (lf 972885279906660420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1999084) (lf 7305793448880598712356) (lf 1999084) (lf 1999084))) (node (node (lf 85232590831888008332066826) (lf 116556286296075) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959840803) (lf 1080969471202082880) (lf 3959840803) (lf 3959840803)) (node (lf 1098997070629994644) (lf 7453223270889304653832) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3375405) (lf 1044953874765119568) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1053928082765594652) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1103458883646619656) (lf 1581121) (lf 1581121)) (node (lf 1053968771877191842) (lf 7674611223571009454092) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 112711552868493) (lf 92368037134376) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289447) (lf 918828887755554860) (lf 128104984289447) (lf 128104984289447)) (node (lf 1477229061658411016) (lf 1103500666699710496) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 202317723467824) (lf 1044926383350136858) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161207443) (lf 102263910334522) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 8855491097756464660534) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 134705745363024) (lf 14966972619) (lf 14966972619)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 119856096542810) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691307031) (lf 1080969471739166784) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769429) (lf 1044931879700398088) (lf 66526963769429) (lf 66526963769429)) (lf 3277113))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 3020234789) (lf 7527109343968265453608) (lf 3020234789) (lf 3020234789)) (node (lf 6644392003) (lf 134699302109192) (lf 6644392003) (lf 6644392003)) (node (lf 127008828350631) (lf 909804097925365772) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 954857688062918700) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1053936878858616876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 1103478676869480486) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 7305658338692754096160) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 1008911878976176192) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446953) (lf 954865383637680186) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 7453115184498247565320) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293455) (lf 1044942877098541098) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1080990361923141643) (lf 1302559) (lf 1302559)) (node (lf 450601) (lf 1053954471044661324) (lf 450601) (lf 450601)) (node (lf 120410684874907) (lf 936823496666382344) (lf 120410684874907) (lf 120410684874907)) (lf 3227975))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 918826691014000680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6778560517) (lf 134705744805900) (lf 6778560517) (lf 6778560517)) (node (lf 61030076604459) (lf 1044949472692011028) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 94567329103916) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 864791190724673590) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 1103490772168654896) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 7231871364596804927524) (lf 2023543) (lf 2023543))) (node (node (lf 10805764233) (lf 1035940071326973963) (lf 10805764233) (lf 10805764233)) (node (lf 132504104607917) (lf 918839883811356736) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 675614718278418440) (lf 14698569923) (lf 14698569923)) (node (lf 3178785) (lf 1044943978355015748) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 756690507358601244) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 119854821228630) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 8191020978444014092300) (lf 15101321423) (lf 15101321423)) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372719) (lf 1053965466160939104) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709957996704) (lf 6272631652368769122316) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1155085) (lf 85769960259591) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 819749698234925100) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436399685) (lf 765696607303057434) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929871) (lf 8191246163922941165590) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 1053942377423388726) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1053942375477067830) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 134703328641092) (lf 6376005711) (lf 6376005711)) (node (lf 16510599358) (lf 7969885242734605287460) (lf 16510599358) (lf 16510599358))) (node (node (lf 102814874558611) (lf 6711590923) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 981890279936835648) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 7231871349203642138632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522861))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 8043555127638289121320) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 1103469878763061256) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 765688909849247756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552966797) (lf 1080956277062172683) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447385737) (lf 8633995055385167888428) (lf 128104447385737) (lf 128104447385737)) (node (lf 50032947060803) (lf 1103478676735262756) (lf 50032947060803) (lf 50032947060803)) (node (lf 132506789224625) (lf 7674611231267590848538) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 102263642062906) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 7822284280641524072506) (lf 11879702699) (lf 11879702699)) (node (lf 7583965263) (lf 134705745428568) (lf 7583965263) (lf 7583965263)) (node (lf 3260681) (lf 7969885243834116915238) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 123153356161031) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 100617327796375) (lf 8855392030659290234956) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034163412) (lf 7969876220142187741192) (lf 15034163412) (lf 15034163412)) (lf 3473723))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 6778298373) (lf 8633913988392851816488) (lf 6778298373) (lf 6778298373)) (node (lf 15235326147) (lf 693631316683603980) (lf 15235326147) (lf 15235326147)) (node (lf 1044962122311188646) (lf 7305604288900155785236) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1187975) (lf 981879282806915083) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 837769592020877366) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 1103500667102363686) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 7453250305681208459296) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044682629126) (lf 1035933476472012864) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 91882494649641645491191824) (lf 8634058113476532584506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080978823360118928) (lf 7231790284410349322248) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227927) (lf 8191264189316566958122) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1080992560946429963) (lf 6375612447) (lf 6375612447)) (node (lf 532521) (lf 1080980466318360660) (lf 532521) (lf 532521)) (node (lf 120410617757850) (lf 5682263784414951669772) (lf 120410617757850) (lf 120410617757850)) (lf 3408201))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 954855488033030184) (lf 96218610196643) (lf 96218610196643)) (node (lf 116561924366530) (lf 1103473178103300116) (lf 116561924366530) (lf 116561924366530)) (node (lf 13355992207350703931434) (lf 7305631311597431685142) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 2214731789) (lf 864791188308672523) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 864791192066850870) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 127555160989744) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798679) (lf 8191102056431446442020) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942549) (lf 116557292945492) (lf 14563942549) (lf 14563942549)) (node (lf 132503030800529) (lf 954868679890862144) (lf 132503030800529) (lf 132503030800529)) (node (lf 48933972254741) (lf 6125039683181291503624) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293473) (lf 7969930296323065118788) (lf 3293473) (lf 3293473))) (node (node (lf 14966841503) (lf 7084369465202851627036) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 126450683117654) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926708908190) (lf 7305586270103599759372) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 106113677893777) (lf 954848890963263516) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 131949449314404) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 7969732107153134878732) (lf 6913040483) (lf 6913040483))) (node (node (lf 24740957888517) (lf 774711497837576203) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288670245) (lf 7527136367765052981292) (lf 3288670245) (lf 3288670245)) (node (lf 5436399625) (lf 936833393143447578) (lf 5436399625) (lf 5436399625)) (node (lf 110620845065368920025317422) (lf 1044953870872805398) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 100063611633671) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 1008906378800791606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 972886379418288198) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 1044953871812329508) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 8053768203) (lf 120409073868947) (lf 120409073868947)) (node (lf 417829) (lf 1008911877701107776) (lf 417829) (lf 417829)) (node (lf 1777753) (lf 1044926382142177288) (lf 1777753) (lf 1777753)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 7822239234749645635624) (lf 11476983971) (lf 11476983971)) (node (lf 12953567408) (lf 1103478674856214536) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 7453340366678639755276) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 92368305848360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8560081976655523119240) (lf 1008900880974135340) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291179273090748661770) (lf 891802894427799588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506722107568) (lf 1044943975536443418) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5704491029) (lf 954868683447631936) (lf 5704491029) (lf 5704491029)) (node (lf 12819226795) (lf 864793389747929146) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 16443572334) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244301) (lf 1044949473899970598) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 126450683117579) (lf 88521223397517) (lf 88521223397517)) (node (lf 135801968320663) (lf 112158239801420) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002698) (lf 7674737322161552801800) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 94569275629730) (lf 864783493203755048) (lf 94569275629730) (lf 94569275629730)) (node (lf 14161633475) (lf 1103473177566429196) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 7453232284685629177876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1302667) (lf 94567328940076) (lf 1302667) (lf 1302667)) (node (lf 102816082649251) (lf 8633913996089433210934) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058123378647646346) (lf 1103489672254357546) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 7674737335355692335136) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 1053947875249963072) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 1053944574500438074) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 3162395) (lf 1044942877501194288) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 131950456012912) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 1008922871475208276) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 6272559594774731063308) (lf 53332690001999) (lf 53332690001999)) (lf 3195211))) (node (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (node (lf 127005338443943) (lf 1008898683561574440) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 1103496267847827476) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129758144512170) (lf 7231862349700968775702) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 3288473609) (lf 954863185889493046) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458380) (lf 918834386253217846) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323589) (lf 1103500668712976446) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023607) (lf 7674611236765148987428) (lf 2023607) (lf 2023607))) (node (node (lf 118757994446996) (lf 1008922871206674443) (lf 118757994446996) (lf 118757994446996)) (node (lf 8855234388183685070992) (lf 8634031095177303195712) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531272257522401300) (lf 7453205256490795139080) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260711) (lf 1044946177512521798) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 8264961085922410414108) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 128650914381910) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 7231817308207136849932) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 1008892086491807772) (lf 15100813457) (lf 15100813457)) (node (lf 12819325087) (lf 134701181263908) (lf 12819325087) (lf 12819325087)) (node (lf 15504007363) (lf 6494019602851450667020) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 864783496492089384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 8265006130714777223212) (lf 97318121824421) (lf 97318121824421)) (node (lf 5973254153) (lf 1103475377931894816) (lf 5973254153) (lf 5973254153)) (node (lf 1974385) (lf 1044923084815204378) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 864793392096739386) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 1053942375477182518) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 1103496271471706186) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1035947767908483083) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1499191) (lf 105561170149440) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 7231916385199915925512) (lf 6510288983) (lf 6510288983)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3260783) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8486322021404397453352) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 1103496267042521096) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 7674737324360576057356) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385041) (lf 864785690750451723) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 1035922479141126188) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 972867687720615972) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 6272631663363885400096) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 981890280943468608) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 8043699252721969889338) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 6051162634893771505672) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162383) (lf 1044931881982099498) (lf 3162383) (lf 3162383))) (node (node (lf 87971467575444) (lf 9060679780) (lf 87971467575444) (lf 87971467575444)) (node (lf 1107986125593821334) (lf 1035940071327170636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825607806998102042) (lf 7674755336560062316552) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569275629700) (lf 8633941009990616088616) (lf 94569275629700) (lf 94569275629700)) (node (lf 6778560579) (lf 909804098797781004) (lf 6778560579) (lf 6778560579)) (node (lf 15638249640) (lf 7453367392674450538516) (lf 15638249640) (lf 15638249640))) (node (node (lf 1433735) (lf 1080958476085461003) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 7822284278442500816950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1103500667370799146) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 936836690805915680) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 105561169854475) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766697) (lf 1080966173204283450) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839151123) (lf 7305586267904576503816) (lf 5839151123) (lf 5839151123)) (node (lf 3440925) (lf 1044949475510583358) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 6715371533333206204444) (lf 10805829783) (lf 10805829783)) (node (lf 11585104751532957909018) (lf 116556286427220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913148743045081579550) (lf 7305577262904345001996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375437))) (node (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 6715398561535624495238) (lf 1080956277599633448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6912925767) (lf 1103469879702585366) (lf 6912925767) (lf 6912925767)) (node (lf 16175177963) (lf 1044926383081701398) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 8265096208204882935862) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 891820486613844036) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007707) (lf 7453277329477995986980) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 1008911876090413120) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 6125057697579801018376) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195179) (lf 972886378545872966) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225564) (lf 819740902141902876) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11732417495893935570974) (lf 1053962166686482522) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457250336) (lf 1044919785340747788) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 8043645193033766928412) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405487) (lf 1080983765390327898) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622460577) (lf 7453205258689818394636) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 85770967367708) (lf 1269899) (lf 1269899)) (node (lf 1384489) (lf 8264961094718503436332) (lf 1384489) (lf 1384489)) (node (lf 126457193447558) (lf 1103500666028621846) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 7674728322658879438870) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577765) (lf 1008906378532274230) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1103503967650562116) (lf 1695823) (lf 1695823)) (node (lf 16577716415) (lf 7674728330355460833316) (lf 16577716415) (lf 16577716415))) (node (node (lf 85232590957989897410068490) (lf 116557561659476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959840787) (lf 105561170034752) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 7674584199774221926408) (lf 52232775721031) (lf 52232775721031)) (node (lf 3440941) (lf 1044957173300052048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 1080949680529866780) (lf 2617548835) (lf 2617548835)) (node (lf 4362592305) (lf 1103463281693196296) (lf 4362592305) (lf 4362592305)) (node (lf 55531981545509) (lf 7969759128750899150860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293049477) (lf 92365687947275) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402121) (lf 8043699245025388494892) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 1103503965234642976) (lf 1663051) (lf 1663051)) (node (lf 132507057856721) (lf 7231889373497756303386) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 1035930175722176523) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1053942376416755766) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 127557308473424) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 7674728331454972461094) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 123152013983755) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307581975) (lf 954875276960628812) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 7305793433487435923464) (lf 8120901717) (lf 8120901717)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 7822257249148155150376) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1044953870201716748) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 954857684640038923) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1080958476622889004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 1103489671985922086) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 7453232291282698944544) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 105562176782400) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 91880723694654925561987088) (lf 102262635151418) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353681) (lf 7674476113383164837896) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326223) (lf 882798992835510314) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 126452897874022) (lf 2214846491) (lf 2214846491)) (node (lf 991287) (lf 1080976068808933452) (lf 991287) (lf 991287)) (node (lf 122060489244874) (lf 1044953869933281288) (lf 122060489244874) (lf 122060489244874)) (lf 3260743))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 954855485751328808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 127552745070604) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 1044953870738587668) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7600842271574581133446) (lf 837769595309211702) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8486367065097252634678) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1103496269726875696) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 7305658340891777351716) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563942551) (lf 1053954470104891403) (lf 14563942551) (lf 14563942551)) (node (lf 132503030833297) (lf 8486421113790339317824) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 5903651732698609958920) (lf 14698569875) (lf 14698569875)) (node (lf 3211553) (lf 891820485741428804) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 774704904525938716) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 123152013983830) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 1044916486805815308) (lf 15101321375) (lf 15101321375)) (lf 3539277)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 10805813393) (lf 8633941003393546321948) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372703) (lf 1080987063925211232) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976446263456) (lf 7305649320498383061004) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 24740957921293) (lf 85770967646236) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670247) (lf 7527109346167288709164) (lf 3288670247) (lf 3288670247)) (node (lf 5973270597) (lf 1103489671180615706) (lf 5973270597) (lf 5973270597)) (node (lf 62129856929839) (lf 1044943975268007958) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027071633) (lf 1053942377691824182) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907620) (lf 100063611895862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 1103496271203270726) (lf 7449747535) (lf 7449747535)) (node (lf 1818814) (lf 1044943976207532068) (lf 1818814) (lf 1818814))) (node (node (lf 120407060603027) (lf 126450683002891) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 1008911876358930496) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 774711502937882664) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 1103472077786349576) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 195719848296484) (lf 7453277316283856453644) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 6346382602072256233604) (lf 1080956278874701864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104984289417) (lf 918828890037256236) (lf 128104984289417) (lf 128104984289417)) (node (lf 58829979623499) (lf 1103486373316771876) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506990739664) (lf 7453277323980437848090) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 46731190509587) (lf 102262634921995) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 864793388808405050) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 127557845344344) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 123154362990688) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015642742935) (lf 954875279242330188) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1044942874816839688) (lf 1794139) (lf 1794139)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552483) (lf 837761897721184296) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 1103469879031496716) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 7231844334202947633172) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302673) (lf 1008900880973791243) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 8043618185729653817398) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 134705745018918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 7305793446681575456800) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238822162438) (lf 1035933474257109003) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 91882494649641645491159056) (lf 981886981401952314) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8855446076609906966672) (lf 7305577260705321746440) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3277079) (lf 1044953872214982698) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 128651921129578) (lf 2080595991) (lf 2080595991)) (node (lf 991297) (lf 116556286312532) (lf 991297) (lf 991297)) (node (lf 999919527894007962) (lf 5903624713299868942348) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424585))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 92367030501416) (lf 100616656707747) (lf 100616656707747)) (node (lf 954875284410613892) (lf 1103475377126588436) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307900137643) (lf 7674566193072293806102) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473613) (lf 864791193341919286) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 7822338321638029361206) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 134701986463792) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 1044926384021225508) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563844233) (lf 116557561380948) (lf 14563844233) (lf 14563844233)) (node (lf 132504104607889) (lf 8265096213702441074752) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531272257522516036) (lf 6272613635771236352008) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162407) (lf 1044949475913236548) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 102816283967642) (lf 128649974808662) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 1008892084881113116) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309471) (lf 1053968764695822438) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 1044925282898968588) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 819747500218302504) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 7822284272944942678060) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973270537) (lf 134705744920602) (lf 5973270537) (lf 5973270537)) (node (lf 13503521126143666798638) (lf 127553416052758) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1543675923) (lf 100064618807350) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8634085132875273601078) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 134705745281094) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 1044957170347261988) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 9329115222) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 417813) (lf 1035933474257403968) (lf 417813) (lf 417813)) (node (lf 53332287348821) (lf 7305676339897124077576) (lf 53332287348821) (lf 53332287348821)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3506539) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 819747496929968168) (lf 12013854883) (lf 12013854883)) (node (lf 12953567392) (lf 1103489669972656136) (lf 12953567392) (lf 12953567392)) (node (lf 13208400242012121219142) (lf 7674728317161321299980) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046286980775231620) (lf 819749693805658123) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044928033423917192) (lf 94566053756972) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291233317385855918090) (lf 1103496268921569316) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1085497268139327664) (lf 7674755346455666966554) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5704425477) (lf 105558888153095) (lf 5704425477) (lf 5704425477)) (node (lf 12819226791) (lf 8633941019886220738618) (lf 12819226791) (lf 12819226791)) (node (lf 7584096337) (lf 5460866824533992112136) (lf 7584096337) (lf 7584096337)) (node (lf 3260685) (lf 1044953871946547238) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 128649974808587) (lf 86322065875085) (lf 86322065875085)) (node (lf 855784546461073558) (lf 981896877006602316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844703002650) (lf 7969885227341442498568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 774711505958748292) (lf 8265006128515753967656) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15235375299) (lf 1103475376589717516) (lf 15235375299) (lf 15235375299)) (node (lf 16108036326) (lf 7674593213570546450452) (lf 16108036326) (lf 16108036326))) (node (node (lf 1433739) (lf 1035922479140667403) (lf 1433739) (lf 1433739)) (node (lf 129204361715875) (lf 8855274924974350483510) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058124478159274122) (lf 1103490771766001706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 1044943975939096608) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 1080969472745799744) (lf 12282159251) (lf 12282159251)) (node (lf 106114751783081) (lf 102262635266106) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 6051207670890045292552) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 7674737344151785357360) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 131949449314315) (lf 6375596055) (lf 6375596055)) (node (lf 34638576050203) (lf 8855446078252865290324) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 6493920523659648335884) (lf 53332690001951) (lf 53332690001951)) (lf 3260747))) (node (node (node (lf 11342585993) (lf 3539325) (lf 11342585993) (lf 11342585993)) (node (lf 127005875314855) (lf 92367030616104) (lf 127005875314855) (lf 127005875314855)) (node (lf 116561924366468) (lf 1103500665894404116) (lf 116561924366468) (lf 116561924366468)) (node (lf 129758144315562) (lf 7305649325995941199894) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 5435957257) (lf 100064618528822) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 8486421108292781178934) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 134705745215550) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781943) (lf 7969759141945038684196) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757323341960) (lf 1008922874092453972) (lf 118757323341960) (lf 118757323341960)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307530437) (lf 7674566185375712411656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309863) (lf 7969930297422576746566) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 819740900799725596) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576148527) (lf 131949449314390) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 7305604284502109274124) (lf 53332287299617) (lf 53332287299617)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 1035913683048103964) (lf 15101075617) (lf 15101075617)) (node (lf 12819292335) (lf 134703731400778) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 7231889365801174908940) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321394720901) (lf 864783491727163403) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 8486367059599694495788) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973352457) (lf 1103489671583268896) (lf 5973352457) (lf 5973352457)) (node (lf 62129856716849) (lf 6272631660065350516762) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 1080963973644058678) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 134705745313866) (lf 14027448519) (lf 14027448519)) (node (lf 3416479) (lf 1044931881713664038) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 1053962166686400523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3691405335) (lf 8634112159970596012096) (lf 3691405335) (lf 3691405335)) (node (lf 66526963769431) (lf 7305703361494888349704) (lf 66526963769431) (lf 66526963769431)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8855256902879259574312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 1044943974596919308) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 864785695783780396) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 94566053871660) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 134705745002532) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007715) (lf 7305649331493499338784) (lf 1007715) (lf 1007715))) (node (node (lf 10537312389) (lf 981890277923356683) (lf 10537312389) (lf 10537312389)) (node (lf 35737416605737) (lf 918836586618650682) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353743) (lf 6124949611188743929864) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211535) (lf 7305793452179133595690) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575436) (lf 8053882891) (lf 87971467575436) (lf 87971467575436)) (node (lf 1107989974220062870) (lf 112158239916108) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066955) (lf 1044946173351772168) (lf 122610245066955) (lf 122610245066955)) (lf 3522881))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 864783495485456424) (lf 1368103) (lf 1368103)) (node (lf 5704884293) (lf 1103496267310956556) (lf 5704884293) (lf 5704884293)) (node (lf 131957033582760) (lf 7674728321559367811092) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1695879) (lf 94566053412871) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 864791189785149494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 134705745051690) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1044953871543894048) (lf 1728691) (lf 1728691))) (node (node (lf 10805764245) (lf 105562445381696) (lf 10805764245) (lf 10805764245)) (node (lf 97318390276241) (lf 7822338327135587500096) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 7453160220494521352200) (lf 14698586323) (lf 14698586323)) (node (lf 3473693) (lf 1044953873557159998) (lf 3473693) (lf 3473693))) (node (node (lf 12819112095) (lf 6862945485923151052828) (lf 12819112095) (lf 12819112095)) (node (lf 11585104749883086422042) (lf 1035944470581657684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 7453151215494289850380) (lf 123710025195727) (lf 123710025195727)) (lf 3391821))) (node (node (node (lf 221195) (lf 819740903148535836) (lf 221195) (lf 221195)) (node (lf 8486285992611741450374) (lf 7084369473998944649260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 1103472078725873686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726093) (lf 7453250300183650320406) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577771) (lf 954863183272247350) (lf 130304007577771) (lf 130304007577771)) (node (lf 936861435992506508) (lf 1103492972534120516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007675) (lf 7969786163542802956324) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 1053958868151468043) (lf 50031738724379) (lf 50031738724379)) (node (lf 450611) (lf 105559827857472) (lf 450611) (lf 450611)) (node (lf 1098997070630109332) (lf 6493992579054663139336) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260715) (lf 127556637278278) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516225552) (lf 8633913981795782049820) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11732417495893935505438) (lf 1080983764853358682) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401054597152) (lf 693631315811188748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 8265006121918684200988) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 123153356193888) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958062288) (lf 7674566187574735667212) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1400971) (lf 85771235803164) (lf 1400971) (lf 1400971)) (node (lf 26940786663461) (lf 819749696892747820) (lf 26940786663461) (lf 26940786663461)) (node (lf 126457663250566) (lf 134705744887830) (lf 126457663250566) (lf 126457663250566)) (node (lf 1080994218401956012) (lf 1044942875756363798) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11879456905) (lf 1035927976698888203) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 100062269718582) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 134705745264708) (lf 5436465227) (lf 5436465227)) (node (lf 2015454) (lf 1044942876695887908) (lf 2015454) (lf 2015454))) (node (node (lf 102815008792731) (lf 123154362794070) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 981890278594658368) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1044925282630533128) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 127557308366928) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 6715389554328785485864) (lf 2885984291) (lf 2885984291)) (node (lf 4362592289) (lf 1103464381204840456) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542276) (lf 8191120057635816423436) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112710479093893) (lf 1035920282600914984) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318121808009) (lf 918828888695078956) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 134705744969760) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057856689) (lf 7305676349792728727578) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 1053944574500093963) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 1080963974181027894) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 134704133947472) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 1044942876830105638) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1035951066443415563) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841255) (lf 8265096220299510841420) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 7453367386077380771848) (lf 8120967257) (lf 8120967257)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 6778331173) (lf 8264979106917989695528) (lf 6778331173) (lf 6778331173)) (node (lf 13624713411) (lf 666609718919331852) (lf 13624713411) (lf 13624713411)) (node (lf 1108013067185963206) (lf 7674521155976508391444) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 81605370723245044590002182) (lf 954857688331354156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 7084387493895012302902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 1103490771497566246) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 7674593220167616217120) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 105559827677195) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191848) (lf 8265123232001670463546) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898670284) (lf 1044912088490803208) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3162391) (lf 1044943976610185258) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 126451891093515) (lf 2214846487) (lf 2214846487)) (node (lf 8120705079) (lf 1008922871206690900) (lf 8120705079) (lf 8120705079)) (node (lf 122060489244826) (lf 127552476528648) (lf 122060489244826) (lf 122060489244826)) (lf 3293511))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 8265096200508301541416) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747289283) (lf 134699570544652) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355992209000575549514) (lf 6272586621870053474326) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 8633941017687197483062) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920055308) (lf 1103500667773452336) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147479) (lf 7453232293481722200100) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860617) (lf 112158239719435) (lf 14563860617) (lf 14563860617)) (node (lf 106114751733905) (lf 8633995066380284166208) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 7674539163777948139528) (lf 1744981) (lf 1744981)) (node (lf 3244321) (lf 7674755369545411149892) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 774704905868115996) (lf 12819095703) (lf 12819095703)) (node (lf 104466155454634) (lf 1080987063388209238) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967070927) (lf 666609718046916620) (lf 14967070927) (lf 14967070927)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 864776898415689756) (lf 12953329821) (lf 12953329821)) (node (lf 12953575607) (lf 126451891093604) (lf 12953575607) (lf 12953575607)) (node (lf 123709555343520) (lf 7453223273088327909388) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 42333143965709) (lf 85769960259595) (lf 42333143965709) (lf 42333143965709)) (node (lf 26940786663433) (lf 8043618180232095678508) (lf 26940786663433) (lf 26940786663433)) (node (lf 4765294601) (lf 1103490770692259866) (lf 4765294601) (lf 4765294601)) (node (lf 62129856897071) (lf 1044949472826228758) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907596) (lf 981884781036519478) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 936857582399258694) (lf 5302214727) (lf 5302214727)) (node (lf 16510599358) (lf 7674755351953225105444) (lf 16510599358) (lf 16510599358))) (node (node (lf 120409073885339) (lf 128649974693899) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 8634085138372831739968) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 7453232278088559411208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 7084369471799921393704) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 1103473177297993736) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 7969786150348663422988) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 92368037412904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792726454291169416) (lf 8265096202707324796972) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829979607107) (lf 1103489671851704356) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506990739632) (lf 1044942876024799258) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5704425491) (lf 102263910498362) (lf 5704425491) (lf 5704425491)) (node (lf 12819243183) (lf 8043645209526441345082) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 134704670818392) (lf 6510223437) (lf 6510223437)) (node (lf 3178765) (lf 1044943976341749798) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305586188) (lf 123153356161035) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 135802505322663) (lf 1008918473160179788) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 882780301137838088) (lf 52232909840411) (lf 52232909840411)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 7527136365566029725736) (lf 95119098552453) (lf 95119098552453)) (node (lf 14161600707) (lf 1103472078054785036) (lf 14161600707) (lf 14161600707)) (node (lf 1108013067185733798) (lf 7305631310497920057364) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1433745) (lf 94567060504620) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 8264979114614571089974) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 127554489901094) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007251) (lf 7674728328156437577760) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 1053947874981527616) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97318524526761) (lf 1008908577824047162) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 7674512142180183867400) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293463) (lf 7305793455477668479024) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 128650914381835) (lf 4228112411) (lf 4228112411)) (node (lf 991273) (lf 981901273710936148) (lf 991273) (lf 991273)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (lf 3490121))) (node (node (node (lf 2751602697) (lf 3441021) (lf 2751602697) (lf 2751602697)) (node (lf 127004935774371) (lf 8486484150990983086120) (lf 127004935774371) (lf 127004935774371)) (node (lf 112163408068740) (lf 1103489670777962516) (lf 112163408068740) (lf 112163408068740)) (node (lf 129207851638955) (lf 6125057705276382412822) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 918834388870463542) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 918834385313693750) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871749) (lf 1103489673596534846) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 7231889378995314442276) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942537) (lf 981901273039798283) (lf 14563942537) (lf 14563942537)) (node (lf 7084346957107568115856) (lf 954868680830386240) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531272257522515988) (lf 7231844327605877866504) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211559) (lf 1044953873959813188) (lf 3211559) (lf 3211559))) (node (node (lf 53328528793629) (lf 819740899860201500) (lf 53328528793629) (lf 53328528793629)) (node (lf 855786745484361882) (lf 8053882966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 6125012663782550487052) (lf 53332690018385) (lf 53332690018385)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 85769960734748) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325111) (lf 1080990362460094566) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 6272640659568023879692) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 819747500486737960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 864785692227010604) (lf 2751766537) (lf 2751766537)) (node (lf 5973352517) (lf 1103472079396962336) (lf 5973352517) (lf 5973352517)) (node (lf 13503521126143398363182) (lf 7231844337501482516506) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 100063611633675) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1008906380142968886) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 127556637384774) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 7231889380094826070054) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 119855827943514) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 303125) (lf 1053947873035321408) (lf 303125) (lf 303125)) (node (lf 5973401685) (lf 7453250292487068925960) (lf 5973401685) (lf 5973401685)) (lf 3375413))) (node (node (node (lf 872488965) (lf 3539307) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8264961092519480180776) (lf 15235080355) (lf 15235080355)) (node (lf 106115624206496) (lf 1103490769484300296) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400238163494748198) (lf 1044942875085275148) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 139275) (lf 819749699509993516) (lf 139275) (lf 139275)) (node (lf 1044931881915957384) (lf 981879284820557868) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99740291233317385788735498) (lf 936838890701586468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007735) (lf 909811794506760218) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 105562176667712) (lf 10537312403) (lf 10537312403)) (node (lf 855780697969082534) (lf 864793391090106426) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 101553901350691461298487312) (lf 5534653800828964536328) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 127554489794598) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 131950455947364) (lf 88521223348365) (lf 88521223348365)) (node (lf 1107989974220161190) (lf 1008918473428697164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696389844702937114) (lf 1044943974328483848) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3309887))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 92370051022980) (lf 864783494143279144) (lf 92370051022980) (lf 92370051022980)) (node (lf 8338874188302428700867) (lf 1103489670241091596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957033582760) (lf 7453250299084138692628) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1695883) (lf 1053936877918584843) (lf 1695883) (lf 1695883)) (node (lf 129205167055019) (lf 837769594302578742) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 909820591472197674) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 891800694532128800) (lf 2023603) (lf 2023603))) (node (node (lf 12282224791) (lf 105561169854471) (lf 12282224791) (lf 12282224791)) (node (lf 132503030849705) (lf 1035930176930496570) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 1044943977012838448) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 131950724448368) (lf 6375858207) (lf 6375858207)) (node (lf 32439015923739) (lf 1008922872817385556) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 7010429357724455305228) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293515))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875298467) (lf 1035920281325846568) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 134705744871444) (lf 1630279) (lf 1630279)) (node (lf 1062978719843958954) (lf 7674584207470803320854) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288604689) (lf 100064886964278) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 918834387595395126) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 134702925987902) (lf 130306155323533) (lf 130306155323533)) (node (lf 206716307161176) (lf 8191120070829955956772) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118757994446984) (lf 116557293060180) (lf 118757994446984) (lf 118757994446984)) (node (lf 8855301943827497287824) (lf 954868682172563520) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 117112149942421) (lf 1044923083607244808) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326247) (lf 1044949476047454278) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 8633895967397272535068) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96111964126363120197550110) (lf 8634085152666482901082) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 7453178237092054122508) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 85769960849436) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292319) (lf 134704670924888) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 7305676342096147333132) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293082253) (lf 864783496760524840) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402149) (lf 864785694508711980) (lf 128104447402149) (lf 128104447402149)) (node (lf 1477229061658427460) (lf 1103490771094913056) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 202317723713616) (lf 7453223280784909303834) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403111059) (lf 954865381221548043) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 100063612010550) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1103500669920936016) (lf 14966989007) (lf 14966989007)) (node (lf 3482023) (lf 7453340380972290916390) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 119855828107354) (lf 1286173) (lf 1286173)) (node (lf 4228309031) (lf 1035933475465379904) (lf 4228309031) (lf 4228309031)) (node (lf 8120901719) (lf 7453277314084833198088) (lf 8120901719) (lf 8120901719)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 819747499211669544) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 1103503963624030216) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 7674755338759085572108) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 253963) (lf 918828887084204043) (lf 253963) (lf 253963)) (node (lf 32438613270563) (lf 8634112148975479734316) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410282221763) (lf 127554355683364) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 7453223284083444187168) (lf 1007699) (lf 1007699))) (node (node (lf 14295474325) (lf 1008911876090232839) (lf 14295474325) (lf 14295474325)) (node (lf 62125695672361) (lf 8043735281518988918842) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 6272523563778688778248) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244303) (lf 7453367404769078444074) (lf 3244303) (lf 3244303))) (node (node (lf 86321998758028) (lf 9329115236) (lf 86321998758028) (lf 86321998758028)) (node (lf 9076653868811560468630) (lf 8634112166567665778764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 7969930263337716285448) (lf 122610245066907) (lf 122610245066907)) (lf 3547567))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 7822338313941447966760) (lf 56628540153895) (lf 56628540153895)) (node (lf 6778626117) (lf 936825696562053132) (lf 6778626117) (lf 6778626117)) (node (lf 16108036264) (lf 7674737328758622568468) (lf 16108036264) (lf 16108036264))) (node (node (lf 1433759) (lf 94567060668460) (lf 1433759) (lf 1433759)) (node (lf 8633913991695816810634) (lf 8043645207327418089526) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 134701583810602) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 6494001601647080685604) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659209) (lf 112156897542155) (lf 10134659209) (lf 10134659209)) (node (lf 132503030833321) (lf 918839882871832640) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 3490077) (lf 7674737355146901635140) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 756690505076899868) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124557991190806554) (lf 1053958869091172436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321435) (lf 7674512144379207122956) (lf 15101321435) (lf 15101321435)) (lf 3440973))) (node (node (node (lf 352267) (lf 819740903416971292) (lf 352267) (lf 352267)) (node (lf 8486322021408760414342) (lf 7822239236948668891180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486173379) (lf 1103489670912180246) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906726061) (lf 7674611229068567592982) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 1008906381418037302) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 8634031089679745056822) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 1103496271069052996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3113082) (lf 1044931881579446308) (lf 3113082) (lf 3113082))) (node (node (lf 50031738740763) (lf 116556286296071) (lf 50031738740763) (lf 50031738740763)) (node (lf 483379) (lf 1035933474257289280) (lf 483379) (lf 483379)) (node (lf 9002984002601856041108) (lf 7231862342004387381256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309867) (lf 1044949476315889738) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516209168) (lf 837755300651417628) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 11732417495893667069982) (lf 119854821310554) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179345) (lf 6272613637970259607564) (lf 123710025179345) (lf 123710025179345)) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3211615) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 864776897073512476) (lf 15100813471) (lf 15100813471)) (node (lf 12953575611) (lf 1035951067651424352) (lf 12953575611) (lf 12953575611)) (node (lf 123709958062240) (lf 6125057699778824273932) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1663115) (lf 1053928081825431563) (lf 1663115) (lf 1663115)) (node (lf 2751782949) (lf 8855256905078282829868) (lf 2751782949) (lf 2751782949)) (node (lf 1035941177349128326) (lf 1103469879971020826) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 7674737329858134196246) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 1035927979182309430) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 1035927976699150390) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 127556503167044) (lf 5436465223) (lf 5436465223)) (node (lf 2015422) (lf 7674737337554715590692) (lf 2015422) (lf 2015422))) (node (node (lf 120407194837147) (lf 123154631229526) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 8634058116775067467840) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506477) (lf 1044957173836922968) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 7084324435803647606824) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1103466580228128776) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542244) (lf 1044928581433901068) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112711552835717) (lf 1053934681110429736) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104984289445) (lf 8486421102795223040044) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829174317131) (lf 1103473179177041956) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057660081) (lf 7453250302382673575962) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 1053944576715079738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 7527136375461634375738) (lf 7449600047) (lf 7449600047)) (node (lf 6510223439) (lf 1103503968992739416) (lf 6510223439) (lf 6510223439)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 1053965465221333003) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015642841239) (lf 8634031101774372962380) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 7674728314962298044424) (lf 15101272277) (lf 15101272277)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 6778363941) (lf 837761896379007016) (lf 6778363941) (lf 6778363941)) (node (lf 14161584323) (lf 1103466580496564236) (lf 14161584323) (lf 14161584323)) (node (lf 1108013067185963174) (lf 7231817312605183361044) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1187979) (lf 94567328825388) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 7822257256844736544822) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314800843) (lf 1103496269055787046) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651140118577370775602) (lf 747685506456010784) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10256632915856606773254) (lf 105562445217856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91882494582086001678942224) (lf 981886980059775034) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322190992) (lf 630578722004631560) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211543) (lf 7674755355251759988778) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 126453166309478) (lf 4228128799) (lf 4228128799)) (node (lf 8120623145) (lf 116554944135252) (lf 8120623145) (lf 8120623145)) (node (lf 122060489179290) (lf 5534689831825006821388) (lf 122060489179290) (lf 122060489179290)) (lf 3342663))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 954855486690852904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 1103469879568367636) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355992209000575549482) (lf 7305604289999667413014) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1140957193) (lf 864791193073483830) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8855301946572114755638) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 134705745100848) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 7674593222366639472676) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747849) (lf 112159515148364) (lf 10805747849) (lf 10805747849)) (node (lf 132504104607913) (lf 918839885153534016) (lf 132504104607913) (lf 132504104607913)) (node (lf 46734814781461) (lf 6051252706886319079432) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277089) (lf 1044946177378304068) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 6863008536317934354460) (lf 14966579351) (lf 14966579351)) (node (lf 104466155454618) (lf 123153356161110) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070879) (lf 5682272791614206427148) (lf 14967070879) (lf 14967070879)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 15100813469) (lf 918820093944234012) (lf 15100813469) (lf 15100813469)) (node (lf 12953575599) (lf 128650914381924) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 7674584201973245181964) (lf 1859683) (lf 1859683))) (node (node (lf 42334217707533) (lf 85771236081692) (lf 42334217707533) (lf 42334217707533)) (node (lf 2751782921) (lf 837764096744439852) (lf 2751782921) (lf 2751782921)) (node (lf 5973352519) (lf 909811795379175450) (lf 5973352519) (lf 5973352519)) (node (lf 13503521126143666995278) (lf 936831193247776790) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7674638256168252833928) (lf 1080963975456096310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062944631225090188) (lf 981884782378696758) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 1103500669249847366) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 1044949473765752868) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 9060679766) (lf 120409073901723) (lf 120409073901723)) (node (lf 837769598262853778) (lf 8855446067257749012544) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 7674593206973476683784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244337))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 7527091329569755938856) (lf 15235063971) (lf 15235063971)) (node (lf 106115624206496) (lf 1103475376321282056) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365607) (lf 1044931879968833548) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7527046280383705464964) (lf 92367030124555) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881915957412) (lf 954857687056285740) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99739700883462732043010058) (lf 1103490771363348516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506990543024) (lf 7453376403172240179226) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 46731190509573) (lf 954868683179196480) (lf 46731190509573) (lf 46731190509573)) (node (lf 11745452199) (lf 8265006138411358617658) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 134705745477726) (lf 7583965261) (lf 7583965261)) (node (lf 3195149) (lf 1044946175365038118) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 123154631426144) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505322647) (lf 112156897624140) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 7453376393276635529224) (lf 50033349713947) (lf 50033349713947)) (lf 3162431))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 774711505958748292) (lf 7822284270745919422504) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15235342531) (lf 738667312957390860) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 7453223277486374420500) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695889) (lf 94564711235595) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 837769592960401462) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 134701315375142) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007219) (lf 1044942876427452448) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 1053947873035026443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 1008908579166224442) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 5682272789415183171592) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326231) (lf 7674728336952530599984) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 128652189565034) (lf 6375596059) (lf 6375596059)) (node (lf 1405189058732671016) (lf 981901275053113428) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 981877085797302312) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561454579844) (lf 1103490770289606676) (lf 116561454579844) (lf 116561454579844)) (node (lf 129758144512202) (lf 7010501420816051503126) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 2214731785) (lf 954863185621057590) (lf 2214731785) (lf 2214731785)) (node (lf 11068262641749675245580) (lf 8265060179407863906358) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 1103490773108179006) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 7453250307880231714852) (lf 2023655) (lf 2023655))) (node (node (lf 87970997764232) (lf 1008922873824018516) (lf 87970997764232) (lf 87970997764232)) (node (lf 8855301943827497320616) (lf 8486457142587358347328) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531270608053633044) (lf 7305631303900850290696) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227943) (lf 127556503060548) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293663) (lf 8043600157037493141532) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 126451891093590) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 981870488727535644) (lf 12953329809) (lf 12953329809)) (node (lf 12819325103) (lf 1080992561483350122) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 7453232280287582666764) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 837761898996252712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 8043645201829859950636) (lf 3288670217) (lf 3288670217)) (node (lf 5436383241) (lf 1103473178908606496) (lf 5436383241) (lf 5436383241)) (node (lf 13503516619794991923246) (lf 7305631313796454940698) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 100064887242806) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 1035927976699265078) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 134703462858822) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 1044928583178731558) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 119853479051275) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 169328146415636) (lf 1080969471202197568) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426882133) (lf 1044928581165465608) (lf 66526426882133) (lf 66526426882133)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 819747497869492264) (lf 12013887651) (lf 12013887651)) (node (lf 12953452704) (lf 1103492968507588616) (lf 12953452704) (lf 12953452704)) (node (lf 128108608643271) (lf 7453376395475658784780) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 253969) (lf 837764092583575563) (lf 253969) (lf 253969)) (node (lf 1044931881915941000) (lf 1008900882584829996) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 113813212455107) (lf 1103500666968145956) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 1044953871141240858) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 105562445103168) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 7822338323837052616762) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 5903588682303826657288) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326221) (lf 7969786166841337839658) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 131948912345099) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1107989974220161174) (lf 1008918474770874444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696388194831515674) (lf 891787500392595464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 8486367057400671240232) (lf 94569074278532) (lf 94569074278532)) (node (lf 1613893) (lf 1103490769752735756) (lf 1613893) (lf 1613893)) (node (lf 131957033582760) (lf 7305793440084505690132) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1302663) (lf 1053936880133685292) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 7527136373262611120182) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1103496269324222506) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 1044949473497317408) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 105562176946240) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 1053944575440011322) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 7231799291609604079624) (lf 6107619411) (lf 6107619411)) (node (lf 3375389) (lf 1044943977952362558) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 6346436651858344083484) (lf 10805829787) (lf 10805829787)) (node (lf 11585104751532957909034) (lf 1035944469373681748) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913153249393488019486) (lf 7231790286609372577804) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342667))) (node (node (node (lf 1138699) (lf 100064886702087) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 1053934679835361320) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912860231) (lf 127553281941524) (lf 6912860231) (lf 6912860231)) (node (lf 129207784521898) (lf 7674593214670058078230) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436088337) (lf 981884783385329718) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 954863182332723254) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1103490773510832196) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007723) (lf 1044928583044513828) (lf 1007723) (lf 1007723))) (node (node (lf 118757994430600) (lf 116554944118795) (lf 118757994430600) (lf 118757994430600)) (node (lf 8855301943827363070096) (lf 981890277923536960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 119311307415701) (lf 720650714552205320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 1044953874094030918) (lf 3162411) (lf 3162411))) (node (node (lf 10625756950164884652048) (lf 8855256896282189807644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732417495893935570990) (lf 1008926171352268890) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1585320401457315872) (lf 7674539165976971395084) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 1035913684256079900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084410014100092207262) (lf 16443572347) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 7453250294686092181516) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479126669) (lf 954855489039663144) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 7822338316140471222316) (lf 97318121824393) (lf 97318121824393)) (node (lf 1477229061658427400) (lf 1103496268653133856) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 202317723713584) (lf 7453232287984164061210) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013723795) (lf 102261292744715) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1035927977907241014) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1103503968455868496) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 1044939578295173158) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 119854821228555) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309015) (lf 1053947873974894656) (lf 4228309015) (lf 4228309015)) (node (lf 6510288981) (lf 7674638242969750470664) (lf 6510288981) (lf 6510288981)) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 6778298403) (lf 7084387486198430908456) (lf 6778298403) (lf 6778298403)) (node (lf 5033746499) (lf 134705744773128) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 1044946173620207628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385055) (lf 918828891312324652) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 1035922480349102124) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 134701181157412) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007667) (lf 7674584212968361459744) (lf 1007667) (lf 1007667))) (node (node (lf 14295408773) (lf 1008911878707740736) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446957) (lf 8634031091878768312378) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 7231754255613330292744) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 7674728333653995716650) (lf 3260687) (lf 3260687))) (node (node (lf 87971467526284) (lf 1053968763756265483) (lf 87971467526284) (lf 87971467526284)) (node (lf 532535) (lf 1035940072535146572) (lf 532535) (lf 532535)) (node (lf 122610245001371) (lf 1044949471886704648) (lf 122610245001371) (lf 122610245001371)) (lf 3211591))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 918826689671823400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6778691653) (lf 1103500665357533196) (lf 6778691653) (lf 6778691653)) (node (lf 1925227) (lf 7674755343157132083220) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 94566053412875) (lf 1695903) (lf 1695903)) (node (lf 8633913990596238000266) (lf 8265006136212335362102) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 1103489672657010736) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007253) (lf 7010510435711887654948) (lf 2007253) (lf 2007253))) (node (node (lf 14563860629) (lf 112159514984524) (lf 14563860629) (lf 14563860629)) (node (lf 106114751766673) (lf 8043699256020504772672) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1044917586049024008) (lf 14295916691) (lf 14295916691)) (node (lf 3522845) (lf 7969885260326791331908) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 756690506016423964) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 1080980466855444564) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195679) (lf 7969660049559096819724) (lf 123710025195679) (lf 123710025195679)) (lf 3457357))) (node (node (node (lf 614411) (lf 864776899422322716) (lf 614411) (lf 614411)) (node (lf 8486322024707362447494) (lf 819749695953223724) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 113263053914246) (lf 1103490770423824406) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177933) (lf 1044939577221431318) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 100062269456395) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125901) (lf 954863184614424630) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 1103500669115629636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007277) (lf 7453340379872779288612) (lf 2007277) (lf 2007277))) (node (node (lf 85231410240267290920763402) (lf 116557293224020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959873587) (lf 1053947873035206720) (lf 3959873587) (lf 3959873587)) (node (lf 1098995421161226388) (lf 7305649318299359805448) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326251) (lf 127556905713738) (lf 3326251) (lf 3326251))) (node (node (lf 10805829789) (lf 7527136358968959959068) (lf 10805829789) (lf 10805829789)) (node (lf 11732412989545260630046) (lf 1035947769116541018) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025179297) (lf 7231844329804901122060) (lf 123710025179297) (lf 123710025179297)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p40237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38a883c5531f5d4266086905b8a3a038a3a4d09901311cf615580748caf1aa432b473980b6031402d87390e7a218c42a87230e92416c037510581c603fc08481bea19b019c86647e58fca07ea881c43f21dd41e683c80c4a09f0c748275101821a43fa3dfc7bf0fa321943e850ff810a0ca407144cf810e133a87ec36301c541ee062907b0291134e04384d2a1f7019c19580e2a1f3086c21a50f5839a01ec87a50f787461dca87ac115074642b2879c03501311d0e3a180c4a1e305541db50ef8cc212d2876c2e5068543ae39c80c4a0a34144130484d90d6213436350e981e21dca873c05b051200e403750e58e4e1e3a871c4270695417e0e080cb01ba1a541fe869908420dd23b9c05b2116202c3b9825f001a001482f508b80b61cac3a6908aa0f341e413247b390761eca870c6a906e14186062906103f5437e171836ca0d3004c06290690e211df6405877ca1bb08ac18647c78f6e1f1a84cd0990189093e115824e8e771cec06250db81fe0db286cd0af03e9435e3938730a1ab04540a342c187a60b02869c5570b9e16ca423c067108d434603e82c08f4b21ac3d250cf80b603bc0e281f5028e1f9683f87648e6f1f943db8736a19b18fc24250cb82622dc2850c08101fe0c0485050c9841a06e2863c21b0c191c6638c87e4a18b07ac21950c3865609e238fc71f0fdd211e19588469fdb153c2fb47fd90d61ff242dc85d10b51d063a080c48fd321ac3f447778eee3fb41a150c184de0ed285fc273076942f629e86aea17708340df507781fa41da85cc37d0f470f64390c7210f45425607d9094a08f032c0689046a16f218c3bb50b583d2038a859c2270c62099a858c8550edd42be3b2872790aa1c9a837c05f051a41ba856c05d018a41ec0a750ab8f160d2a854c8750f45429e3bc878d068d1cbe432872ea097412c1a34faf8d8e1bf47d7884aa14b189c82cc6c720b22062851cfdf0c4d21b643686fca143013c055509f90ca1de283cd0790edd427610a8436a11b017c846509b88ba3f8284cc73910c61cb284bc0eb05d60d1a84ac081008a02aa849c045008e06f238cc0c50e321d0a848c73d01891f0642a87c0a11f1dcc40587c4a11b089c1304793887e161c23d471380ba1e4a387c05d01e20a5c06287390e7a1c3c38987230e92422e0378003028d42260248fcca10f1cbc3c6c8650f19421604390838a32038a840d07b01891e4e3c980c4a0ff21543a4507d81ea10a4826507b8e9241e642a873c8f271cfc7f281468e2f1c5c3c95077810206d4823474590c61d1283ac05d007203bc824c06f018a4124391475590761d52839c20d086d416e14182790732051a3b5d05b0ed541c60e58146a0df00dc037506d88520d0a835c8630ed51d4e4328752a0d3219439d50678ed6218c3b0506583ea418e0629061a0921d820cbc083032d1d2e3a5883b0ee1417e0a3806f20bb1d1482dc8630e45416643a884a84b3021412c4fdb810e3f6a82bc05d028d415638b8772a0a703dc0fa50518ee6031438b874084b30cc416e425184a2006c12c419b8106066a827c22704bd066e08e819aa09b0d0c825c0c50f1641264318738a08f0134055504580ce0ccc423c22904f11c7638e8846a087012c7df50418106066a81fc5230c0940f610d8436a07716942998ffca07308cc11a86dc8e3f1c7c43050378dbe1c0281ac09f0a0140ce37186f4a06305ec0d3502f8dea40b638d88588f2f21ac3cb47218e42219e43386fca057409c2fa50218dd211e42c448698dfa17e48108868a05317dc813c80f0e371c6c43486fca04b1fac2b650238bea1fa4810c86b101d1e6609e81b8845f1bf41178798a03f166423c8f78909f213c363501d8a821aba80dc7590fd721743f55019821610da80bc7e70ff721d43fd50158b661b1c3ff885d109d404e2c487e70fe721d43f9501187ce0fa41c582daa01f21743cc500d86d60d5c071500b805600b43105009813e084c0dd50078422027c0dd50058d961c02801c33105b1400619782da9fff19ec26084f89ffb1bd42fa854f90b6217440845458a8a033c2a74ffb8b2a3fe62a9856a9fef0f9c1f5808504560cc416d4ff5880e0f9a7e3c44b1f8d3fce043851f0896134a7f8c3471fdf1dac7f6c8630f153fae29181e70bd11ebe43187ae9fd3123c6da4fe78f863f9641d874a9fc7120431dc6370c761b727f0c62b1fbf1bf440e822f90ba21b2116c22d045e1b727eec0690a3e11fa7edc52109a53f660ee85e89faf032406b821e9fab18047e9c51d0a993f4606e821e9f9f018c08282a500e93f3603182a900e93f2e08483729f931bbc3294fc7810e147c2654fbd810e11147de4fc58a363f0e034844309013f0628d854c9f7f018c08380749f7b139c28c84ca9f77146c23f4fb98d063ede36687009f6b1be42558fb38b623ec637e87fb1f5f21d44334fad84620b627d5c859103721ac40d4fa985da3e9e37e8785109221ba7d2c6830e013e8e36d86d304e60ee27d0c6f9095616da5f2c11b024a06e25e9c12503292f265e48bd30b2e2f925e4c59b0b422f227cfc55d0abe00c27cec33f0d410fc637d837f07e20f5a7cdc231065e0a027ccc6f90b9e155c2d84f978b3214b47c44f958b3a16945bc4f938b3a16945814f91946a166c5194f8f970616645c84f8d867e0bb27c5c52f0a662eda7c4c4790939) (ReplayFast.packedGroup 6 0x91c17951d780fe01f48e151d380fe01e441988310fc2474c33d89bf0dee21428eac3590861474e4b091d18a6213828e7c70307cd473603d8079239707cc0d451c98b9e434c3fe880f218b43142fb4905938a1bc41e18904a38f14742a180e2a38b01fc03e8679136226fc8e1c6130cd1470633e8700a37f15542db475b8fbe1d6a3e2c05f0f8a1f0482a9091001209828dec07f0a22205a8ddc08101fa038a8dcd00701c602040dd51b79056212a8a9c1f522a602528dac05101590ffe1e983fea367133c26984450a0146c60ee810b20b546be02e85870f263f9c0a751ad8632109c1fa51ab8c2e19ba8d4c319084e1d043da83f49c8339043188e36a34f011405651a58d0613fa8d1c5bd17a5438615390e0a3430e7c82b5187820a012c8c3519f884e071c86c519d83a20e8c82b519b8232075c0d78192a333064c0cb81250b85429e1728225214d465e35282b2a24b187c89251958c421b728c9c32d06e546463788704889f113c22686dca31f13c4380518d851e413a8c5c51b090d462641b87ff0b61461e1558074a30b109486c51838446439c3b5825e9cab0e5472a518186fe1e8a8bfceb50c623aba8bec523090d08be1178396a2f701940f280e2a2f30c041285177872a0bd28bac67b0ce945ce1d09056a2e3005c03a516f8cf219ca8b6c7b507f945ae1418074a22b019488a51698d4e1c028b3c0e10a8d45960f4841ea2c70c1438051618d020c3a202c40501c5457e19681e92131457630b8674a2b719fc3805159822e05628abc05708d5455601b806ea2a71cbc3b15151809201d28a7c72107ad45362919134a2970ebc1d386dca293148c2425147874241c43a58264a28b19e433a5143a15e07da8a0c52308fd44fe1d09070a27b0df41eb513b8292004e7f28012a273146c2a351378d461c0289ac44308fd44ce017846ca263161c0a7512f845a095a896c76b209d44ae3dd86fca14f0c5485382c2a2530e84890d04f0e9641c23a8c7f90d8d1cce07d807482ff04540e187310e5a1ccc83f87510ece415c0bf81f507320f44210841ea213040427980aea207110c23750f58cfa0c323bbc07d05ca08943bb50f38892111c36e50ef860e1c02875c06f20ba41c2871c0af216713dc38050798ece07d283ad0550e5601ba82fc10b0a8d0eee3f0885287670ecc36a83ba8e73019c39c50518a2e417a3bbc3150eed3fa600e91208e9301e43a44fe380be41427c7c05f20f121d60348fe290e7071483a42c180fa0b02438c31921c521be03f90ee90d701fc88148658a2e1762431c32321e9217603090b28f27143c3c9484f9f2a3e3a0a3c1c5028d1cfe031873e8e7b01a439e484980d2442241fc07921e520f624d8fe880df016c03746698dee19a2333c6f70ccd199637b86648b731be42dc45b58df216d22d8c6f90b6105fe03d817e84bf017c12f409980f20262161c07d0585060603d8180830701ec0c1409580f20252258c07f096111ee030847a84c7017c131426780be099a130c05f04c1099602f8264829f01740a7414980ba05220a5c05d0295053602e814c895f01fc25744b380fe12ca04bc079012d20ee29884de858b01f416244b580fe12d21ebc6fb07ad16de37c85b68b671be42d943dd8df60f721edc6fb07b50f6637d83d8906f2174427482990ba20a23fbc85d0fed1f2e42e87ca903b217440e47db90d61f6a40bc86321d51f3e43188368f7b218c3e747bb8f7a1eea3d6c7bd0f591e7e3de879e8f131ef43c4475f8f7a1d7a40ac8171029200e40b88028ff3205c3fc47ef902e1fba3f0c8170fc11f3640b87cc8ebb205c3ae4831909220c2415c84910551f7e42487de903f212440f471590ea1c52416c8751059209643a88248f6f1edc41f480b901620f2404c83b10111e8641d87a08ecf20ec3b3471190ca1c4237ec8730df9214e43886fc90a321bc37e46c790a61b1a425c8510d8d1c5642586c680271c5400947118e22004a86cc0ef00b64362827c05f209d41c608a805d20e1433628d90cca187019c86150d38df2434a800c0852001400e04290029f9b015c7e64fbb80d23eea7e0c1071f813f560858fd48997021c26540b3810202ca057c081015d09e60338278899b021c26644d1810e1342140c067050109f6033827c84f7019c13d427f80ce09fa170c08505c10b6604282d885b7021416d42dd810a0b727d6c0851f590b7e04282de8af71b7c2bd415980ca0562056c081015902ae04080aa8163020405845818dbe16022bec6df0af915e636f85788aff1b7c2bf4bd381062f4a0cac0830329064e04181928333020c0cc448380d2120a242c069090911fe034847e9fbb112c7ee5127820e42227cdc0671f351dde3bb82c2a1b3436403751258c3a00c2837c67b0e011e1642487848f1b03c483747798f1a1de2891c68309f143560e6805f07464352890c02f04ad120600f802d0901447e301854c890f01a424350e9851a43a23dac80b0f6921560e587b187421dca3b7c76f10aa1ec23ebc7b70fad1d464318750828f044c0a3511d8106078c84c511b805a0064237407580c601d288cc11900613f3e0248fcea22f0df47d74a97956a0f2c54b511583b2038a889c02f08e144461148252a21f1aa4082829f065610cc1ba45af8b5e3eba886c5230c9d442e2f581fa8e7f194403a40c58e7e0312884c10d0a36)) (q (ReplayFast.packedGroup 6 0x117c7a18f3b0c623c52048c8b1130623840148017010a009c4de846f012123f600988e102564a9447e4e33903a1e9a6f3c2431169242e1bf82bf229e0e7c73e48fd92ce260c4d780d501a6031c0408029002e0214013846b0a8e14b422d88fd1e7e38cc13c82e705d23d3c14c8f0291fb14b422d8f2307423a0a45ace7107423b8243bc2430c551c86094856c8d17173438244ad8a5e1a72254c6111f5d0e0e04380830b8d0e062f48704828f14c4815412f88b64a5a095c013122d0246129845f04863bb2045cfb121a5004e95288b525d24be41e1887d11fa4c1c00992d311f1004e47888770df6020403b8085010605ec2aa86fd10ce1d7c3fd882d237e16cc04588ed012612a46f78de7035606a415e812f0256004c0a3408b8a1e05ec43b808100ee021404192d5121e4b9448582bf095a37bc7328721011602440e986c307060e0433387110d161cea983c6fb0dfa1e7c1be85a7043605c40948901048e0e5a982c21b02e14c0e1b3903ca5f7086c21952e5810e020401480170cf64b9273dc4ab25f639ea980c4630c494bfe6f383a11bd94bf63288280a5f70e7c8a752f9a5a20f0c47e52f78d8e4bd63f7856aa5d34ba41e1808101064bc443e52f38102020c978c20d03754ba637d92e9078623c443392cb0ff623e40bd90d311e94bbe2f4870aa5d3168497487ef25de1ae4373856b08be2402977c5a125db1bec81752eb8c2e19da956c67925594ba637d8852916b0f0c45a52e7827a06f296ac67f25a94b9623784fea5c7207c3cd52e1810202141b092b4a5a3020404192d0a5bf04a40de52dda37a42aa96dc6fd0ebe06aa96cc6e70dc6241a96bc2bf0e414b5604380810a7a13f2969c087010617742e352d1842a06ea967c4ab0b614b362aa856ca597021c04192c4a593184c15f84ab0cd14b1e3cf87f0a58b156c2e452c3806a01ba960c35906114afe2e68708a57b17342d952bb90a21c7434e4df793aa26bc06a80c70102020c4b3854b1bed1c8637d872107b54ae60408017010a009c186830f06b2095295bc67d200a19d295ac681061937de29880931bed4ace428881f0c494ac61219234a55f184c313514f8df6453a8c0c6fb23014ab604380850ce54aae7e78436a553216437a52a78a9a13f2952c02501a20562951c20d08654a860408083253f083c0dd48eb87860f2c475529d922e0efc4ad529b8e3e15b294cc71d10a14096812886ca52f48742b552958dea2164949c81b0e361aec313529191ca0f0c496528f865e08c413d528d865608a414c827a94cf01440574a5d94ce117452e528b8d6e1b042c4514f857e453a11bc23704721b72944c6dd04720faa943c229053a09ea3dfc50d087e11ec3df84b4a50b04342a552838a2210fc318847aa503045483d527f80fe143c40b527d809a03fc17c80aea4f707841f18192a4f304240ed80e2a4ef077407152758d52146c2a4527386520bdc938c22b05b149be0ed832d085a107a936d26d1b420a3c78d526d85160a5c6c8526b8c2618a2934d25901c6020c1f5526789b2135c6eb4f6588ba12ac7b252658e3a217a931c6770cf6132a930c10b01fa377292fc66109614976196841ea4b7435c04a46938cc21a4a92cc0850662038a92bcff31f8e495633d8670a4a7044c08a8dc8a0f7017483d525180ae00c2868c6190de61b723b7c76f07f91de618a83430ef24342927c315044a0b94161524d81c2033c925c27b2493006c03a52478d360d2a922c1df023a0562915c51f245542060e290810299490e0f083e30662107a920c3e320050dde18280ff015d0dbe1bb80cd06dd48fe200838507c948f605481bea47715243045239a47210da914c21b245148e68af860ca46f011c03a52358c22189a919c5530b2615b2852c611214948c608c8192a45f156c2bc522d8cf21c02915c44b090d48a63068607086e457c219520180aa11b2239d20109c511a6234801d08e5489e299922590a2488e38e86a0a4430404057521f89de1114235521d8fde214a90dc7df09c148662ad857aa42f1fa440d92158c4a1b042b552138ab615fa8f3c07900fa479a908c3670d59483e42888310cd148364168780a4170b3c1f552098b9a1712903c6cf0e01481610a8432a40713042e15201905a1f628ffc80f0be947f60c685c4a3f70d9c21b51f98ebe1bf28fbc1410afd47d64168866a3e716842b6856b0252115c0df850103d614942fd51f18ab6170a4c5c6d30b85234e469898b0df23ec287ec35121f947be38291ed8d921c028f5c6c90e09080e109820301c547a609e857aa3cf0cfc17851e58cf640da4ccc7850f51262e4c588d391a626628f1c9050b85478609881aaa3bf1f8c4d2c78905e52416369870491a7241446989a518371774382498b80f601fc2db8557131527161b08436929742a43ab4923859e19c2469c8d312960f2c4e248d391a6248c37d807b00fa25e6433837d21520f6a469c8d323be2664482807f080e1c0438486df0d9e25e44e28ff5131616842df86e5183640ba8efc6f911a601ec03f8fb1237e40dc4bc51dd859e0f928e9c4070e0d47163ef880093830d8435749bf87de1c1a4d8c37d07b5234e46989c1238a19e441689bf0dee219a4b0c22b05b5234e8e988d323b6258433d89bf23ae26c28edc07f00f24742469c9b10fc61e2403c807d23ae26fc33e88d323b3) (q (ReplayFast.packedGroup 6 0x4ec6195827ea75f00ac00c8254a75b0e849d053ab8db2192a9d4d2630ce141d683a8264a74f1b6c1dc519f806e467a423c299108d4e968ac8176a747040405853a184460a1c12f52d9844e4b629b7c46324d54d6e07f830106e54d26248936e907b4d246df883d1b854d269ad9348977b11745de539f97b6118c5df525b806a496a983c125260d4e76111832304bd469e07d91a6849f0a9c17b824ea737156c2e2539983c648c29cbc6dd21e64e5630d8030a727110c7dd53918b424a52800c23120014e3e191839d1f1d496e073925b00dd4e360d78bd2a32303bc03749e3a322107a4efc67b0c3a12fc33749d793ae090412289e293af275c12389dea30b071c8c2538ba7162dac2cb8b90a717164c2cd8b74a71308a41405387859e0c2a9c2c6d10d961b5c1509039065609ea9c1c0510155261600e847e92df26144b7859b12d126162d0859713094e061bd8faea62718c4989537f8aaa15aa9bec7e9101e17ea9a8c22326a14dee3b6825ea6f3008c00a84ed08d9409e81385faa6ef17f49bac5ab0bd14dce2df8194a6e30e64921515381d2454a7f3cfe708f5385e03c807f1c2d05262c38148a6df3d8424b8f74a6db01a46894d73834a03a404b4d6d9ada35cc2448d6ea6d712246ae5369803e00542d38142a287450c037536785d6026238cc7190a694d96111825e87e30afc1f8471f8e3e1bd29b1c0f1051a0c5c40b907b0e46000c03753619ec212647bb535f891a124c7b6535d9a16125c67b535b892612447c05359844e3f8a846c31d2119460e1449182a6af36d42458daaa6ab003c23d53538d021c029a8c28526354d3e36f846ea69b36e426d8d42a62f063498b43bd8de20ef2766d28b0c653b2e76584911d994d2e8a190e6a6933dd424d8f76a68f1f0c3e08fe52122001c0a44da19b4236429a2c4a10f9a21829a1c88b03e6255a87bc6a50cb93a5e3e8876c8c9b0c8c87b46498c9a1b443244e01a6863a5c0d18e00a68706940cf8df2a6831304337533f8d0602a4280533d8046005433f846ca64f1bbc993528183964a0299dc8dd048e26e299cc2470c554cde33f867909994cd630890210c4a206c3fa53338c221892998c5532041352e0348d4b1caf124424b8e569a9701a40318d499a9612246a4532f83d640a2996c023002a11ba995c2670e96053a795c0db0192153433f85469d1301a403380651d120e847954da1850a3682994c18d03714c9e03480670c993b762038434919b090412288cc877b019c0328415070a0ef2129c36104a5361e0338d87052e0a5476e4d8780ce018c6c382911af14c9675091fe8ea31ba43a89020a647154c81085f50fe62032990c06700ca10341d9531f84aa0c3a98ec01b04f146b60e391aca6370c5c7f153198dae1b6c11d5317870a0f9a98ac22326270c941305311803a008c014802f1f3e15f2987c63f250d4c3630b8644a6170424216821f0bfe05ca832c1c7084a4192984c6f10e0d4c1e2de9040a5ff40e413c52fd89621a4440587d4a5f316b40c152e9839604540a752e780ba074c3a052e588a61b7296cc31d04cd4b5e10e853f0c114ade0dd92a5837e0464820529190a220c4332515d8f56200c2d951079062200280ac859103618927a1c6f906fe05ec80a4bb98c2618545dc4f3f8dde1c1279dc55d08d93cd622f8f178c26189278ac6f1081a1c22776c45d0c493b7e0ed92589d43167c749c45f242d159e36085670c5139ee42186a09ccb06ec0dc804d015d37de26084fe9bcf184431284df124f1f8441049218126243e42887df09c9241e1dd883a91f31a1c30a866491cb1a0c054830c9157169c90c489580a202ca1eac087010a45721e3c01325c2195400992e11156034c013827900264a94043808511ca0f1c44a92b7114a229c3438e9307423cd21e3c3d5078e241a1ead2d9112e0f541e388f91201211640e884491f31bec14388f59fbe48d21eac0d3004e09e41e388970df6021c04280831e2e3a8479783d5120218442d788f9259623c488388f491cb245c1e088b09157275448783c71155225e00988e501020214490830906b2225a490c013124e248244bc3c1112d249e11e8081002e0214013825506b20c3433e892712171bdc30990a28027004c94848fd8c02151a095d0331f5648d2048c39f1dbd004e04892d10256004c470888f121623f447092d1111e0dfc0bd8de725ae273a6f3c67b206e4b92485d2a501a6021c0408085004e020c4b3809312160afc4e792d3134205ec97f92eb0501242e0408085010637bc0bd88fda5a62682048c12b06fe004c9528087010a238404892cb134223f44b3890b139e0afc73d490b802604ac1bf809111fa4b2c4d088e10102020c48592e7111d242e0bd92ad1bed23f647e91e5139d23f647082bf0df621448a7878507de10c419b89bd048e0bb2048c01311c204ac1bf86fb254a260c47e8e650122379c4e789d5135e0354063854d010a14cc4854e7d8dd618547d74de7810e021433d86750c1e185c7d786eb138d024600988fd02564a9433f80d3004e024473e82791bcd3b8637787069bcf22c44c188e10052005c01389bd08de094c22f8de69cfb19fc9084e718262223a732c087010615442aa85c91341024647080d3010e02140138673139e0afc04892fd04f102464c180d50052005c04280910ca2271c24389bd08de) (ReplayFast.packedGroup 6 0x2324906491b8dee01fc03e82b111ab1944443c88711a523264518247112122ce4598d81051a3be2459c28505123672440cee51e3a394478c8ec31b1a0a4c8cf4453835222f43ad84d500f601e403e8521099a133c017801d088a114c22585bf110237bc7518ea52442122475448878c2a483a440c07b00f2400416f82db019a0cc405783e71bf637cc6f686d5102718c432788d2900322f43ad84d50d090eee45e807f00f21d6c1dd88ce8eb722f403f80790d0216d64db83bba3ae4f2c419421393921a0446a41a984260eec40087df10261f8c3af91f500f601fc2e6875b035216d44cd88b3110e220440985cd23ea22f426a807b00f214c42fc885103d624944a28c491cca040464848b3a3ea22f403d8079035604a4098897b0ab615ec4558591134e21e629885f4900347d403d807f0b9a1d6c0d485b5133624ec45e41a9a3ea22f403d807f00f2200440287df0ebe476c27089a70a4a38a430681eb042a06a444343bb842622f403f807900fa19f41dd86f9116623244cb8879048e118c179894f09c522ce10983bb123619f43ad91f5117a135403f807900fa16fc4a28cd518b222cc058898901fa03fc4b6c3e3086921e633e807900fa23244cb896d048e477c43c494f8f121f8a4a2d1f5117a06342ee898923b6269a48ec40707d1230e23188c287770eec459c8bd00f201fc9e4487980fe01e445e84e10a4a138c22b91f523b6269c33e807b00fa169c30685810af2077483b855b271a37d43358dee8eb722f403f80790eb621443ef93c88eb747d445e88b3123a1d6c33e8879134e01fc03c86f912362514271845703c6468c2ee921b032a118c08c857f12d925163f1878923ce4f1a43cd1db0fc61d7c3c491cd23ce21e23adc91d116647d445e8887128a1be44cd85dd0eb525168fa88bd00f601fc03c86fd10a21d7c3ef81a9239a13840f589a70a4a38a4306491da3ea173445e807b00fe01e448e867d279e249442888670fbe1fec8ed84e30b6a269c22b8463133638a4917897a924b19f403d807900fa1be437d899b124a063464482ff1891247645991f5117a247446a91e70f0e1e143f093df1277476c440491d916647d42e688bd00f601fc03c891d23ce4f4c49d885110ce1f7c3fd91db09c616d44d3845708c6232446185a7245d24ee37c86fb123623240c688b6923b47d42e688bd00f601fc3c187810f0e1e2440e87fb0fc21bf42da91db0d76269c2ee88c9132e091c313491b80f601fc03e8c8f0cd63222459d1f50b9a22f403d807f129e19f44a287810f0e1fec3f085b523b624ec440c5dd134d084e44088b3042647d403d807d123a253c48d867d06fa25144cc83da923b47d445e807f00f226248ed84e1134e14943028e290cfa24724c4c7e30fbe1e249ec491da3ea22f403f807923b6138c27089a70a4a18142d38989123a230c9ed878523cd22ce45e807f00f24f24755867d0fc61e244a291e711661c124a2c07900fa22e48ec89449d5747d445e8887129e3aac3adc9a723b61d6c8e64eab917a01ec03f80791c521814303852503d613843ad81a89c5347d445e85a727aa25ea109c2131c3306344c6c9050b89084e8fa88bd09aa26344d382131c31262623189889c3347d44c689a7117a01ec03f807913361be442888530fbe200c27091bf0a4a25ec70ac5a70c09084e70a85250c12084c33e869900f201f4382870b0daa1b4420b83731d560fac9f08e290d363862755c07b00fe0f8c3358eb50d363aaa70ac67d00f601fc03c87051e7e1c2c36a86d10de2234c20b8e1507c619ac7cd8df51d3e3acc75a86312442040475780151cca146c76f4e1591a601e403e867707d6495c9f08e211c52387428c863124c638540178280a7c319dc33e81b10c121464910801d24c526368fa88bd23b61f643f187fb0f12263438253df93361be4428498d80f201f44c6867d11660bc4179833f27bb091c4a2498d80fe26347cc899a910347d445e8881134e476c3ef87e30f12247c9ecd3db27b219f449253db8df621429ecc8510df622da9ebc6d507c9247e203870a916f01e403e891f23b222da440c88127a3086c3034881a3ea22f42d3888127a226229eac07f00f214bc22d84e10fba1fac7fd898c931301fc03c852f08b613843ee87eb1ff626229e9d3cf119d4f462c888bd00fe01e423184e30fba1f7c3f5856b0d7a2142440c8bd00f601fc03c807d12f619f44618977048e0bcc3c3875d0fc21384292860903d608540d48880a79f19f44d949a7917a01fc03c807d134e19f446589a3279b091c179878727971f8422e84e2a79314bc27053c78bba2322459c6f111be0f0c45953c5842a18229e1c18d27354f06203818d277f1c1c9dec6d51fe94eee37791d2a4374eec4d151f5917a01fc03e91f523ae23e433488d30d823cfc2e686f710a23ed43ef899723b617744d151f58dee47d24aed21b10a122f645e807900fa2574341867f0cf6233c4db89b30dee4ef4178833f128a47d437b807b00fe01f447c866911a61b0c43386ef21521c1c1ed8407123d4ef637b8fa6a77717744cb53b9a3ae091c4d28834a41b0bcc90691d6a76f0e141da4963848a189a45ed3b712c619f433d88bc92c74edc4b18683277223524b1c96327731bdc8fa91d6a76f01e403e824705e61e0c3c4881d0c4e1aec37e53b5881a4c229d9c3ef2611)))) (q (q (ReplayFast.packedGroup 6 0x144497e493b83ce056242ac28f10a9249637f931e8f630a3c3d8491b88ba379a46cc0f9248d235607a906c9197074c8d743ff863e0ffa464c31721d1230e2929348917b19f49c348b9807e4d9a459d35f26c1228e0e792f8910f043493a4881865a49e2438c10d21c121be0e891a085830c7c160486b81ea21c2432c51110dd2176286886a907f07544324813864221723c9c0610f25093e02b824e8fb3078c9b9475b807a35ca39ec1050e791cce073883e8b83078c98345b58c724e12229c0450e650eee1978fac8427015c23641a98d0219e433f81a90426033c05880af11fa007426842138d0219e433f81a9099e133447e801d016506a62298801015d026e04d8679035226dc45e807900fe01f433e93cd11b107de0278256813706a4109809b00f201fc2da88bc8137026c03d807900fe07dc6fa807d1c3e0eec34085c101c21d6c16e45c18776026c0fb87d900f201fc37f85c1226e38fa3ecc68100f601e403f8df500fa387c01792410e15170603c807f1c7a170471b868100fa387c4098e0d04a208ac3ec82db06521ac2409c07900fe1a044408e3f0fb3194424345c180f201f403f8e1f0d0240042e08e0d0456095c02484911a81170623a8e170d0201fc03c88811c82234c328864883ef06a445e84d5116607dc3424473899e13342ad84450afd07de0d488b3013622f426a86ff00f201f40fb80cf08a617020fbc1a9077622cc04d88bd09aa01e403e81f708e6204c28c851f1c4238744438e090fb2124469e488780f201f4710807b1bde38941ca8dd1035e37f430485f11196091c4d14813813601f403c88bd09aa0eec0d488b303ee11cc37f85c1899a11142258e1b1c3a170489b8e268b8301e403e84891c4111ce03d8079200211cc070851f05b60b74017823909a206342e28ded1bf637cc369881288e7133c266802f08a247f416f41f78352084c37b88bd00fe01e40fb84730a4a2572239c09b00f201f445e84d51c4211cc00e84cd0a3e38742488d3d0092011c70483951ba111ce04d807900fa38840d488b300f637bc45e84d508e6037c28f8e1d092234f43ec8e09072a374408c816b032a050c2e084c308da15e23ecc25105520a94358447380f201f471084cd088a112c70d84891c3907de0d488b3042622f426a86ff00fe01e403e9001100211cc29291370a32138426687d9089607da400c01b003a0b6c07084cc88e706a44599001042622f426a8473110e0384266844b1001221e80088bd09aa0b6c01784cd0a3e200640086f700fe01f43528649110d200637b807f00fa1ac439f888688e706a445988bd09aa20040178473099a038416e4801835222cc04d8213117a135403c82db04ae038419484cd0d62112c40088811c1e382c2488d38910322e446448018dee01fc03e88d488e706a41dd88b32002026c03d8079045611cc6f5875b87c61c2a239c8b91192465c15641f78c9220b446986150cd1026e0d483bb042622f426a88010eb61a140fb810101fa182407d80ff019a084c3ad88bd09aa01fc03c807d08e6026c4408f491e8e3b242f888cb2772268a440c0cd0426400416d82dd005e08ac451447380fe01f444a80b300360b6c79e8d95092e3d1a0fbc2130eb622f426a8685117a1bfc26a80af009e0114058819d0dee02d400080bd00f601fc03c807d08e63d247538eef1b2a06c445c8ec900de1ca43b381f70be22572239c4d5015e01340278045003602c480082db05be0cc419488c3117223242399137056111ce26a80b1015e0114027804d1186299c35884730afe1b6c44083e69187067403d807f1d3a3be46c08e4f1dca3bfc0d8828d233e3af2239c07f00f201f445c88c90ca2234c30a88c308e619a245bc18d0b8d20060d483bb042622f426a8801019e040426784cd005e007422284510b8a1d6c22980b3036615fc45e84d50166095c45b4801917a13544598a67016202bc00d801d009e200426884cd01c2146416d88b691fb0634467c5c50db60faa45bc8bd00f601f445b88c31d363bd477881b10c123ae42f889a308c625c2461c8c308b625da461c247118522e61228241119d22de03d807f00f201f42718ea30fb21f8c0c690a90f12224445b48b38eb6084e45e807f00f201f4109489180f601f44d84801803a013490984d088a7033406782db005e13321ddc1a9117a01fc03c807d0776084e10993cd13650eee0d4807900fa1bdc2298801112208f437e89a50775224603e807f1dde01e470f88bd0eb6135444880b3009a3952448c07f00fa01ec75380791c3e06cc72a480188a606a4400875b00fe01e48008891019a0b6c16e801b005e08ac45186a501fe38fa451c0cf00f601fc03c88a31c2e37d47068e2b07c60a1445c88c902060ac432888d3090e3902451c0cf117a135403d807f01f602cc4408e9f1d3a22cc46482b10ca2234c243917e910306cc1f18880912322f40d4875b2002114c40084d500fe01e44488e17123623f412888a31c7d246e03c807f0d4a38fa47ec07900fe383403d8df503c6385c71582851192228c15880630d62147492c88fd117301fc03c8e311c56380c21a842727ba22e2451c07900fe194446991491c81224680088bd09aa01ec03f80b1015e006c022804f009a0b6c198832911023a7c74e88b312362322440c19d00fe01e403e81b1110222cc48d88a31122) (q (ReplayFast.packedGroup 6 0x166c1cd41a983523cfc75a891f15624204a128c131646300430886eb0df215549c05425923e2ac475a8976a1033ad4840542398122fc47cc8c009563247c5dc8ab0a5eb117c8f7cf351d4b4bd44104ab183522ac49b384cf09a203840178ea505b647baa0ac55317c147be38286e10daa128c30283eb0b2205e437b941528453a9638286c926a5289e1238245144d2ac65588bb98cfe47ba1cdc5cf1f321ffc3fb88370736162a558c1a90946133c26880e10e0a00bc38586d50dc2101c8f7868105b60fac0bc86f728463a94a0a85a10b2e2ac45dc8baca83f0f0c5714ea58dee3a94a0f54158dee4f7c38d88590dea2aaca0a84631c51508e4298803237e508677a8bfca83f2ecc5dc8ab4a83b1914327865104f1506e2319296a833167c22f856aa82f117c65653678a324d9aa0acab527be2ff2a09c20f0c11502e2aa9296a80b0f0c54153e988c6485a9eac27327a90e4e1c98faea7c72e241e48a6ea6cf14f42674b61832a00ac16d49ff8b422c424cdc0fd0155233e1e58a548fbb1b243658644878b0de41f541a9a3de1a040d48eb50e16101c4cd93cf27c629f41e28a92835347bc33f868109463ad438584071c3206a49f489771782303c3ee8ac0835347bc70c870b080e06a4467867f094627fc50e8bb9141d27fe33f84a316c227fc5dcc6f727c12d8675a89a6919f3cfc34084a3119e279455f88fd057238da467ceb50d0220061e5940885e30ae48e141a9833a47bc75a8f3f0cfe06a404d8681094620041788bb9172a0ae48f3840727be2d82400ceb51002262415c91e7080e5014a054801950a0f0c55d42f1812604c437b936709462144429897b0f0a1f7c3ae817909c206b42e288cf038603dc22882b9200220042668e3705e20bcc0a1850326a2373a9e3d3c71041504600d90c2a81f063c20c85c5281b1b4c384540b953a50261e18a7aa80f0f2c4fc5405877e0f2c544540386f61bac38a540186ce10c29ffc6f307714ff615c89889d7b027c75e4b1987862c629fdc08903594fe61b386aea7ef403421b53f5879629ea9f9c6db07d94fc629e86aaa7df0da41aa80e2a7db40049db53eb83e6472c173842a95b32b641e18b74a41f3ad490753e993ea0efc50553e789c6249c31447dd88c6024c3ee4b6195e20efc5b053e5809e02ca9f1d3df16d9281e1e58a06a7c3118c429886d13121f8440e84e305d24dba972c5530ad91f8e22892e48fbb04c427187dd0fc61fac3af856f23c215440bc85c4a7bf091c48553dd8c261bdc95953d986f60e5a9ebc38508020f9a9eac6f3276d4f4e02780ac9dff3bfc9e7d20d16e94f369718396a7932084411879f0fde4f241cb51f7879647da9e5c3bf1629294e1e68a52a3ff0f2c8ff53c98d8a15ba9e3c7ef0ae14e965b3938d877e2bd24e4c3cb13914e1e15b91a706214e161e48a6093ff0f2c4ff4b6387962d8a526c3cd14994df680c8546a6e7146435753678ac606442e253618a5a246a9afc51909994d263ce879f0fde1bf435e856ea63f3034983c3cb17254bf61e58b60a43b48742b852f98aa637b2948c553204949e6602859317d949d62969026a4c7118c7fc5257870a4342923c44b0a3e133290dc18d1be5483e1df83cb15fd48361df8afea3ff0f2453851f7877e27e28fac3bf161d47ce0ca87050daa0faa8f3d3d70e11477e2ab8faea39b481c1f551af879227828d1c3e503c206528d0c6f70c264a4280dd01b2465467e27385190af215742ad84d2a32f2d5c510817b180145fe28c854ca28714643024a3b87860f3451d512b89a614642805119934e37aa710ce21173d153e2fb854f0de943a604385790af6111488c50e1970e3e645bf5081934e303a6f7cdef171941de23391f6a0db0f0c58d5017a336181a707ce0f1f5b255c1e188e69e930ca41704f47842a4ada79ec7fd23fd3c765d083c914f13c6600e82549dff0f2c1e18ad8934f0f2c4d34ef987862b7277ac3cb17093bbe2a988369dcb0f2c5724ec98a4a4cfa761c1ff01c53af610581ba9d731adc37a4eb5882a3aaa759c85910c21fa440a91f29d5f43f43574eab8de21c32754c56f1d4f1fbc4104ea59f6246fa751c6ef0c9d3a7e1e58b869d3b0edc0ef811d03292dbe1e58b6e9d37042c2a64e5587962e5a728c1f30359393e8fc81ac9c831fbc2b74e3f8c224aca71ec533204d38de30a8b9492c7184c4b14e3188260eda715c2b505ee0aca714c555237e405c2b54e2580ae11ba710c3c9079629da70fd00f0ffd386e4f1870a9c2f4e940ba4e0f879638361df89129c1744ac2154e0988f218ca701c45f1ff537f623f864e9bf7164c09881f326fa48ca6fac8610de937ce7db85c49bdf0efc5894b6d87962db26f6c131204937ae5cc83bf163925de1e589769bcf2e7c6cec3bf164536361e58b7a9b030f2c5bf4d738796304269eca2302622f7a69cc21b0c11349e5ea83cb16d533566048ca387962e32648cc05191f0f2c5c54c8987862c4262cc3c31625312602e9080972b1bdc9074afd83e6409a52cc6b50e3527261e68a58936f14cc35049b383e6069a4d3c3c315c126961b08430934708c419782e093372f741e18afc932f075c10f495d826225fc1e188ee8bdb25742f685f31945262637b8613241d25e637d897892f704c496d497787862b924b8c3cb1729257665085f11a4d253e0779142928b) (ReplayFast.packedGroup 6 0x3af60c68ebca41b2f2c5ee86f7241a05e40c6808b179d48369b3920ca9d72dd45b48a9316e253a69c586e5048e3eae37a8fab255d539e3f98856a9832c8c58594c1161d5396a59926a8d8f1bb41bd86c6a38b471426f53e18dee4f82a71c71510324abaa70c0a5037d532e0c684bd2995537e40e9234a9bb0deca6d855127cd28a61228a28a5bf091c1bd92dea9b70dec37688369ddf0dec3768eeea9b305e40dc53258b3e4c92a6bc7cd104153562e78588a9a7164c93153e189564f82a68c531204d199e309866685e7091c17994cfa99a4abaa65d4cb28a14a269448a04a99b1e2441154cb827602940de54c9a0ee1194a2854c7908a1a82a62c45f1d3d530e37c86f717f14c962999324a983434c40194aa9d7b52fca348a0507d60f9c010833108323af2a5fc5e50972171aa5ec5210bd1441e8838664a977091c91a54b982f2434a962c18d258938a625584de85e312ac231937f1c521fb40bc883105e20faaa37c46328dd52de1df8af6a96b0dec2ab86ed1f5d52ce3fd8818a963113c24354af9d4e18aa8f7c46323dd52b629784dea9571bdc42954a981be151aa53c4791eed529607092eea4cb499435044cf8a42133aa51cfb1290552863fd85b2a93f116c296859f20464dfaa4ec0510379526e19f869e90832094420549986520f929dfc407277d525e29084cca92b1b9438f8ffaa927116c7fd549182525202a47c5cd0be938de1df8b82878b185471b871505720f12a46c20d23f5522e36a8706a9131554255859f08b614b42b584df290f1f7c3f65485880e4a8aa41c5550b6552060dc81bd01fa02ba889c01b222548fe91f90010de2502a5fac6f90dee2fd2a3fc6b9252d51f615c808905e551ee2cf8b14a8f32bfc1e08a68a8ef0f341e18a30946b0f0c51a54758b4a2daaa39c5a315f1511e5169447077e0f0452d4a2d87960f341e18a2ca8e31fcc8104a4f87960f3452752a78102021c06380d5254d51be2a99296a8cf519ca32c59f0b4a5192a35d45107c9519ea3585a328cd51b61069461837249140b85457a8c2515aa35cbc50b3a2f52a34c083004e2812a33c59517cd51962cc8bca9e7b434c2e78f3ca8c718543438666a8c3036416d545f83b606e2a2ed24502dd516e1f383e9010a5142a2cc083010a0fa2a2bd451006206245025455819e17a2a29cab521a62acaa28c38b071a00c2a27c083010206f2a26c6d523a54ef69de943aa897101c21954498df21bdc6004b878df21bdc5c35447947a0f24574512ba25613faa22c32905b52c0e37286e7160550f607085e8a877101c3844fa190ce1fec7d05431888a1332a17c52d0b4a17d2a11c13d217542fe37990bea81710049db53cb88024a8a56fd3cb07860f2c56f4ebd9d7a038a96fc86d10a2403c3c2839705e6022496f53ed83d606e29f5c17926cf0e1420a83e6a3e70e1420a83e4a1c3091c7f04e9f8df2502a651c385082a1bc49f64c4f8a62024c2704759a67221147ce46c58126313a268c5890fee1ffa1cdc04d015506a60d487590d8a1d641cd84d10946300437c88670ff6508a268c7592862133c28c84d113820e6c651839b0eb2133c28c89c11d3e1d6426785190736128c4e086f910ce0f2c3fd90e089a350c43ac84d1005e133c07082db005a037c0d4943d23e5472e37c902e8eb306a436f87590ab617148ad942e8eb3247c3ac4e158d7e0e5a3acc1a927860e6ca1886df1d6a4d4c79f855b0b8a05e44bb8c0f178228845cf8c091582304c5918247239618441bd93e70eb11ee612393ea873706a43dc839b0d8b4d9c70a439b8f7250c42688eb50e0a1c2c20386d50736114401781a90dbe128c3808681140a05e437b886d10ce1feca228613279647d42db8f990d8a50ec559544597fa3014a21cf9917d95106807943f8d860e5aa1ec4d108a21114a1c543b848e4f9a9f6d3ed07c950b6379861b0db94f2e9e58b90a7fb013407f80aaa3eb47d45c44a09814a119c2804a0587d60f9c19882da8737247c1cd4a0387860f3451b439b8f7206a49fe9431099e13442288445285a3ad438286e11e7e50e437b84a3079628145018a0913d2280430a839aa87304f42bf54378a5a17d2a1acfab0de928a61238a28a7fb1ee4251819d286a50c426784d101be00b40ca87050daa4ff41f55435833a1ee42519431099e134406f802d032a3cfc38286d507d60ae41e58e37172550c60d4942b8dbe456aa14c6d907c9507e2ce8be2a7d721b49f3d00f103a0e5ca1586288f73247c3dc52018ab64802914c5a724512bbe1e18aeea397024c8e547b9977250c40d493c32852507c37b87b9141e2794123886d103a117493547b9a862184ca14941f09461ee45b393e715391ee60d4855b0b8a50bca1886132852507c25187b9156e2edc9f3c247012611749f347b98ab617140bc86f710a61c6c4c48eb50eba1ee438583ef27d650ce1df8a88a86306a49e194290ab61714a0f86f715762ee45cc8a1d02f250bc5dd8c050126214c3ae91caa83f2ee40d486f70ab60f2ca0f92018af248642229200a83f21b442d859120663cfc75a941ea85f50b4266802f004600742d390e8a85b146470a542b88ae04a42bf54298d0240dc0d454278de64e5aa12c5910af5483e2ad908180ae2b66029857e8353247c0d449c18d0227020d4c1a91d6a2b640d4920e95630d74188439b8aae))) (q (ReplayFast.packedGroup 6 0x3a0c37b9395247e14dc29f9469100206148e4897123ea05e49448bf50b9a38629cac08b0b224e328e4c3e7140a51341f54e839d021b6c1bc857b0af248fc094845708e62c0c4e74e81a72a47226abce831aae12447405381878229ba178d38101160bc4651813d041e50cca2bd2450371501615c9404a8a706342e4544d80424962a19c13d02e15026278860ca80b128c33453cf848e2afa9e5c247048a28aa9e0c65d0c894e36107860ca393022ca34818507ca472416887070da615e483b846528ad47268e4938ca72b106420b8415011651a491f938d92e2181430685e104054e0604585a705e14dbe2218482a393008416d42f181162fe41788ca3239225da997c4151dc149ae372902e85e30bc493592bf97f2022a935c3850db6022c80493cf298a47d2804c5dd23f938263438e089ddf091c5614e19a942219a390c7e90e412faea6682f495c3184c123837b29c5061620c818507cd21de22f887685e3022c5fc82f0878b178438542f195c2200470c86c90e021a145f58bf524d61a6440094490dde1bc437086c920120f14178938d1ddd0f165d58bdb09563e84433817907892faea2486c917d62f3ca378be0a4d72abc56082f11555386670c8ae117ea1be4804861310da49ac1788b67271a4d9c20a92bea4d72fd437c8bcb1756536c7d093eb15fd40265ee941b17813866570880128922f3c5f0946f17652b86400808b09aa38643648beb17ea2fe440094490de21b845708ac127022a22570c8012892219c3fd84d50d922fac378808b28d2091c8048179030a16cc2db85cd094649ac22b9289247e2b82944c4170e1549ae428881f252e49ac5ee5009811651a41f38a05082e1064381802112e2504a70cd1d31c321be443387fb17ea40240bc868b0b6548fe7068956a013022c1f38a0507d6402420c802124b23af62f087049c332004045944918022f3c55a8be12956214412385530fde1e142b691f5041e04a48f9947d037d2fe610a944a97eb15542ab8bca97d71bbca248c0126de2ad45ff882d8d0e20b258cc4170e0d2b864b884fb0362027c30485e101c525c629f853701c5200604585dd1c3111ce36d94c88117022c2398c0507862c4491f8c8e88e7022c4008c0f08e6166c5f54473811620046078473070a2c62239c08b10022fac0458801181e2b842398bf91d7a25c2239c47325112006400944d17e920065fa93cb15c22fd4944880101164cbc2cd90c8a65f37ac75e90c987862c126f5c3c316192fd665188010116269a400cdeb0117022c36a91d31002022c1c28ade9003022c36d8ae1100216448f44801811620045fa83850daa474c4bb4bf59002022c1c28b230daa2fd4a248c59080e50ec2e6932f086531661df8b9e88e71b6c0c684729607091c9e6926a9003022c36a91d315c22c0c30986f701160e141bc86db0f7220025fac08b0db606345708473a3fa17242f2813d08e52c0e57086130dee022c1c2837917ea4f045818a8915662ad43768557106e1ffca298179027a43225fac08b070a4e44581cae10c261bdc04583790db61ee2239c57f037a13bc239408b81162c0c9ca8c09247e3162581cbf501162b849ca923f280a091c5818fab0b2204f4a364bf581162b849448bf717ea2f9c2ab9409162a1bb49c05409a47e4e529c0c61327013e8637b8fa0a7871b5c32353958116328c56f52df8c324e52693c61b04da192a572c4650afd022e96f808b15ca166c1e18ca316112b9696f8d2701162b941e18ebd247e2c22572c3c30796328c57252df811652148e4d3df1946200275ecff5080e05e48e44d27a90a328c570808b25123be2045d4851946349c570808b02f24b7a045c6f90b56022c9e182471566155c75e408b8d82184c0458bf0a7871be42d5886d2982537471b52df9a4e1be41f582b925be184c4858247151252d455952df95824b7c5914d27a7863fd420383e5041a349a9e1cca315c247d4944c18d07ce1b7c2ad93c30e064a227d8c5230bd1349e1f18432979b19fc2804ae19a4e3ec45e68ae1078648fc5884bcd9f62349c57093bf02f206345e69409247e2b82a04c5a1080e0f0c58691c916092f366938ae1277e0634a618179179a214c40190d3178d2b867d88d2707960f0c6518ae09f63349c6028c0f1bd71bdc6f593bf02f206345fe8fb121a62fb26f5cc0f0dee3014429880328122ff46f5936729722fb2a04c18d26ce37aa9f6d05924694f86a678f8ca57f05e4a558803257e16ca77cc3cb1df14e46a198a9ca7173cfc356915f0d5520b638d88671216210c416869f05ca199a9b7cc0322b62eca777cb891742456c9f08b668117512475e86130116300275ec86d10a6536c40190d3161d349ea428ebd1a4e3bbc1e58c0917ce4dbc6518b14a6df154c30986f7241b1bb49c04eef97222a645c694e916f13af69c583cb2716483475e8eef0b260efc6518b0a9ddf328ca2488530fde47d42aa856d02520efca248b0b2982173c0bc93ed20513af69c5818d26ce3674906818d26ce1bdc309886d103a3af41238ab31dde2a2275ec18d26ce4e2c906936f077e2bd448b89131d7a1b6ca6585c8a71748349c58ca3272250228f7c55323dd4e46123939127be1b9c572538ba41a2e0c5cf938b0aa61bdc309929710a621b4231880329b62d9c574838526ce3af40bc90d317114836a7583cb2419) (q (ReplayFast.packedGroup 6 0x19447383b90db61b7c449813d0afe4cf4380489391f6163438f842b07860f343dd83cb00ce019447383b90db60ecc1f783bd123222642cd80d7003e064c47b88930b9a173c2e2893891ef019c031801500420acc15a88e386ba095a449c8990dca194437a89431292216442f885708f218443d2882b0fe6163c31a954f224244f23ddc6e500ce018c00a80212642238c44987bb207624341b382ad056a194412b8903138a07ac7f647bb81ae007c2e685cf287623dc0c9939a8e3f263c70683c3264223ca215c58d11f6019c0328063003e0054a3385a902ea05cc0f581290286083470783b307720fbc1bc8e0d0856255c49786e50e3e48ca215c06700c60f2c1e4897f115a48cc3f887bb0f3e10ac4b783969c1b38344c751fd8dd24bda471c06500c6238a8e7c7e90f913f5e032806302ea47a47eb50c58c2e248a706c3cb1269343636a86d3031a473c8fe46638cc64d0a2c6c58d1a1a255c3788e0c9a1b16341e583c30de2239a477c4a30cdd238e1068663827a05ba2c6c6630e0623ec2c686ef0de2552caa48861102a23bc86246638b1a23ec37786f12a96552442c87a511de1b4c48f86630b8a05e438583ef2a9e0f0c471490982f6434a331c6ef0de2552442c937907de34341e186f90ffa1e9437086d111e6238c2ab8f9906fa44f442684a30cc60ae433b8908a6f31bbc3789378aa971bc447d859b2a994de6aa48861102a4312477c8fb0b1a173437786f12aa2166c2e7954910b21fa41e188f72a9623bc48f86c90da6035c00f85c30b8a1c040c9813d26f215faaa8c6f12a99553e1be83d8aa9340ccaa4554d878623caaa5c06500c648cc094813102de083443d4d0d878623da4b7c23d066e0ab22c6d54d1a1a1bc4489898f12de25fc37088fb2a9e154caa592330fce1fcc1d0858caa9f5534686898f12de01a403385a91e51552e03280632a9555364c786ef08f2270aaa5c1290262222c106816e9d1312347b54d0d8d9223ec37786f1131e270c489859908f20f04456954b1d121c0c38088fb00d23cac219843103d60d9c4e885331a1a40a2aa5c6c90da6035c00f85cd0b9e26742e185c50e024de448f857f027a064a7f6c5a51fda40caaa4c3c31205551e0a18172aa8b08340ba49ab826215c249fc85f0de923ee4d59545127e23eaaa2c3c31355550e03380650db21b441dc493f87964c8449f529ba5361bd2aa0c68106c21ab2a9fc3370861248e33e892292df25bc4bf85931355236618d88d887ff07341ff48c987422322a9ec6790ce154ee05491a4917303ac45c4df78cf637da73ec6f71cf916be37c85aea0a30c9c828530b83b64c2a8d4c1c723514d2e077934aa68f01749a35539873a4e72847c6312506423c13252ed8ee21ca4037800504c14a0603d92809dcb0d7c1a780e296132c8c584859d0dca3b94a9c944b25da2b42a9cc977164554de02a846aaa6b0874a9555338b4e15ea772cb2304363b92a98c6fb0e3554be25c85c2aa5b1c1ca95c411081e038aa94c40f0e0d549e10e8434a7a3169c9e855258bba1822a91c353085d54860f985f6836f014402a81b6aa3f19c41dd864eaa3b020404384feaa37020c04385c8aa3322cc6e155178b5205c2a8ac15307714a76475929caa270a6c1dc551186aa1ab2a87c6d30daa049aa86c6f304e6191a07dc0fb015d542e0b681bea9f753ec5ba550984d608eaa2ec20f28ba06daa83c215037d54162aa856eaa071bcc3255473842210da09cd451027148fea39923eaa03156c2af9040a9ff04f4a2741399f3e04e401854fd80620624a2d54fb8b2a2e0aa7cc2bf12f153b6a7b86ae85db0afc1764de78b46379a79bc13d11553bee041808507d53bce09d80589c5b021ca764e2383d20f9a708ce111e6e38b41748efa9c23384417282eb1c45384670882e71de50db606380d306d93a0e0c58e82a9e30384a7854f7865219c2a7ac32905b153ce15f83d6a953032ca5454f1819e0db2a77c1e1208153b62228030a9d70d8418854e986620b82161c6610585538e22884caa8e71694a394f538a7a48827a7c5872501367e6cf8f4f091a3d4aa6ed4970b9150565fa9415179d51360c385c48273513409c8189024e058c0dc54cf8de652ac36e54cd8656191a4a2c6611289532e49d816ea9930df48a754c194d60f245c14a5187960f3452854b982421b72a55c387295544260289108a96f2adc2cf8aaea96b079c0ba54ab871200c2a3ec51d0a8d3d6e7a58f5b07a63adaa3dc1b1036605da9b1c05f26c551d629685faa8df17342e1546d8a8e1abaa34c18703fe06e2a26cf9f006204e42bd5433837e06f40ff9040a81347245ba5395815213f295fc6db076948fea3d8afea3ff168ca3a51c9879229a2761c20b1d85294e8ff8a53172146ce29792249d0314b47405009813a06ea101c20301c6027495b4e838ac61712740c45b0b3e3da2202c4030809061695f84b70309387e1e58b7685e30bc427e44b7882a4c22178d1b3096e3f6a0c2c18505e216440458e1f0dbe1c0409e820f2812160270fc5a31bce1674a5b4de78b3a2da2400c4e90e0111ce22f93dc830b0bc42c8818511ba23844008e8108e61b6c2bc4801955e1654559418585e2379c04585911d064e540c286db06f21b3c804870123ea091c27a8bf5041e181c0dd81bf0b9a05e409485b31c3e0e5a0c2c08b0b22) (ReplayFast.packedGroup 6 0x5694682559d806e01cc84483952b4a32b2aaec499093633f2675c325062e33aa2ebc223062e098201bd59d110600dc1418591025205cc0bb80652b4a01042cf95a9093633b42eb4d03872a32ca676d14d23d5175e6828cfd0ca618fc28d8fd5021618b46618d091a06145c676877120d62024391806f016e175a676d55d211a33b476f8cd0ab5b0e547f055a9850600dcace95a52b521b7c037849b0926039c6858cf7007a315aad4d5a52b3a56a4ad5c49319ed56a6392872f006e567402086df08d213542d1849b0926342c2798c5701ce025c0ce959aab4f1c8c03755a58ad20102aced59d072a30aaacec883187e194c36586c90dbe0a7402085691866015c881864e80831b7cad18bca807b13cc23440378dbe00cc01b803d008230cc6108469220613ccacbcc35091e30e28dac4f32369513e3978096988f04c450e4883ab2a4c0c44188858d921c1a441c5912b2e5654ace959f08361054ad285dd0bc2221410788832b12038c1e58e70910b04a40b8917b03360204a278c47110956962c8959f13c55676ace95a38dbe56861e58de6ab3f081c0f48606ab3b56542c881292b3a05c409494572b355676107959b8dbe2f2c0988a14ab3328640988bd4ab2f1644aca8a138a86284aacac6df28cd564e36f94b7048e49e693c8bd8ab23168c2d28bd0ab1f1b7c881558d8dfe1474355558b841a05da738c1290dbe513c7388982978b03fc0df4a13843218324b4c6df142604c45e248838dbe25a40988882ab131b7c5b481311401561e1be83db857e0f6aac2c67d2b054ef60ee81d72779560e30b8670aaff193cabf83a50db94f8615f93e0ab03090c957557f86664bfaabec4510b76134aabdc40d23a955e62038430a7ab10549ea55778b924e642e1557587de0f5aab9d217255155c616583eaa267006c899556f809a02caa63d4c70c5555b629091aa9c47078c71154278dde191a78dd4ab284d368678d8da11b093c6e78d828d05123bf278dceeb05263c6aab5c05b00ba01846ac55698396070c6a8554daa960a4caa64ffd8dca173c7fe55678b4e160207dc04501f50bee17d836eaacb3cd42d19434aac701542bc50139ff2154c80952cf8aae4b3aab0c6172a79557e275804d2441046e08c811b0b8955761ce832304c94afe36992beaab30ccc13c4f7f8a361212797cf2f050e0a4478d4f2f9dfa0a2c7754e95aa561c226ffc6050216181a625cf2f1ee218c47bf4c479896321c0d28c469897068c0cf8c4a9be337c40d1819f1bfd37c66f881a51d2939267248dd89c97392ca91c40d086539360838fbb0052007407180750812548a725d559086d391e72381a11c95392672681a11c91556e6eb848b1bb1556630681070c0e079c28e80652ab2009400c80e306a601d274cc1a503463a62aacc93b0c0d555e4de824711c1552e01c954a88ef018423b8816aa9300a4236518f83d6463c2bb860d0c0e147436f9548aaab08dc16c555383c20f8c8cc5551846e400aaa6d0e506855526aa48436a15f42bc037554b852601baaa4c70109e245a4a43c10d0a91463e0f5918f290d54fe06580df0a91521e2d38176a8db04840ac54318a3250c29bcc5a70c194d0e00c9342a6e70dfc1ec477983c6064a112c22505ca1de23bbcdd31b9a1ddc6e85343805a11b28c7c1eb231e041421b47e5838a1f9482b533d80fa0c54172904ca67718b411182609cdb0e747365299807e025a8c7c1eb0b4e183430384372086147436f8367231e1522871c05121c54a5685082f9047546de118832f04f14636086829f00e9004600580111fc5450e28b8696a2631a0418551218982172285ac5dd0b89420e2ed91430b852b5e1e183cb15ad416e2e785f69fdb015c12b4fd7a52a1adc35a90a29c57148426548458d3a21143124e0d88be168c4e5d4350c5525be102842e8c6746dc3194953857244f24a6d3730cdd25262a090b492870814205842e92070fbca9f48f780ae38b241dc5931076521c7fc48e7963e0efc5ce48dd85aa0b1c045489983ae020c08590829127075c0c947bb8c7e3f0a3dcc3a123191c7e083806303d2416a2c6c085065e038a11cc2dd05b208e4337442b83a644c21bcc1070bfa51f206cc42b0dbe1c7c06c932112260f044568379245a10ac36f871f01b24c8448983c1115a0de40338063002a00842c682ad2382095a331c53110d1163638f89d10e3e03649908913078222b41ac833711f626e499d9293108626da1bcc9cb06f223749ef89b886f3272c033806306b20ab411e87ba81b31c7c215858d11f6019c0328957077e0f2448988ad077a0ee449486db06f21bec7eb859101b2272c33187b91c7a27423dcc9290df640dc34089b911ba184c3dc47bb921626e2331c06500c607ac33140d9aa860ef447d80db01b2035c06480210f76274433c86710cde1c1416c85e906ba1304a3647bb877a24a4aa1806700ca0ecc29986fb07de1eec3d4913d05724a647ce890d11b91eee34c806900ce018c38e8f9d11ba19f475186710ca638aa38fc71f0856163447d806700ca166c37283cb07860f343dd88e711320ef41d9954312320fbc44989530dea14cc42c885f0f4a1c7489e82b911ee240c4a6890d8cfa19c2481c06900ce1a743438ea3129123de06c80c900ce018c00a802106e6095c156489391f6163438f842b07860f343dd83cb00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x336c65d8ca51a5e01f419082952c1b145c43955d58a36055423f80291091324ead28c6101ce0d841ae94470732580c690848d1a26146c9b6803b0d921b3c1b18c85076e324cb068fba99270bdc87f8cbb03c20a548758c92ab4b1b2c36486cf06ba0d843408c3f288e569422996050c8a0c3c689928f09165752b07c14318455836017801d1249582e1cc9446ac0b580c1ae836300ea0074b02560982ca581e1dc9446ac0b3eec69056038d021494355560180a2563aaffc6df08d2015c27e844508dd57f6292850118aa33dc923873309b233ea349c3210d253bae77582951b2157ee1f581e107c957e61038606abef2a0c1238b10abeb048c0c955f3892212246d555f1803657be017846ea57b07cc81851618aae4af245dc3cb117545168b088e3256925061e58940930f021c042914492e725cc2cb85a1130d25ce4b5859b12e5579e04180870b8e4b2c0408029002e3f54af355ed8dae1b4c32255eb8a6217ea498c3cb126157a62a985970ad94586040808522c1238e00b802711c60952af3c46f09f5441e25591070b615796043808525d5578e36a86d90c89578613982b4abbb024c27252b58102021495a55bbabba56eaaefd5bb041a577421b4e498102005c042802704aa0c222d9c5570b6538067008e48abbb101c1ac8012abb7034c0688013083d4eae36a93aaa2e3031c8b855d9870a3beaaebd4592b8556eea2c91d50025566e854954eaa271bbc986438f805e00b41c746658dee155c25594db105e1992a1ac6e526b5502e01685610ef317243bc85c2a6b750d478b51a5827a48f285cd0af059651aa857c0310322516a738c465097a4692655c4b90bb6170a4b6c96d061922f616788bd061e03fc05640418b3601024eec64f1fba19ba4ccc99907960e5401b95bb006e0e544cc83c313ba3f5c58249dd93ba548a63dd0af03f926664ee8cab133210dc5c149998dbe2f2c19b8cab072a277409486c91ce231ec14c82a502de566c5c181bf037210cc1ac808902f249141f78ab328162d0c17a89992a9d31ee1ca8e71195627740948c7b0372566a63dcc1902f231ec5c1843308020fbc85c8b4298f72c2c922816f18f60a7c1d08ca69ce339c48bcca6b07822c2a738ccab1ce20e544ee80370252566c4c78b83037e06e42198401081603fc0bc83ef065a2d0c071954f0f4e1fac8bc8cb717da1b7c2d4845f0c12176c9bf8be09957277409495132b3606e49ad8395192a109465581e1065a00dc738898f220a32dc36f85a92b731784304535baa26277409483c92bb6566c0df84210d921b3c37f8a6b05320a9c1da832d0d564d6aa89d5db07920e544ee95d72bba00dcaec81290dbe2f2c5f6959b14d606fc22f804f2a2656e424895df0852326c8818c9cabbf1b7c66f910319c1544e36486cf02ca544aaeecca908523252aedc3bf1615576667284291941575e64f842919c55756ae783b8aba71b2c364865d0ca65746150864e983b30fc60e8d20ab9f059469455c78c1216a2ae0c5f1039207eaadccc29085230c286bcb7502622832705d0d70e65298e37f86ae93bb298c73889dd0d961bfc5f6959b131e0e544858bf11c1653b44a68ec29c17298cadc8b83077e2c2c70589dd006e5702705c037072a34a40b68e0aab83197432995c702c6347467280f92b8157362488cae94c70f2c5318b7b006e572e1ca8fd6ab8f1b2436795c70771572625d866eab8f19741398652ab6b1b3c37f808501023bec186801294c7277401b86ff2b7a34746728a630d5e56d2ae2c407081a570e9708012ab6b197432980f92b7a00dc36f95b52b8318b414186c90d9e0e641398cc907720c5c132816120d630ec391915494c7298cadec6df043616a2705cd21197630fc441c491092e220c6894c1d8922344a531c0371a51277619b81eb006e0e544ee95bd2b3656e41078b83077e2c2c53183ef2b7e307470555bf8dbe16a2adec3cb13ba0e5401b86df2b6a298c21695bb9fae2dea531c6c90d9e0edc1da8163053232da4eeca63298204c4adc83cd041a2772adcc20d2b35530652894c0ab6f124468755b587860f2c57b8adb026208344f654798c9e1962725c6df28f21b7ca3b49698d9e009c042801701023bec4928012806f392c020803714c625a41068a530b4253024b4c03714c6392c4b485a12b3556ce2df8fd8ab6303cc0788ce2ab5f43941a555a984460a24131558997b209145344e4b8082083c10d959b07965622020c591025201040bb49d789ca249c31540418252275c0204a638dbe298c1e68bca808316440b886df0082392ca3349d7806e1644094856908a606fcad4860d2086326c68285690b2204a437f84532b4a19740df95a90c1a410c3548cad13ae3152ad4c1310b3e168c50c49d7834a0c444eb55a58092095411582510dfe114c7e7830c97a31aa432e4a658dbe2f441228a64ab3b13ac08085190a91311e10a8606983f416431248839a0a015cac74037806e164409486df183e220c0bb4c1f806e307c21b8fcf0556311a60fc6df1107086ca3340378d961b2401b8c1f054601c4ace958f1106568e3278652983f00dc038959d2b1e1b7c23484571a26123c69084f3183e0a6c623c3951975307e6308c1f02521b2c364864b2b4605840208ca5037e168c0d28c471c7e287aad1cccb0d921b3c64283b90742568c585559dab3a) (q (ReplayFast.packedGroup 6 0xc3c01f918503d20544290956d186e268c26c83e30132309c0d0817ea43f071407b86df05f2238c0d98c2f184e01f408a8713064231028c6c35d06c2511c1ae804100921fe485b8c6900ce07ac36486cf06c60d4434083b700ea006c022827b061e46140f481512ada10544d151858dbe571a024c0490e6542de020835d06c2511c1d5888498d301046348c738d520c046398df5803a3eea639d18d187d31a6354804106021b2c364835d06c60d44322827b003601d461f47f983d60d741b187f918e631a466e95950d5234a2639c1eb0c1a01040338c732b2a07ac30687f906ba0d84a238d1d2c0a05540a885232b1a343c8c3848919fd31ce3fc835d06c607ac634d23702e11fe60f587f902e91cce1148254808307ac020836106ba0c04616873319921b2436794470772057466e8c69006f00dc52947338d921b3cb04404183d61b2c364835d06c21ccc0328041288e05540a887f92b7e14ec304958d0a4651e23fcc06506c20d74180944702aa05440f58c3b19ba584cac48c3880831ccc03281eb06ba0d840ae816519ba0104639944714a605542f981512c2631c2020c1eb0e661a041b0835d02ca33740328145288e294c0aa8151006e530436486df0082293c37285530e0a17342c587f91be9010636586c90dbe1c14696851d2b1a1484291918709f2343c7518cff0c624e7c60640378dbe00dc020859328113376032860d0c0e14ec0f3815094cb0074243473386ba0d84b0343018dbe02b43998cdd19e60204180835d06c60d441b090b702c644540ec9185041e29948cec39518e5461610f853b0c0a148c8c2849b0926342a8c2d5b71a3942dea2386df19e601ac36486cf02e60edc85b930b0e0942de36f820f0b5133ce0da88e299bb337439980810d921b3c1ae836306c2511c3a486a90c1a1824679815f076e0ee40f485e121f533ce66e836106ba1d243548609288e33cc035816f18e201940aa849102a2148c6374cf3872a0c0266ec73300d602b436f8cdd11c633c62d4817699bb56fc0ce836106ba294c1808295288e1ccc17c8081007201ac367835128f605d41f5806502aa05445328ca119b233748c28d1d19e242644f14cdd87321b2407985ed00de148c391906b0e0e0eac6648d2d1026343a532ca652981322e28b881698cb34c4689863119951cce18080390dbe0d7417187490d5219643168c6518b634940738c8b198e18fc685848d19fa11a426a87330e621c9c6794c8b81ce322a632c35d0e92196418080f30922319466e803919e70a540374cdd8922125c36f82e30e4a1cbc39984d509b211a467d8fdd19ed31963168c6518ae18fc6288c8b851231f6873876b2629238e02681428e5b014436f921e807b1b7c01e430186ba1a0466e88e30e9219643968301195a32ccb0095cc8e5b1b7c3968cad196611a424884fd1fba32ba396c6cb05c60bdcaff867119fa14046688d0909220c8467b95fd0c7e491c3968cc319f642dc11382c2928b01540a148e399ba238c18084971965238e66e84570d021404471849718b5238e1ae86990e92125c246865919663494685862d05ee335cab08321248e346421e84db128905461b1868121fa43fc04088e3061d02b6056835100560d7436486cf02a2045c1b09447077209ec1cc811919e64ebc01680190dbe1a0466e8d031a3e00e414a846f18fa125cb0b4c7d991643ac63e4d1fab9a32ca056c35d0d921b3c0a8811706c2511c1db813519e600b400c801f004a0d8c34080f301de039c0568c9f19bb1aa43a440ad8dbe22040ed8169043e14ec3028c5b08de148427c80ac82a333cc03586cf0d9a33740a8812703ae05ba681c63f0d5533761ae83612baa0d749d78cf32c22007c01290fd2c2a00b400c8cdd19661b7c2378497195933d62f585a899bb1b3c366812706c20d7408893af19e658441a8801f004a43f4b0a8d03005a006401586df0d02347c23786ab0cb2586466e872321ce125c2488cc30c7e33da66ec6590c5a140c36487450f9e337467a919d2c37148c382519d8c5a1b2c3648699283a0e6482b80bf0d2933d66848ccf091a18fc68b4cdda0d61d14144919d2b524c54846839919ea490c66e5619892e31f268fccf306ba4ebcb08801f004a43f4b0a8d03005a006464096190e46016c36f846f19fa348432c8d25091a342c28f85230c7e346468f8cc703a60c9493f561999e600b400c86df06ba439c3a48cc708de196431f8cfd2c2f12346854d0381e6340c63856158dbe14ec2d4561199e601ac1ae83612c21584e36f853b28cd5846aea8172ab1317cc5294cf386ba00641b1807519e52996ac48a650b2e30141228a70ab131b7c2c9859b2b11581e36486cf2c0d581668e85ed14a5580e36783b8abab054ca234cf399e630e4ad2c6a9187d33ce1b0835d0032511c0a9802d0d921b3c36f960308de19646198489186a18fc1dc4749ac061d246904c93809601d23a4cc931a0a1d241ae86df08d2410c29e8cf2a6db4a3c946830e99e756fc61f8d13092634a23a4d6051926580c36586df06ba0d441b0868105c634146908c3f288e11a4ac7960100b61354273801b002e00cc02b8c611a62346c3378849061e039c28882e103821d24209832719e5324ead296031a4234c42468d130a360d841ae944726da1b2436783512baa32141db8c9301020be4180888122be) (ReplayFast.packedGroup 6 0x97c82a92e699e7373c1d08cf29fdf074402e83a30012424485690b1001a099a004c00700124caa1a3c69b01f20c4c19983311b9e37446de8e5f1b9a42347f78346ac470c4c195832d1b9e375411383a325d3099c3a592e8ac431a6434d854d1bb9587e0e281c72c2f371c1d58dd4a9730eac0ac811f297158460868ddd2c2a03940828d330212372cb088dcf00fa033c0668c432c3a3764b0b827b05020a0c439831f1baa0e941d694b0ac3b0414699810d2c3312446ee5617805e033c24356158a0a141cb09cddb24563762b08c1c5063a1ec2b05c58726d9582632f82e0ac0f05b46eb9605892a377aaffc63f249a121aafec063020a038aaeac491092637742fe8ddeab9b0c9c6f255c787a2565e0ce81928e67015c399558d821a377498dc4971bad00ce6e9829703d601ac087817701ca4644aa58033000a373464a931b1b9e08a414e8254875f01f418f90908187571c1d78d330176030c28194fb20eb0e6462191351efe11fc6eb862d0de6113c01d83a91b9e0a3c83a43af82ca0eba880c317063a374c8808dd0875f310c0b095971bba56346ea83a7075e53ec2278fbaab8f565c6ee55b79fba376aad2d2612b2f142c6f2558d82ee372c0aa80650a06377c2128e4d29f73764988c5151bc939367268fbb27264c446f3cde729f5494687992509277019c621954b00de37340198229007600c48798dd686930184282807f01ee12242478dd71bbe012c8c38dd328f6562440b87610f1651e4299842906960d24145829105c6373c49d8dccab1307140b28dc6aac30eac6e75431a8623782a78c6311bc951ee18d8de4a8f310a40fd54318b0e160c6e3941182ca377a9d7c5831b8e058c6ef536d82b2371a924d249019e00bc24393598c7e378a681c5131a0637821fecdd508460ff298ec48b1bae410c3bfc2a31bc5052e3bf81611b8e4c746e9814b1b9e0a8c0b68ddf0206324c9aac48b1bad052e18d85151cbe18c41d082650ee21dd47f287c726aa052a98ed1871bae05b42458dde8eff33cc2c2877ea61712442478d330eff05b46ef434785ca0a141a346938cc2493c3bf87b70d25499e98e8074a48f0a7ca0880748d1f1484abe4413a51e46dc03383ab0826491c6e344138e9a202c8db928f0c5a0cbc065841303d20dd44d18de10d32197c6f285170d1d491e33586f30732491c0f09236a48f43fcab68704a46f41c46e4521f887a324c6eb5185a31a374404291851a6610842148dd3065a041490f8dc900f63e3c7f183a10446371c6e6917b054a0bdca78521f820a0cb48c68dd100c6020c0f080e324860e643788f8f00fe376c2908704a31b01f49ac518580be46148c690b700fa01ec21083991ba2490c6e44c9580ae310c0e081c9038e07140e18de11baa371c6e4851d0bfa0194041811d0bd2491438185bd074e08b464a518da5da1d9c3d881f51b8e067485b839d1baa461403e807b1ba2372408e927aa30b205c7f18723000a4642888c07d00fe37446ed851924b142de1328f8f20d60004ad3503fa24e378a72fc285051a378c6e68d331b7a449c6ee4dbd8516378c2488d33064a18c424790891bbe040c0b28dcb1b8e10a41d088d91fde09926d4c4e72861340e28685071bb63774043871e99e705846e34cdd83aa07346f085bf1b9123264648dc69943310c380493b8536444223bc07b02f20794032893b1a6605940b08ddf1b96123c24581c31bba375c6f18107224e410c28e918724b2373414182a31ba637441728dcf062e03d446a908d08ee1e2a49dc1e5092612342488ddf1bae377428e85fd127617a400c802d024211b427385c8992b43cc0184c739f9e0a1c6e64c698c6210ec28a847a98cf02740df4c4d8af647a49184c2981c61c1428e86ae984f10543834b49969236a42488f68969312242468dbc82a31bdc0a8417f82fe09fa3a4ccb3195a1374626430181de07d20bfd389056d054637c86fb169102b69338e5a8083010472f84db1bb9010626e84d71bb500de1b0835d060200dca23804118521b24367817f187602b41dc806503b20544b0987490d961b2436f865928ce40fc32740ad806e0c04ad28041060200dc614835d015a1a046338d03184d319e36f936d251a33cc61583951845309e01b830102fe565c61d417f806e0c041b0835d008230a4a2386c90d9e1a040b4816318460ee41b18999184e05fc61a4c279a061fe632c86aa82ff309436f817e86c7180cadf417f8b0e16a42ff8c3c806f0d741b0944702fe01041ae8361184e0d8c0b08cdd18ce00dc6504363984e1fe41b0835d02fe018c05686cb0d921b3c1b183510d0205c41dc83b70092076c0a88453249a0c3c32286a918d2087c0de83e3208217944f14c698bc21812613c35d02fe010436486cf02da05941dc8049192a0e5463347f986ba1b24367868108a61fe40b283b926da31cc68147f980821fe40b08cdd2b2a32823fcc35d06c601d400e84530d921b3c34083b926da3eec681417f86ba0d8c91b404186ba0d84b0581eb216e46340b7835d0602463485b8c2518d230e402080ad06a21a040bf8d0326da09ec90f802f0a06121a0bfc6c90d9e42dc1b0835d06024634a2383b7184a31a461c8041015a1a0461a8507243e4db413a817f00a609520bfc04106ba0c048c6868126da30846348c3901ee42dc61287f900ce07ac1a882e31856))) (q (ReplayFast.packedGroup 6 0x3c6e781c101be032c146842700da07ec2f5854d001e373c191805f03821a644358de519161e2a036c2f71b8e07646e580ef03be372403d81e71bc2003c6e7832300be07043b08767102e4bb4289862d00da376217bc00f1b9e0e8c19181c105ee0fd46e580ef0f610bde0078dcf0e9a4154147800f1b9e0e8c6f181c101ba19349ce904f01e237340abcdd11ba60bdc43840b5846e0b82036c50f22d9003e03681c120a21d140078dd3053e34cc05a963500b626146ea8de10e4e055c6e580ef2c5e371c0ef8dc900f63794b15851721210c5606f80cb0a99055e0ec83cf07e9003e007814981ea03c408acdcb029634ca05ac06d03ca02d2007c00f0852108c6e581db1ba9003e007878f0e4e3f9a007c33702ae01b400789db022a37642098dcd056e18fc7cd8dd1062a43b208ac9db20a21d14036800f0292375418c834308260b8c18c8d3320a21f3c3d78157038203746e6811505ca0e7c6e88dc704623e6c16d81e70c5a197c6f091431bc905260e081e503c207a46e3925302923782828c7231fcf26144ed8d329c9f0c5417288d493b71dfc036498580da378c150829d1ba637343d0c0f12a95104e14e8de287eb07640eb92371b8d04560788423063255341fa82e305ca04520abc06d02aa02d66e380b51bc904566e883d10775035e2428dd880db045406b8d3302aa01b206bc0d7022a07646e580ef00b6079c6f081e51baa003c0e0806f0e4e055c8db8dd1075e088628b8de482af055408a40d7822a037406b80d1188600e401d8dcd1bae08a413d82790de60ea40ab9250822b04546f1806d1bca371c11080dd2492102e31f827a822b371c69981152c5e371a08acdcb03b637540ee8de103ae372406e840b04f609e431683991bca41c428b83270e9a04543da880b01e24142205cdcb03b637540eb8dc9001e037c06e80d701a2311411982311ba20fb41e98ec31c9e276a160c0df0196261403a406d81960374933400f81960374141806d1b8e003c160827f02ca377c6f18c930c7e556a160c06d02aa371a036c283058201b400742c18506037413c801b019601d4007406d80da0a0c6f1863f1bca08866ec85150196324c6eb8399091237748938dcd1fce1e846ea406d8506032c06e924a801f03746998de3001e4a1cb03400f9bc634cc02d81c101960374316863f0c7a37946ec8515001e371c0f281df03b237546e48dcb064e01ec077848d0e761d046eb909f10161a5434c806d04f246dc1108dd105820b8c19e83711ba501b606b80d1188609d414a83a902ae49446e6400f9bc6379431f8dd90a2a34cc036800f1bc20774abe406d9a66037413c82292c0d003e6ec85871bca18b40e080df01960e640a6874f0f8e12443c9847b1bba376c036848d0872002c00787131bae0c9c18d832109ce37546e98dd1099a102c209563583ce07746e3957dac5e372a3e1c8090f8541468288dd2816b0a0c05a81db2afa372a05ac77f1baa0a0c69996350002001c05a806f10df1c8c3a2886eac6b34cc6ea83272c5e372c0eb81dd1b92378428b96350072373414c811501e2374ab1ac1dd1bc2145c193828300ba0704824963181e2374cb14c2a11bc555f60f08dc900f61dfc699962b2c5255f4b18562983d2378428b81e11b9201ec92981c101be037469980ef2c563d3cb148dd8ac6701ec3894c49a68e312403e800b1ba211ec316928eac6308a46e6562f83d658b60a2816e822b045403d81c1073e1c4ab15c0df0196035c19083271ba2375476f81e502dd58a603d87390076583689a8dd6ab4f3f8c40b80052b4d55f60ed81e91b9658346f053a98b764ea4abe562780ea34cab12c1e502b1581e14a8dccab83058c6e5518581e657028b8c2a32bfd422ea7882230296372c07b81c504c61dc48459185221f0c946f24fe78666041c0a58dcb038a45c482180750e3e375c00d8de1087609ec2c3862d1fcd340e0fa8dd50296372c0e28283050e0a448b88de31b9e374c8c38333020a491c03a8dd71a060e6400d843b04f618b43b78ddd0e3e37842c38fe79fce05323b7d18707f312246eb41f58ede3774030814b1b96071428380f7073e109484596070e9a41fc3da8765075e07d41fc807b221d0fe60d58757215226c41fc56078296372c0e2806120ae001c887d5cd0189422e0a58dcb01ee07146228fe50ece41c496d81f484bf0e7c11182870646097c679c77121623f948488a55800e415a3b7c39f0296372c21281c50f42373c111828706461dbc12f47a18296372c21283ef038a378c151910f1ba610bc18c8dd30522226c0308a55048e4c4483e43cf873e371a0a5cde30296040c1e78dcf054657fc00e8074879f040c8448dcd2c0e0a0c6798dd52a721dc43d08fe50556374c211839d02c2371c8458ddf1baa07441e7859d0299581e081816d192601d46ef8dd7003a1254995cfbb1bb94b9e9d08dcc99e74b9c679516da456376a845c1d10632108c0b68d3301e20a5c8b6908a868b0b8c1a24cf399e6052e6ec814b1bc933ce03181031dbe37448448dcd26560aac6e9831d04460a0c12d8cf304be1db484f924f1bca1984adb532b820605b464980751bbe007423f955aa5cf4b9c6e782a30c7e4932973c51f0a36377429185031bca4b9c6e991872c0d4b9e19281032112376c03f8de11bba0a2c07c8dcd0446096c0b08cf31b8e) (q (ReplayFast.packedGroup 6 0x374411383d30ef60b143308ddb14aa03143aa81830b563f6c3864a55805a276e28585151bba3eec6ec477b80f602e4088877b213e1d5439d81830a2a14442d58dd91fe6376a321c3e705c10ffe96c87710f660ffa05fc153017d19063bf81f4817f048408f802b18860a0405f8dd9064f190432186dc817f00ac13c811d1b9202e405f877f1a6658c419381cf1bc21474b0c45b587a25822193c77f1a66379428a8061050601ec19340bf805609e405f877f1a6502fe012801f001e038c072802b1bca14540308279050604746e4807b017202fc193d0490072378c14e8dcc817f009400f800f01c6070c6e5849124c102e66f28a5513b60c4c015832706420c6c6ea8dd11ba602e464580bf05f758a413d40bfa35609cc33c867d05f6100416c40b98636374c05f8a5513b60c4c01580b9050209e41509512817329541908dd10cda0c6c6e983271baa02fc6ec89db01720c4c0158c4307320e241d583ad0dba371c2b181251b9216d43228e4f1a66144c3b78ddc9c9f12346eb8fbd2c3116d613d928d05060a7c6e68d33007243aa05fc0bf1bb6147c0abc02d08fd02fe52a89db0056128cae68dd5017e3794190831b1ba2374c801867d0cde16d46f140bf87a2393c1cc89db017e04441d58dc71fce34cc82b87470ea6055c2918de51bc20c844518dd107c637220abc02502ae37927f3c02d2656393c4ed83ad07121f3c4ed4e4f93b60c4c0159359050129564ed83130056379418d8dd314aa322eb14827894ab276c6f283211ba2268c19384151ba9276e8878dce930b1c14368866e90e300bc241486b864a161c31892e890c7017402f95611b8d1f3e62184971bae43cc2488dd91bc618fc241478b80be0454147839d209e42c41d781c703a21cf66e58dc702c6126c6ef45279b9e088c6ec93130eea42c482a87c70a4e50c46e78dd904464c4c3b88fe521621454192805f0296372c17b8ddd022a1cf46ef81652b12371c84883a114a91cf62478dd88a4f1454192863100be052c6e58c6908f6375c005804b0a4e378417b8ddd022a123c3a095891bbd149e0a58dcb0392424407280f500ea374c1558de28a270aac5e8444b85560a7c3244379884204542168dcb0392418c8c242c386420b0a191c2911b990bde1608dd90296372c28e810705ee377cac485fd0a9a378c89386a91b9a374c148814b1b961aa46e980f51bca0c6c28a91271b9a1a64083806100c6003c1918dcf0b1a374403e82e520950c8e3548dd31bca0c6c8938dcd020e0c8a17bcde30582376417b8dd3230e4d5217bd1271b9a041c28e82c11bb251ec17b904305060a8c6e78de50647052c6e58429044603d4031800f26261dc485887670f1e393c1a58dd12c4249642f58dd5038e07ea17bd55b0583052c6e58063001e148c8a0802d003a110c2258de30e7a374c17b82c102e2377c2148e4d02b10bde00e873d1ba6112c6ed807f0886375c6ee85052c0a51ec0a58dcb01ea4524ac4863f1bca373c34d805f102e10a414590aa858317f41bc8fc10cfe13fa110d3591b9d055e0078313063657f46e9406da0aa4b62007c1c1001e373c0368ddd022a144c699814b1b96055c6f081e703d2078c6e38dd51b92494c19183a300f61c4c29382f682af01b46ee85131a66052c6e585f10a1204540078dcf00be07040ab8dc703ca077c6ea8dc9064601ec06287670581055e0368ddd0a12144c69981571bb2037c3c581e11baa1f3c110478b801e373c2898d330f160c5c6e98fcf1b9a088c6e481571bb2037c1d0913f050e1d3482a82630f9f18b4242478b9b9201ec929806d1bba142408a800f1b9e07041d087128a2701b46ee81571bb2037c212c4972c190fd67ee8dd885ef10943f242c1884a07ea110c00f1b9e01b46ee81150442070419181571bb20e8c7c78283058108860ab8dd901be01fc6ed844b08fd045607980f70229055e0368ddd02ae07d62488d3282af055c6e3816500da37740eec48f1bbd055e0368ddd0a0e003c6e781c102ae372c07b81dd0b0e37840f481e31baa37249298323074658ca0eec06d1bba055c6e580f70a0e07746ea81e11b924a040078dcf062e374c0ee8dd500da377428384911a66003c6e78fcf1b9a0a1c1d0908a83bb01b46ee84911a66032c6f1908903ea37320abc06d1bba141c0078dcf0296075c0ee81db1a6637246f08dd501e6161c431406d9bc601b4699814b1b96003c6e78c430442374c18b80f502ad088606580dd05561aa41b88fa52a7d055e0078dcf0a26378411082f700f6001c6e481df03c2371c6ea815707460fd2289c51303ce371a289c1e31b9207a46ea800f1b9e0e8c86a83f58e96003c6e7806d1a66449c97342f780da34cc8938dcd001e373c02f81c1018a1d047f2905507ea0bdc6e343f5801e373c0f28dd5073a4e8217bc06d1a66449c6e6800f1b9e017c0e0815724a6078412f8dd482af003c6e781c122e501b60078dcf00da37540f281e11b8e37240ab8fe5227d055e6f1806d1baa07a46f081e103b6372c07782211b9201ec0078dcf00be070439490e71b9a03140078dcf01ba0c7418b815680db378c0078dcf0382037c065832305ee371c0ef81e703b237246f08dcb00f603bc0368dd30d5210941fa876103f617ac2a643f5801e373c02f81c10442205a036c2f71b8e07646e580ef03be372403d81e71bc2) (ReplayFast.packedGroup 6 0x3c194832d1ba23754113962307a60e8c435858510260ffc6f08ddf0eda04543a98ddd26ee060a110c1571bb203146e786310176371c11083a1039d088605d8dc7018a373c1d083fe839f055c6ec80bb1b8e044400f8025001e039408a80e31bba147428c8de11196376a062c02b039e03140a48dd306560bea062c3fb0176371c062833304423752062c07b0176371c0e580b900ba05e40e783fb018a3f940ab8dd9022200ac007828104f60e641c48641215a10ac0938ddd0b0a37842b18ddf0a3a17f42f443fb82ae53ea0e7c17902ae37640158477066612040e7827907324c441fd41cf8b5a374c0bc84770666120405d8dc7039601ec0ab8dd900ba02e46f281cf0efe145414e8d33102e3734391954a8b5b00ac2d69629218516b603d80bb1b8e072c05c817908ee0ccc24081571bb216b46ee850702220e6438945ad82f211dc199848100f6055c6ec80bb1b8e02e400f8025001e04348af80e31bc2140c7a744818c5a055c6ec80bb1b8e044400f80250056003c07281150292038c6ee8dd3039e147428c82a1218637846ed8399119511de05d81792a1e00ac6f184770292374c15090c307120eda23bcdd51bca02fc1ffc1571bb214541fdc0bb1b8e01ec0e5811101721c4a110c1cb00f6017405c8111018a3f9405f9056839f543caf186450dae049a0abc1cf02ae08821e7c0bb0742371a193c32d0662374c6e88149051a46320abc0bb1b8e0e840ab42258176371c00f8025001e08920e7c02d039e121a112d15f021a375487d83a31b9d073e0ab83990176371c01580e1050206061d08dce82af055c2918de10176371c28181d30a36377408a81110172147c6ed807f0e2504863a592d8817f0f3c05dcde5017602fc6e9832d06520cac6ea8dd11b9e04843b681810c5a0e7496c418182421db405d80bf1ba60cac6e7832d1baa0ca46e881811bb20e744094181817603842404121823a372405d80bf1ba60cb46ea83291ba20f4c1958dcf044e060407080b9022200b484f8753058a060c32f86610b56134c6ed40bf81760384090811f005a310c05f8dcf039e37641938486839f04746e480bb017e373c1998dd5065e37441e98181029201ec05c81cf1a66016c28a80c50f66108c1fd41cf823a372405d80bf1b9e0ccc6ea832f1ba20f4c08f83ed019a00648b58dd50296372c2138149066e08946e6829b085e28fa05fc0bb019a006405f8283051a589a0e6c1490c624d446e68dbd207e377205fc02d13b6017c0a48181017604746e4807b0242047c05c802d0e82415405f8dd5030204746e4807b01760384016847f1bb218c49c740bf81c20cc46e88227262602fc6ec41818176038408e8dc90242047c01681c31b96052c69980bf0ef6376205fcc4310ea378a05dc02d039a02ec23f8dd8817711dc6ed8de5039e009400f800f039a038c07280bb1baa02fc6e7805f023a372403d8121017200b431885150b5a372c0e1874107fe202c0c0865f0d2d11de6f281cf004a007c00781cd01c6039405d8dd5017e373c02f811d1b9201ec05c81110056144423b8dd90c6216b46e581c3018a1d041ff918d0eaa202c6f08dd1114616d434b45ada616498223bc1cd02ad0ffe02f807b1f1e1d041cc905508ed073e0e68121023e00b46218de3039e21d46ec41cf804a003c0e680bf1b9e379472f8dd32bfa12d20e6c0bf1b9e07340e78dd90baa37920e7c1cd050602fc6e7864307fe374428180cf00be04746e4807b0172148c28f8de11bb637940e785ad0e861f5c432921f096b0a3c69941cd817e373c32183ff1ba2140c02f811d1b9201ec05c84b51bb2148c28f8de11bb637940e785ad0cc21d0c3eb81cc896b12d432183ff1ba2140c05f8dcf023a372405c851b0a3a37646f28de10c62073c8c64643817e373c08e8121022a37746f2851b0a3a14646ec85cb0baa190c69980ef1b961dee0b184931bbd190e6e481151bba14646ed851d1bc216b428d8de50296372c07a8dd30c86144c32446438296372c07a8dd31b9e04546ee851b1bb218c453682a50a4e37322eace5f1ba60a3c6398d3287ff04746e483ff039e070c6f08dcb0a4614746ec8583a61637721ffc3ff0a3e14646ec84b59bba124424794111a650ffe08e8dc900f602e428180bf1b9e017c06287550e82415405d8dd5022200ac6ed83ff05c20f444518de10a4637640a9847687ff376c6f2850300f602e402f87430fae1d04405865f039a16b46f085230a3a37646ee8631087e1a4429784b0839b140c0168019096a12cc21e84d508da375a0c0c5c509a502ee08e8dc9039a0fbc05f8dcf023e02e4088801f004a00ac0078de507fe039408a80e31bba146c28e85191bb237846ed86310b5a1dec2c18ddf017620e43e9914310ba197c3218dd0817704546ee851d1bc214646ed85ad01761d5440481810baa07c4ae0477ba5061f0c41f43ff9bca1dec08e8dc900f602e40e680bf1b9e017c52a8741101600b46458de107fe18c42418dd887ff02e48a1865f07fd322e05f8dcf00be04746e4807b0172073452a874120aa00b48be8dd90c620e749c793a11cbe0a3c6e68dd31f9e34ca52ac5150a22584a3bdc6ef0ef50ffe08e8dc907de02fc6e7811f0056190c6e8839d07fd1dee6f2811d1b9207341f780bf1b9e017c03d8121023e02e4088802d0056310c36e86170c86)))) (q (q (ReplayFast.packedGroup 6 0x415c0e6834b000e14ac3a041219bca072c6e981571bba073c6ec81dd1bb2055c6ee81251b9e397c09041cf82ae377428581cb1ba651ec08a814b1b96053c6e381c500ba10a41608de10be207343b487610e2e205c46c807d000e0a2c6e887e51b9e0e648db41cb8296372c0ab8ddd022a053c6e381c500ba04146f2850b1f9e01d46e6801d02e2072c6ec95ff1b9e0e841928cf32741072e0ab8ddd029e371c23a81251a06149a0abc1571bca053c6e3814b1b96041c17b8de10a2e449c6e681c500ba018c007814928f6072c0e782a31b9e0e849d0825f216237548889090839f041c6fa8074839751ec0a48de5029e371c0a58dcb05ee378428b81c51bb2072c2c3801b00964d1c6eb8c690876373c23d82a30c5a31241cc827c839b0524a3c41cb9bca449c6e6810700ea0a0c1518526829f05946ef814f039637642478ddc8397053c6ec81651bbe449c6e68de50396374c148931d0a4d072e8c3955a829f0024007815902ca377c0a58dcb00c60b046f081c9029e377428d8e4d0852055e2898dd2829f053c6e99187092a375a0a7c14f28f60cdc0a58dcb022a1494004800f02ae37642148165058207ec6f0860b0ec23f740ac8ddb24fe218c217893c82af123ca08414f8296372c2f99410824b1dfc0a58dcb0692376c23a876f1ba60fe403180090096324c71680cf04520c8c6ec814b1b96053c6e78dbd0c62373498a90b10f1e04920a7cde30296372c1a48ddb010e1a6c18d80630a0e018408a800f0efe053c38b81651b8e0714214874111524fdc44d414f8296053a090cdd91b9e04846e682231bca12449898d332162052c3c7814f9b96049621488d8824336f46f2411183a60754b0b40118022378a062c3d1235902fe05f9629276102fe9468dcd007204246e5810d1bba016c072961f052a378c03782a10e4e4a3cb0a8dd1075e5844b0b40bb9ba249ec6e440b9919234ca036c06d091a3762036c32b0816378a008c2a110e209ea005d0411b9100260ab8dd9262237940048de100da002c09080c51b92055c6ec80bb1b8e02e4088801f004a003c0088dd3223a377405f8dcb038a124469995fd0a42376c03f907a817f01b40048de1003e03146e480111ba644746ee815726163762008c1571bb202fc6e7863100123784036800b024202ec6e380b9003e009472f8011038a07346e5406d824202fc6e781571bb202ec6e380b9024a01b46f286311fde375419683311ba6374472f8347211a37743ba87c7250631a46ed8fbd1bad01b60708121017e373c0048de102ae376405d8dc7022202dc08a81491bba374c1128329029e37946e8874d0c6201b2092cde5024a03146e480091bc216fc6ed85ab024202fc6e781571bb202ec6e380b90c623fbc3df8dd50cc20cc46e8412581c204840048de10176371c08880b7022a05246ee8dd3044a0ca40a78de51ba21d1c3e88124824302fc6e780091bc2055c6ec80bb1b8e003c2c28ddf024204540a4800b1bba374c07085fd044a0ca42f48de51ba218c496c8e97024904860ab8dd90176371c2c28ddf001237840628dc9003e009409081c503a2372c6ea81cb039b46c42c141cb8bfe03340708fd9081e062c4cb41218176371c05f8dcf0742379405d8dc70172044438981571bb202fc6e78631001237840628dc9005a01f403f88d31ba2376c29085bf09a619b475140bf8012378405f832f1ba2379403e80b90656374c0a480bb1b8e01741998dd503a21d0c3eb8125102e1d84070800f0242372c21381d1221617a2092c0c51b92055c6ec85ab0b7e21746ed4121817e0cbc6e8807d01720cac6e981490176371c02e83331baa07443a187d71bca03840048de1018a37240ab8dd9024216146ef85ff039a3f646ed85ab10b9048605f832b1ba6052405d8dc7066637540e8832f1ba201f409040bf817e34cc0628dc9024a00b400c801f004a00ac621877f04f209ec0e794ce817f072c05f41cf8c72378a0e6c5212b65072e0ab81838922376205fc0091bc2002c0628dc902ae376405d8dc700ba02e4088802d003e0094015800f1bba46c428e8dcb01c607140838d33017e16146ef85fd0bd216ac2df8ddb00fe10fc39d87390fa200ec01c84af1bae373426a8212817f00246f080c51b92055c6ec80bb1b8e02e4088907b00fe12346ed8dd70b7e3ef2005c01f004a003c072811501c614746ee40098b9a02fc0058399005600246e783331e7e0a02090c0b9022241ea005c0091b9e02fc19980bb1b8e074c0ab8dd90b0e03146e48125024602e4088802b188610ac3a787c7024242b403e807f001637446ed847b07c618b44d182810cda0eb436e4121805605240e781831ba502fe0048dcf0056375405f81210292374c19581cf030718b417d41219baa055c6ec81110176371c05f842b0e9e1f1c83f80091b9e074c2c380c51b92048c02e80b9005642b41d7800b1ba211ec197862d05021bc41db4009879e060c6e981571bb2379431881210176371c0e98587017204440e78009215904860ab8dd90176371c0888329065a37446ea83a3024210aa0c1cde5029202ec6e381d302ae37642c380b90c62397c008c7c5002211ea062cde5018a373c05d8dc7039601ec0ab8dd9017218c428a82210306374c0a481cd07fe34cc1d183271ba9060e11080e102ae37640628dcf0c6202ec6e381cb0222) (q (ReplayFast.packedGroup 6 0x2c090810902dd003e00581211a66003c6e9810d092e3772007c0c300f6372400383990022371c0e8800b024234cc004800f022a49846e5842720ae433c3a6819d0f6a031208ac121092e34ca061c3990022371c0e8800b01ca0484699805b102e42443b0907f018600446e381d1001603940908d3300b600240078ddd24c204346e58dd320e2109c8d48dc92b8e0c02061c0111b8e07440908d330732030c3878dd2822308a492840c3801603940908d3300b600446e381d1212241fc1cc8009001e042405f8dcb0de641c43e78dc9070a565c83240c18182424438990b1001a125c1338dd7092218b47e18dd88183002c0868ddd024234cc03e824f1ba102e6008825b076500ce20982788023002c07280c9018e04846998009001e310c0ac80111bb202e46e980331b9e0eac1d883a91baa0c64211829712761c8c39587af0e2e0d0c0608dcd0452494411040c185c6108c18c8399001603341728dd104620b641e883f6806700446ec94f10172374c18b81211a660a340088dd90012003c0ac80c30732002c072848d04ca42dc6eb849120d602f46f192610e4600cc6e540b980223764b0e800a8023002c06781211a6600440b191350172563408740b98012003c0ac800b01ca033c06481211a66310c08690751ba63eec7bf910106321864379814b1b9d00460058121002249840bb40119bbe048424d8d328017048469980b91bb2002c6ee80110182148c6f081c903a61cf2060c00b1bba02e46ec8121084a34ca008c00b1bba0484699931b0172376422180b91bb211fc05c8dd90a3e376c03f84830c5a055a005c0b91bb2002c3168f7e801704546ed8de50172376428d800f00d205240a792591ba219840888dcf044e03040088317024234cc1468009211a1db43ba909f0fa21edc162869107a21a642a484d5096616ac0be800a829304546ed807f02ae00440888dcf062e052408a8ddb00fe0484699805b018202e46ec828d0c5a3f146eb803b2091055e06080110222373c18b81211a660a340a4805b2b4d053e6ea81d51bc23b848a4411581720fd2060c0b91bb2379428895b6817300240078115018202e40618158822b0024007811507324db408a8111030104560888dcf02ae3774a7881211a660044146831704ca1dd43db8115029237942468dd70926377c8c18dcd192a372c0b18dc703a637847ea86990d2904560888dcf29e2004418b81211a660a340a48009001e02e40ac8399216d02e600881111b9e048405c4111824234cc08a8ddd030604546ee811101c204846998de30f764c6a08acde3022a43346ec411582220cbc6e8807d066637546f28313002205240908d3300b614540a781151bb636a422284e71f7a197c2368cdd00ae1d046e6877d249d045608883331baa0cbc6e88de50022052419b8661022a0a0c14e84230eed0456088832f1ba23794330814f0a2a0ccc6ea80e10022052419b81150e6637343bb8693084e1a64109414f82420884699411582420a5c699411180ce00440908d33001e04446ee90851bb6053c6ec82970229053e0888ddd00ce003c28d80e30052378c31f918a822b04446ee80670022003c25181151bc214742c680e31ba23794330814f0a3a048469995d50a99053e6f18dd102921a6435190a70ce6373414e88a6822b00440908d330926378c6ef8de503ba0c6c21f850d00fe05240908d3300b6002400790910e821f043da81150f2611ec6e3960b07560e641fe4115863605240908d3300b646f4391862d250e552c6e641119bc6072c0088149024234cc02d863f261e45246e68de100720a4c2848de510e20c6c14081112456376c03f90488023374c6f181cf022a373c195863f002104560908d33051e07ec6ee8dd3039e01a40a781211a66003c08a8dcd04fa3744846876d213e0a4412f8ddb010e038c1968de51baa142c3c5425f822a373413e8dd11ba6053c846876d213e0a4412f81fb1bba073c0348de3024234cc00784a30a0a1e2c6ea832d01c6229431b86771bca19844534291844e0c7403e825f03f637746e981cf024234cc02d80e10a06148c28f878b1bc2376c6f28dd505860de486f427d83f637746e98de3024234cc127c24f263504560fd8ddd1ba6053c08a425f83f637746e9814f1bc60a0c15382a11b9a373c08ac1150e4641ac98a8de4822b0484699811521cd07ee6e98de3039e146c6f2800f00d243fc6e88321110e13540a78ca109d213c46ed8dd70a22198421e84b10faa202c34b41cf9bc637640e781fb0d5215240908d33194213c411042259f4a1522110c48d1bad084e6e581211a66124c2a686031bbd07ee0e58ddc83eb048425a41cf9bb204846999619029e073c5e88de2839f038406d80d51bc60484699800f05060a9c1508dcd1b9e00e46f293150eea41ac3e387232322372c2488ddd213214646f08ddb0f264ebc941414f829e373c0fa8de30c5a073c6ee86a90ca507d6a788dd883bb07240e98dcb02c6371a0e7c62d024234cc24b936f1bad073603480e30052121a0a7c62d1bc60a840a786571bb9053e316814f039737640abc12103e9053e1958010824304846f1414ba9723752092c075249a2992062c0c5032504860a58dcb029e371c02e81c502ae377408a812105060aac15182a91ba6373c6e6947b08520e849d08771216241547f287670f1e) (ReplayFast.packedGroup 6 0x4723e0c4bd28151efe33c894c8f271e4c770478b81ba1e2a1a1c32b06851eee08292468f73185ca1347b786c244c23dac2872a711636033858c8f671a04a7541df8cf246aa0cdc1df03351ec608091b48f5f0c9484747978dee20b23c9d32727151e2e20794a48eff19e4a76477d8bce503a3bdc38728591dde221844d0afd1dd67ee939309f91dce77c91f483a316fc0e8476f80a6095a3b4c5bf1fb51d5636993a6839f073c5a48493091e122c6d341cf839e1d5424c84951b611d567ae849b1b45073e0e78f5e8ea70ccc13f474f9e7e0e8c770474d88c61684ab9474b90da40bc40e86b71dd91d1e2d29437101e204440d885b1d723bb23a1c81b1dda1aec38d469f8bea16c429284a309f11a362a98eb286730ce4346869e8e830cdc29286a08e7b535c7cb473b9f4a022a39cc71b0a66203c34585f48e671b6c369943b0b7a3fd2395c36528e51ca681786f50d76405238bc1790b911c4e13a823a8e1f17c47014695a8da45642bd4693a4724812348c13d02ed19b62d391e88caf1bc49b38385082a3a72326c17b1c31190e20b83e88c8348bc6d491f08c7b120c7bb46378c22182e7ef8eec8be71b248ad45f19d4e18922eac5a70c0d073e0e78f728b6b37fc2a486048b5b10f47cd83e48b0b015caf782568b0704c40d3452b88d211bc02884fc8a4f189c97184768a2f272471045118a222b9c1e58b248a230efc1e18ba08a1b179c2e385c303c25032284c0e30bca14162e385c323321b4c36b943b1d6a1c34921867689e313bc07185e71d2913be2f28704896b024c7d382f4896746ac33b867d0775120630b861b05c111ee16b823a88ef0df41cb444f855a10f61998280885703ec0b7442795120f0451544258df60dfc4264413848e206c3cb943f0c4d102e2cf845f24290ffe06186d722410ff62cd8faa87f7117c22e8ba887f3154c372929a87ef03a40738d6a87eb071486c43d38b32173c81543cf8ab61304abb857e87631bdc91343af8dde3af21d6c6e90fe620947664199832606640f185c2801f144400743499b4e13646d24347868e0d2452f43a5889e11fa1d1c33322c90de60e2894e8693116c52e434788be297207ec0fd01610d0e14f827a865f03c48c884292b5d0c9e3778708864714642654319837601340dc431380a6013c0de430190da1aec31242fb8d0240da17bc44f09050b9622e8182858b3bac14782871b090b060c6932924fa06ea148c5df289909f633d934084cf1b247d242618dde196212fc4c122dd093e5f58626846707a477042318cfa0b3c18742278d020934558411d88024f5c08e83b6844305541c28e308427119c2bf41fb8d721ad481241f58dca1b9c58086e10e0e103470f41dd8d060c420eacac3156e14c455541d3810e148493b4011802238bc70982e51c4d07460f194bc839f2d2424b8db283971a0434185488347184442241838956471496741819d7a284c071411180ce04420abc31d2319053e0868fd282970df41239587057e47640d1839682931a1c34e41218b2e498a08ac359086d035ea2b816e818b19f41678674818713048ba40c180623e7c57240bf8cf61a0c04540bd820202aa05dc0a508ce13fa05cc6f9294501b6341939480671b6436883b48023004479c82e91df9004617582e71ded003e21e925e8017014471640098976001e33d91aa800b13bc53340018022371c090962d0002002c084947b1ba5000600580012b4a00446e381212af9000600580c9018e048469980091886001c0008dcf000a0a0c00783a5075a0a5c14a8dd31b9a08a4088806d1bad003e141800b019a0484699827f208a37341498dd31bc6043431f81831bb9001600780070002373c00280111b8e002c07281211a66016c824800300721c4c6e6839900650016621807d00f637446e4823107c649048e089a28003001c0088dc7001603940908d3300b6311405c842100021c8c39480bb0ece372c0e28301102e01ec96d400183ea002c07281211a6601bc0078001000902ee83587450022371c00581211a66002410887b9227e02ea05cc1f5000e02e4002800f801600446e381c51b9649840e98de1024234cc24b8dd7261645346ec4005801e374c0fa80111b8e002c07280cf024234cc02d909120924d8c858800504c211e431680d6817300446e3800b01ca0484699807d00f602f46e88dc926e21dca007c0111b8e002c07281211a6604246e581c50f61001e0088dc70016039406781211a66016c6ea81d10172374c0868ddd000e373c1d191831bc603046e640078022371c0908d33001602e46e981091b96003c6ea80e5108e373401c80bf10e601bc003886e817f0484699800b017e04346ee82832186378c119863d0f9d02e600781211a6602e4149828d018a37341148dce8173002c07281211a6600446e38dd503a202e43268dce8173003c0908d33017200e46e680338452002c0668032817300446e38dd503a20484699805b00160394824800f1baa00446e3807d0002001c6e880b91b9a08ac062886f0185031600580cd024234cc141828d04f2373a061c00b01ca04840378d32817337540908d33000e00446e381d1001603941cf8114801f375405c8dcf0186003c6eb800900fa3744118807f1bb6002c06488f71b9a001c1cc80111b8e074407281211a6603146e98115a0ae4174aa540c58022))) (q (ReplayFast.packedGroup 6 0x3a7a4a9c3ef12a5263e00a952d06ca297a4bfc851103e52ea4bac8850e01257630891de92af1b7c9164939859e50a4062492f802a063496284c928b502ce0598895009a15fa494d4f7123303fc1b943e392320f8c89049198cf6130433940c38982030caa985c6922716a469548fd8da2306a45bc8b7243619ac47e48fb8dba23ce00a91248c8300542ad85dd0b4e37fc85a8c1b210615e48f8860521d21b4432084e70a920b5ca9e48cd84325492460d3011d4e498a45ac4c70a1122b60e8866e9143091c9498842913f1874715488b8cf21ab243dc217086921ce38383f98da209f21dec40d25450d262ee860683fb1be47d941f988ca15e206dc10906520dd206cc10d21f503261a48d3e8123123479140678c2a3822032c0911cda39ba011d2650de900863778c1a802b036400a89190b22019c42c8023077a00841ac81f9025224bc10d80651182104c4ba406590be1c7442c87e90ae24b3422f806480cf0ef499088f280cb0ef41b38337136a26544f386a08043008400a81f9025224642c8892f11420fe444f40638d6a1af494d401f88be22d200ac93912fe263c2a9806300ca0ef400a820d02de04a40fe85912896094c4944015911607f401183bd00ce0194031801f002a25fc0a1813102de07e421688fb0766244c01183bd004222b41b389d1019214cc06d42538df640920fec91901b1008e01183bd03fa094c10d80d884a70194031816f26d203620fec3bd041a10dc1de4023877a0194031954504a6008c48c81fc84a7019443941fd9e5640da034c4571fc1008e49c8023077a007c00a90730285008e1de806300ca05bc106932d004601a41de93210786257443d41f9877a0194031821b02dd01a61de806920e6222a034c97f00d2018c99681cf077a07e40b4843683f304c4011c06900c6352c72e8e5b091a3532010c021077a0f341418023002a26e40fe825303f243dc1b090370e0225fc23788cd282d0086141806700c60054010865d04aa0b1249cc92f01b121e6345887891e723cc37a428f850a30b2145d22d011507f600a802104a907e6145828f1b0d02de0fe80b703f124d62468ed084a70ef40338063002a0084936825305891c3e22f86110e1d24be2d38919877a0194031821b02e921fe2d584ca8eaf1be44364721815207721dec72100ca019c70783b307de1d5443f8063079605cc0ba812903d60ef406c89292336083c85a888b133a40c40bd959b0ead1c86707887f079603644c785a712fe154c37895430b2201a4033806500c63a8c38289c30b9a17fc810816f0e421fd243fc06700ca018c4ab8fad07661d541f780d9126a1b942ce86f510b21e943f483bd1232553c0bc90b5127205ec43f820f0cda05bc497812925990a2e0318d87050e0a2c6bd40db80ce019472983a11c89032606d80c9223d0e7e1cf839d1cf12ac65588f1e9bbf154c97b4ddd8c2e3a8a6edc27d0dae480a6ecc5971ff1375e10890089bab0b5c1f54dd380aa52726e8c819104642a43c4879f0295373e2ad8bd291e71b9437388f28a6b173c29a4dcd8bca4e6a6e5c0930a5a11742724dc786ca371a6e4c8c31b7e3a247ba4dc7842e10da6dec29d2b4536ce22e89ca9187230caf98db4885749142154da9847a3f5a6d3d28f276d14a634485290d39368e081816d192616026b5cd6b08fd35ce0bd89789ad7148c79f4d4f8dbe519c69447378f120bb22ddcf6d1eee12247c045358aae193214dc9ab0262204a04cc0990a69012614d8048868316ec29094e2801f1f44007433b86760d0456140998e6e0262699cf9f0afd049e0cb81268fb300b43ec43fd8dca0ff2681c5630ac200c2679d38516cd337653c8a2b067e296a650c29523213256084842d06e5322e30a8687220d31ce22e94ac821f01cc10c810e98d3150c3574c49819603342ee8e1a97932f246058bf30b262f7a622cf9b0559310eab48d63038a353a166c67d0c3e0b34338427b8ac6049a092c2a322e218fc0178125019a09ea5f5c1e107c257d202dc0f100b60c6c28a904897530334070923a972f187430f87c69693101c1f24b01835247c2048c3a101212b9e7b78f410cc23d9a558c3a11cfd29b63578705020e51f2533c6d30b892996086854c94bf10c4a9a843694bb47e44d94a558b824e642bd4a4d8daa1b643234a1389fa4e0c27c49fbaada17a2406c5951ff6473c24e43ad875a20342fa49e78a4a54924edc9970c2241624e4d1af1419265e3088eec929f0b3430f9508929b1bc42ee8708927b106c77043a5874a193a3a8c5990aae173c3a8493b84d60aca46cc61111a7117c97b45efa58e4b322c1c7a70f561fac3ae8803259a160c2f794829197194435648c98a621a82454c8b9210e425a453c6510f25229600b9548914714cc57e489b81020c2243ac02d003a050a439c015003e018caa3487182f615548ae937290df279c0988ac690d7015c881486584960934018486381ce4b0a42ec71b101e116c296859f243a17ec0d2890e909b29cc1e48b98908b0f2c526483f93f604c459f483995ae4e92416c79f08ed204e9638396901335cc5cb47e5a0da30423ebc1792411047e08f96248fab0a1c8a345898dca155c2e786f529ce16223e9c5cf0a5a060a3e7c47f0a463cfc24147c7826e04fc01847c582a63c6a3e1d459202112ce30b84b28e7741bc39d411d8712) (q (ReplayFast.packedGroup 6 0xfbc902525f86b24272925cf2b2495496610d9253a07a10cc3038f4f0c1949460ae8754a49f03740658370a49b0334070854aa0334a1480c854aa4971f1ca9945df8bbe1822924c20702dd491e2a1853b22f52eb62d08597175948ee0f99474a473525c0d45237a7a60c32914c5211425489e2a0853901c54356378841d21a9487e36f813d041e169c2c0860d26a6486e88481be97370f2c5cd5209803202ba5a8c6fb16a147e601782d8847308e4339404782e205d40238fbea3eb169c86347cf8eee1f3a100c2010865477e2ad9576a39f3cac36e51c780a206fa8e2c6df0ab61b728e1d18d006146ee36f8f2b201146e60b183b8a36b05541d951b18836038a8d7c2cb061546b67a786aaa35346a42bd857908ca1f1a8d4c55d1e561f1c2338580a323186c36b86190f8e15ea16fc30b05be0c328c7c67f27e14636ab1857a8c93191c32486192281422609e9088a2e7156c8b9518583d2038a348c20f0d21176e1c495148987176c2e18cab278a130c263935ea2fb105498b427b831609ea8b9c6df241e44ba5a8c6f716a145c611e812908ed204e2a98131102615b28b6c3c3247d45ae0348578a2bf08741b28436a28714c449041a7a31e069a4e0c52513814216340835d0615311e84280a921d926761ac903c8d2708549688693188d066e10781b9033605c228fd30d0a3e46aa16fc04f04a908de11b82de915b19e44ce87068cd319e4383870b0daa1b4445683e689b7184c3d387a9103a1e14418862923b2136c334471789461c5a6f0c6790dde185c6f081dea26317749e8512585f6449288fd11d223d449636f828aa23f2c640c0511d8bc657e24fdcf3f046627ea70dc5e11c3526764ce889ea2230d941a980e2a21f1bbc856510b9f1e0c22320c8ab027e190280bc55b243242d42ee9016a20b0afc8e15101842600c287fc34d06b6038a87ec9df08fe544a7e8c0cd1fa143de38581db13c50bfe2d3821e8363101c18282ff1dba06c41f450eda43215ec2af9432a1d710b438340c981924d3426b84dd1a8142e609e90b8a16f42dc38450e9881a576c7f250df8bc61c2a86ac5e30e1142ee968809f09ea4f142f08fe5240942e636f870121761b4c2ad855f041a42e40dc50bb8afe13dc85d5085a43215ec2c0855f0aba421285cd4ef0b821c2285bd1f129dd42be086909ca15b0ebc4c750ab9dca4272853c59b24d542662e78868a12304f410785a7037e18348848580a11f173c0a3508b827a1b7c10787010b4e181c3068c670bc2072a3a0c741267d422683b80c0a10f1ddc9d5508588da0144a19507b86e60cb438650758dae5432838c2af2bfa0aca1d2c6d70db60e92832c1e128bd418e336813d0b4e083c30385c1037141769de944a823b412c37893d71e2a04742f18194a0b3343438343c5878a3ce282ac6f123a5414620392faa097177448f4d3381fe02c200ac0151a65412600a952c9a0700546814b97802a2e5a432c01510c91f1e00a87c68f8b00543e24693802a1a4a278c01509e140fe00a93ee83a700540e9501d802a4b7a0c0c0150301405600a9084801700540055011802a494247bc01511ed030600a80c098530054614500d802a42e2804c015299d3fce00a90ae9fdf00548824e95802a3a527f3c01528d53b9600a8ee49fcb0054a954899802a22627efc01529f93b0e00a8ec28273005409c4e2d802a38b2202c015080925c600a89709fb30054a554203802a080a7eac01527ed3f1e00a94509f8b00549cb4edf802a3b7a7d9c01521fd3eb600a92589f4f00549344881802a22027cfc01524513e5e00a90fc9f1f00548dd4f73802a46e27b3c01523613d3e00a915e9e83005488e4f39802a4032071c01501c500c600a80309e5700547cf4f2392460b3c36c86d122de0fac0e887049e3f0a9c3574e218b2e1b947104f1b91e6248a775c71b03e6203c82d4ecd8bba480a764cfa520de061245ac23d1215142600a867f255a130412f88b51d72143416490fd203a142275cc67f0982097c13e82390da237fa759d3a301623abe07f86ae9baf005433c92ad245a1b2436584ef0e0e1c14337952b0b7e0dac10881b91bae06ecaaf86ae916b005407080cf01be22d274ec70b0e0a1b4c36886f10b8a490ca9e4e979316306a744c5dd23d539fe2ee8c1b11fa1c2c36986f12a7a490c85a4e798c221ba49f64e6fa332171a736c015015248f499f953b113206f272fc6f11835394e10d95249c9f005496b85372a561c2a726c5a928ce3da2722c5dd1c89389e2318e271c41391660d85b50da6420a718c0150dde0ebc74a4e2f88c61d34713c6b70d723a943124e21a7d24aa270fcec90bf5386e00a92d50a7a19fc2f18eae9c1f15041b586ae9c1314f486349499f4a1b2401b872111ca08ac4a482e11bff0cc43834949802a3e9401b92b511ca1b2c364867f0e0e1efc16486af12921c126fac6172a3d37962e681fc9bc714f433f8fa5006e1aba6f0cfdd2a3d361e1f7954e8e6f1cdc9574d7b8d0602a41874d4b815206f239bc737104534fe00a8ebd238e3aba4cec33104722674aa8489fa2de227ca9e4d2b8cf2185c0ef956d1f8e132c017941c94bf005433c86ab11164ab44c2866f22be1b4438349e7848a242a4e8c0150e0e1044a968ee528e5270e1f783d89373544c3dc8fc7096526d6337899d8da60d0438249958b22) (ReplayFast.packedGroup 6 0x3f7419892ea96731be437d86b5168e2cf459c874d168952d6aa88706a81b19e444586ab29ea00bc1914ecd8cf61bbc0038fdd1be922b645687048187177447e8ecd018650321ddc6ef07753b2e5cf8a2114ba30226b6d22b229247c249acd6d1d96125c49a4ea988c63aa4980426d8c3609b2a57c29101c50eee30b92550776191aa4cc0e10501521e28d9486a82304348c9949906e513a638085fd09d2170a9e1c57b0da64f0a7b4d41128c23da2a56cf7f0d5552ae01a8296a94b52d470b54a396a60afc55d517fa2fe13faa4ec0710559525ea1980af019641029fbcbdd27ee2d022b3c851243a4a5c40f8566a90703eca85547b80e605daa3cc1cf055216ea93cd59124f151d6039821902e951ce2ca8bd88b7716eca398f6b091e3d82a39c49509163dd26abcd5701215186a30946b17b131168d38c4486570adc19582b2a8df19ec337546b88b6117c5dd546188ba117c5d54f1f9e3e1aaa0fdc06303f54806329817ea3bf48048ef545f805a13243bc545ba46a304aa2bcfe50861514637c86fb16952d1e37c86fb168d50fe60b890b182150f64b98983135e164c4c9543b897e45d2a1bc531244950d622e845f153d21561908854a8630adc31f82aca2d30c9431887d49e9b3e2c5e1852d18153c1e2468f068c0f1834303810d22d2397628e85489cb7038406783709cb3501453b4e579dae124476948b3916654626a6ce571cb6123472e4d49892e12447a640ad9a923532020c041015a39626e1cdc32862126424a8dbea86336ac24d8f6aa85b13e49158dc88a9b027c2a64dc39eda3e0424b8dc2a85350ac2364f279eda54647938dc2a84f3f94385541d8cf613fa9b5c67913b936ee32c95409aaf0e846ab8dbb26d63562a0bc469039d50467c58bc317be3a046054aeb95d62bc2872c6710ce6021c4794435a186556421a506180aa11ba6c4c0e920c10d2e1a590e500dd02460488d88a81f2c1c8175045908e41142184f7b9eda370ca8c84971efe3e02793c4971f763e026cbc70112e21a12573cd9715ce12347bd4dc59b86218c7214d9b8a3629920f2c1e5086535f66bf8d83091235f26c4cd8f1b1212246c540918122125c2488f20812302447934d999b3212246cd4dbb892e1234743444f889e10c26cbcdbb1b2e19846e2535790c6455400048b391664d5aa05c51d0c0d3dee7bd8f710cc23d1231cc6392afd501653084ab14dd4f1e22f93c71e694fde15f8aaea7e33a6c21b53ef8a4611fc3e085e8a7db042c2a553d78a5e116caee52ab82ce4aaa9e9c45f295e380a9d7c851103e117c9d5c6250d824a5a9d4c68b2649203622d880c9c3714f470d8608929b10544a648cda1aa0ebc49e8971119a038a9d3c55b259a11142e450d1870a1f047ec5009a1a2407480440b58e4235ec19480b4a74b1b8c3728b7ca73b128ca3741fb83f640ba9ccc6f104e63cfc3288648a02f1bec9124977a73225da320c5a70c82405a9ccc3c30dee1c6c42c928d0dca167437a539788ae243a4ffc9ff15f54e5642c885b10360c02633c625174b1b042b74ba3810a0204187420b8416319a4d9cba50b362e8a3ebd5210fae26ca9c7c55728054e3681f86aea717115c9095385818e034c1b9537797d61b729b9c6f70c26307a8d7c02f06ba219434091ae9e773cec2c05371841e04f42d39460a67f173c34f52cd8ab653749cd4fdb88ae4f7206dc72101b635ea7a4c30f1e920c42540cfdb035101b699f8e2d00d91d063a0872094fb29f49668a80a6db14cc0a44bb58a662ed2195c32b05014da604e80e2a6c7173438553598eee120a256c687095943a62a8857e9ffb169c3494e0f8cfe383a348c5a70d2138be20390e89943168471745898b361622228c52108a132562cd8ffc97d71b545f54c7b865a32521d3c0391941047e1d3811e95cb1574572464d8df619321e9c6f907a52b860778c7a865f1bdc5704297852e0cba228c45127513136a808c4c9fe751647f948bd8cfa22f29aac59d28694036078954c91cf2b8c4734aad955a52da7f3d45920192e36a2c8fe680cf1ba40334b7f9af65014a9d4aad8b4616945564b71971a2dc49198b7ea6a31b4c1d2534d8b46167457b5347869a0aba5f5c6db17d642d29a0c0e300e6086470b532d8dba43cc2ba9536a65747eca008f3f081e3d9c3584aeb88be2baa59bc45f08ba2cda993c0a500b13e9e20c84171f4d4c6e80b815084db09b498d53218dee2c22568c6fb0dee2b4206bc20d01ad4c7601684cc83cb385c0f28174a6370b2c11d5317826257a2988c51d0e094c3e37286e716094c366e783ea822f05dc08b8174a6171b9c3718b16844f028c11352ed831e4ba42e386db1c454ba60c785c8a46f1a0491b87b682ff05fc15a52e78bce47c2524c6fb0dee2922971c2111fa92c1e3718b0695c70f0c1e58ae2a5bf07a421952db8d8218a2583c6e50dce2c1a96cc17903554b1e8ef9218a58b1a0c81b4beb8bba2fac384442b827a08340df842b03714b0e0bd95869c13169c704521b841e486c9c652b58d7a15aa946c3cb15b54a1e2ce85a3178d4a1680e8646a507085c7ea5281886210cc1028f38a4ff0374a1e4181a4ca1bc486a85a7030149f607d81bea4f71784071527786b649a603982b6a1e3107487852679dca549a029c04f00a606fa599c6fb0dee2cca932c41b2611340e68185c2a4c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384e2f284c70a091b1601193b50d89268e37791d306ce4ed432895c326551b167eb83c32bed100612386c48613194c1ac8e13056e0abc21891a706123e6c20089a29c2b19e470a4e45848e3f5a70ac6512421384e1ac867d270d07ee09881fa8e97091c25a46b588ba4e5437a86b50e95008e011821b2a45365e2d391df11552bae22f9494823b155c3264023823a086c575802314630f341e18a2f28fe28c2011c11d00462bc610d8aeb8b4e47d49e8851d131f52e4a5240238786008c57d947f15e1008e1e18023131e2c24ab4932127ba1d2c5754b3da69238547f04a37a7924ce24c7c6ef075e57944c743c79dbe442a011c023043628dc7cf8433080e0f1a51cc2470126384a51bc023079a0f0c5188a2f147228dc4ec83fb88c618440988e3f0d7a3aa2011c99d0046047432991f527a2539c72e4023aad2047410d8b0707f63914011952487f7512c37a902f10b21be437d8b471d262cf2011c11d0436512c0098b070ca6539c23485250bfa54fc7bf85491752146498891990d921b4481e83371b2e19dc7cd82b302ca3a1401183fb20d93a167b78f251e0a3d8475691691d09539e0398365056d52e60838548a20f0d941a995bb01c5047610d811d2b86441c2088fd50a7656e2a5ac6ef2a2509b6125826ca8bf156ca2f51af804e46ba16ec61b05b9187630e94ea88a31b5c228543b8c3a50ea0fcc55d03f134fe3408d3e9b7b36f432e54af8df238628c4c6f92311499e06392668ea31be43a8523786c248da26dc24709b527ee33c89fa99e71bec71f4845908a33ca6d1c1671b45160e0988582a81b0214202825883af075c9cd52b5891a33fa7a0c1bb037e0464a774a49a3564bac37f94b486af297c445867906c20d5c1b586ab202a1044383870b0daa1b247a085e71fea5032520c6fb1492562452051078e1617842f18f3908610f162ab9106823b101ca2c811d2af20f1406f94b8a3474b4426194ae917b0b3c45e92b529ce006490989230db2468c905558d88022692ac4c6df238152e6aeb843304123ce23f1c02b03290e3e1c787e2a92b168ca4a547f8b46116c5b8540b9f2a2e1c9d2902e9a0738b468141b7802e3b0c0db4ef381463bca8e3c13b238d4c6ea05860ca1972e1c8174b3387962cca256d31b274a432c428871d079616746c08b8116fa12b45ae50cba63640ba52bc3cd14ad3e561e58f94913b0f2c1e6889c9fcf10547f386569b4f1f1c909447b84d611ea66ec6f1082a369c8f94b7196e2216437a86b528fd2dc63f48cdc967f1bec37b8b3e941740bc37a86f710b21fa41e58a0b21962dc29d2c3cb27492e1e1e58b868e1b19bc1a0870c9fa33f44a5c5209828605da732c019028250ca389d2091e8d0e9610a8e6485bb0e1c38942378de6400416e823701c20e92ac2c16b290555fea4180d695971be437d8acaaafb1e2c16e44258c1e1092703c25d1c0d55de1e18a32946b0f3451a4f91879a0f0c7c85573880e19a2ab4c5a30b3a0f0c57b55638026443a076c3c31f2502660768098aac3178c10386089c17382c431549781be064c2e552b5917a014411841d982ee05cc0ec815899bb4ad438d4a43948650cc027949686770cec66e545b9216516aaafc45b2025544e30b92552abd18ee30b92550c7525aea1e9513204a40bc372896aaaa7554c36e555f8c2e553436e463baa9a18eaaadc9712a3e3e3c306555384763caaaa6cf3f06824baaaa5c5fd12e2106c3845455819651528c5c8b32316370aaa4c51d0e15551e0e8891e96531bbc4eec61713b90cee19d8ba106762ca2a40cbbb17fa12ac607463b8c2e1ee431d8ea28173173c05c519596ce2e7c2558b88948f0b54071422d845a4652522cb4f1682164c5a14a4386265202520ca43148e29146508a4087b70dfc1ed5545937e453a43ccb1b162221e457855438b3e4ebaa9cc6790d5d54de32c888a965f103c7704b29867a2a723a6cb2716522cbc3a68b30aa571bbc33e91ab1e7e1c1c29084110bd12e0e436902f0fd61ae437286e70ada2bda1f8cab307e22e0a56dd52b176d2b1656d8909158954d6a9a8b0b0dd22c7aa9ac6eb0dda2fba941c707082213bc9419048aa5b2acc0498bb0968b0d245a28c1a9bff19e48b7866f0da237faa95c59317612a3637c86fb1519549e7959532aa4310440c950df8822437aa7ed5851e7e3b8416494fc9a93352421489349b3f14cc1e94d9988be18aa6a4cd9f1a923662a8fc97109f954667539232aa2b19fc9569227271943c637890f0aa27264c4c1943d252137fe6ff9164976b14bc5da550f979611e45ed5165a2ca1c1aa85cbed17b248cc60255098de2435475e903f01c6150c08754a3a946303a596c6f90df62cb27b4cbef17b6164c6034e4788d2519c2d485451ed137c66f88e470001275e29789d6887b10f4383531da63a224aa06ca5f115a5034368953ca9fb178c20f54fb8df61bdc5ab54f795824f7455d54f184b21c1aa76c5551d5119c633886730c3a132aa26c5e7289953ae262866ea9cf22f402682308a0b14342825165a2ca1c125dec6f510b2206c3158fab246a2ef2a71c017297953761b48a12a9af0ee40ae82b2a99f0eac0ba54bd805211bca8e50c18de2106c86054b99f960ab25f4c6e50dc62fa2a5bc60f28dd466e05e84f8968b1b4c8cd90b48e9f1bbc30b8f3f1dc21d3c2f1864f083e) (q (ReplayFast.packedGroup 6 0x178c4f480cd013e14fc81a95072a3e015425f846e93d338bc4ba496da5a2393c9e2492fa5a24f1496b85371d290bc6178896d069e25c23f1c02f1e31002e899934300151c4e4f58fde8463063449781411ba6484a095c3a50e264102090c411081e3f9461486d10f7d04262348f6d1e9650d422e8b3708be0afc5d34047808e042456f85a5078604843f18047021225dc118812b15be25dc45f86e50dea216443087fd102a27a42ad8509240614442e6903a93d322fc77c89e920b607cca034231808e39149fa412ba18a08c4473823d02551f8e0238eff079f117c5b84109808e04242ce88be821304840238977018622fc37291cb1df1011e1e180471f260f3c09089f70dbe55e48e9944b1f4a479408486d5277a4efc5a48fb3288a27c43f149f7879e011c090957923a6101ca2581090daa1b4437093bd16923fd41948fb32a9224fcaa386f510b227c40ca802b05b60d6417c947709f6115c90b49f18bca247a49fc67b2b910f3e0238f93079d21be26092c6879f048443786df1f4a0f3c5658fd7205e1b941238a7e879f011c43786df02423e941e789f1127e2b44817885110da1bf43708785201e1eb439c8ad313ee2c840a58a8693e32c4c56689f12bee0fec541493f90de0f3c5688a7b205d0f3e090867b09820f3c8d5881f160e24fa437c86f15962a42437c12110de2b44548d5cb170529ee37095c3250521be33d84c123562c1ca0786fb0d7a21bc94d8ac6808f41440908a911612011c2ce934d0dbe3e949ef8a7e808f048453d86df04364f442d391f50a3a14fc7d285e30026011a53dca91161229ec565902f08e61b9457b4a9182422a448f2934c952304848f28a90808f2b1434a8046958b178c7f28aa7a20e43e2548ca7b15962a449d79476952329ec5658121133a3b34a074a7b824229ec5488a258b4e2892548ca7b16122a4409094770bba4b4c96b8e31160e5592548c121133a086c00985dd2a4a4b5c29b8fe521be2a36883842e94f7030c0904a47954e12a2517d4770b4228d2512d2c7233e47d24fac2471f511436260867b1ffe37dca8e81011bb6143433985e5148d08c633d82cf0462029c050943b01023f1c5c68fa7097619ca4f4cadd158a27a24f7c611280527b6284827d0dae1b441f1c3e30e0d27ae16b8b8c93b31a0c38086cb124524e6365827c879f13041e78457296e1892476d3f90ff123ae83786c923a5232e38d9293048e2a3245ec4c1018a24e436b83e28e8f00b40ca41219196048456b81210e8e1b141e188ed221d1d1e0908023047a0f0c5799235103e217c819859d15d90fee6e892ae82430f2c45e8a2f117a04844bb87470cfa290457183fb206e3bfa3a3c121004608f41e188bd11d61d1c7eb8591145a25dc9f28a7b13d6024c4ec4747945a25dc33c88a71e3e22fc571852508ba16743a387c91f1127ae37783af1dc21d3c58c84192681276611e8ae30c22428c3298c62917b22f4465c3c3004608f47c98fd6917b0f0c011823d0436512c22e862b103e232c9ed8ac88b6b0d846dd89a5138a4b8434086ef165e104410b8c2885cb44cc7f64121804604841e183cd13d22764172828713e10b962da93d123ea27b44fa85cd0bba149417289ee8243008c11e83c313d6118c31589ed024220822dac21b27a247d42d385e10bc6529488382a9111652e2090c7ef0241008e2da8023144a22f41e58b7b1716429c37d84b7166128961e588bd004616d45bd86e5144a40bc37c86fb170a25345984a258b3a2dea4dac6d7136922f62da8023134d16d61e580230b6a28945778f9516ba1b9437a8859205e3f5ca9886f7048e2c9c5b288bd1521289601185b5144a0f2c72f8b5d16be1b942ce91ca95df0f2c5ad8aeb16b92a9e1c890a29517519c35a45b58b6a008c7ca86b490f311e47af45b58796008c5538023144a2bbc3788a8b0b4e21e49ea83af165a4e6443688cb0b6a20745008b771656173477686c10c9921e64658b7710f22df2577c02315dd333633e8aa2988b43543788705261217848d84aefab421ad2567c4630add2a9e4658a5095471bc413989dc94b31bc486a92ad14b12a2e36f855b11fa4dda52cd2651a7e1c12520d0c529f928be1438ade944b008c41c88bf1197167435a48bf87864a3243cc6f90c6d1d1e22e881b0fb63bb426f860f11dd03b633c88ca80474ed4076802314050a1e2d286b480474ed407686c5004628d41438f3f0bef17343a34287a76a17dc0768023146a1b146dd8655147614c443c8cbd1a46493480c827f2a9233342038287148121e68539225066e10c43a98f2f2aed1b161e683c3145d17de9da80ed00460f341e18a25048e3e447eb40eda76a22fc36286ef01da008c4d185f714b2203c2fb86e710f11b169da80ed00461edc36248bf81da008c3dbc5a519111b16076930b004617de37a902f10c21bec40a8c8902a2101ca2581eb26c617da1e3d579261640bc37d815187862b3a076d3b502a2008c07643098c22091c37d90a282a31b141ac80230f6e0c245978dc723aa10dcabc841103d60f1c79f85cd0bca54ac0a890288f6f1b14abd80230d6a2bba184c6c506121b14abd83590f6e31143d946c58d8a22fc37791d31fae091c35a8a8b0df6429c55048bf9fae091c35a8aa7117e40cc3718859205e54c437c86f715162a8c55495792896371c1a9820501c6) (ReplayFast.packedGroup 6 0xd8637a8859103648d46d98b62814f029c7ca942b10b5029e7ca80b50de2029c1c3826b04960ee4159815d02ca398c1ca8f10814f02d456892770046016405382219506434486090f101c5029e568802300b23cac0538f950cae049c565852880b301c402c41278712054c09b90f1024d02d611080b5081240f41b0865c8813088405a8a510dca102452784e10bef559452c8516881302d444e822103021972110c0b509c21f6c34085f7044216341b089a5128610240db458d94a212065758a4e844302d427087db04420d84ac689c5134a250c204821720e6038c011858d090219622fbc0b509c21b7c3e7915b0bed120611594e909021efa2fbc5b51e7e21142fb8a528fb74b8444e47cf816a19622c6c9c5042e48da270c0b50cb908864228a531942293a0dbd2270d5d02d6abd822114161a0c05a81b72b4207fc1078e1b044f2c8432941ff816a07fc05484d505060b8c2d48fa518be382c61d41ff85560aa439041bd896e252205ad4ff027a48f40ff80a9037a2b9436f86f105f6194c1398add27aa176ca808865016908865058ac51416089c95082210de609cc9ea8a7f075e24f460d8202844f089c545445588ba2bba113c22104e6282c09e94ff044e0cc61da82ad04e6115487f86f30bb64f5419880a3150e39921dad4ff0769115609e815520ca0eca1dac6f304e6176c0388331a03a04f43e78ea2844f1bcc13985db0ca2092c1268865203a00542218dbc841704f410542219416194c340835d044e28c457691ed06620a74151826f04d60c2c1888089013a0ed417082210b1a14ec35743b58d021c0436586cd240e47b423491450f7e12142c6815515ee0edc09a81e90062504c22a8525094656849d286f510b21f6c2708aee86631a0490391ed041e45141ae8a59165a08f4156830b07720ed40b28331248e1832596d5a1274a2ef2579c6f12a7252a46144aed94622a2e5458aee95bb19f44ee4a0baaf62b745058af315da1a0c593d4e3164309cc53f83af127a2c4e4b880e321fe02840874af3941619445178683254e282c1398a7f0de6176c9ea8add145e1a0c55195a11b522bcc156835b043e33c40a188e300363d22579c071203a3a8c9f78f3e94172b74329835d14162bca57bc1552491282e34094e30de249945638de3274a56845054af395ba2bb6ad0885a95bb28c4328895195a61a0c35b493381c237f23e0c27327fe05d40388fd88d6f09cc53f8aa30d6e169c72f83af127a07e4269955b2a3a115c1e5895126aa24da35bcaa3254e1ada35cc6df0ab61f043bd87c722011ade7ca93d516661b7c4288fd7205e207c29486b70ab61f04312877b08ae369a294c3cb16660a0c42890cb0e3a1ae43728b791b022e04500893316562ddc2998e3d0a5205ec3269225039207c499e897895a7008c11e890b1fae16746668d8095a308f4053cf951fad0166053813f08ce0162565c9df00612b1ea9c87070e0a07a49134a7f883a46d2518c2fb0ca528be7ca885b9b52008a346c3cb171e2dcc3468b808e9b4e9447986f510b254c41e5874d274a1bd442d917d23e60b3c5c3886c9413546c65580e293d710549db48f3879647fa44dc085113512fe33d8a090e2619ec23284bf09f106de041802901a60354a8e81b708dd1b1625f80308317156c83b9121031623cc13e44ed907a3c9c8848dc4874b19ec7db89ea821328bc2764055808e01541d292d1213a0d647cf810914610e961d28047041a015421b8ac50d8a508c1829036874b01540238109841a02a40dd80832546512c2088fb9086e3d0453e8ee480ab011c08480550d265614902909d25a210ac1068a3122be035c1d2813503c24444902944b0bc253bc38284c38da6130a278c86d2882428a084c04700aa10ac8b68047041a10dc951841100aa1b148838dc7065a512caed810914fe2b1c26384f10bca262a53fc4370c2e29fa563cb39281d1b1651a947719421b12084c047041a512c9518259086e01542d481090556079202ac0550dbe011c76490b89507156c53e4a7f9e7e104e38185232ba2191202ac055008e08342094a7b8cf6038425d8238945f084433d900523da24fc8244413808e104c276d44b002629fa209ca7b082610dc1b591fb0b52324c0f24413808e10cc208840f086e022c009841309da3edc53e91071fde04a45174a7d8bca54ba276c047086e10cc2088a7b09ee13b40df8129145e441c2f291e28827011c2198437011629ec7a0809f09ee1c0480291ed14fa45b4094840f06e2011c04580131fca1c1429184130fba0a847514a7b808e29ec33d951d14ff19eca258433086e4014196841114fe2b1c09a946f09763fba53fc67b200a24fc7b94a7b808e29ec53eca7f037129ee0238135025245b4045843304b2104421b9159145e16a414181e505560a7c7488f331e9629ec89490411d6d104e5838413255129ee21b84330822441ca5f8a8314f528bea3b8a2f00c62e0a209c7e90786104c53e4ac98ca650b24bac1b92a0215fa08cc68323da474c80280a9247a06ec08c8975158f09f4a774ac586b241ca548c5230e152a1e2f28f3e950706cc53fd2452a2d29ee2f284b909f6170c369931093ef277c92a82d7006127c609d94e093d71304a2949e9a56a343a02ac04700aa06144b685dd0bc2178c7a3809f1c5e481202ad2d10cf641bc364892f0bc2))) (q (ReplayFast.packedGroup 6 0x66e7ca863b274a1bd442c8653014e0a1c1e58fd7047a066c31e813f026e432c4658acb172e0e1423d463d814e35b41238a9b152a2a6423c8d15214d18ee7ca80a7000a0a1c37982730bb60e241e58e45152a2a6454b86f9214d17de13986f30dbe2b942bf85810dae3e8c0b28933055a0dcc067935087131b7c2ad86b90712495c3bd87c687131b7c2ad86b904260e148044005850e029c00283890bed186e23c8f0a8bef487c7ca8a511fae1b9437a8861102a21643fe921f14a619fc09e872908ae50e49098551267e28a21c4c287000a487c7ca813d014e03041e58fd703373e549d286f510b2206c1238a9b0c224ccc9c5819a81831bcc139865120ea54342ed861b2111001614380a7000a29442ce86e50dea216440d865d0796289c3158fab08ae145ca1c867b246a1b4c1da874c800b0a1c05380051f2a3f5c06080a7050e001409e83cb0712115c31192130337091c1c88a9b152a2a643a88a968183029c1438da90181001609e85a7041e19b43488f372352160436b8073033606fc002818505ae45d21c4c287014e08f406093a50dea216440d93330796091c54d40c1827a1b7c379838904e6119c2ed80c105ba0d840c2823686c319ec5514287850e568435a8aee850f0a1c0538361004612062d382e50af216042ae87c7045208ac3aa815d030215e42ae86db0902194c8c544818dbe40dc31d868486c3083c09e927d0d210a1e1b08f951b520a1a145c2bf09b6561a143c287274a3e540538023027a1b7c1458480850f029c143939904a10a1e0538023050e147e09e865104e60accac293c289031bd442c93952716232a143ca53050e21121c4c2730de604f4a1c85810dae1b6c2ae8fa32372059449981bf12320ab21b0c0a706c23e545178481095a29443728388895b1bcc13985db0a3e0ab425685f70c7a471c0b18c7b076518f609e86f3203a11b43bb864e8bef04f48f4817718f64afa28fc13d01f656140df91e902c23e8a256c13d2872160436d92bf23722f148c94481814e28bc09e86f304a245cc13985db27aa290a1b0c0a7274a194c7ca885b06c208f41c48455827a115403895851e7647a222ac2b3056e09bc1b98fcb17890c0e341830300450ff6042808106190d6e22980750096140214ac2951c15029e9da80a6840709ac12582ae816b1fbca0c40a7840622741ad8681014e02d43c9435b8406294444e80a7016a0d6c1fe848104eb1bcc2d391910c8e09d48d443fd8b3a1b944228e211b66293c11e908b00450d6e1018a510902080c52886e514a6166c1c483fd06b6036c8d2435b840629443728a530b361bd442c881b113a029c1ad827508aa00640168137002a115c8dd8f170c2e145a22ac0a706b609d41018a510dca294c2cd83890d0602d436f8a510dca294c2cd83890dea216440d889d0de60ed428b8f1708ae432c2ad86b924ae369a1fec6830406294c52880a70de602d411e83fd0a2e0ed628f90fc86b7080c52886e514a6166c1c4889d014e1bcc05a85db0f72432c4f586b88407029c9cc80a70de609cc2ed80b504060d6c10792a121160ed44f8901d2a063f74881953a876b0d6c101908b08d20ed412680711de50ed6053820306b64a8437982730bb602d4942435b8406029c569868312a22c9a101c0a70de609cc2ed80b504060d6c34180a9254e0ed42d48d4f1f490ed63799075287242243ba8d2686b7080c7ca80a7016a0d6c2d4846908aa3db21adc6f304e6176c83a94ff027a50e4899835b076a0aca1adc6df10ca421c8084203814e1bcc13985db016a3e5410185a91b520acc788807102860e54731420384061a0c35b80a684072b4c053c35b0e9a294405382030d024e9405a94ad0b3a11e47bb85a70bee293a1adc2030d0202d41ae86ac8407029c1ad820314a2422c2404203814e0d6c1018307841e48f409a80a903761bc472f8707096e53ba101c0b5014e0d6c845846908aa3414950820f0de243543808e5f096e4adc18384e10e0a1784101434d84de0d3415a435ba74a029c05a835b14a2167437a88590fd212b43a684790c7a293c22f8dd88c7b169c0fc863c8e9b0f2c52b44ad804608f41b0435ba74a029c05a82e3050612b426a868306b6020404394e32a3a13f42d384570a4a1d0c2ce8e430dea382c9a24743879624da1adc0a7095a02d437890d506b6138475e8b1286b7029c25686f10e8656849d280b5047a1d341ad87bf08ae272a3dfc683285a14040b280492c0643ba1add0d50de2552a087c53f01420d6c087474d895a1d0cad08683016a34a43804059849a01623a1c0b50a52029a346c57924a21602294c5a703f21bc486a87050bc22c4c86084e1049a3f62256c0a70046092c12685290b4e12b401480c701aa2294243854928f114a6011823d274a568422a89ca895b029c2d38f2b2a4e492c2bc84490dbe1bc49968385238212b2270c26f268d029e9d280a7004e021400b802501021384a7f914511e61d3437a868300da239442f868d0a4a0cdc91144e189c2451405344e1814e3e5442d8683254d102620e9226814f4e940538a5314a2166c37a88590fd2102452795cb2465049e0188f2b024d102605393a514a629442cd92c50713211437a874310b1029e05393a5016a23cc37a885912261c6a053c0a7027a56249d28f950dea216440d940b2426115c9ad93331735) (q (ReplayFast.packedGroup 6 0xadc13580d90f8e11946e44237800a066c005840123ca5124428881f046e09eca2d83918c460e4211bc0050016066c8f2840115ca1bc436f827327aa08dc2ed84671fb2407422a955288cf0014005819b23ca100423385f708ab08f4a1f890b19aa2fc46cf8c0088032b9437886df0ab645cc909821321a208848e2807323ca0f3c329893b0c410f3e3e2853a8737466c27f4391848e2adc5598ab5157e0e443a842f7873613fa0cdc00b000a066c25f86df05ee147ca2480a685ef066c25f82f72ade04dc09f80a70de245cc2ad86df0dee0f3c1c288fb14422b042008bc0879f255ca7d419b85ee4e641398a7f27aa066c13986f1095a11741e78ddd1f621c121e7c3cf29ed066e09b819a85ef115417b451f8de2309c45642f78de2029c17b8c2728a10bde05386bb2432484c8b9859108ae22549b786251042205417b82471962147c2008a1508f2287a28fcbb108f22efa25fc5450ca6029c7a68d2288ab4e6413993d50de2176c53f8193076e12b422a93d504e61bc42ed8a7f03260edca288853102a214440f845d1dda183c25f85910afa3e8c0a98feb1e7d12fe99c82f6895b2ec45e18bb717663e2c1e94455a7aa09cc37885db14fe064c1db945110a62054428881f08ae0b94312860f08aa12b4038846d0886054a256cfd102ed115622b859105ee0f3c6ee914d1e7d0ede90993a71b9a44d46ee4331a7ba3f8471f82471579029e13d80a710a2207c13d9235048e117455540bb8176301a17bc9e5153a2adc91d8aaa84f7438471f8abe83ef37c49ee8a2083371bcc36f855b206e1a1430b86dd070a00ce3bc80159fba193a005c033258a00cc105813d0dbe0014005823d0496093400a8f2b08ae4d0c23691e908921ddc37882fb20220e140a986530c56207c0c5819b28a221420cdd4691a061794071418b883609bc22a834c82a71bc4139864e801700cc09e86df0de20bec2a280c10ca6002c1c2841505ee0edc0a9858102ca37220a9d0f308da01c48e381631079002e01986f105f6030432984e102a6151409e86df188e066c9a194330316002c15b816d037241040f190b683371bc409e86df28721b6c2af90f105ee41046e4816d0371062e9a191632865054e105813d28d213bc07140c184e60cc2019c3bd006502ee5ff8bbf17de14b41e940538cfe1a7a019c00503361bc40198ab700a62ad48b9815280a72acc2cc86f90aae173c1e9886d0a661fdc561902101822afa019c6f1027a066c57280050066062c36d90c103ee061420a9367017e1c4c25f8053113202ea0fbc13d03361bc4002803303161b6c878917304f616040fb826b237225d213dc00522e6514411e806883171b7c109912e806704f4572827b0066061420a8712806704f4572827b1fb2430487886f1031650e42c0801504d64c643aa91b929e205940df867b14f65454019418b82a6514422b90e082a704f4572827b1fb2430487886f10dbe484c2ad8a83031647140a98fc501c61884039826b055a0acc1b4865283ef07dc7328f2a84f704f40388467264d054e0a9827a88ab05941d9419b8dbe0014378819b153a2adc5598aab095a2ad437c85cf0aae214c4288fb5102a1c745608455224a22b222acab71556075456184550bf112b60028aab0de204f48b992190ab645f42c88a8f0a5a0eac37d93db204e2b0c38e8455885223220cdc0050de21b7c28f819b047a12b48929451115a242c22a8fe0895b08f4378813d0dbe12b42bd85810db6157c22b90111fc208ac8f99450895b1bc409e86df05ca1514a1c86db218212b432982f729063722256c23d12164f54a2892711fc2553422ac45d1781066e22a912528a2066a22ac4ad0ca6115228fc6f1027a45cc909855b08ae0eac256865321c232f41ca8c76879f53ec87043aba89a1bc493284ef01c63b0c81f807302de0ab41d587068337214440f90e1048e48d428f80a788ba2efa002d3b5014e001400b802704ae0f3c2c689310b4624c445d87430dca117c0cd458d8102169c45d80852542008c96a93851c2216743a143cf800a25042c689310b4200142c683cf1261163600289412596163442c85a50dea1b943a1458d814e0014aec88ca8a7709cc9ff44ed975a26ca23dc5a710de2892143c24709e100169da800483eb0434071853b06e100160fa80050b1900ce15680ff1252464c01941f5800a029cad081f5274a1bd431d885883eb11ec00295a1050e029c46693d50796232c42c86f50dca07d4a628b6888f7001414380a708f613b231dc3cb10363a4c31d44edab424e9437a88590fd2206c1e584ed081618ee5b794bb152513b65b58a99048e383223dc0a72b424f547668b33079649ac9d78b6883371bd442c881b26710016002942b050d00160028a51014e16741e58a271fad001614180a7000a0a1c0cd85a7235209ac11d86530c820aa411e822b079611ec276815b8b4e46a413583870de2435486083b912e2056a276c57b0aa21b4c95f8705082a16742e68b2b140219345bb447b83f2120c32993a5014e0e6437a8f331e962164827881b20d618ac39184570d1a13b2154c2af056609d4039857b23264afa13ac2af056605740399193076508ee2d391a904d60e1c0fc86df0de609d48c893ff126605544b8823b0552056c0bb8219075e44520adc5a702b6183211dc26b070e08ec1b093d5046d) (ReplayFast.packedGroup 6 0x117c005815b000a02d4a30845728ce2f2c5ba8bd504420d743789265273206f45638bdb14222f7437486f712161bf438d8385072a1d7c40785510fae5052110c0051796519c2d48aaf048e1bc4932939917b611e49848705083a452491394791e1102d6005815b28ce0014110826f27321bc405a8c07070e2f9a05ac0b506010e1e23c86e90d16404a180c00517de3fe43f687eb103e0c02137c35d0de249949cc8bdb27ba2f747918ac716822eac37d8636844f02a40ff826d1eed0886005815b000a0e1c9cc822117ce09bc55b422184421844113827a870f002c0ad94670b5200145e58aaf048e0e1c33f86f127322f6c23c923510421f34382849d2292149478f8f08870f519c2d484691a023f8216ec6e90c221bec9ed8385214620ac38e8559047e18d419c87110eda4e820cdc19b26d9057e6fb8a7b0a9a3ffa0adc15f02b6002c16e43858c22291a1b0cb4303162fc205ecb3503162e7a027c04f01790b862a9839325210b7600282dd0ca6115c22f94670b522f545e58bdb08f214cc7bd8f771f823e020afc15b08ae057c005800505ba117ca338b7517aa2f2c29983d3179e0b84557836114224f5445186fb16810d8637982730bb654ec0ff84bd045b219411642e197aa14cc4508f9c85bb117c5ef42758aa647f2137c24727a509b67ee877509fd08b61598071250908869e78f690407159c35d86bd1d4a18a20fbc6110c4a38fc41086bd1c81056e005800504060884329826d02b6301c2d4946703ee2f9a0adc22d0b3e056a136c00516ea2f545ed853303461d643438aaf17ba062c6798b408443080c0af800b000a088411b847306c2302211bc22d10a2207c2cf93aa845b1aec113c6bd0be25062110cb7517aa14cc3ac8aaf0d064f745518bdc8407002c0028c0b17be080c05a8c1483ef3db423c936f1eed02d62cf81f726661af405a882084070014605800b17be167c0eb81f7a43a0e542b341d78df64f545ac419b9082019a0afc545001611a400294611e9a39320adc85110da207c3f59333242a2f6a06ccf011e0612446be40158de227aa005d3b500160604005801501b20526113852881b3002c37885a70e0a178486a80150dbe02ec09f80d904d609bc3e38f2b01c615e4a3a844907524cb206cc00b0b4e1bc438285e1002a02ec09390d521fe036432982b4824f059ca5c860c81b3002c00a80bb027e001437885a71836435438285e121fe24f49ea80e328a201cc156823d04963cac8b540bba1aa1bc438285e121fe54cc36d855f0aba430405d886501c609cc32992768177169ca9985810aba2194a4e846c802b002c00a815b0016005409f85a70de2435438285e10066194c8a480bb01b209ac137825724d2038a06cc275056a0b94a5c94788177194c8a480bb04ea036414f883c81770b9415288b280671bc42d387050bc2435436f8273127a038c10c80730902181c15640158b4e54cc36986db21aa1c1486085e101c60864a3d400ba76a02eca158015024e00cc05d81490d0604fc094800b000a1bc43298155289213c411e927709c2066c01781f902d60adc32b94490ca6057c11b845705c22b246cd8315202a2b9a0cdc13f0f8e3f6413594d682ab08840fb80a11ce105264ef819a8177005417d8005001600540938033017615143298f4d03ae348c9ee885108ba1c745df8149178502ee0cd818b28be02ec0aa94510c6d066e09b813f0f8e21947ec894e806700140058127026e00cc1c48015027e40741018273025247940cd81f902d6057c11688b5055908b61398a7f21fe11f40a9415fa8a2465c7654033a732002c0028015024e04fc09b901d040609cc66694fb10a2207c38e8a7f0066055422e862b047a057c0b5807302ce05740a987c1076611f48d84033826e1bcc2ad803284071bcc36f838504da473a093c01505f6049a0aacbb1176e283c59d8bb30b9e0472093c00b000a00540aa868315ca01647ec91e50336194c7f394fb03ee08dc093845704d6080c2bf912b0dae4a520fbc0591fb21bc436f855b044208b493b419b80b23f64378827327aa42fc2ed94fb07de2194018901d05ba0ae443390a90336184c9ee8b9508ae128c7518fbb2245066e89e8b5682ab002c002854502aa066c32981d727ba115c22e92130959075e5e08cd514422fc45cf8c170a5a166469188a283370554002800b0de209cc9ea8a7f0bb653ec0c98851076e207c38e819b095a1174315823d02be01cc8d3821f03ed055600280150cfa2a8c329818b02aa484c05d94510c6e12b20c5c385082a47720aac457002a19f4551800b000a0554a28823682ab4d0c2ad921928be1de40c5846d10ca131c038927701c605542f381d702dd08de429875d1c7e56b450f8c07173a2d5495e8bfe8337001437982730bb6115c315823d02be01c4236901d0886193a0afc2ad066e4f745e08cd51192305a00ac19b2856066c0058005046e04a420080150ca6057ca2484f1072209ea0afc137027e1bc436f8b97159600bc1c3826b07721b740af815d0aea462a00ac401026e04fc09486f10dbe09cc9ea901d1d9a5144a7883cf002a1b6caa9823d09e10056139813f0de21b7c897857902be05ac1d982ad08364ff41b9810d002a13ea1e7c13f0dbe11942ba8fd9079d100609b813f0de21b7c541917321a208841c494b121e24304039865320e2)))) (q (q (ReplayFast.packedGroup 6 0x296c12292c5108a1174297862b030620640eb80bc817300140058015276a4f2c05c820b03025024098845f146d082e9e58251067507be15f86fb1f52108c8a741d18aae386206dc6790d55005606d800b276a005400281ef03a20bec4a4884504920f248e4820b1495092659a8b7504171bec1fd41efa65e33720e8c00b276a005406d81d10a2e1bdc5298005139253040f793e312164f7438d86fd08ca09141ca8457101e1d7c2ad8a5b245e16443eb41ef8b9e155c0f783c90c9a292a0f7ca5b166a091448494b3255d07463788707083a062c34081ef0a1213bc7cb888b2a7254dc536905f165207442d494ce83df1bc4383841d0e0a1a044fd85e90a3a1fe20e8c6df0ab6517c23f86391bb9036e25b8015276a002c06d800501724f2c0f7851724ca19e411c86f10e0a14847618de103a254dc86d81ba83df002c00292af103242a40f783c914960df439b82bf08460f5a0f7ca5b166a560415f881921524ecc89e40db802a002c9da80052796242c28b825112ae115460c922c817328ac1e48a9c80d328840988bdc80b72f6c0988a1e802b0dbc034848100b60f440028015048a0f2448580bc802b0054005800514a629a48be936714de05e405c94c0802b082c005800519ba062c8be801523e6145c13b82b912160dd44c4823d048a1c84a02405b8902002c529806906de001402d8f1d01b6242c28b867d03de0f2459a8b750df613c48518fe10252184422b8463173a2114ac182c91cd907be949880f14d2292c37d84f11fc211f42b4845708c607ac70f884481b7091406d86fb1495036e78e823d048a29a423e82f301b6118c422405b89020dbc034800b000a294c378813d00b6242c28b867d04920f2459a86fb1fc2428c22b8611242607bc5ce4249827a292c37d8fe12146115c308921314ea07be32e83b51371016ea60813d1e3a08f41228249115e296c52586fb2a621f24421848714de484c90c84570b2214cc24e84a11c7a1a7491281ef00b5121e42988030b9e434c0bc81b903d6036c4348531108912061de806888fb29a452595310dfa0bcc421879f08ae118c530874122e248f2034c36f001600149da8a53139201a423e818b26ce145c0bc86f7121609141ca8a5d14b511f6005800508fa11960058a53000a1154428886d048a207c3f5846480d3002c9da8a5306de01a466e818b26ce195c28b819127ba0e2422e884480d3001400589c900d211f637d8a4b07922cd2034c00b000a2144429881f100601a412283c912c613c47f092350a2e04a422b8b9d0cfa46ac90984a329823e645c440698dfa1d7c38d880f0016001452d8a4b08fa29bc2408129072a01a490944818ab61b7c52e87d702f216442e4922f243246342228457026e3f64679900914e911f6429880302f6434ca60446782f2361a232c40b14d1115627890d723920f2409889e0889304c4534441b955e04c44f2436f800a002c12893cb276a0cee1b7833b0cba3bf220ac2bf06fa453c48189f4880307ac9fd43fb88c60bca1e7c24527a50ede8bf8544876705ecaa743b18cfa0ec423b823d06220c2c04482b9035a252c89e43b18f2a1e74854875d227a06b415c808921e902b66a680ac87274f3491a427b88ae09ea1c8c1411ba615fa1c3c67b019e12ec29b8a1286c310a471e432784e61bc45518ddd0cfa3f749a88a488603117c1c342dd88ba1cf44cb41d782f65282005c00b000a075c16e830125aa259c4e380d50052121c4c988a508f2117467c8e3e8603075c005800505ba5764496837d138e264c374802901aa121c30880870106194c23c8eb11ee24b4c2d789a085bb264caec892d0102020c37d837d05ba260c2a985951bda4a7c44742dd8df64b2c95089a1111e155c326817b10ce173485489c3064d075e005800503ae271caec892d13261ba430886fb06fa0b744d092cb130650f417042dd8dd225720ebd399135e021c04289d525d6273c1d8890b066e08f444d955680174ed400540b5848e0fea005c4b7016a075c00582758d020d7437890d524ca31a4614410f8b2a09d2005c30103ae002c002839905ba117c00580b506c2043c62243618ca611a468382f285bb2dd45ed8bdf12fa26045a08bcb0df611e471f845908c20b72180c273016a075c005800521aa2c841d7893d28c243fc0718073055a08f43158821103a1fbc180847310da380c37d836086031d5c72f8bce85e73f844368395103a1fac63341d7816a002c00281d70de243549328ebd2a1240fc0718089020201cca9c815b05e6117c180438588d23722180d4fb04f50bce55793f705e62f7217ac5530b2a4bd20ebc1d70016001417a800506021bec5aa870f16850c0622f800504f50bd65ed8aaf06122d020ebc0b5000a002c18081d721aa24f41d780e3043200141c286fb05e90e1622f8b3516862a3c2ca87591d3e1494a928b4a85eb117c00282f521c22aca17ac45f21aa24f41d780e301ca18b400285530b2a506c6f68e9f070a0bd454b88cd15550bd6123933905ea208c099882c870b2e244668b6685eb4ce440d884310461e24123833f0eb24f847c6949b05ea142c15d80970d2e202c39a41d788be075c5f985530b2a506c74f8bc3119a300a180cb7517be2abc5a0824727c22f747669461175614bc3ac426f8a5e531a05ad3b501690886308852682b71944af040b5816a) (q (ReplayFast.packedGroup 6 0x51a029c533264500ce019800502ee001401993b5109900ce019805904ea014c00293b5192202ec97e80050de2014c17086e50b361bd443088150d1650ba05dc053000a01649da82e10dca32442cd86f510b21fa401981bd140e50ac98b815280a7016401980bb000a1a041ae80c117321bc486a92651d7a060402988a7185212145898f8f0a8601cc2348d48818300cc4ce80bb80b200145f6803301762eec0608c0f0dee214c3f7949305f62f62060c0bb000a01645f680330d0230144538c0d0dd24994378835d0e0e3c8c579953907de1c145a980e50a4a166423c85cd06fa17d41d6880f10221e943e587f710520f5caa7849f0b1e4a2c42a86348177001402c8bed00661a0460293b517320d740de8a1d2856054c6fd85250d5d02e615c946280b300cc02c80c1133a02ec00282e102a6154c0ff80b925fa116ca4a40b9817204bc5dd40bb818200cc02c86df0b4e1bc486a80bb0e0a04fc09b85e1024e43fc0888273127a464415680e3049651d4795914b2611044686a85e121fe1bc43299149056a0d3415b88b301c604441d494748183030402c81490065054e5b68bd8829300142a294671c8e16a40a486e50dea21643f4957b16da524c97e414988d22f8c5e38e81175d030600280c1276a2022060c059006605542a2813d000a2b146488bb502921bcc13985db01820934432901d0eee054a105c6f92131055600280590a8a4ed440482e119222ed42cc814927aa075c0aa414985c2194c98f84791eea48ac8a491f11f06173ca10405980660164183803300b226740a48b21000a0b840ff931f0dd2082c5038b6d0aa604c494d420b800a082c17041ffa50e51ca0a4c03302920166002803300b24ed434180a904da3244170859903fe0aa42d482270de609cc32585db0c3208b2113c00505c232442cc8683044e11e498f42a9a58a00ca02cc0330d0600149da8c9105c21664404853300b216a415493d5154605565a8926b02a90aa62cc865305923e0423c8f7f1eed016600293b519220b842cc80330d0614cc378805927aa2a8c1398b510bb60e241798155943a2bf45cc4059800a4ed4648853300660164170865323ca0aa40aa82f3992a3bd2170cd8d17d90b265eb8b931bf6286a154cc0517da30340cd8c0e84d711e4aaf4053a4ca5422019c053006600149da8d8d0dca167472f91cb1de909260828c92806700cc9da8005109908ee8a4922b090611342e14033a76a014c019800517b200145f685950aa62aec5cc823b01724f540eb8b530492303a11dc005181a1bc411d80b98df21bec05c423b8b2a219c3f9868b266100ce0299091000a014c0198bed143a08ec5ec826b27323032135c5950262154c2b687e70fe642a43748479204217343788ebd1d563ad417083ef16a6528c89e423b8302014a019c00500a600cc5f6820b943a2f642a981310b2a4a4412986f901732d4c4a68bfc8067014c05c823b006502e60298005276a169c6088abb17320cfc50e8bed181a194c23c820b177602e40498c632365082e141839903f246a4241826b1eaa3cb415482a5214208ac6da8e3b1e8a44b4431418b8df2423a0a7c6f91dd502e684a80fd0171014e0a7820b00a5053e0a78053000a05de9da8176829f00140a78053276a39549cc8be9096e014c2d286f510c2205442c8005029e4ed472a818b16661c6a0c5d2650de2001438386790e0a08e420e85cd0a425454a1792fc82ef0f344674053800a3014029800507924ed45cc405380a6001453982c903161bc42779399090a16a4a33800517da30345ec84790dd234441708177181d0b8693286f10e0e1c1420e85cd2a2a51ac809418b8ab61bc4002917317da16649da8957181e1bdc0c5813d07550b260a78005182109de6e380e280a700140298a7284930df4812839503dd014e0a7800517fa3044029859917d9014e002824917b215549cc8bed181a173c374933108f2527c3fa87f720262eec3fe881108ae014a124c005276a1be40c5912516a64e645f68c0d0b9e155c81095310fe9062e0028b99143a50ac0f992751775053e0a783cd000a30140a780050a660a0c34c865d04a22aec120833d197a48920a7c14f0316082e1058005191d082e0028be30dca167481786fb20aa2d320c5c14f000a30120c1c37d03dd053e0a793b5030629442d286e520761bd42e68859079654c475a8a3e8307053c0028a72829f4ed40c180050de216940a793d503ae2ccc853818b16f5075e1398aa31bba1bfc79f8523064d053e2d285330d32194c983814f274a40cc81788611a4620547bf85fb1a2a10a423c8b7a83074ed42998182831714cc1b0922483071bc40028b9915760cfc0a793d5202e2d4a0a7c6990ca648946918ce9021a053c83d41778c2a0b8205ec2571fda2b6200ad2271799002e71684fc800b0014005801511620f249da895a817355bc0bb4015802a02e41de800b000a02f48459409001653042ca845f000a3a7c72f93e2817b02e41de80150016530400293cb21224f4ca0440b9802a002c00293b5139202e405e818114b2502428b82f5298102f605c800500164ed405e94090262117c59e824508e60bcc28b86fb0316292a05ec005001600549da86f10c821c14a6093e30b9a155c05e83c90c9a52bc9f58a4a817b00140058015276a530432093e30aae1bc438285cd1e3a) (ReplayFast.packedGroup 6 0xdbc0b7813d06ce0d4c1b283072bbe0e24ae98003126a0a84153819d001a12447358ed91d7e3b141d08469007218c426a80c121c63812006c009055608341ac843303d200141b7816f027a577c888850306ce0d4c1b283070712574c001893506c20a84153819d050635dc6b88d671ad23544234843f04464c4c192863109aa1db43ea870120c21f443978d6309ee00bc2588d37248219841fb929880130d9c1a98365041a0c1c001837507123b4c76b8e57091e35d40528eda80070d4c1b38365041a0c1c00182ab00120d6407b85bb001a03eca118468801b000c155836706a60d941068307001203dc2dd869306c20a7c225800d01223f3c0ce8283084204d40a6813b012e08346908f590e0213dc05f80c91e81025e1b382ab00120034349835306ca083418385bb012e123c0b84097841a3d5c04b87010e7613dc2f28f4082e30d9c1a98365041a0c1c155829f001205347e781350b761a4c1ac8d29000a1c041a684f7074206fc0ae8e90829b3cb4798848f1e6504ee09d8f751efa3e147c08005073a18c43d7859d163d04ee0e3833a826b3c44787848f1e1503de00180a586a60d9c1b2820d060e0aac0048359001a0244ac280a52896037c82080c98b8229f2052c20d06a60d64155800908960d9c1b2830701225614015802d02462f9405286ff0cf6032421940a586a60d641b0836706ca083418380a52b0903be1cf8ab0814b00b481b80a48193188438186dc81230834193809102d606e2048c20d02e216ec09e84690d2606ec27b8d4f0e01003610692f306b9002614f82ab06a60d941068523254607a40e6400386ca0d6495180030a4638ba001d2a303d200141b792a303d20014aef91110a060d941b38353041a0c1c1b0819d06b20a0c210816f01de071400483f5000600e401a803b219e0e84006809101920eac4238f2c81930a9c1508ee2812f574c68940919c72342c8718f5c801b12440068847054e3cc2006c49105060eb41508ee680131084106836106ce0d4c1b2830725460014aef81e92222140c0b780ef027a04ec09a8283001237046d88db900fe00346c180911b1e0a846e495f1065640742094091838a088c19286311fc6451c07483a91ac900361538dbe80131084106836106ce0d4c1b2830725460014aef81e92222140c0b780ef038a55ac0ce828301ee414c3b2876120fe42c40048091001a025c14c82a11b0900361d0814d20ae11e40068262812f35e41538d90812336dc6d78d7f237a0c944238d8a801310840ce820d06c20d9c1a98365060e4a8c00295df03d24444281816f01de0714829876101ee04f4ab58359012236dc6d791bd064a0c846c58d9305423e6c8008dc9001211a2048c421033a08341b0836706a60d9418392a3000a577c0f491110a0605bc07781c520a61d9483f876101ee04f409d956b06b20244064809725e10326001803f20ae35141d080c881230d9c1d3848906b20d9405781c300fe205c38084f7118636b4150832501210e9eae98c3e838730dc8598da481930a8469d4097833a414c3b080f70366025c6a08d451a8e0a848de83251a75025e82987630e5e03dc04b915309aa136406482e9222649046ca40ef833a0a0c0778d611ab635746ac807f01ee357c15382a11aa635541118325262618c47f1876d0ee2310c3978767036602dc69a852d253103be0ce828301de0f2424883b500720e9c86c8ae10e4a070c296872f1cce025c0d98de887930a0c7478e871d1a0a9c1508e751cee0e9c111876b26250ed62488e73054e3a2a1d6d0d900723c3a1d5d0530eca1c9c1d38f0a860f1474183920514c90c1e0f48f4f25a20c1a0e6c1cd2222293404195df064e14ea1d4c1b31a850e26106852306b90dd600295de86df456406b4361841a021c290835da5be44421a6d5f70a660cf6592805516350cee3da906720a50c9e0ae81b8860f020c06a8f730a950bce12882e119750bc612889e114e628ac51c8a6085c34f2c120ca7304822aea164c33720790aa61e08af4850b0014516427d95b62eaa13ad1271f9e1aba139c005288d092e18b828526c9029627e84f9014a11ba0ffc1ff000a08b602a8976844f020404384fc83ff001433c8617130e1e4c02a8651145907de0028976837b001447341818456095a097c96d030219ec85d812e8303060448b810923da245c097809f02bf1784824412f82be060410a81bb03c604bc7a3418182be085448b8683015206ec0c081e3256e2764178418184ce24ba0afc5dd12d9030e9ee890b10a2115c11e883116fd001e0038b2513da001c59283a512923ae2003c0c313f20e9456a86fb000e115c58e84c10cf646ac71f8b1e800f1a6406189f9000e1304a9d83a502bd001e58e84c1018627e4a9d8a89048e3ffc292937116162bfc2ca845f0c5620843e68f89000e2c7a061c0c3162a130433d8b1d2356060458f8b0b0aa2156c57f81310b2607dc12984570a1a2b520c0c67b098244840bc827d0ce61b4415c897907c62b52061c19d018505de399840701260b8c0ce891f0166179462e93ed0865031690586d90189055636783ea82a7159491f41499fba3dfc9b784f8825f061458e4127827a559a088c3c1162903962ff88930b8903360669166818356a4073944f0ed902ee8a48704806700ac00c8256800b4ed40198005128e0f2c4de40598b9a))) (q (ReplayFast.packedGroup 6 0x13c27f418f93f20f044f0411da9160fb2050c67f036e097c05081a9097a1da48e640a1836e087c050811d0a8203740c78227001a171a10fc67f059504760509227036e097c08e867f04d2100c13940a1836e19fc00a821f014213f2134c7010d9e0f9208ec1b7002a19fc168821f023a54443be8269244e0b2e00b92cb297909a633f94dd0d65089e0c793f325d1047633f81b7023a1c043678b48823b12dc4bb811c843f06348e6411d8cfe0b4408e84fd09f20144113877d043e11bc2b08a7d2719087e33f811d0efa089c541938c839b091c58e411d85a206dc33f80150a7a1504354811d0efa087c0e692cb0ab60dbc91385c9082e06449228335054609a4165816f0aee0bda165c1f92385073629e85250cfe538c2d49467244e0b2c20b936303990c367db85c285a306dc33f81a90b7e4732165c6f719722b041238c0e839b519c429902b0fde0cec5f38e03180906de0db84c10cfe07346f984b9010a005438086cf140a388c1689227277e1abc10ed03f04e507362df81a8836f19fc38080850cfe1b3436492e9036e073427e41b78d9a4ba43648085036e073658c9226836f1b34a2980150cfe02867578a12802b19fc00a92ed0e02451401b80a106160b1c0db40a1802a19fc380914525da028416382fd0399028601b86cf0cfe0c341f280a10d5e14e47d34015859619fc2df84b9002a1c0436780371c460f9c1f58fad0142150410e4015859612f425c85bf010e19fc0158019071a3fcc71183eb1f5a3e5c16380a10622005400c835c85970b2c2e186cd22b50b2e45e81a8843b19fc1868311179a0b2c47b4209843a082459783af01c50e7e0038b0e873b0014861955908610e26382812b0da6468a048c7d901210dfe0028a3a82ef05dc1bac0050a210dbe932867f0d5e1024984436188f228521aed4291c490d3633e866e8677001457c83c317a90cae13f86ef25fd0c9e21b8433065a0dc2088c11114e10c967988f850c623dd2183c60128f909ee9a980fa84c716ac269425389f6448c84a422f85d6382a0f4cc750e01073691384fc834f001402a8a02830b0df412392af057e1cdc40c8337215255d42184177800a0152097c9391f4904761d2808a8233165404b40a79f5a1c1a02dc1bd014e016c002811d163d016e02d840716a9016e02d80a7000a2c7c562812e80b7287c02d80a7000a05dc58f405b82322f6c02d8bff02f6029c0028b1f180e160caa783ef023b47540974119814e562408c405b814e046433e805b206e2f6a02dc0a7023219f44e3805b23da13bc4e8405b8aca016c0538005163e04740bbc99d025d04765f785530aca3da412941199826303408e8613000a2c7c1bf86fb023254d441b411d8df621b208cc11917b6154c5f74119981a304c08c8c15023a2ffc05392c5177e12ac9ed87df18e505c62ab94da823b029c6068119258a2efc60a8c130ab604742519131177e184c0028b1f06fe1bec0538c0710a62e549ed886d0fc20ae440f93e723a2258c11e8089258229d208ec55b182a1bec1e885c90b864b9c2e685dd180e051c2c88c4c82330bec053c171014e0464a158bbe823330340bb811d180e14b408c4177814e047437d86f716aa55cc609411988ba2afc08c8921143d029e0c28c0d014e2afc08c8a1f182a06145df811d180e14c40b886f90df62ffc0bb8b54830b04740b886df180e001458f8c0d030a1bdc8378c12830b0dec9e78c1504f621b480783970252484c5f78d9f17fd05c65ed8119143e04740028b1f06f62fbc7b48813279e303208ec119000a2c7c1bd8c0d279e047460986f7039a271c7cf411d981a4f3c0028b1f06f604640c281a7177e05c408e8d9717fd047608c8a1f000a2c7c1bd8c0d279e069c5df8171030a2d549e88bef0b9a04720d3c18516aa30349e78005163e0dec08c8a1f03d208bc5ff817b04c6069c2ab8bee84c7287c094821b26f24f442d395671c121ec452a86531d3237e2117c1e9030a046423d41a7872e1e543ce87fb0eba16dc0d581a709460224a0e41e9830a2d5437d8c0d279e001458f837b0232073602d822e830b06144758bbe830b30349e78005163e0dec08c89c71f3e05c626a8bdb00b64e7c1cb93c90f3a18a43f78ba4829b0ba48f0412f878229d208cc185157e073460693cf025e1e6c3ca87852152053408c867b2a0e401404491d9057249520a6c185157e304c0a6817116a904be0028b1f06f608544e3812f072e29d40948433086e41941a9800312e2504a0e6c1850d262fbc0e68bdb181a4f3c5df8005163e0dec2c892630fe21e7c1cb81292afd07367fe8185981a07345ed8185180e4f3c9cf859f040507360c281c3800a10aa0c2c185000a271c0844185957e304c0458b550dee1054606412f878204ba0b8c37d057e49841eb4119842a04640b8412f800a04ba0b8cc0d279e04a40b88b5508ee1e6c40f91e51b322f6a0b8cc0d279e47945ed8005074a2c7c5ff837b072e1e743f7845f2a0905360c28c0c8277001477f4135800a20e207bc9f902622bfa064c1311679030600289a6814b0f0c5354097800a22fc71b8b0a812316fc715400d8a3a4612004c0050fc9000e1b2820d086607a41b38353060e0014aef838900120aac15082a700060dbc0068ed11daa35bc7608ebb1cd203cc19283a12305003600482ab041a0d6421981e9000a) (q (ReplayFast.packedGroup 6 0x1dc4e691d7106604bc13d4077813601dc46f870100f201f436f8981137604bc3c391d880ef01dc446807900fa562433e8981025e1eac448892b059e01ec380815518a60644471813118d501ee446807b00fe01e44cf91bf100a1d7c8f0412f80ee223403d80790eba478203bc07b00fa01dc09789cd23821b2c491822c825f0fec4dd91d7106a1eb44488407125501de03b89cd11be26ec03c807d277101de46f83fb025e085403b807900fa26ec0fa88af000a24548ec824706f61e0c3c0900f21520e5c44881291256494c81e915f0006035c20293c50a6e56120fac12f213a26ec46f824300f201f419b82ef0f0620740fa8679206e21dc4c041f580fa01e446f8243066e0bbc3c090a90ff61e0c40e83fb065a0a0c1f7812f042a01dc03d807f249e0dc40fa80ff0c4e18240dd86c10d8617341ee85b9125606344cf43fba40a04be03d807f00f204bc4cf83fb130246fc402875f09ae24ac20391e12546223226bc07f00f604bc4cf83fb130246fc40287ad11210fee04d903685f7001448a422d92f224aa097c07b00f226b4116892b11221eac3ae812f111a478404d827ba06e2602097c22d125622443d488310fbe1e1403c807d137647648eb88df139a04bc6eb896523b6274a116c407132208b482c888c845b01ec03c809b206e2604098901b23c107fe0d3828304f6001402a84d7012e07fc270817683ff001402a85a509b204ec04b86e50dea216440d822d03fe0bec1fd899708f20fd42c483f7075513862d286e50dea218440a885f0e3a0014023819d207614cc2e986a10d3a17ec18d88d5085203d483c879089b3001402a8aeb012d135e00283c31f263912269d2050042104409544cd8cfe42f2261cb8d0e8e0fa225fd0dd062100c60188fc72ae1036606c8d7d092e3c1a25ec0870d89092e07883171fe2092a25ccfdd1f7613ea25bc6f9271d0776234846f00a20772259c83d26de370a087cd01021d12b62ca92e4893f120c242802f2931079610681e4890316742404487a94a410c2c0813f1f7d1206002822d2191086610c853f26f111f61e18005160911ee2d2941e88e721a481581eb0b2206fc2c08089272d11961ac8ab888ab1844460444d80b6001402a81bc88972a1402a8a88884700141e68b0a883f00bc4ef9444883b14cc7508e7a84df11741374415a4b61392209c005280d0d761ae92388813001445f44038dca55921fdc00515c50fde00a8eb887eb001456b43ed800a3be2183c00522310a160858306834f069c14243e3960e54d21e4c02b235d0ed60f3946c875b001472543ab800a1dca1d4c0791b110e9e369870c8713032c9334385800a41b21bfc37f14f10d26907846c85ff001456f42f18df60282148c005146909ee002805515bd06be8d092bb09ae4aca0d4c1d3096644320c3c9bf29e5039600283c1164902865a7800507862b32010c021035203941489329037e1774385818718361b4c85a81e113c6170c3649525035e13acace91ed05e209ec050429181ca1774385818718361b4c85a81e10522278c0c9802d05e3177436985c30d9254940d7834909d247b499b8ba8852317740d480e50e16397c60d86d3216a078492285c32a4a105c80a810702dd09fea968a1483972b043438ac2835f177428c8e96835317740c381af1d3a23f40d48beb01ca0d24a92816b1cbe306c38586d3216a490c0f0890d246209cc20b9411240106be0729525069206bc60d86d30d9213a20d7c1a901ca306ca9283490bba1b4c2e1935f0b4e21d20d4c0e5069254940b585dd18361b4c3648d0d0b860a4428c84e923da06a426680a1830e17743858c4913c60cb41998549039644dc7f480a08353549428c81870bba3a74624854882e730fc08dcd13091a3412072c17301ca06bc1d340e58bba05cc08d81a90e0a2d1436980e48353177460d86d30b8642d40d48605251222620d4c16902e700140b9827f03b6061c73f85dd18361b4c2e190b50352107c07081a91772083c98e417384fe08640ed82f101c2105c60d86d3216a49142ee85c324561b24455820f112605cc0b68605100252e20b9c2ff0c0605ca17fc65322363722178c5dd18361b4c2e1922b030e4b4c87b80e314124054686908305fe05b4329838484ff1774385418784360e240c385dd1e2a54941d480210e1638bc20792d70a86043408381010ca605fc13f82510046368417843a98bba1c2ca928389030e42bc7174389830e177482580e1019e037c10d95250a3214dc1c48e6e830f177482583a7030e0ea42e183ab0a32394a1d5c18725a60eb41d58e892381061e1d385dd25a64f140c390ab09864c421d6ce891f490eae2ee904b074e0ea42e184cd005a064c065942687531b4c2b195210e110e9e2ee898c874b11dc0028ad4839b0734544435d802a2a0219ac5571cf10c367018ea7132d0bde81194d285a314b42728927132d0b2e2a28c5c843f001410f8a76855325dc8ca8773107212ac6ce426986f6043a12fc0050025089e1548a60843f0f0459141b79e7209ca0c0c3bf000a2c8a050c2b104e5013e02d847914d5005600a80a10cfe013c0c683a5044d013e0508015036e130412f81811fd2483c02741b7814219fc00a8fe9036e087c3b482278e021b3c7fb421f802a028433f8fe9206e013e33f804f1c4a13e20dbc67f03520c32027c67f1c4a) (ReplayFast.packedGroup 6 0x42a41d989f2804b00849da805508f64ed402a80211912064c9da8055261e1bd4430881507ba009403192cb015a17342fa85252a722d448174063804a064c2e6802100c64ed402a930f2b22322437a8861102a27042fa4063804a00840c985e70bca17341ee93b500aa4c3c00995911912153c0f58fd480831c1c7078fe4804b069c1ee802504be008496583832af601540fd4025832617940208dc70326179c11685e51fca0f74888842f03d600942138481000a01541fd402587ba0e0c01281290326173401080231fd20bc4002805500c50bc61a4921280c74c3c03140258326179c2f280252222371ca2b4063ab22503c2a782f0808347546e38703209100961c180630046064c2f28021004e005c01280290102021c06392cb04ae050c2a584712af6010402a895e80c70e0c1ee8021090a020c04292cb2a3625cc1ff80630aa225aa242c02103fe064c1ee8427090200141fdd30f07f61bd2213c5e50bce4444260867b084e085c7f28872884f0454217840f04710fee1ee8b512059000e00190728707064c2f385e5000a069c883907283270fec0c9846b084e0e0ca13446b8e56069a213c4c7131613ba0c9c1930e09108e8ea806483271c2c1fd86d32406008c36883dd0822108c533890d0325108e1fd8f3f0a0a48ac26486d10da6480c01183dd08460084335903722ae16a432985450b75108e010953d1c2649cc9be953883f70f0c4f989ff03f62bea202c6e1090240ba1fdcf1500aa0f745a88f3f0902503a0c9c03303250f76203870b080e516414885e506434174888957880c71bec37b8b3f107e018a18ec31d06423b1a1e9c6ad0e0e46b438243cf89064524242802d292d0dbe354836e879b16942cf8bce87973f9421743b18b4a0cea0c3c37d030d0d3e1a7937a871b1b2cad1407780ee44ea1b8c07720d10d4603b8718869f01dc388434d80ee41320fac07720f9036e30b936a814f178405340d3826217bc1cb400dab061bfca5a40078506069c1418007001a09ca003c283000a09cc1e080d3163a09144f38b23000e426c57a40d38df60a44077400d87820a0c05280d3050600140d3800d0b32165408881f515fd003614180d3034e001458e8245122e036c57f800d03eb086c9e8848723e900360698283034e0d3400281110b9e07d47c38f1124fe51543f1806522a24504006883c83eb0a0c1a740db8506069c00280da81a70a0c0fa80d3069f197432c83cd000a0f0458e8283069e16d4225434f879a0f04141800500ca101c4fd8ad5030a2c8a0fac283079a0f0400285a715fe029406dc3cf1639034e14181a701a65504170800507822c741a880d30782001414181a70222245caa082e104a20d3405285cf1e2649fca2a8065080e003406d8ad52afa2c8c0fa8ef681a70d3414181a701a60f0414181a7000a2c74122834f02220d462d38aff27a602921a7c2830a660f4c052434d878200141e68b0e846708cc79f432da77a3b7217dc37d2a890bbe1a886ac858b26741134291880e019213cc279056a49b403283ef04f755041bf903d2af210dc5388a73149607ac10685330c221bec4f090a325760e541d8824284f30ad49369541207a001421b81eb1f220a44371837f0dea218440a85330bf509860d38a3c84bb2fb429a8bfc84870dfc3438a76815b17942f38f3880cb1c2c13980ad086610c400282430e0e1bbc0d3805b069e1b44052821700ca034c08881d3069a066c10f4227844e29ba056c24300ca09cc05684330862081472d92ee84874bec1394065834e09cc0328430844b0dec3a840659dc2016c139800525f602b49d8806521d6081436492ef23da48b48ad870b15221a9410f80e50a42312c72c84ab044d0196002827325f60444770805b07c6029495180ad289603bc0328a6f147a27842ab85cf1e861844539406584e6512c07780ad28a2089400292fb25460444770805b07c602944d282270aae173c0028111014a0b84128824300ca2c741be90a480cb001412e80651dd2079c34a4243800a0f041214225800a09cc97d81111dc2016c05289a5015a089411385570b2200142e783c1163a2a2495894711031090e58e8aff151203dca8c92b0844f00141e08b0e844b3b84002827307c602944d280ad000a069c1708a7314de016c51e86f90aae0dec85241f5857e109a077c00515aa0f0452540e5800a089a069c0e506fd029606983c10149034e0028423146502b613981f5040a02b410b822d0486196c13980ad0e16179494040ad800a009401480d101aa056423f8273018e005c03a80d3000a009c13c945901aa00a401280ef03ea08344b480132bae050c11295e708d6355c056887d026223c2121c0ef0042001413985a928ce090c041808528b23d6c44b424381de008413985a903ea081410b822d048609842f2870a84c3121479c8e9b096609242dd422d965e2a1c07140ef8e0e09cc37781f5045a081410b8da32596008438585e525023a6c259816304863b9487d8005034e094407782c51479090e2188272845b098438341f5886609ca0aac30708be04ea097c65106ce06f204dc021180901fe0cb81950032130a03bc07f079601da03fc07f000a01dc02a83c311fd01fe03b8005078623a203ec5cf1f32155c37484790b32134203bc2fb00ee0efc4ac407b89d6488203cd20b071a3c6a03bc9bb0136))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c2a9884b1056019a112c6ef00b61a1c37b85332575074e0cd8205021e014c369807d2a360fe453e81d30dde016c370822517e2154c13d94fb06423162112c6f70dde016c37086c904f61e5c2a98fa51565066e102805300fa0fe4377805b0676066c5e5420580fa1b24102915b17bd0816029807d044a0fe41358c170dee0812135c5f300f908961fc86ef00b61b2430a915b182d0816087837b00a601f41fc94670dc208145f88ddf08be303a102c10f00a601f40e986ef00b6519c364837b1cfa1bf42a987ad17e600545a182051f4a52341f8420586f63e9410285530d8e1fbc2b6813105ea2872102cab3142a04c41028b0317d9081622f8bec821f014c03e85ab28ce1bc457f82110dde016c30a86f70de22c2c2a986e1040a343488b8ad480fb519c378807d15fe2bd458e86f116161bbc22a805a80fb1bbc02d946700fa0cec5f38bb708aa301203ec10f00fa1bbc5d5805b05ba2f62087c07d06f61bbc02d9467044a18442d4846928c2043a112c07d1c8e0dec377805b28ce1b4411286790cde48ac2d4846928c221e2112c55300b639f4607419b83362f720d1c103289501f6029946717962ec422d8bb10dde016c03e8bf1044a2fcc343853103462fb2112c6ef00b61b243698225142a34345a18bed04d6128c2e4817905164d4c559426ba6c2016a112c9ab0fda207c4cb8bec80fb2ec4377805b0da201f45f9867917da19bc251936080fb2ec4369807d0ad61af40a3939d120d01f6377805b0fda207c9998bec80a71bbc02d86f10dc2505413e80530dde016ca3386f10dc201f457f8b15161e2bd42e7826a80fb014c377805b052201f411282cd85ba2eca112c6ef00b601f43088225052101f65fe829106f6014ca0a86ef00b6519c37086d10df2173c5dd82cd05ca19e433784a300f90b960a38c10859b520415791888523014ca0a86ef00b6519c370833b17ee2edc148861118090a4637c837b08b64bda029c6ef00b61bc43708053059a0a4419d8c0505ea3022166d41504f90a46377805b00a60abc14886f115fe2c7417a8b22855f184430a8c0e85230dec0299449282a1bbc02d86c70fde1d445e78e0317f9014e02986ef00b61bc41578c0b164a2fcc608829118050abe157867b282a1bbc02d94670de21b84368953d0b5219bc7cd84a324560c0c23c82e51a223ca47bc8b15059a3012181cb0b17c22fb41bd86f911b10b9623c807d203e34447948bfd161e0b36317845f06f64bda157c6ef00b61bc4157429186f60a42029c6ef00b61bc402982af86762f2c57f8bcf06f62f64148c6110ea1014ea0a86ef00b61bc4370805304fb2c2c5f086f904f62fb2029c6ef00b61c3c60286ef00b61c3c5fe86ef00b6519c2e7805284f70dec2544221852209ca108c39f1645081658592f913f1074e0e98201800e29ca0e9c6ef00b6519c370861103a60dec0038273052202940778a690df6154c46941d38de2001c51e41a989da09f2081d1d3004a101ca2c810304361b540328ff528020c84aa385e523e2391a081c407041a086c9de80fd23a61b545a48ff50f160654015842305b503f607e82170dde1c1c20395e51e7e185c59781a9209103f608180fc831f0b4c872417f98222d6477782208257091c5a94103842e086c329867911da04acaa4905e81fb0d5c07e818f2af60d6433e83fd23aa103c0bf81031fca18741668281055e09340e9899d0a8a11b418141d3a4560d7a0c7c18f042e081410d800506ae009402d80fd06a6441c21690eb2a922a4438586d103a619dc7cd8f4d0649063e07e821b06ae00940c78fe905ca15142418302831f0adc0b385451e9a39841ca8f0e81fb009432c8065080e10343a9926f0402094479780e5145629cc106818f01fa28e2100c65900ca101c206926f07de009402d800704f504ae33c92ad276a101c9378120822f045c90440638de218242f08aa6804b018c012841104010096002805502560094a61840500c60e240d342098422401c04f92a48257082483786c90cf640140958025127e0e02104c20900c6069c1c2838980061c121c2c6ef0256001402a8063004a0834215944b2b222d1ca07438386b20192104c063041a08221afc523130904ae031812b042a0822095c06302561044902412b80c600941af9205080e11ac095435f80c60854012843325a2103c20389711e8e4f1404f927a86934efc203957923a6512c03283530daa4ef45b08b48860737240b685ba85e3371c7f241dd9c4a0772104c43706b2069a031c209000a018c02a930b004a086c23e944b0b3a2d1c8174209800a0154031930b04120cdc3db82f10dea069c42f83670e3a26dc1c242f180aa3222104c00500aa1edc031800500aa0f1a031c00500c507ee1e1844a80c7015410486ef00c60094383840703f612045a3930f205d082617883af165e082420690d52af60e240718e4906064ae2104c05504120f0c480420985e205461d786ef041210dc772835f02a10bc6012800500aa3b842038b470dde0bc44d181a683f70eec4dc406380c607ec32881a683f7001402a80630dde00949dd8b4703f60bc63db902f0dce0e1439c8b1083f7018c32e93bb000a2674ab14193875e2cbc377853f12e205462f18e9480c7194c32c9303000a015423d83672af201540a8802506ce015421883ef07862c3458b903310ae) (q (ReplayFast.packedGroup 6 0x1b2c36486df28261734001813b060e025c327855308be4cd422640af81fe1b7c0e7911b270600140ec81e5036a1834a5285ed05fd013607f86ff1fba580427c80af1a6600740268483228211fc07086df282616a46e1958b0ca20dca0f4c6ff212a03ec0f48fdd04f7580427c41e9853e0aac36586c90c96344c15586df0dfe123c69485a902d6504c0f48003133211e40de40e78dbe1bfc62d80e718aa11a413684fd18ae1114248846f00963082073c49718c20aac610406180160b8c36f806101ce09ec082918708a609ac62a8c5b28c21254011958518bd09ee171800b00c2093412bc2371855093607386df0dfe044c62d8491092e315c62a826d08d1044e32e827b0922125c24d8113046e32ba089c0ff0dbe1bfc7ee960109f233fc0578eb30b5200748a0941281cf34846308453183a30fc06dd60104490186171806080170b8c00580db00c32f4403040db8016093417186df01ce197432c80db05c6002c01386df034e0b8465b827324b2519a06dc5a90d961b240028273236e34e497d836b01b64434a0640e785c6002c030c1a705e5002e12682e30016022407382571a26018422b811284af0ca401386ff04da3eec7ee88491efe00bca9f81df05b5044e0868329004e1bfc35483730ca6443c1db40e78016022436f86ff01ce3484689826d08d2341424b9461092a30fc01195851a51039e00580890dbe1bfc15082ab01ce14040898c391866125426e9461187604d401181d38b52000ca0941138d961b2437f935d1fba19bca22802f22821c12073c3290112009c36f86ff08d2135413684fd186a342c6578cc5088a039c24d800521ce41842378d0f0e461c94637801b0b5241ac397875b05b651743da8c9d070e2204677400b850611d4005806b01ce12342488061183a32cc1508cc721ce1c8c83581d280c3097c12b8d048017018423a80890dbe1bfc005827d007e097c61f8257053e3414665848b0876088c03bcd290b5205ac2fe860302ca07a46978ca5190a0724089858700ed097e35495d2801711d436f86ff00160aac61c8489186611a427e844520c2308c4cc8479025e574a005c6df0dfe348461f84891a0a11a488d95f10096002a12bc3290d961b7c37f84692be2139c33782da849b1bfc04486df04be11a41368257049a09241458491059e0ba465d8bd119650b3e66d8bd119ad0a2e61782e91855093637f80890dbe097c234826d04ae009c126859128ce4964133c11902750936126800508ae009c19b86df0dfe0a2c09d809708f2016c453826700423a7c1d5428b8dbe446c23480270d921b3c37f86cd06ca41248758b490e0e29f4b128f412622251427e816f088a01c4237425f81121bfc14582a504da097c12b42a58dbe0a4212fc28b01121bfc246825f0a0209f41748cdb0a2630ba13eccbb0a2630aa12fc48b091a0b8c36f94610046097c1748cb72b0a30aa12fccd92b0a30ba12bccaf05d2334a013c6df004e021400b8029010211bc12f825704fa0a941458c54854b1b7c37f94e305230094a30428b995a0ba4668427d84be1b7c37f80850d96021c33a88d111ae231c17a88c484bf0354014847f04be1b7c37f94e3018e00dc5d18549054e0a9460e425f802e02140138081124a1b3c77d825f06d9074e66381d3262a349213dc1a705c232ca135c6ff06b509a636586c9021a53341b942678dbe0c1c1ba813b083a0bfa126c6df004908de0d382e0844b125c682420586d209ca0e9ccc71a4a18c468541af985a30d43188c40833748ac2418561079d062630981ae821f0ce41a74069821e062422f802500c63024034859f275215c460b87ed103e087c4d1933300b506260128bdc821f04ec0028def018b117c11b40a3810a021c8ba407987163752033c2cf0cfa028c187824d00ce0314043807880cf0b3c33e80a3061e0934041806681470204051807900cf062478d4025804a019a03ec5a307610096010802507da1be4012807d021e1b94204410f804a074c81740c1804a0302031c0630d9241bc0cd8025021e074c0cd810f004a030471383f483a7165c204419b8dde018c02986d103a619e4337819b0a7a463c25d877f0cb25584a8a419b80a60084377806303a619e4368866f24561bc4a9e8f9b0336505402d810f28c211a423c8f2119f23fec7b1862f0fce500c112830d15e9074e0cd86ef00b6043c3788fc908f2074ca3084691ff63d8468387ed093e207c7b78f25266618bc11241d380c61b24837419b80a60084a0a86ef00b6018c08786f10dc21b245858be117da0dec37c86110e2a2064980906f1761018e13482050de2066c377805b00a60084a0a810f0dc23f240e9826700c614dc29f8f7f1c5e09ec13585fd0e1509ee5858bf117da0cbc559426b8b2a529a031c053040a074c13386ef0de2066c1348fc921be016c69c87032292086c03182e104a2186c8bc4269840a014c37781d30a7a19fc47641d38de2066c377805b055e014c0109449282a043c370946103a6089658e826917d9081637786f100a6043c010819b282a016c15794490dc20c1c22f81d3983e0dec58482f51615066e0128976821f014c01086f10dde01f402d8bcf17962bfc5ec8611096e2f3c37c886680fb009409d405380a6019e01281ff0181014e37786e100b6014c03e83f9021e0dec102819b03a6303c37b8615044a) (ReplayFast.packedGroup 6 0x264035804d183a0a7468f80891a2e124469240898d961b7c37f80891a1614542468cfd0f4211a4391872509aa1ef439788b918b61cb43378d19200210fc258866119ad0266035804d003230fc61c829d188230ac044c69b001201ee0bb8eee80ef006432e8c1c80d701dc02680190c7e34840358d3080ef1b2c36493c080d71a6c02fc00706fd013600c800b19ce338c618863f09223382022ccbb00161bfc18882368033221400c800b00d601dc329865d0c5a0a0c0228c3b009a30cc2459431186901366158c3b001630c436f86ff08d213cc26a94e30622308401c88b90a6e14fc398959f2162038c2eb83331859011600c806b00ee1974005865328620a0c00586df008a0134672805f1a1d01de61f8cbb1a5200dc026406b86c6002c36486df086e0dd4183813b00ee4c9403582fe80ef1b24345406b8bfa1c12030c00b0559017e2468cff08d213cc26a822f18bd013600586df0932124c67b8ce108d213cc14984d5045e315a022cc2b195e124c65b4043801630c424c8cde80731b7c03e9592806f146c89a8076804f0b7c1284019847a149400c8027186600dc23a851b001e1b7c183813b0c5620843e68119093900de36586c91b7a046a013c02700ae563c36586c91b7a30fa013c6df08d2009c7f482e300ae563c00386cb0d9213542798e0b1b7a3182013c057269d008e02b800b0dbe1bfc12887e304aa11c427984be80330064128800b0d961b24002800704e6069c8228a730cba09e4323844c80331b7c0aa800b086e10c40ed810b000a56d400c829d04520ccc14087dd0a36038a00cc00b0d961b2415a800f0a3636f2007c00b207a4fc2005c00f0032002c32c8c3f1a62041403a801b003a0d0c2418ccb1a2618c40d3805a8017003c00582a1004d002e00c86c90176008c15580190016344c6988ccb0c6206f422684648047006400786cb0dfe008c01b866f1fba06bc61f812f0ca5008e00c800f0dfe016c0118149035d0066007800b0d921bfc316803900320a0c15382a1055619441c689dd188230ac6168fdd04464c5461b876d213e0b0c6178037004609b4b0082f909f2107c7dd4037800a002c4bb835903f5006601c800f0d921bfc5e8865d006e094402189dd04ae0944082824908a609ac00c40438072197401b8043000a1eea021c251001e095a01cc00f0d961b2432387dd0072010c61f4023801e1b7c0114043820a01d400e8d6a8073003c013c29f187d008e23494611865003e00786ff004609b4b008fdd008654ec01c802709f2146c87f8fbb005a1b7c00e8143006e366c03586c9040e2bdc08b81d90e09010e00786ff1fba008c136960109f23eec04480391fd20132011c0390506003c7ee86cb0dbe1bfc2348043054e0a84443866f004633ec00280450c5a194c11d88ed0551008e36f8469001e010c443955d1fba1bfc365866f00720a9c24b94611a3a008c00281d312ed011667e8cad198634240798c7c80871b7c234800f008a521c02140458072003c01386ff114e52b201cc00f0d961b2401c8bd11f763dfc0178647000a430a01cc00f1fba1bfc01c827b04d900e601c86df08d2010e1128d208073003c7ee86df0dfe197432c803703be0944089826d08d2006600c82370e91006600586df153e2aac5528aa908062a82007c00b0dbe006400780431a164d7424d84691a26343c26a865d0b521a6401b85eb04a2345c657824d0a1600e404c4043801e006400586df092212346908cfd0cba11a401b84d504a2093414a8cb2801f00645e88007001d0066141800f04be0a0c00782a7003232bc1508cc5000a00e400586df0dfe342c9ae80f308d2446c03784d50e46382c3a2906b18ae1ed41ca872d19de31bc295962510ea06cc63f913f19190066141800f05420a9c00586df0dfe1244249848d003232cc67e8cc71a3a00e4234911b000a16a426a8e0b0bd6039c396852b008a056464083a1008656f40b4820f060e31c402380f68087320403586df193e05bc0218378808b17ac002806b0dbe07041038c9f0c124d2c0ec8043833a21d200cc28304be003e035800b0dbe046c23484d5183a13cc7058c6080171b2c36486df05c6002c7f482511f9e389415382990c8e120c0b9400b85c6002c03082830032010c0228fbb1fba4e4c7bf801d0c5a01346108c2b186630dc91084d5187e0a846168c41083e4c54617800f0ed901360228fbb003a3dfc9c9810d05061b7c02f804d00ee34a42d485fd0c0631846978ca501563d4c0e4819d04d2108486c407789323412026cf7f0c5a3eec00e851b021a1bfc15086a9110e366c20f826d015606742f5810d0506009c03d807706a6481410a911122f607840264077821a1b2403b407b821a1b24570842100ef464c383405f807600e4656404d9932325c18e8c79228e321a022c04304be3184884817280870aac14f804d00863184022807a80871b7c37f8cbb18c2332c6898d1b2212017c111843f1a0a122c0218076809b0a7c15586cb0d92191c7bf401980c202bc00c82ab1a410066057800b00c2039c171804d1872342c2498d211a3a0a8400c40af8016018407382e303d2013460e806105c6002c07381e9009a0a8405780198dbe16a42c8806105c6002c073804d01fe00140da93fd01564e0c00c80d903b234e4123830683b317fca6541b580c20b8c00580e7009a))) (q (ReplayFast.packedGroup 6 0x7c34d903d06e9007600786df04ce007428d8009020e001400586c92b6a412200ec00f00161b7c00e802300ae40f4a33401d8012041c36586c90dbe00740248fcd0c8e3194012805a803b00f400490430dbe11a40258107001e002c37f8311004e007401c84cd0032339a013c00f0012002c36f8cbf195e32ec00c82a30e7e1334653807d00d9008e004800b19ee341400c801f207a09cc1518651198606f43188d08803f5654007401d800a003c004800b0dbe1bfc025846908de00f44ef8311007240f4266897701124e42007c009001e059400586ff003a1ab400486af001e0574893919d196d007600780090016007400c8ced02c2059421b805719fd007600795cf0011003e00e8d29003e0074641800b19ca34b48f580090d9e197400c8653054614ec6768523199233fc1d08057001e0cf434d8d1c803f0074696800b19ca0c6c64180090dfe1a6435686af04ea041c65b801f05060a8c66493ad00e242c43c7909718be00f467f805708420d1404c401da3d6002400586ff003a008c35680270016002436f8d31190a339c6908d130636142c02e869b01f21224682846902da135465281c519ea0d42013c1070bfa3f4a011c01d23d6002c36f86ff003201bc357401da3d6002400586cb0d921b3c36f86ff2b7e45348a48fdd0a4617fc2fe866f09f24504357802f005240f4011801d024a0ee44bb946119fa342434d8374803b47ac00486c90c92012401384530039009e005903d0dfe13e4365866f00121b3c36f80730a7607dc138946101c633ec2ef82a88047002c02b8cde803f002422980751926006c00ec6ff00160c440028007034e09cc1d68a3d14e60b841ce801e80330024364865d05460e32004d1eb00121a640118027093200ec2918019008200dc0f3914d22923f7423f90cd008619440ef802f005a00746618255090205641468cad14e60e64123824a807700ec01180270926126424d8009008a14f468540418076008c2c891eb00120064300817480775654011402780460024013803b0a7a565201dc02323d6002436f84691866122ca308c3522923f740ef84808047008c0208c3a804747ac00586df0046148c01d804119ca33fc234960108863f0c26a8c5f1c4a01341178cb6808347ac004800b0dfe56fc2fe86ae8077008c8f5852300121b7c37f82a529c61b240208056804747ac00486990016008c0228497007612346858ce1050a327468b831b052d011636f846900d647ac00486990016011466f82850bfa51f464d81011a12315418d94aa8047008c03b800b091a33840048d1706361a64003800b091a338401d80610842015a03bc06b0dbe47ac022806f8bfa16a2011c4d500161b7c0378ce1004e13cc62b80231c160b8c1758585195d008e0058ce105060a4c0118cae80df002400584cd0dbe1bfca7184910b52347469480091a5a15048f5851d0d921b3c36f802500820dbc3838fa7288e0e8c3288cc900db18c402d406b93d21264ad5404d8526013431f8cba80c303c41a540578dbe0552022ccf719fa12446194027801200660058a6280130114013800b055a1b7c03080091866446c234806b003230e407c8027185a011414186ff1c4a015c0178443088a3fa461a84fd00da0bf4283848f11c630bc61d8c3f1846194c31680051332055c0e085a902b2076461285871879002600c8061187201ac00586df18821a6c0028375001241cc22f804717bd018603580450506009c00c8077198e0c5c0308cfd2aba123468e8d0b1a42194c3168cfd0076002cad886cb0dfe1b34002806f0e4641ac13283a119023f7492281631a3213e433785c9086e0aa2030c019004e01dc663800b2b62011414186df0dfe11a488d8d210ca618b40308e2500ae00bc2228fe909fa01b417e894519ae31c4846876b22a901de03580450506009c36f8497092201dc6618cc508d2580443584d518a2329c667831b0d3622a203bc4910936125c03580450506006400586df00c2220c329862d00ee33fc0028d090d360dd40049073086e011c0b48d3d18d901de36f86ff08d2446c712805710d600bc2228fe909fa01b417e887519a631bc846876b0f190186022802700c101ae0228283004e006400586df19c630c466095b100d61c8c83584970922337c6708ce710d6194c6548ceb267501ae005849719be1b7c2488ce1088658048309356808b0064022806b00ee197469040778cba220a022c04500d7197461f4045803201dc32e8d2101b60112026c04d00d630ac1468ca680d70a4c147404d801630c465482891981009e00586ff009a01ac32a928f004e32ec1858236804f002c37f8229004d01ae005806b009a194c15b408981120cfc1ba4099801610dc839899a8113091c5cc406b800a08a402686c90879013600c800b0dbe1bfc026806b0112026461f8c390c7e0a7461a8c41062230ac244869b18660dd488d8051072a41ccb07409981120b8c035804d0032002c36f86ff013218fc14e83111a3e02bc6928d0b063614542468493201a33f43d0842108d2077439687230276135421c8d190f7a3a7c25740af8922345c18d869b201a10841ba4099803201ac0268d211a620a0c36586c9015e1912044c06b0506013400c8099011218fc6908d31015f02bc4418cba815f1a6c18d86df092e3414234960109aa22a463040898032) (q (ReplayFast.packedGroup 6 0x6401a8007068d00d67fe801908d22b1410a85eb05c6067421080450cba3b3c05b803d0eca1d8c393872f0082541c71a80e9012a00fc01a8f05255636aa020c45300820c146d58f050f423d4203ec039000e01f404c86931ffa0064035925f0b22298453b8a6923de29aa04cc07d0132422c09d409980fa01141ba803905c6001c0ce80990b22025c22f8019026a498c29793e90fda1f243ef84150941026603e8005008a083c88e80190c1a4c6ca5c8e16812300149c8407d841e001401c92a100fa0084a25909100c6003c02b813b026a024488f87050c1a4c6c4c7409188c6265203ec0910072418c09d807d223a018c04c809680fb00e4002809120c604ec107802100c6025c95b80990c1a385c03e80fa813309cc2c8845f0602380c22687ed0056207c31582471e6a2b02048d2a1041e427490280210122036c269407f8b2248ea01cc307137a02bc03f8b53017200e450e80f100aa528c1068091180a02644bc813d29b10246848896d00c617842f195290412038a01ccbed00fe2d4c048809b001e05ec1be80af157600e45ec81310b2a12b406987e70fe242a43af814d136100e6048809b001e155c03f8b5302f630140ce80b9015e26f400593d1007217348ae4091817201fc5a986fb015e2aec0488c110132214c401853317da24242cc800f2056156c2e692032736303c0bc94f88173036405c8a1c80ff02bc03f81a2815f02bc203801902060e0c76e40bb9dc2016a057c0af180a267410040af96a61bec04880bb01f2006450e8bbb015e041205dc00f16a61bec00c8853100602eca4094428177006407e80e68173068c5a993b5177602e437d93b5163a02446088bd900c61c1c38283ef0b9a21c4007802101e6026a05cc091015e2bc46024091817219e48f680b904020d9c076805b0cf201145f6847927f23dfc29289bd0e0e1c142038411081e048428e95151ece08e408080bb177602441a08a1d101a38040248bd9026e04fc87240b9840202e44d1805b181e2fb423c861506ce28740898b5306fa0114a518abb207a50046e38027180a09640588bbb0ea2024c007819b1c3902e60228421004e02e2089c04515761084203807f000a3b845dd810301722c7402d8edd143a0d9c69993b1012629cc12082511c0d042e0318706820b21745ec40f981e20c1a079d279028d03c607980d9180a03c404c90370ab6508c27b943881e717ac04d40d981b203c610680e7822a080206dc0ff1e8103661838005163a0f0453980c98856031600180c180c61c1205dc0cb137a033c97140b9973200f4342820d23f60802057cc1117761bec1e8819d015e02e425191f1258e17342c8814681731bec42987e10a62313c4838abb08ae48bc2c89027000e0c1c0f5811514e502be37d825c813317ac0578a1d01322d4c55d89bd000a0c1c951810907de532460740af97b204c42f580af10da1faca8540af8df62d4c03f830681330264045407f80fe50ac011407f91d601fc02689bd000a2c741e08a730642008c053ca83069101fe6088005163a101c02a8021181e4efc007944917da155c9dd805b21be0abca6d9205105e02e403f4099860e101c02a80fd1dba029c00786f90132012c60840a7831a0b041f44099814e026400740a780aa2eec2038021046222dc04d927900b102662038bed23a61b541f381790e1617340e840898aea418203ec4f5007901de2f180a680eb0084007400980120e3a038c009065501be004880080db002428f406b80124702030c00911f5017600488ac80af00247644055801241ba026c0090e75012e004922c80930024aa8404780125552022c00926a5010e004903880830024877403d80121c0201dc0090db900e66078a1d16a64b0c55d403793f21bb450a4025804a0304023813d018207fc02385a7024e422c90d402d80124204897402b83ae1d3a007c00f000a0eac1e180551619003e007802b07562b14113402b8056003c1d5948d044d00ae5fe8ab5048e00ac5d98c03005a09bc19b9579075500b65fe8ab500562ecca28886d103a117499c402b805600240168fa5156900b65fe8b4b1342003c1718005075604240c28c00805700240078ec917f9009e004915a801f0eac002800e803300247d2400f80322ff4007802b156a00b400c8ab5004e2ff450b91e518020d2405a8b4a805b091c50b8bb308ba024c4eb402b80322ff40138b0f258a2f845d983c108ba29bc4ce8bf705ba4f7402d952b1801009e00c8bfd142e2f3c22f80c9048e2ad406282c517ed008e03191d2801f003c601804717f5003e0078019142e2c3c5fe8bcf06f604c40118bf7004e2ad41e6845f13560a6c11387f1047a04543af84010f65009e0988247072e1e6c3ce881f0fde102a011ca17179e0b1455a8247003f117c064401d88c64b6c567400f801e00660238dea801f2c3c5fe800f27020b145fb86811342229ca158be1059a016a007c22726062c3c50b822717ee2ad4123800f1802184ca158bb308ba14b431489272bb9003e3c58367156a091c1bd86792ae6385411c953928a22d2c02d8fbd0c221bac29390a5025243a2005c5a72352187c015801b0cf6447410c893f031e038a004c00f0012002c36f86ff003a1abc011801f0096440c00c8d13091e3482011c01d001e164402b90c72b29007e00586ff003a1abc67e8d0919be) (ReplayFast.packedGroup 6 0x364123806d057e04d4778852d05fd01de03b867900d219fc34080d501b201b409a82bf06fa00e412380291f36136ca7983ef1dee00a4010938904521c1c385876f1fda014c909927e80db01b409340d981aa19fc01c80d9029a0084050802900b60b740ef40d9807219e40c2806881ab19fc34080390052016c0108161018f071416e80f880ef00cc01c80291f3654441409389046a54f40348239210a1ab419b83670122091c03b81270306060203bc9f5057e01b61df81da806700cc02282368067001c01c802900b61844313881f27b60412014c02100523b84036840d2b8a08cc0198045080e378406c8027086e085c116800f00ee044407287d3014900ce0228ee100da5714019406d808a00a403692ad018e1ac4328822f0072242c06c40c780da035406380270042151a036c273006700a432886b1004e3b8479f8021050a01b40ad82b7056a00cc114876f299502b607882bf020901b6066871e805308cc79f802900da02b42f2821c80db00a4119806d207e06da036c0271e7e01b433c84cf0d4a1a0477080291e9e173437780210a461924af68043044a003c0348205026908963778ee1081a43ac1b38434840b00e422e84ab040a52243e9852d03ca03e401682471e1908160b0826b048e5392036c00f1e7e00a401385cd0042229c01c806d2ada01a403b8f17103220843fd87e104d608142968e28840b009c07240778072009c22e80e480db00a44538233036d00a60138021002e00a404380c701aa4ab42a3806d001e08040348225007211b42968f6480db0354014847f00da57b4a8d406d804e035401080c70a8e00a423f8083255a4b3400b873f0b52505a024d3df007100860138045007201b403480490042003c0e281c1000a155c0e886ed065d01b60358679206e01540318705004208ec024800f0df200e40e0806d038a01740e8824716321bb41bd8d2b214a016a024c02109aa08140318ebd04f219e403b89b50e0e19c40228407009109e610280630072008400780690c2612ac11d87050b9a16c43ff881d1dd9081601c845d206e1a04010800f0cf201a425584d50df2487c10287050b9a214c7da87e10aae097427142058042003c37c80390dde18dc02d40778cf21354010895700c61c1444f8077040a31a213ad1f7022d09c612381c484df01a4485803884db4b3c04b426b83ba4b3c0d94269877e049a012c0252b3101f6012807c812300940484039804a00e201bc025006d099e01282ae82ff00940bf4211804a0842095c025025503be01280ee839700940e540e5804a0392132c0250891090e0128242839b00940e6425f804a0e9212ec02504fd04460128110809f00940274259804a0d8207bc02501ed016e012805a84af0094a874255804a391a126c0250835092e0128d3c849300945224241804a3d3211dc025282908e601294fa83ab00940ea4231804a435a117c0252aad089e0128bf4844b00944b34223804a244210fc0251111083e012888e8413009446d4207804a26a2100c025135d07fe012899283f700944c141f7804a27520f4c02512a9079e012895a83cb00945e541e1804a2fca0efc025168507760128be683b7009459a41d9804a2e420ebc0251741074e0128baa83a3009457a41c5804a2aaa0e0c025176106f60128b66836b00945e141b3804a2eda0d8c02513c106be0128a0e834f009450c419b804a288a0c7c02513c906060128ae882ef009457f4175804a29c20b9c025116105960128aae82c700945614161804a2ada0aec0251539056601288e082af00946054155804a2c520a6c0251675050e0128a8e825f00945ac4127804a2b52092c0251681046e0128a88823300945924117804a2832089c02513f904160128a4a8203009453040f9804a2aca079c02514d503c60128a2a81db009450a40e7804a27e205dc02514d102e60128a10816f00945ef40a7a126374c7794069804a02dc5cf803901b201a41238ac1133a039a034c02501b200e405b8b9f017228844e7806900424ed4007944916460dec0538b5702f603b45f885571cf24f4c02d8bdd23ea064c57840a7804a02dc8288b9e80d3009406c8039016e2e7c05c89cf00d2039c05d8b570642029c0d140bb804a02e46048a210df602ec00788670ff624245f840ed804a0d9c4d1843100b60fbc91a8e3307b102ee01280b9144200e403480d9016e2e7c4e780bb01b60bc401280b9144200e403480bb01b602dc5cf80d9139e05e49cd85e722221bec47a805b10f608b205dc02500721bec07683ef11ea02ea076c37d0df61e8a073c0250172288401c806901b202dc5cf89cf2af62c8c1bd91d51b8e0fbc20784070822038ca7d8b570f46036e0bc817b1b9a003a06cc025043d034e22e82d08173009405c94fb000a087c59183bf173e083408a800315823cfc02d897f0071027e010803d256e027c34240b9804a02e40c08b9e81732fe406980b9004a01345e080d3001e3024a24912500722f7423185550b3e4a5a069c02522fa2c8c010808b031a013401e8c59020606c40dd40b9804a00e405c803d016e015c5cf80350d0902e60128c17181201345e08531001e512405c8bf10b9e04f423940b9804a3024a24954317b902de0128180815f3a0c007409b8ab6003a012c00500490266909800e8083170c007403fa736003a01acffd158a)))) (q (q (ReplayFast.packedGroup 6 0x4ed4065859501ee00dc04785cd0bc2444487c8e2f00e605bc0a283b5023e162c01d84250fe9023e01a8187000602c409893b5006e03b42ca944b02260df410f8133025a01d437c80150496267412680d7024206bc1f7852f08b64dfc6ef87ed0fce1f7c85484df09ca553c89e84a50882023c0be82bb057a0dc2058c035207a0d940018187017207ec4ce812900ea018ca2580cb021644442f0961b075e035c12b80b11c0103ee031815e8197037c06585e30245035e0318d3925ae1c2429b8e2e806b061c001800704ca06c2001c0050252541c10a80030c1200d401e84f501f6035a001c00302520054a83821501fd061e0c393d081ff10dc01e80ff060a0c9a0c3c5e3025200142d38695260906160ab8f9903c1060e04d857a82ef14749ba416b878205da0b4c45d0071053e22e89208247086c7f281218e1217540314111875e46ac004c00910fd04361f79180821716ac0cb400f8b8a003a084c5c7001d041e2e4800e820b172c00741038982003a075c4c9001d03862f3800e81bb179400740d98322003a06ac18d001d034e2b0800e81a34ed408440cd800a0982063c005022102262238088817b00547e440b5800e07d2041c6ef1be901de05189f680e307cc331406f8dee3cfc01c805d80b61a1c0c44047826204ea022c1a30269010e8078397005f091c01c4029877e104a013c15b072d008600c8164803f063c0f9815c802b00540108043008a012c0454015808e00a4002801f005e00540138045004205740ec8117037a024c0698038808f0084002801f005e00540148027008a00e4023899710421f8417f83bf0122372c2094047877e0742014c02900b500be01c802900b6003c37c80270c6e04d401780290cb201bc02e8047000a007c20b8419008a19fc91386af207e0da4914406f804e001494e4053a7ba01a2023c0210e0a014c4ab804680bb001400f80210cd2011e0078045000a00a4010805b00d200e4133890b00720734123837b02c21d4407c4027800a007c01381a2805f00bc021c005003d00be01786b10442008401483670086016c01c82ff016a025a021c02f0cfe1aaa017c00500e201740148f9b020a00bc21e804307160084045802901060fac38285bd008d00be038805d020a00a47cd86d5169201a494e80830b5a0f94017841706ba00a401080530da6489c7bf913300de15fc0b58ae680e30174014868105de01dc36986d50de201c41e485ac80ef1a048a283d280bb01dc340903700ba1064085407780ba106406880770d4e0f4c38586d51c4501de010888b01160174196806900ee0054007803927be05840ae818f01f216640a74083883203743e181e323cd01de02e8021295101be369857900a50176010805d01c2105c38585e9002a033202ec05d244e01dc041804500dd020e4458a5f021a405203bc40702063b74aa48f38808f06545e98123008d01be037806900ee043401c890b047a0ac411b407780d2017491380210052016c80a947d2272312c38280531602003c255813480df008402e92270052041c071901528fa44e4aa487051d6a016c203805318962c04154405d810a020c48e95d92539011e805803a8087010c21e403381fa10da00fc0290042016c0198077003e01a433c92ad0072011402e83f7008e1b5c368861f0e0a1c1c27785e7200640fc8b7953914da128c29282ad123608f405e81c127a6074a023c3f7004254f402394f505b20334a9c40478cf219bc263953d07ee4ab4010822b008e1c1c38583a700a6179c81f913301a9011ea9e82d30cf219bc1fb806f0e060d04023406f80421c144ab805280bb011400f80690cf200cc037805d0da254f433780c701b200bc1918e2b09961abc38580df24b9036601082d9200649fc38540c780424fe43c591f9064501be00f8069255a19e4019802100de0d9c9fc878b1c1e14e4a8a812112dd01be00f8069006619e4010806f0d5e0d548b2903700a501be00f806900de37fa05ac2dd0269007e02280b5003e00840b080390052016ca1580c6816b007c01c803301d60a0c014805b00421a64123948d246a20843f080b50142044c6e5942b029902d601c80b5043e0364073401f82d203ac019802900b6523401c8063048e48d440c90a9030e049400f811282d3008402280eb0066059401c948d155a09349e340eb808a01b41be80eb023607340f7818081d701b4022802900b600cc141869901220df41df81e901b2018caa240d98072091c30a80d9001e537c1df8247057e0df43c187a7105e476417683db29e6199c88280eb02fa0fcc96e40d9848e0df42ad93e70f4e20bc1ed8717220903562bc857f02d60ab203bc03300523e6c03b82a1053a035418580d882b70df41bd812681b300cc082823900d2035403b82a1007200a47cd825b00b60364009948d02b6006c0b480430aa2060c1239235103227bc09380b501cd060e2a8814302360df437589db26e6071422b870508a20e6a0b4c02900b6184401086d30dc2014c0c1814302c203e41be82dd0ea211e40e2800f0c6a2a0c413881b2666115c2bc857f1c1e05a41e541838c22091c91a8819104a18d423c82591ba2077a0adc03300ee0a7415082a30052113a082c0291f3654f4368861f0879036601c802900b6024437b897e81ab00cc03b829d007200a47cd80210cf219fc351806901aa) (q (ReplayFast.packedGroup 6 0x7a037c059001e007400a806f03a2046c0c08119067e073425a406f80b20bfc02c813500fe00744298803019a00cc02c801500f2169c88e869506ea025c1df94750aae079c03780e300b6105c038870b02f2458203cc01d10a61fbc02c8227077e01e203fc0590bc21c14007801d10a61d7436980632a66175409481eb012206b4049813480e3105c385811d0b9a0b54645806880df1bbc1d78b1901c501660d1803380b205340078143002a04bc0668005024e0efc0ed80330142000c0ef8af10a5e155c092845b0ade1fb43ef95dd00e100ce0028127077e076c0078143029a0074066803300de01c6064811280df04ac25a4033802a04bc0078059029a007442987e1000a049c1df81db02860cdc8398113189e12ac019806880b3003c0668059000a049c1df80c903b5016600e800f002a01d40978143014205340898169228500d619f91771ca1007600e80d1001e033401a93b5019100d600a801d025e053437c8075014214c40078143006a4e8c9f2812b196900d600e800f022600d400a812f029a1be403a8059014100760d186f900ea0bfc0068029001e024400780d3008a003401c8247003a024c35d833f049d007601c80930df201d435f801503ae0074298809b01660b2a02cc5310595011e02c80be801f01ac007814d00d200e422e93dc801f068c034804700fe00140698097001e1bdc13a88511062214c401806f077e074403884ab259e23e406ac5cd1e7e016a038c07505fe297403881790b9a00fa037c6f7037a01bc03a809b05fe035425180410b9a16640a340d58dee05a4483406f8dee214c40192cf0b9a01ba03fc04700d204a400786f7002a214c4018815026a035403f80d9012d01fe0cd815703ae01fc0c184ab0309036600786f710a604d406a8803002a036402c84ab0aae3e647d0819f034d016642987e10252026c0c1857f0b22115c120890f09be069425181a700b2010206cc6f710a6205409a80d502520bfc05fc5312bd6082c05f40d58252003c03a84ab0072262415c85a72a66447436d930c808f001403480d50dee003c03a82ff10a61fbc06c80470051036677f9233012d035603481350956018c38282271bc9034e00a837481a3076c0028268819b088407740af848202ba05fc09b284900760ae82310276091c231839727921e743f7801c814f0364083409d83a604c40d7408b807201ec9ec8118810f07dc002837500be034406440798276379c22d856a801313541be93b5000601d400a83d10072008412386ef1dc20ebc1cb83ef0f361e5441890a925920f5c03482b900124baa02bc021032647d2028c531026901362e780708097044c0988124805300a408b403188b6033200bc2ff0b9e025a006c03d001e01f4045800d002e012c06a80310632021c031870501ba3b0a025d48500fa003437c809710a6200c40a804b009a07ac17f859920b501360a08319037e05e402885b30afe1734482404b809600e4007948500fa013437c8853102a200c0458679012e003403c81eb063205e42d990d30b9a076419d8eb500ad01e617f905b04162f2429881a8801b01e477d800f00fa022c01e8679013a185c026800d0dde0b5c01d8f2b04a901e6007807d0116027436a8f3f2bca1c1c7e383df07c210649758079098a4dd204ec00f00b6013401c804b048e25fc37c86bf01aa52441c9404d80fa0132025c09d17f2012a047c1610a66058a025c03d0096029c007808b017e19e40e281d5007205940b080f9155a173c17b404b814e003c0b28161011600f402580bf02c607140ea803908c603e455694d310761fa4251880f291e023a057c5991e79029e007809d000a0134215409d801e024202bc057048e0efc0e88463040601f40a9408791ba190a03cc0d301d6041a033c97f02c100c6a7f80d50136041c03c839101d604e2007c005003200c40078799013a101c03e803900ce184c07380d4801f00c403e800f013a101c0338039010e184c07380dc810f53fc20b8ec280630274203807d001e173420c841700ce1bdc00a80ff01aa037401881bb03d63b0c100943d205100c60409368801f01f404e840700ce005407f80d5001e023c05780d3010e00c418980a681ff00e409a82ff09560dd437b845d120d039e04b86f70aae039c255886d03fa536c2e7815481cf48340e8409d8032039c163945900ce03fc06a83e70db6003c06e80e101c6027476181ba81ff00e415c86130dee21b44c484ab03a205c40e040e7a9160f92033c06900ce0882066c59f1d3d023e06a81088043023c00c80cd0072016c047899d01ce091c117821b0c2201d4a2593b50df203e40ad83e30aae11e460f863308be072c005802081cf086c3088003246a149c40c88230f3e01d4a2581df096e097a047c0ff00b6000c01c899d0216267401c8611000a01f408f81cd0236039c04782c9049d047e4ce861100060dec3758393048e01d437c845d01f2155c60f410b84e200141c9837b03a103fe01c80cd000e016c3088003020201d407f94ed017503fe03a958900d2090c07983c50cca173478a8260819b016c01c8003046e48d4411879f000e02e611b839706f60332058c5952521023e08d809303a101ce12981ce806b00d40a1403788be00e201ac0930299000e10d80350006061c094899d016201d4031944b0aaa04c4107811301da) (ReplayFast.packedGroup 6 0x26007800100c6015400c80690012001c17d838901e100260078001001a002400e80a0801300641de8013041a25b40658008803b0004006812500aa08e4aa18038801f00ac00e813b022e08c4007815d000a06041bd802f008621b2017c6f900ea025c0ec8593005e204a007c06b001d00ae09d801d001e197c0008005077e03dc10886f910da1fac01b9504801f04ec00e800f012e01a437b80b0803b001400680150a2204ec000802b003a00640ae401d800201b4015801d00d219ec37d8851103e1c6c3e482e3007252ec02d807d0106076429984750b3e117c24e401d803a01240ae402b80da1bec4288785005600741df811b057e00c47c6401d803a00e2018c2e3039900ae37d86fd0f3e21443c2800100d20efc01582b912f205e401881cd00670064000403188ee3e340948d4b023500ae000867b0df6560c02d802b11ea00e2015c23d1af6073200ec6130df6030c000400f826200a2004c019002a0154968809f01f50006007800128ca0022007c001003a0024018800f0df617ac015803300c61a2c0a3403383a606a404e9290803b007401983bd006a001c0648100806b00741de820d001e002400080310056018c01a816b071202ea01ac6fb10ce42a42c98553204a051c09485cd0372119c3844033803a2b14004802b0002003c37d886d0fd6001c08080bb29a600e2018c031002a00cc02f4031806201a40158015000202dc2a9800f00121bec12592330fde001408c86c70c2600e2018c02b002a000405b8553001217ac5e4800f0df600c46f6819a806301ac01a402b802a07840008009001e07940e08531006200ac03440318062007407e8115014900d600a80868067007400080c48063003c0008063003a1bec00a81e50382078407c8853000e1f8407993d7071203b2000c009001e1bec00a80010382078442993db10da219c3f0881f0f0a403c854803101da00cc12e80f923a2128c01c91d92976052c15c805b25d601a2019c001014a0074000803101da003c37d8867215207fc6e391d51fca0fbc06d954e8063000400e8031000e2b14079403183860072000c01d0002508c018813d0132083481b91c706ee41ca018c001003a002400a813d041a06e40bc85eb015d000600085570012173c00780150c9a066c01881ae8003002404d80010b3200242f580150482007401c806b00d2184c007837d0df654c4436880f27ce09142fd81eb022a182c0804001801e007421080090bd61bec00a800110da403c01981c5031e058c104804708ee001c046953110861bec2cc94d1028e07b40d085d112f24cf44644033801e1bec00a80090bd60004436900f2a62203c01981af006a11dc09481a50306164412085fa806b003c37d8867215254c440780090bd6005417489b102f2068401f85cd048217e2019c00f0df6005400485eb000221b480780930336011c01784768003003c00485eb002a54c43e4880f000206bc0198129030602642c8845704823e2406a85f480031bec9ed87df013602cc2f583d10002066c01981290132115c12084e480671bec37e875f0bd606ac0bc803f0b9a09042cc902a8003026c2f5804723a2000425181370332041a018c5990315007600480d3026a003c37d9437001e002437d813510ce42a49ed87df003a034c00280970b32062ca688147013610a42e685d30ba207a40c08041007e128c0bc91d12a9e25e417383f30169007600780090bd6034c00a8241003a01a409a813b00571bec43390a910da1fac42887df0062167c22d94d1028e48744d5890709ca3fe494b81c901d2173409984a3094e17642a88807020a1cbc0bc95870129007609a80090bd600541208545001e1bec43390a901a611a41488f6b120e194c2518ee112a64baa004c015003a06d40ab800f0056058c00480328057005400e802b06e900ce00e80d28057005400e8157133a017a00ec02b0066001c01a81750402007459780451e7e038406e8276803b0074034802b0066003c01c8007006a06cc37d805c808b00ac0198007006a05d4562802b0066001c01a81a7001e05ec0158033000e00d40ba93b502aa0d640868430806b00544ce802102e60542019c01d05fe01a401c800f026a01d425586fb10ce46843fd868700b63cfc2e6826c8057007400a8685007900760078007003a00cc015827301e20024072402b800a003c1e880150056004c578802100c642b2015c03900ea1bec1e880910056016c1be8247066a025a019c039003a01d4002800f0df60df4019899d1482016c1f1895d012d00ce33e8075000a003c1e8801504e6562401080630221007600282ff018e003c07e81150192069c0b086fb002a00e40d98241029d003e019804d00ea068c17f80330346034c00e804d00ea00cc0d1800f001a21443c288530fde1f843ae8045002a024404b80290126313c01a84a300b2026c02392d9020d016609d8231246501160228032808f214c40a8129008d0136026803300b2068c0144059801a00ca028d4bb007101360028059001e007400a806f00a2034c038807902ba071402680f880f3214c40180970416434c01c819f050d01c62f581d50a620cfc0de405180b2034c028819d001e016400e80d310a6200c038825d041606848694071803a016400788510f0a214c3ae8071038a00d40de4071833a025c10580390e96))) (q (ReplayFast.packedGroup 5 0x194c1298dc8803b0ae400940178dae000433d88ef0006026c0048551002e07f200dc0030022157c36b8001003a028c8d4801b00ed0076001803900d200747ed8580803b000c008855d01361b6c000800d027e022400e8dcf07ce008c77d8417003d008e2ae80cf015612e4011868f0e09008e9888072803f000c000826301c611fc039821902ee1c1200ec01501be447418a904704c613ea009c6db2bf64c32008c001000600e4009857b03f215e48c6813708ae014c0018001005a0054004867b003a0214040938507aa05643298010803b3f1c0304013802a000400680030072169c007867b254e004c572857f04263f1c22b803b00c2185c02d8e3f0df2040c05340138cf615dc09b813f00c20e6c1c584bc801f002400185a70b220054006803900d21bdc9ee871b10da115c407900f0afe04a465182ff011614cc2fd93df003d002600493bb00260a0c01c80010006006400a801d00f608bc02b82472172000400c80f902c2166400a808f0412003c03486f70842063c8138023244a07c40f6868900430c6c1a6401d801e09ba009c0090dde003c000801929e201a400a8251046e197477b80070159003e000801900124eec7664009802a003c004801300060004abc944b080e474c00c83530da61b5405e83e520022584159816d02ce15ea007c0130002006400e80690dee016c01c93b50042115c007812902fe00943438022804b016c123815b0725008e04792ba804301a437b8330801f000c00093b507c600e400c805b0132056c007401d80124c0c0104013807a19ec000400f8df2003c4ae80f8801f1be44bf4009802a19540008019000e016c01c8611046e189c411879f04a2000c02780b91e1604a49ac40038006004c00480330285000e00180098046003a001c003002600240898125003a009435f81df0492204a012c0130012012c436900f000a009a00ec0130255000e00780030026414403a812503be1be405840138056004c004800f00060092009c0350002002437d88672152214440f83d1001e001401880370032089c00980d7019617342f081fd0c9a00bc251818f07de007201bc0090df6214c3ae886721521fec015800f08420cec10381a70aaa40c46b9817b076652bc2db81c7063e25ec28783a880631bec015807500620cea01ac00f00121bec015821b06760094018c0b103b900be0028a8d00c900ae000801900c61bec42987ef10ce42a4428881f005600bc4df800106fa453c00e810300d100be0048165049a48cc07c402b8182173403186fb0012219c85487fb10a2207c11385b10c9a128c0c789bf003b0df489e914f057201a4975805100b5) (q (ReplayFast.packedGroup 3 0x382c0b68db48027002c00480d08023002400580d1001e016c01c800906120242007c0330012002c00080391d9a01a49ef8090801b00240f481d7109e076c0ec86fb2a6214cc003880f108617d435092bb204e174c2e880f50041002e0008019001200040018039001a1b4437086ef00b6003c051800b0022164400986f9012e219c03384790aae1fcca6a40138cf61b44081866e8023000400186d10da615ec8c6813700ed003e01c800d00061b4c034800f1fb615e2006c00d0072000c008801b0b4e15cc00b80690026128c00e89888027005400b80030aba026c36d86d7000200340098705200245047118ea302ee) (ReplayFast.packedGroup 2 0x720054005800f0ca60044009800300021a0c0a482e300b6002400a8005000e0dd404b83e308f2005c0148019001a01d42d3911d02f63134758401986fa11e400380050df618444368cf3077e21448518faf1052116423082230e3a08fc2ac810f0c69005e17184d5015204f471d81bf21da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40237 : (runProg 6 (evenMask 217) (s40237,get4 s40237 0) p40237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h46 h52 h54 h64 h76 h90 h94 h100 h107 h110 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z4982 u107 107),Z787,Z787⟩,⟨Z1580,(R Z5833 u124 124),Z1580,Z1580⟩,⟨Z2489,Z6939,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z5214,Z969,Z969⟩,⟨(R Z1814 u100 100),Z6214,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2813 126),Z7265,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4348 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,(R Z5473 u107 107),Z1114,Z1114⟩,⟨(R Z1976 u110 110),Z6615,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7539,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z621,(R Z4583 u124 124),Z621,Z621⟩,⟨(R u57 Z1253 57),(R Z5622 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2188 u110 110),Z6800,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3527,(R Z7844 u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5052 u124 124),Z811,Z811⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R Z2556 u114 114),Z6977,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z289,(R Z4154 u107 107),Z289,Z289⟩,⟨Z1003,(R Z5259 u107 107),Z1003,Z1003⟩,⟨(R (R u36 Z1844 36) u52 52),Z6334,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7330 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4400 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),Z5503,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z6682 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3341,Z7605,Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z4644 u124 124),Z654,Z654⟩,⟨(R u28 Z1349 28),(R Z5650 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2254,(R Z6837 u52 52),Z2254,Z2254⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z875 26),Z5104,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u1 Z1678 1),(R Z6026 u119 119),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2655,(R Z7026 u119 119),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z4214,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R Z5308 u124 124),Z1044,Z1044⟩,⟨Z1905,Z6406,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z7416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4444,Z484,Z484⟩,⟨Z1200,(R Z5549 u124 124),Z1200,Z1200⟩,⟨Z2072,Z6725,Z2072,Z2072⟩,⟨Z3388,(R Z7665 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z705,Z4699,Z705,Z705⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5748 u124 124),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2339,(R Z6877 u119 119),Z2339,Z2339⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z5146 u124 124),Z940,Z940⟩,⟨(R u36 Z1728 36),(R Z6094 u52 52),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2735,(R Z7165 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4248 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,(R Z5437 u114 114),Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),Z6506,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3018,Z7493,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z577 76),Z4535,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1223,(R Z5602 u114 114),Z1223,Z1223⟩,⟨(R u121 Z2126 121),(R Z6763 u119 119),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3469,(R Z7801 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R Z4919 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,(R (R Z5794 u107 107) u124 124),Z1485,Z1485⟩,⟨(R u127 Z2435 127),Z6898,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z794,Z4986,Z794,Z794⟩,⟨Z1584,(R Z5848 u124 124),Z1584,Z1584⟩,⟨(R (R Z2504 u110 110) u128 128),Z6947,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z247,(R Z4113 u124 124),Z247,Z247⟩,⟨Z973,(R Z5220 u124 124),Z973,Z973⟩,⟨(R u36 Z1819 36),Z6247,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2828,Z7275,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),Z4354,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z5477 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6626 u119 119),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7548,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4599 u107 107) u114 114),Z631,Z631⟩,⟨(R u121 Z1277 121),(R Z5630 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6810,Z2210,Z2210⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z5065,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1623 28),Z5970,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6981 u119 119),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z4179,Z293,Z293⟩,⟨Z1012,Z5264,Z1012,Z1012⟩,⟨Z1876,Z6358,Z1876,Z1876⟩,⟨Z2923,Z7338,Z2923,Z2923⟩⟩,⟨⟨Z440,(R Z4414 u124 124),Z440,Z440⟩,⟨(R u71 Z1158 71),Z5511,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2036 36),(R Z6694 u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3355,Z7614,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4665 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1381,Z5714,Z1381,Z1381⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6859,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z884 26),Z5111,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u65 Z1695 65),Z6039,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u119 119),Z7061,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z319 71),Z4223,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,(R Z5422 u107 107),Z1053,Z1053⟩,⟨Z1914,Z6434,Z1914,Z1914⟩,⟨(R u121 Z2949 121),Z7428,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4450,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1206,Z5562,Z1206,Z1206⟩,⟨(R Z2079 u100 100),Z6740,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3425,Z7675,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),Z4711,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z5758 u107 107),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6885,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z944,(R Z5155 u124 124),Z944,Z944⟩,⟨(R (R Z1759 u100 100) u114 114),Z6118,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2744 u54 54),Z7195,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4319,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R Z5441 u124 124),Z1082,Z1082⟩,⟨Z1953,(R Z6527 u52 52),Z1953,Z1953⟩,⟨(R u57 Z3032 57),Z7498,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4554 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1227,(R Z5608 u107 107),Z1227,Z1227⟩,⟨Z2151,Z6780,Z2151,Z2151⟩,⟨Z3473,Z7808,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z751 71),Z4953,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5802 u107 107) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2449 u107 107),Z6910,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z798,(R Z5019 u124 124),Z798,Z798⟩,⟨(R u127 Z1589 127),(R (R Z5860 u114 114) u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2509 57),Z6955,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z264,Z4123,Z264,Z264⟩,⟨(R u28 Z981 28),Z5236,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1825 36),Z6275,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2848,(R Z7288 u52 52),Z2848,Z2848⟩⟩,⟨⟨Z387,(R Z4361 u124 124),Z387,Z387⟩,⟨(R Z1128 u94 94),(R Z5488 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6639,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R Z7562 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z644,(R (R Z4615 u107 107) u124 124),Z644,Z644⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5636 u124 124),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2242,(R Z6816 u52 52),Z2242,Z2242⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5092,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5986,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z7003,Z2632,Z2632⟩⟩,⟨⟨Z297,(R Z4184 u124 124),Z297,Z297⟩,⟨Z1019,(R Z5278 u107 107),Z1019,Z1019⟩,⟨Z1894,Z6375,Z1894,Z1894⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z7381 u52 52),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u26 Z459 26),Z4432,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u71 Z1169 71),(R Z5515 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R (R Z6710 u52 52) u119 119),Z2044,Z2044⟩,⟨Z3375,(R Z7625 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z4675 u114 114),Z680,Z680⟩,⟨Z1387,(R (R Z5723 u107 107) u124 124),Z1387,Z1387⟩,⟨(R Z2316 u46 46),Z6864,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5118 u107 107),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u65 Z1703 65),Z6050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,Z7101,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z324 71),(R Z4232 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1060,Z5427,Z1060,Z1060⟩,⟨Z1922,Z6462,Z1922,Z1922⟩,⟨(R u121 Z2955 121),Z7469,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4456,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1212,(R Z5573 u114 114),Z1212,Z1212⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨Z3441,(R Z7710 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z4722 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1447,(R Z5768 u114 114),Z1447,Z1447⟩,⟨Z2406,Z6889,Z2406,Z2406⟩,Z3663⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3878,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z950,(R Z5176 u124 124),Z950,Z950⟩,⟨(R Z1763 u114 114),Z6150,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2767 u119 119) u125 125),Z7207,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4332,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5458 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1962,Z6586,Z1962,Z1962⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7507,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4563,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1231,Z5613,Z1231,Z1231⟩,⟨(R (R Z2162 u46 46) u58 58),Z6787,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3503,(R Z7821 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z773,Z4959,Z773,Z773⟩,⟨Z1554,(R (R Z5812 u107 107) u124 124),Z1554,Z1554⟩,⟨Z2463,Z6924,Z2463,Z2463⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R Z5040 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u127 Z1595 127),Z5899,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2547 121),Z6971,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4138,Z270,Z270⟩,⟨Z997,Z5240,Z997,Z997⟩,⟨(R u36 Z1833 36),Z6302,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2878,(R Z7305 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4370,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z5495 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6654,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z7582,Z3328,Z3328⟩⟩,⟨⟨Z650,Z4631,Z650,Z650⟩,⟨Z1341,(R (R Z5641 u114 114) u124 124),Z1341,Z1341⟩,⟨(R u36 Z2247 36),Z6831,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5097,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z6010,Z1659,Z1659⟩,⟨Z2643,Z7017,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R Z5298 u114 114),Z1023,Z1023⟩,⟨Z1899,Z6387,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z7399,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4438,Z473,Z473⟩,⟨Z1191,Z5534,Z1191,Z1191⟩,⟨Z2059,Z6717,Z2059,Z2059⟩,⟨Z3382,(R Z7641 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4686 u114 114) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1391 u92 92),(R Z5738 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2321,Z6869,Z2321,Z2321⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R (R Z916 u90 90) u114 114),Z5123,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u36 Z1715 36),Z6079,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z7146,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),Z4243,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z5433,Z1070,Z1070⟩,⟨Z1928,Z6478,Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7482 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4463 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1219,(R Z5584 u124 124),Z1219,Z1219⟩,⟨(R u57 Z2099 57),Z6757,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3454,(R Z7789 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),Z4906,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1470 u30 30),(R (R Z5777 u114 114) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2427 u63 63),Z6894,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z964,(R Z5190 u124 124),Z964,Z964⟩,⟨(R u36 Z1773 36),Z6174,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2800 126),(R Z7225 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5466,Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z6603,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7516,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨Z1235,(R Z5618 u107 107),Z1235,Z1235⟩,⟨(R Z2183 u110 110),Z6793,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3519,(R Z7829 u119 119),Z3519,Z3519⟩⟩,⟨⟨(R Z781 u12 12),(R Z4964 u124 124),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1576 u63 63),(R Z5824 u114 114),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6930 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z4983,Z788,Z788⟩,⟨Z1581,(R Z5835 u124 124),Z1581,Z1581⟩,⟨Z2498,Z6940,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z970,Z5215,Z970,Z970⟩,⟨(R (R Z1815 u100 100) u107 107),Z6218,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2818 126),Z7267,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1115,(R Z5474 u107 107),Z1115,Z1115⟩,⟨Z1977,Z6618,Z1977,Z1977⟩,⟨(R u127 Z3256 127),Z7541,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z625,(R Z4584 u124 124),Z625,Z625⟩,⟨(R u57 Z1254 57),(R (R Z5623 u107 107) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z6801,Z2194,Z2194⟩,⟨Z3530,(R Z7846 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z5054 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1611 28),Z5958,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2570,Z6978,Z2570,Z2570⟩⟩,⟨⟨Z290,(R Z4167 u114 114),Z290,Z290⟩,⟨Z1006,Z5260,Z1006,Z1006⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨Z2916,Z7335,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z430 65),Z4403,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5504 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z6683 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,Z7607,Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4651 u114 114),Z657,Z657⟩,⟨Z1358,(R Z5708 u107 107),Z1358,Z1358⟩,⟨(R u36 Z2256 36),Z6856,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,Z5105,Z877,Z877⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7032 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4215,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5310 u124 124),Z1046,Z1046⟩,⟨Z1908,Z6418,Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z7417,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4446 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1203,(R (R Z5557 u107 107) u124 124),Z1203,Z1203⟩,⟨Z2076,Z6726,Z2076,Z2076⟩,⟨Z3390,(R Z7666 u119 119),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R Z4702 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5750 u124 124),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6879 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,(R Z5148 u107 107),Z941,Z941⟩,⟨Z1729,(R Z6095 u52 52),Z1729,Z1729⟩,⟨Z2738,(R Z7168 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z333 71),Z4314,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z5438,Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z6514,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z7494,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4539,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1224,Z5603,Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3470,(R Z7802 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R Z4931 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,(R (R Z5796 u107 107) u114 114),Z1487,Z1487⟩,⟨(R u127 Z2437 127),(R Z6899 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z795 76),Z4987,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1585,(R Z5850 u124 124),Z1585,Z1585⟩,⟨(R Z2505 u128 128),Z6952,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z261,(R Z4114 u124 124),Z261,Z261⟩,⟨(R u28 Z975 28),Z5224,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1820 36),Z6262,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2829,(R Z7276 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z369 71),Z4356,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1124 u94 94),(R (R Z5479 u107 107) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z6634,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z7550 u52 52),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R Z4603 u107 107),Z632,Z632⟩,⟨(R u121 Z1279 121),(R Z5632 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5071 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5974,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6986,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z4180,Z294,Z294⟩,⟨Z1015,(R Z5266 u124 124),Z1015,Z1015⟩,⟨Z1879,Z6366,Z1879,Z1879⟩,⟨(R (R Z2925 u119 119) u128 128),Z7347,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨Z447,(R Z4415 u124 124),Z447,Z447⟩,⟨(R u71 Z1161 71),(R Z5512 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R Z6695 u52 52),Z2038,Z2038⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4666 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1384,(R Z5715 u124 124),Z1384,Z1384⟩,⟨Z2295,(R Z6861 u52 52),Z2295,Z2295⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z891,(R Z5113 u124 124),Z891,Z891⟩,⟨(R u65 Z1698 65),Z6042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z7074,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z320 71),Z4227,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,Z5423,Z1054,Z1054⟩,⟨Z1919,(R Z6442 u52 52),Z1919,Z1919⟩,⟨(R u121 Z2951 121),Z7461,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4451,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1207,(R Z5564 u124 124),Z1207,Z1207⟩,⟨Z2080,Z6741,Z2080,Z2080⟩,⟨Z3427,(R Z7683 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4714 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R (R Z5759 u107 107) u124 124),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R Z2347 u125 125),Z6886,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z945,(R (R Z5163 u107 107) u124 124),Z945,Z945⟩,⟨(R Z1760 u100 100),Z6122,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2755,Z7197,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z337 7),Z4320,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5454,Z1088,Z1088⟩,⟨Z1954,(R Z6530 u119 119),Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R Z7499 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4556 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1228,Z5610,Z1228,Z1228⟩,⟨(R (R Z2157 u46 46) u58 58),Z6781,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3498,(R Z7810 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z758,Z4956,Z758,Z758⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5803 u107 107) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z799,(R Z5022 u107 107),Z799,Z799⟩,⟨Z1591,(R Z5864 u124 124),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z6957 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z4130,Z267,Z267⟩,⟨Z982,Z5237,Z982,Z982⟩,⟨(R u36 Z1827 36),(R Z6286 u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2849 u63 63),(R (R Z7292 u52 52) u119 119),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4362 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5490,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z6646 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z7564 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z646,(R (R Z4616 u107 107) u124 124),Z646,Z646⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5638 u114 114),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2243,Z6822,Z2243,Z2243⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3808,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5093 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5998,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z7011,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z298,Z4195,Z298,Z298⟩,⟨(R Z1020 u92 92),(R (R Z5283 u107 107) u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1895,Z6382,Z1895,Z1895⟩,⟨(R Z2930 u128 128),Z7383,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4433 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u71 Z1172 71),Z5517,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2047 36),Z6713,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3376,(R Z7628 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4679 u114 114),Z683,Z683⟩,⟨(R Z1388 u92 92),(R Z5730 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2318 u46 46),Z6865,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u114 114),Z5120,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1704 65),Z6054,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7102,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z325 71),Z4235,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1062,Z5428,Z1062,Z1062⟩,⟨Z1923,Z6466,Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R Z7472 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4458,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1213,(R (R Z5575 u114 114) u124 124),Z1213,Z1213⟩,⟨(R u57 Z2086 57),Z6750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,Z7713,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4723 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1461,Z5771,Z1461,Z1461⟩,⟨Z2408,Z6890,Z2408,Z2408⟩,Z3666⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3879,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z952,(R (R Z5181 u114 114) u124 124),Z952,Z952⟩,⟨(R (R Z1764 u100 100) u114 114),Z6154,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2769 u119 119) u125 125),Z7208,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5459,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,(R Z6594 u52 52),Z1963,Z1963⟩,⟨(R u121 Z3059 121),Z7508,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4564,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1232,Z5614,Z1232,Z1232⟩,⟨Z2164,Z6788,Z2164,Z2164⟩,⟨Z3505,Z7823,Z3505,Z3505⟩⟩,⟨⟨Z774,(R Z4960 u114 114),Z774,Z774⟩,⟨Z1564,(R (R Z5814 u107 107) u124 124),Z1564,Z1564⟩,⟨Z2472,Z6925,Z2472,Z2472⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z803 76),(R Z5042 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u127 Z1597 127),Z5931,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2548 121),Z6974,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z284,Z4139,Z284,Z284⟩,⟨Z999,Z5242,Z999,Z999⟩,⟨(R u36 Z1836 36),Z6318,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2888,Z7308,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z5496 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z6666 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3331,(R Z7586 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z651,Z4635,Z651,Z651⟩,⟨(R u28 Z1344 28),Z5643,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2248,Z6832,Z2248,Z2248⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z5099,Z859,Z859⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R Z7020 u52 52),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z4204,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1025,(R (R Z5301 u114 114) u124 124),Z1025,Z1025⟩,⟨Z1900,(R Z6394 u52 52),Z1900,Z1900⟩,⟨(R u57 Z2942 57),Z7404,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4439,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1193,(R Z5540 u124 124),Z1193,Z1193⟩,⟨Z2064,Z6718,Z2064,Z2064⟩,⟨Z3384,Z7660,Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4687 u114 114) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1392 u92 92),(R (R Z5741 u114 114) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2332,(R Z6872 u52 52),Z2332,Z2332⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5125 u124 124),Z917,Z917⟩,⟨(R u36 Z1723 36),Z6082,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7147,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4245 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,(R Z5434 u107 107),Z1072,Z1072⟩,⟨Z1931,(R Z6486 u52 52),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z7484 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4464 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1220,Z5598,Z1220,Z1220⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3455,(R Z7792 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z739 71),Z4907,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1472 u30 30),(R Z5781 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,Z6895,Z2429,Z2429⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z966,Z5209,Z966,Z966⟩,⟨Z1791,Z6178,Z1791,Z1791⟩,⟨(R u126 Z2806 126),Z7232,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1106,(R Z5467 u114 114),Z1106,Z1106⟩,⟨(R Z1972 u110 110),Z6606,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7518,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z609,Z4575,Z609,Z609⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5619 u107 107) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2185 u110 110),Z6795,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3522,(R (R Z7832 u52 52) u119 119),Z3522,Z3522⟩⟩,⟨⟨(R Z783 u12 12),Z4975,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1577 u63 63),(R Z5825 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6931 u119 119),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z790 76),Z4984,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1582,(R (R Z5841 u114 114) u124 124),Z1582,Z1582⟩,⟨(R (R Z2501 u110 110) u128 128),Z6941,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z971,(R Z5216 u114 114),Z971,Z971⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6226 u52 52),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2821 u114 114),(R Z7270 u52 52),(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z366 71),Z4351,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,(R (R Z5475 u107 107) u114 114),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z6622 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7544 u52 52),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,(R Z4594 u107 107),Z628,Z628⟩,⟨(R u121 Z1274 121),(R Z5626 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z6804 u52 52),Z2198,Z2198⟩,⟨Z3531,(R (R Z7848 u52 52) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z5058,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1612 28),Z5962,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6979,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z291,Z4172,Z291,Z291⟩,⟨Z1008,(R Z5262 u114 114),Z1008,Z1008⟩,⟨Z1873,(R Z6342 u52 52),Z1873,Z1873⟩,⟨Z2917,Z7336,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z431 65),Z4407,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z5506 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z6686 u119 119),Z2030,Z2030⟩,⟨Z3352,(R Z7610 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z663,Z4655,Z663,Z663⟩,⟨Z1378,Z5710,Z1378,Z1378⟩,⟨(R u36 Z2259 36),Z6857,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z879 26),Z5108,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u65 Z1692 65),Z6031,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u119 119),Z7048,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u7 Z317 7),Z4216,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,Z5418,Z1049,Z1049⟩,⟨Z1909,Z6422,Z1909,Z1909⟩,⟨(R u57 Z2947 57),Z7418,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4447 u114 114),Z493,Z493⟩,⟨Z1204,Z5559,Z1204,Z1204⟩,⟨(R Z2077 u100 100),(R Z6729 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3422,(R Z7671 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z4703 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1401 28),(R Z5754 u107 107),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6883 u52 52) u119 119),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z5150,Z942,Z942⟩,⟨Z1743,(R Z6098 u119 119),Z1743,Z1743⟩,⟨(R Z2740 u54 54),Z7176,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨Z1077,Z5439,Z1077,Z1077⟩,⟨(R (R Z1950 u46 46) u54 54),Z6518,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7495,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4547 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1225,Z5604,Z1225,Z1225⟩,⟨Z2136,Z6774,Z2136,Z2136⟩,⟨Z3471,Z7803,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R Z4935 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5799 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2441 127),(R Z6900 u119 119),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z796 76),(R Z4989 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1586 127),(R (R Z5855 u114 114) u124 124),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6953,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z262,(R Z4115 u124 124),Z262,Z262⟩,⟨Z976,Z5227,Z976,Z976⟩,⟨(R u36 Z1822 36),Z6266,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2832,(R Z7285 u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z370 71),Z4358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u94 94),(R Z5482 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6635,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7552,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z635,(R Z4607 u107 107),Z635,Z635⟩,⟨(R u121 Z1280 121),Z5634,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6812,Z2213,Z2213⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z5089,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,Z5978,Z1640,Z1640⟩,⟨Z2613,Z6988,Z2613,Z2613⟩⟩,⟨⟨Z295,(R Z4182 u124 124),Z295,Z295⟩,⟨(R Z1017 u92 92),Z5270,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1888,Z6370,Z1888,Z1888⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7375 u52 52),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4416 u124 124),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u71 Z1163 71),Z5513,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2041 36),(R Z6698 u119 119),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3372,(R Z7616 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4667 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1385,(R Z5718 u107 107),Z1385,Z1385⟩,⟨Z2310,(R Z6862 u119 119),Z2310,Z2310⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,Z5116,Z902,Z902⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u119 119),Z7075,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4230 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,Z5424,Z1056,Z1056⟩,⟨Z1920,(R Z6443 u52 52),Z1920,Z1920⟩,⟨(R u121 Z2952 121),Z7463,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4454,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1209,(R Z5566 u114 114),Z1209,Z1209⟩,⟨(R Z2081 u100 100),Z6743,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3428,Z7705,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z4715 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5762 u114 114),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,Z3658⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3876,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z947,Z5167,Z947,Z947⟩,⟨(R (R Z1761 u100 100) u114 114),Z6138,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2764,Z7202,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),Z4328,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5455 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1956,Z6570,Z1956,Z1956⟩,⟨(R u57 Z3034 57),Z7504,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4559,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1229,(R Z5611 u114 114),Z1229,Z1229⟩,⟨(R (R Z2159 u46 46) u58 58),Z6785,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3500,(R Z7813 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z762,(R Z4957 u107 107),Z762,Z762⟩,⟨(R Z1499 u125 125),(R (R (R Z5805 u107 107) u114 114) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,Z6919,Z2459,Z2459⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,(R (R Z5027 u107 107) u124 124),Z800,Z800⟩,⟨(R u127 Z1592 127),(R Z5866 u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2518 57),Z6959,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z4132,Z268,Z268⟩,⟨(R u28 Z984 28),(R Z5238 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1829 36),Z6294,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2850 u63 63),Z7299,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4363 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5492 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z6647 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,Z7570,Z3323,Z3323⟩⟩,⟨⟨Z647,(R Z4626 u114 114),Z647,Z647⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5639 u114 114),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u36 Z2244 36),Z6823,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z5095,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6002,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2637 u52 52),(R Z7014 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4196,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1021 u92 92),(R Z5290 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1897,Z6383,Z1897,Z1897⟩,⟨(R u57 Z2938 57),(R Z7387 u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4434 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1177 u119 119),(R Z5519 u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2054,Z6714,Z2054,Z2054⟩,⟨Z3378,(R (R Z7632 u52 52) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z4682 u114 114),Z689,Z689⟩,⟨(R Z1389 u92 92),(R Z5732 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2319 u46 46),(R Z6867 u52 52),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5121 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1706,Z6070,Z1706,Z1706⟩,⟨(R (R Z2714 u114 114) u124 124),Z7112,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z326 71),Z4239,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1064,(R Z5429 u124 124),Z1064,Z1064⟩,⟨Z1924,Z6471,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7473 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4461 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1215,(R Z5579 u124 124),Z1215,Z1215⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,(R Z7716 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4724 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1464,(R Z5772 u124 124),Z1464,Z1464⟩,⟨(R Z2425 u63 63),Z6892,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3668⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z958,(R Z5185 u124 124),Z958,Z958⟩,⟨Z1765,(R Z6162 u52 52),Z1765,Z1765⟩,⟨(R Z2770 u125 125),Z7210,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4336 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5462 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,(R Z6598 u119 119),Z1966,Z1966⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7509,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4566 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1233,(R Z5615 u124 124),Z1233,Z1233⟩,⟨Z2171,(R Z6791 u52 52),Z2171,Z2171⟩,⟨Z3506,(R Z7825 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z779 u12 12),Z4962,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1574,Z5819,Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),Z6926,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,(R (R Z5045 u114 114) u124 124),Z804,Z804⟩,⟨(R u127 Z1598 127),Z5939,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2550 121),Z6975,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z287,Z4140,Z287,Z287⟩,⟨Z1000,(R Z5245 u124 124),Z1000,Z1000⟩,⟨(R (R u36 Z1839 36) u52 52),Z6322,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7314,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4383,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R (R Z5497 u114 114) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6674,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3335,Z7599,Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4642 u124 124),Z652,Z652⟩,⟨(R u28 Z1346 28),(R Z5645 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2250 36),Z6833,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5100 u124 124),Z864,Z864⟩,⟨(R u1 Z1666 1),Z6018,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z7022,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z308 7),Z4211,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1028,Z5303,Z1028,Z1028⟩,⟨Z1902,(R Z6395 u52 52),Z1902,Z1902⟩,⟨(R u57 Z2943 57),Z7405,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4441,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1195,Z5543,Z1195,Z1195⟩,⟨Z2070,Z6719,Z2070,Z2070⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4688 u114 114) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1393,Z5743,Z1393,Z1393⟩,⟨Z2334,Z6874,Z2334,Z2334⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z5138,Z926,Z926⟩,⟨(R u36 Z1724 36),Z6083,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z7153,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4246 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1073,Z5435,Z1073,Z1073⟩,⟨Z1937,(R Z6490 u119 119),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),Z7490,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4531 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1221,(R Z5599 u107 107),Z1221,Z1221⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3456,Z7798,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R Z4912 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1473,(R Z5784 u124 124),Z1473,Z1473⟩,⟨(R u127 Z2430 127),Z6896,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z967,Z5212,Z967,Z967⟩,⟨Z1803,Z6202,Z1803,Z1803⟩,⟨(R u126 Z2807 126),Z7233,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4344,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z5469,Z1108,Z1108⟩,⟨(R Z1974 u110 110),Z6610,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7520 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4581 u124 124),Z615,Z615⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5620 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2186,Z6798,Z2186,Z2186⟩,⟨Z3524,(R Z7835 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z784 u12 12),(R Z4977 u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1578 u63 63),(R (R Z5826 u114 114) u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2485,Z6934,Z2485,Z2485⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),(R Z4985 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u127 Z1583 127),(R Z5845 u124 124),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6946,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4107,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z972 28),Z5219,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1817 u107 107),Z6234,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2826,Z7273,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),Z4352,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,(R Z5476 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z6623 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7547,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,(R Z4596 u107 107),Z629,Z629⟩,⟨(R u121 Z1276 121),Z5628,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3533,(R Z7849 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z5060,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5966,Z1614,Z1614⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6980 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z292,Z4176,Z292,Z292⟩,⟨Z1009,Z5263,Z1009,Z1009⟩,⟨Z1874,Z6350,Z1874,Z1874⟩,⟨Z2920,Z7337,Z2920,Z2920⟩⟩,⟨⟨Z436,Z4408,Z436,Z436⟩,⟨(R u7 Z1149 7),Z5510,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2035 36),Z6690,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4659,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1379,Z5713,Z1379,Z1379⟩,⟨(R u76 Z2281 76),Z6858,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z882 26),(R Z5109 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u65 Z1694 65),Z6038,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u119 119),Z7060,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4220 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,Z5421,Z1051,Z1051⟩,⟨Z1911,Z6430,Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7422 u119 119),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4448 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1205,(R Z5560 u114 114),Z1205,Z1205⟩,⟨(R Z2078 u100 100),(R Z6730 u119 119),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3424,Z7673,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R Z4704 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1403 28),(R (R Z5755 u107 107) u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6884,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5151 u114 114),Z943,Z943⟩,⟨Z1756,Z6110,Z1756,Z1756⟩,⟨(R Z2741 u54 54),Z7181,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z335 7),Z4318,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5440,Z1079,Z1079⟩,⟨Z1951,(R Z6526 u52 52),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z7496,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4548 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1226,(R Z5606 u124 124),Z1226,Z1226⟩,⟨Z2145,Z6779,Z2145,Z2145⟩,⟨Z3472,(R Z7806 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),Z4952,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5800 u107 107) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2443 127),Z6901,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z797 76),(R Z5010 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1588 127),(R (R Z5858 u114 114) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2507,Z6954,Z2507,Z2507⟩⟩,⟨⟨Z263,(R Z4116 u124 124),Z263,Z263⟩,⟨(R u28 Z978 28),(R Z5233 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1823 36),Z6271,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2846 u63 63),(R Z7286 u119 119),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z386,Z4360,Z386,Z386⟩,⟨(R Z1127 u94 94),(R Z5486 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7559 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z641,(R (R Z4614 u107 107) u124 124),Z641,Z641⟩,⟨(R Z1282 u90 90),Z5635,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,Z6813,Z2214,Z2214⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z5091,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5982,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2626,(R Z6990 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z296,(R Z4183 u124 124),Z296,Z296⟩,⟨(R Z1018 u92 92),(R Z5275 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1893,Z6374,Z1893,Z1893⟩,⟨(R (R Z2928 u119 119) u128 128),Z7377,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨Z458,Z4430,Z458,Z458⟩,⟨(R u71 Z1167 71),Z5514,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2042 36),(R Z6702 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3373,(R Z7621 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z4668 u124 124),Z679,Z679⟩,⟨Z1386,(R (R Z5719 u107 107) u114 114),Z1386,Z1386⟩,⟨Z2313,Z6863,Z2313,Z2313⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z911 u90 90),Z5117,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1701 65),Z6047,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2665 u119 119),Z7089,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4231 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,(R Z5425 u114 114),Z1058,Z1058⟩,⟨Z1921,(R Z6446 u119 119),Z1921,Z1921⟩,⟨(R u121 Z2953 121),(R Z7466 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,Z4455,Z519,Z519⟩,⟨Z1210,(R Z5570 u124 124),Z1210,Z1210⟩,⟨(R Z2082 u100 100),Z6748,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3430,Z7707,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z4716 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5766 u124 124),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3877,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z948,(R Z5170 u124 124),Z948,Z948⟩,⟨(R (R Z1762 u100 100) u114 114),Z6142,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7206,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4330,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1099 u54 54),Z5457,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1957,Z6574,Z1957,Z1957⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7506,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4562,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1230,Z5612,Z1230,Z1230⟩,⟨(R (R Z2161 u46 46) u58 58),Z6786,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3501,(R (R Z7817 u52 52) u119 119),Z3501,Z3501⟩⟩,⟨⟨Z768,Z4958,Z768,Z768⟩,⟨Z1553,(R (R Z5809 u107 107) u124 124),Z1553,Z1553⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z801 76),(R Z5034 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1594 127),(R Z5869 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2544 121),Z6965,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,Z4136,Z269,Z269⟩,⟨(R u28 Z987 28),Z5239,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1831 36),Z6298,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2851 u63 63),Z7300,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4364 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R Z5494 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6650 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7576 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z649,(R Z4627 u114 114),Z649,Z649⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5640 u114 114),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2245,(R Z6827 u52 52),Z2245,Z2245⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5096 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6006,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2642,Z7016,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z304 7),Z4199,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1022 u92 92),(R Z5296 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1898,Z6386,Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z7393 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4436 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1182,Z5532,Z1182,Z1182⟩,⟨Z2058,Z6716,Z2058,Z2058⟩,⟨Z3380,Z7639,Z3380,Z3380⟩⟩,⟨⟨(R Z699 u94 94),(R Z4683 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1390 u92 92),(R Z5736 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2320 u46 46),(R Z6868 u119 119),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5122,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1712,Z6074,Z1712,Z1712⟩,⟨(R (R Z2715 u100 100) u114 114),Z7145,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z327 71),Z4240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,Z5432,Z1067,Z1067⟩,⟨Z1925,Z6474,Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z7481 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,(R Z4462 u124 124),Z531,Z531⟩,⟨Z1217,(R Z5582 u124 124),Z1217,Z1217⟩,⟨(R u57 Z2095 57),Z6756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3451,(R Z7780 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),Z4904,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1469 u30 30),(R Z5774 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u63 63),Z6893,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3670⟩⟩,⟨⟨⟨Z194,Z3914,Z194,Z194⟩,⟨Z961,(R Z5188 u124 124),Z961,Z961⟩,⟨(R u36 Z1771 36),(R Z6163 u52 52),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7222,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4338,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R Z5464 u107 107),Z1103,Z1103⟩,⟨Z1969,Z6602,Z1969,Z1969⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7510 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4567 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1234,(R Z5617 u107 107),Z1234,Z1234⟩,⟨Z2177,(R Z6792 u119 119),Z2177,Z2177⟩,⟨Z3517,(R Z7828 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R Z780 u12 12),Z4963,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1575 u63 63),(R Z5821 u124 124),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6927,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z5049 u124 124),Z808,Z808⟩,⟨Z1600,(R Z5947 u52 52),Z1600,Z1600⟩,⟨(R u121 Z2551 121),Z6976,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z288,Z4150,Z288,Z288⟩,⟨Z1002,Z5258,Z1002,Z1002⟩,⟨(R (R u36 Z1843 36) u52 52),Z6330,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7326,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4399 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5501 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6678,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3337,(R Z7603 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z653,(R Z4643 u124 124),Z653,Z653⟩,⟨(R u28 Z1347 28),(R Z5648 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2253 36),Z6834,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z873 26),Z5102,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u1 Z1672 1),(R Z6022 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,(R Z7025 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z314 7),Z4212,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R Z5305 u124 124),Z1032,Z1032⟩,⟨Z1903,(R Z6398 u119 119),Z1903,Z1903⟩,⟨(R u57 Z2944 57),Z7406,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4442,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1197,Z5547,Z1197,Z1197⟩,⟨Z2071,Z6723,Z2071,Z2071⟩,⟨Z3386,Z7662,Z3386,Z3386⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4695,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z5745 u124 124),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨Z2336,(R Z6876 u52 52),Z2336,Z2336⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R Z5142 u114 114),Z938,Z938⟩,⟨(R u36 Z1726 36),Z6086,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2719,Z7158,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),(R Z4247 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1074,Z5436,Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),Z6502,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7492,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4532 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1222,Z5600,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z6762 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3458,Z7799,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R Z4915 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,(R Z5786 u124 124),Z1484,Z1484⟩,⟨Z2431,Z6897,Z2431,Z2431⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4070,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z968,(R Z5213 u107 107),Z968,Z968⟩,⟨(R (R Z1813 u100 100) u107 107),Z6206,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2812 126),(R Z7263 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4347 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1112,(R Z5471 u124 124),Z1112,Z1112⟩,⟨(R Z1975 u110 110),Z6614,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3204 126),Z7533,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z620,(R Z4582 u124 124),Z620,Z620⟩,⟨(R u57 Z1248 57),(R Z5621 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u110 110),Z6799,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3525,(R (R Z7842 u52 52) u119 119),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z785 76),Z4980,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1579 u63 63),(R Z5830 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2487,Z6938,Z2487,Z2487⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40237 ok40237)
