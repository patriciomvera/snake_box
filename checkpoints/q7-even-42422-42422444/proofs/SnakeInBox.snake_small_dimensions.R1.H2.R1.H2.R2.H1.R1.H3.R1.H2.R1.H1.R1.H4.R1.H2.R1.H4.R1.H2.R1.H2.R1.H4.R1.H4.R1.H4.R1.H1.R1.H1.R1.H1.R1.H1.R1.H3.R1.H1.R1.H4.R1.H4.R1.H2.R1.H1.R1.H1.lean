import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s30478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 9371999926323713490988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 8191327221019652587528) (lf 13490495625) (lf 13490495625)) (node (lf 1958125) (lf 1071975470918910040) (lf 1958125) (lf 1958125))) (node (node (lf 109960827576452) (lf 1117002667811340360) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 8634112159970596012096) (lf 7449468971) (lf 7449468971)) (node (lf 12544200348022960848916) (lf 828750302298767380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 14093884496544902529118)) (node (node (lf 3422724115) (lf 123157516910646) (lf 3422724115) (lf 3422724115)) (node (lf 12886417590) (lf 9371999951612480929882) (lf 12886417590) (lf 12886417590)) (node (lf 6241869853) (lf 909817295017689114) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 86322065875085) (lf 8633941003393546321948) (lf 86322065875085) (lf 86322065875085)) (node (lf 869298094524989600) (lf 7010429355525432049672) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808365639) (lf 972885282658123844) (lf 61029808365639) (lf 61029808365639)) (lf 3359063))) (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 8634031089679745056822) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5033730061) (lf 8191020978444014092300) (lf 5033730061) (lf 5033730061)) (node (lf 2023669) (lf 999907975236288582) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 139647037456470) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 8486484168583169130568) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 7969741118750436147220) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 5704425491) (lf 123158724870216) (lf 5704425491) (lf 5704425491)) (node (lf 104466222497946) (lf 1103500665089097736) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025195727) (lf 1071946882005975072) (lf 123710025195727) (lf 123710025195727)) (lf 3178801)) (node (node (lf 4228112411) (lf 8634058096983858167836) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 828747002958528520) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 855785095410728998) (lf 127008828350631) (lf 127008828350631)) (lf 3375461))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 9371954895824997842998) (lf 15772016811) (lf 15772016811)) (node (lf 6375989319) (lf 747687707492532236) (lf 6375989319) (lf 6375989319)) (lf 8121147447)) (node (node (lf 1695889) (lf 109961632350236) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 8265123246295321624660) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565960) (lf 909808493958610964) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 16643981398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575607) (lf 1103475377529241626) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018385) (lf 882796797436133414) (lf 53332690018385) (lf 53332690018385)) (lf 3309887)) (node (node (lf 53330676293663) (lf 981901273039798312) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 828753600028393480) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 8191327237512327004198) (lf 131407411962059) (lf 131407411962059)) (lf 3244399))) (node (node (node (lf 581639) (lf 1053936877918584843) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 8634031095177303195712) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 882806691430170636) (lf 6107619411) (lf 6107619411)) (lf 206716307161176)) (node (node (lf 2214731785) (lf 15435874344) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957927) (lf 1144034160575987798) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 101165136740374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244315)) (node (node (lf 14698127515) (lf 954848888546983964) (lf 14698127515) (lf 14698127515)) (node (lf 175926223028272) (lf 1103500669115629636) (lf 175926223028272) (lf 175926223028272)) (node (lf 843875) (lf 999895885306118192) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 8265006124671624773776) (lf 900814489246040108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 999900281473581064) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503584176538449985582) (lf 972881985465417790) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473785)))) (node (node (node (node (lf 548869) (lf 100064618266635) (lf 548869) (lf 548869)) (node (lf 11074289796) (lf 8265006136212335362102) (lf 11074289796) (lf 11074289796)) (node (lf 7181393995) (lf 5903624713299868942348) (lf 7181393995) (lf 7181393995)) (node (lf 15973843120) (lf 8781541996272953114686) (lf 15973843120) (lf 15973843120))) (node (node (lf 352267) (lf 1008922871206674443) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 954873077937373256) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 7969714097152671875092) (lf 117112149942421) (lf 117112149942421)) (lf 140204310388927)) (node (node (lf 5570224147) (lf 139650191573046) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261814) (lf 9371999954911015813216) (lf 136352328261814) (lf 136352328261814)) (node (lf 761941) (lf 765696604417376282) (lf 761941) (lf 761941)) (lf 3522857)) (node (node (lf 103914386137229) (lf 954848888681562140) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 666607517010395144) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 972886382169751622) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391835))) (node (node (node (lf 1204363) (lf 14630469643) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1008906378532274230) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 6125012663782550487052) (lf 6241689613) (lf 6241689613)) (lf 2023635)) (node (node (lf 253969) (lf 1144034161180262490) (lf 253969) (lf 253969)) (node (lf 11215908654132681310224) (lf 8486511190180933402696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 891813891221798932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548461) (lf 1103475376589717516) (lf 1548461) (lf 1548461)) (node (lf 140202833862815) (lf 7305676353091263610912) (lf 140202833862815) (lf 140202833862815)) (lf 3375413)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 5704851525) (lf 7231844327605877866504) (lf 5704851525) (lf 5704851525)) (node (lf 9076870067985174806694) (lf 101166210482214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533))) (node (node (node (lf 11074084997) (lf 85770967367708) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 9371999931821271629878) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 855774098549620748) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (node (lf 2523186) (lf 9371927890719907987540) (lf 2523186) (lf 2523186)) (node (lf 136904298930377) (lf 7305631311597431685142) (lf 136904298930377) (lf 136904298930377)) (lf 3178773)) (node (node (lf 100066162565254) (lf 128657491050586) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117047) (lf 16443179172) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 999890387747979302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 10625756950164884652048) (lf 128649974693928) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 7969741112153366380552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690250) (lf 891806190077001770) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3342703))) (node (node (node (lf 1630343) (lf 100064618528822) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1053947873035206720) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 7305766414088694906892) (lf 14295916739) (lf 14295916739)) (lf 16711884985)) (node (node (lf 5436088337) (lf 109962706092076) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 1053968763756265558) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 882787995705966614) (lf 122610245066955) (lf 122610245066955)) (lf 3391773)) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 106115691421881) (lf 5903588682303826657288) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772475619) (lf 111063023779914) (lf 15772475619) (lf 15772475619)) (lf 3539277)) (node (node (lf 2886000675) (lf 8634031084182186917932) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 7453367386077380771848) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 972885284000301124) (lf 17114718443) (lf 17114718443)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 1105960) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 8043681236124437119030) (lf 56627600613411) (lf 56627600613411)) (node (lf 129207314768067) (lf 6493920523659648335884) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 7969885260326791331908) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 9371900862525073948744) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 882795696850763796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204243271870)) (node (node (lf 14161191059) (lf 119859653066816) (lf 14161191059) (lf 14161191059)) (node (lf 12685041819) (lf 9372063010803357253738) (lf 12685041819) (lf 12685041819)) (node (lf 53332690034775) (lf 891797393983979546) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 846763051944411276) (lf 9150539909450900865052) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 738672811387830280) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 118758262374480) (lf 15504007335) (lf 15504007335)) (lf 3539291))) (node (node (node (lf 1597587) (lf 15435874315) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1144014369366655030) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 693631313797922828) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 385055) (lf 1117015860944044043) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 8634112164368642523208) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 7305793440084505690132) (lf 66526426882133) (lf 66526426882133)) (lf 3260681)) (node (node (lf 116558702747794) (lf 126458065109076) (lf 116558702747794) (lf 116558702747794)) (node (lf 12684992669) (lf 90169886597140) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 101165807829024) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506485)) (node (node (lf 14966595743) (lf 9371981903129110954012) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 747687707224096776) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040009) (lf 8191210143922015158310) (lf 2040009) (lf 2040009)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 1144000076319801372) (lf 13221601413) (lf 13221601413)) (node (lf 164929965760524) (lf 8043681241621995257920) (lf 164929965760524) (lf 164929965760524)) (node (lf 16040845519) (lf 90169349373964) (lf 16040845519) (lf 16040845519)) (lf 16712130791)) (node (node (lf 1695903) (lf 139648446742556) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 8634112170965712289876) (lf 1499191) (lf 1499191)) (node (lf 136354006204616) (lf 855774099220709398) (lf 136354006204616) (lf 136354006204616)) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 128657893703776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325175) (lf 134702523793446) (lf 17114325175) (lf 17114325175)) (node (lf 12986944727638820388896) (lf 93469494870058) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162439)) (node (node (lf 123708011454623) (lf 1117012562409111592) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 792708306576998408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941739) (lf 972878686393663536) (lf 1941739) (lf 1941739)) (lf 3473779))) (node (node (node (lf 9740205138888510980100) (lf 900825483422728203) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 8486484164185122619456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981901281160872082) (lf 8191327223218675843084) (lf 981901281160872082) (lf 981901281160872082)) (lf 1007707)) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 8486511200076538052698) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 8191327228716233981974) (lf 122060489244874) (lf 122060489244874)) (lf 3178785)) (node (node (lf 18143888187405) (lf 8486322014807327686684) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 7969624018563054534664) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442787) (lf 130854233079918) (lf 15772442787) (lf 15772442787)) (lf 3293521)) (node (node (lf 11476967587) (lf 8265123224305089069100) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 8781532959386884407304) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718415) (lf 108863999836230) (lf 17114718415) (lf 17114718415)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 954863182332723254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173196812426) (lf 7305577262904345001996) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 811091) (lf 999906875724660804) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 126452897726550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1053952271081717832) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1071946881200668692) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 12013756563) (lf 139650862661696) (lf 12013756563) (lf 12013756563)) (node (lf 12819194011) (lf 720650715424620552) (lf 12819194011) (lf 12819194011)) (node (lf 69825364451415) (lf 855774099891798048) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 2214846487) (lf 1035913683047989276) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 675614716265152520) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 1071975469576732760) (lf 16577781959) (lf 16577781959)) (lf 3408225))) (node (node (node (lf 872488965) (lf 15704612970) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 9371927874227233570870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449747535) (lf 7231844329804901122060) (lf 7449747535) (lf 7449747535)) (lf 2023543)) (node (node (lf 1187979) (lf 1144050653250650123) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 981901273039814740) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 8781532965983954173972) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 1237015) (lf 14630469718) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 1103490770289606676) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144036915530023070) (lf 891800692518862880) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522871)) (node (node (lf 12819095703) (lf 954863182198259752) (lf 12819095703) (lf 12819095703)) (node (lf 109964384813188) (lf 909817293809729544) (lf 109964384813188) (lf 109964384813188)) (node (lf 13355992209000575549514) (lf 891803991053746214) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3457387))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 954868679890862144) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 828753600296828940) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16577781943)) (node (node (lf 1140957193) (lf 14227767336) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 9372062998708729348180) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133398212635) (lf 828753600967917590) (lf 51133398212635) (lf 51133398212635)) (lf 3293463)) (node (node (lf 10671595675) (lf 139653412798566) (lf 10671595675) (lf 10671595675)) (node (lf 140200551833759) (lf 12349038672) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101313184) (lf 891809494249029680) (lf 15101313184) (lf 15101313184)) (lf 3293511)) (node (node (lf 123708011454609) (lf 1144050653250650152) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 891813890416492552) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 972874282441506864) (lf 69826438324327) (lf 69826438324327)) (lf 3375481))) (node (node (node (lf 900799099506311300) (lf 1144019867529101376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 8486511185782886891584) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 7231817312605183361044) (lf 48933972254741) (lf 48933972254741)) (lf 1941693)) (node (node (lf 792721505079361672) (lf 109963377180726) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076626847213796245654) (lf 8634112174264247173210) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 7305631313796454940698) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326241)) (node (node (lf 10478164980977407000588) (lf 7379562406379015110684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 738671711876186120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 23891558468) (lf 972881984123240510) (lf 23891558468) (lf 23891558468)) (lf 3424597)) (node (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 8191246156226359771144) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773485263) (lf 972888582535184458) (lf 140203773485263) (lf 140203773485263)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 1105931) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 9372062976718496792620) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270217) (lf 8781623031379431981064) (lf 14564270217) (lf 14564270217)) (node (lf 16040960177) (lf 7305793463174249873470) (lf 16040960177) (lf 16040960177))) (node (node (lf 1138699) (lf 1144024264971190283) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 9150639008433912496192) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429617172) (lf 7231844334202947633172) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 14093884496544902529086)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 9372063002007264231514) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 972867689800990746) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 103914386186381) (lf 900805693153017884) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 7231790284410349322248) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 999906880422395972) (lf 56631493189671) (lf 56631493189671)) (lf 3490135))) (node (node (node (lf 1204359) (lf 14227767307) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 9150539923744552026166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241787973) (lf 8781316788803793485836) (lf 6241787973) (lf 6241787973)) (node (lf 2007251) (lf 1071965570347958342) (lf 2007251) (lf 2007251))) (node (node (lf 774704907479523466) (lf 1053962166686400523) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055115281) (lf 8634058121173113978952) (lf 26941055115281) (lf 26941055115281)) (node (lf 65427317907479) (lf 828759098391920660) (lf 65427317907479) (lf 65427317907479)) (lf 3449251)) (node (node (lf 5704491029) (lf 126457259802696) (lf 5704491029) (lf 5704491029)) (node (lf 103366039781530) (lf 1103463281961631756) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202833862875) (lf 828753601639006240) (lf 140202833862875) (lf 140202833862875)) (lf 3211569)) (node (node (lf 6375596059) (lf 9150566931048665137180) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 7305604282303086018568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 882806693175001126) (lf 135805726941383) (lf 135805726941383)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 85770966990876) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 8634112154473037873206) (lf 15771984035) (lf 15771984035)) (node (lf 7449731143) (lf 765702106002046988) (lf 7449731143) (lf 7449731143)) (lf 8523800679)) (node (node (lf 1302667) (lf 116558702215196) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 8486484175180238897236) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 972858889278717972) (lf 123709622493385) (lf 123709622493385)) (lf 3260687)) (node (node (lf 819742003734659206) (lf 17046683734) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 1103492969715548186) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 891803996690890790) (lf 53332690018337) (lf 53332690018337)) (lf 3326271)) (node (node (lf 53330676293661) (lf 1008922871206674472) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 7231871349203642138632) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962027) (lf 7305703380186586021930) (lf 131407411962027) (lf 131407411962027)) (lf 3260783))) (node (node (node (lf 1122439) (lf 1116987273641295883) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 9150539929242110165056) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151171) (lf 891813890684928012) (lf 5839151171) (lf 5839151171)) (lf 25233924184)) (node (node (lf 3288473609) (lf 15704342568) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1053965465221333078) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357895706) (lf 972878684648833046) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277083)) (node (node (lf 14698143899) (lf 1008892084880736284) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028256) (lf 134703462613062) (lf 175926223028256) (lf 175926223028256)) (node (lf 876643) (lf 104465954013246) (lf 876643) (lf 876643)) (lf 3440973)) (node (node (lf 1008911880453079184) (lf 9371846803936382615596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 7305766411889671651336) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 891820490707484740) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 9060401163) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 9150449851752004452406) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174300739) (lf 738671712144621580) (lf 58829174300739) (lf 58829174300739)) (node (lf 1007735) (lf 8781650082664010203198) (lf 1007735) (lf 1007735))) (node (node (lf 614411) (lf 1008922874092453972) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8043735289215570313288) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 747687708029403156) (lf 119311307415701) (lf 119311307415701)) (lf 140204310257855)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 9372063005305799114848) (lf 16644571321) (lf 16644571321)) (node (lf 6241820701) (lf 882806692369694746) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570617411) (lf 7969660047360073564168) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 999907979934023750) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440987))) (node (node (node (lf 1335435) (lf 15033491552) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 1035927976699150390) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495245659191197764) (lf 828747003226963980) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 2023603)) (node (node (lf 647185) (lf 1035951068658057312) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 8634085142770878251080) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 101165002522644) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 117108525670533) (lf 14227783764) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548445) (lf 1103490769752735756) (lf 1548445) (lf 1548445)) (node (lf 140202699612367) (lf 7453250305681208459296) (lf 140202699612367) (lf 140202699612367)) (lf 3391797)) (node (node (lf 10805829787) (lf 9371954881531346681884) (lf 10805829787) (lf 10805829787)) (node (lf 598085) (lf 7305631303900850290696) (lf 598085) (lf 598085)) (node (lf 2040039) (lf 972878685722574886) (lf 2040039) (lf 2040039)) (lf 3539301))) (node (node (node (lf 13221568645) (lf 1008892087498440732) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 9372062982216054931510) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 882795696313892876) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (node (lf 20669939732) (lf 8634085149367948017748) (lf 20669939732) (lf 20669939732)) (node (lf 1117015867454554312) (lf 747687708163620886) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195157)) (node (node (lf 819742003734659206) (lf 136354072559706) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117039) (lf 12349374587) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738600517664) (lf 101166479605802) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881)) (node (node (lf 10625756967207516225552) (lf 136347495612456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 7231889363602151653384) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986469458690218) (lf 909820588586516522) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 1116998268757917760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 7305793435686459179020) (lf 14295916691) (lf 14295916691)) (lf 1121531563521802424)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 1117021358502264918) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 891795194960723990) (lf 122610245066907) (lf 122610245066907)) (lf 3440925)) (node (node (lf 18143888236565) (lf 7822239228152575868956) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 738667313829609480) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 12349374544) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 3422871587) (lf 1053936877918928940) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 882780299124572168) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 999906881764573252) (lf 16040943823) (lf 16040943823)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 327691) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 8265042165009354391606) (lf 56628003282983) (lf 56628003282983)) (node (lf 981897982089117834) (lf 828743704692031500) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 8191246189211708604484) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 119855827861590) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 981894675970048072) (lf 12819226795) (lf 12819226795)) (node (lf 1098995421161226388) (lf 909817294615035924) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204243140798)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (node (lf 12684976283) (lf 134700107522068) (lf 12684976283) (lf 12684976283)) (node (lf 69825498701915) (lf 8191327230915257237530) (lf 69825498701915) (lf 69825498701915)) (lf 3326251)) (node (node (lf 846764701413179532) (lf 9371900838335818137628) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 828744803935240200) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 122056797306960) (lf 16577847527) (lf 16577847527)) (lf 3244383))) (node (node (node (lf 1597603) (lf 15704342535) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 8265123229802647207990) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8781343810401557757964) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450)) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 9371981927318366765128) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 7453367392674450538516) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 116558232961156) (lf 128657088397396) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 1103473178103300116) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479582) (lf 7305766425083811184672) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522869)) (node (node (lf 10671579287) (lf 9150638988642703196188) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 101166076723208) (lf 117111478853765) (lf 117111478853765)) (node (lf 16644882632) (lf 7305793449980110340134) (lf 16644882632) (lf 16644882632)) (lf 3359083))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 8486403099391829803072) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 972867688861466636) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130743)) (node (node (lf 1695919) (lf 11543085096) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 9371981933915436531796) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354476007624) (lf 882795696984981526) (lf 136354476007624) (lf 136354476007624)) (lf 3211543)) (node (node (lf 10404368998033204142090) (lf 136354475212896) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 17114325167) (lf 101166210834470) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 972870989006962730) (lf 123710025179297) (lf 123710025179297)) (lf 3211591)) (node (node (lf 106113677893777) (lf 1117015860944044072) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035937878814244998) (lf 7969786148149640167432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726061) (lf 7305766433879904206896) (lf 15906726061) (lf 15906726061)) (lf 3506547))) (node (node (node (lf 79791760605864921497911300) (lf 1008911878707740736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 8634058116775067467840) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8191029990041315360788) (lf 1744981) (lf 1744981)) (lf 25502367836)) (node (node (lf 10805715081) (lf 128654404042796) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 8634085152666482901082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 738678310154010650) (lf 122060489244826) (lf 122060489244826)) (lf 3211553)) (node (node (lf 51129505521677) (lf 8633895967397272535068) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557171361) (lf 5534689829625983565832) (lf 106115557171361) (lf 106115557171361)) (node (lf 1053968771877191842) (lf 891817190830424126) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3342673)) (node (node (lf 12013838499) (lf 8486484153190006341676) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 7453376393276635529224) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 972886383511928902) (lf 17114718383) (lf 17114718383)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 12886007872) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8043735279319965663286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 7453151215494289850380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 1071964470836330564) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 136348502523990) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1117002666804428872) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 828753600833699860) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (node (lf 12013887643) (lf 1103489669972656136) (lf 12013887643) (lf 12013887643)) (node (lf 105784551419033653416149022) (lf 891802896910827552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457325)) (node (node (lf 4228128799) (lf 1053928081825906716) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 7969669054559328321544) (lf 14161600707) (lf 14161600707)) (node (lf 16577781927) (lf 1071978768111616094) (lf 16577781927) (lf 16577781927)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 16644104312) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 8486511180285328752694) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 7305631306099873546252) (lf 5302214727) (lf 5302214727)) (lf 8523817079)) (node (node (lf 1187975) (lf 10469310492) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1008922871206690900) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 891794095449096212) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 15033172054) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893667069982) (lf 1103503964429336596) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 7969885240535582031904) (lf 1843297) (lf 1843297)) (lf 3162431)) (node (node (lf 14966579351) (lf 1035927976698888232) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 90169080938504) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355992209000575549482) (lf 7969885243834116915238) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3506539))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 8043735284817523802176) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 7305658327697637818380) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 2214731789) (lf 704552) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 1008926169741606998) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 7305658333195195957270) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588483047582) (lf 122058139721822) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709958062240) (lf 909823892758544432) (lf 123709958062240) (lf 123709958062240)) (lf 3342663)) (node (node (lf 864779649745649808) (lf 8633895976193365557292) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 909828288926007304) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 882809992917844030) (lf 69826438291535) (lf 69826438291535)) (lf 3408249))) (node (node (node (lf 900799099506311300) (lf 954873077803057163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8634085138372831739968) (lf 7449485359) (lf 7449485359)) (node (lf 51132995510293) (lf 7305604288900155785236) (lf 51132995510293) (lf 51132995510293)) (lf 16376496316)) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9150621008329054142554) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 720660608143589402) (lf 6510321755) (lf 6510321755)) (lf 3162407)) (node (node (lf 10478164982626875768844) (lf 7822284264148849655836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118368) (lf 6124985639985762959368) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 23891558468) (lf 999903581887512638) (lf 23891558468) (lf 23891558468)) (lf 3473749)) (node (node (lf 15235080355) (lf 9371954890327439704108) (lf 15235080355) (lf 15235080355)) (node (lf 13490512009) (lf 972852292208951304) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485231) (lf 118759604551760) (lf 140203773485231) (lf 140203773485231)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 85770966892555) (lf 155653) (lf 155653)) (node (lf 11544076450) (lf 7379562420672666271798) (lf 11544076450) (lf 11544076450)) (node (lf 972888033719779464) (lf 5534689831825006821388) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958065) (lf 891817185193279550) (lf 1958065) (lf 1958065))) (node (node (lf 106507) (lf 116557561380948) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9371999937318829768768) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 7305631310497920057364) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902398014)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 8634112177562782056544) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 828753601236353050) (lf 794717) (lf 794717)) (lf 3326247)) (node (node (lf 88521223348365) (lf 8265042150715703230492) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 7305577260705321746440) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1071964474460454980) (lf 61029808136231) (lf 61029808136231)) (lf 3277145))) (node (node (node (lf 1335431) (lf 1106006) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 9371900852629469298742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436383245) (lf 7305586270103599759372) (lf 5436383245) (lf 5436383245)) (node (lf 2007219) (lf 8191327255104513048646) (lf 2007219) (lf 2007219))) (node (node (lf 774704907278172292) (lf 1117012562409111563) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91880723694654925561987088) (lf 9150566955237920948296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65426780905495) (lf 855785094202769428) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 5704425477) (lf 128656283091016) (lf 5704425477) (lf 5704425477)) (node (lf 104465551409306) (lf 666609718919331852) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025195679) (lf 7305658338692754096160) (lf 123710025195679) (lf 123710025195679)) (lf 3244337)) (node (node (lf 4228112407) (lf 8486511165991677591580) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 7969687068957837836296) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 891813892429758502) (lf 131407143297191) (lf 131407143297191)) (lf 3424613))) (node (node (node (lf 9463472261) (lf 774704906874748956) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 9371981917422762115126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 792723703766319116) (lf 7449862223) (lf 7449862223)) (lf 8523800663)) (node (node (lf 1433739) (lf 10469687324) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 8634058127770183745620) (lf 1466531) (lf 1466531)) (node (lf 136904298930389) (lf 8191327227616722354196) (lf 136904298930389) (lf 136904298930389)) (lf 3293455)) (node (node (lf 86871553228934) (lf 123159932829786) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575583) (lf 1103490771094913056) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 909818395200405542) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 53330676293649) (lf 1035944469373550632) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 7305658325498614562824) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 972878685991010346) (lf 131407411765419) (lf 131407411765419)) (lf 3285391))) (node (node (node (lf 1237127) (lf 864791193073483830) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 981890277923536960) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 909828289194442764) (lf 5839151123) (lf 5839151123)) (lf 16712130777)) (node (node (lf 5435957257) (lf 16643981352) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1117015860944044118) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 999900282413105174) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293467)) (node (node (lf 14698111123) (lf 1035913683047612444) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047604256) (lf 5460866824533992112136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 107764488896580) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 1008911880453062800) (lf 8043735273822407524396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964745) (lf 7969849198544423469064) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 909834889216999492) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 10470088732) (lf 286731) (lf 286731)) (node (lf 11544076420) (lf 7822320307239519846454) (lf 11544076420) (lf 11544076420)) (node (lf 99740291233317385788735498) (lf 6124985642184786214924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7453376426261984362564) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 1053958868151468043) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 8265096218100487585864) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109380) (lf 792723704303190036) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140203773386943)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (node (lf 12819341483) (lf 9150639029324633423974) (lf 12819341483) (lf 12819341483)) (node (lf 761885) (lf 891813891624452122) (lf 761885) (lf 761885)) (lf 3195179)) (node (node (lf 846764701413228692) (lf 8486457122796149047324) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6644359235) (lf 8191020976244990836744) (lf 6644359235) (lf 6644359235)) (node (lf 16040911075) (lf 972888581193007178) (lf 16040911075) (lf 16040911075)) (lf 3473755))) (node (node (node (lf 1597579) (lf 15033171979) (lf 1597579) (lf 1597579)) (node (lf 162730472685576) (lf 1053942375477067830) (lf 162730472685576) (lf 162730472685576)) (node (lf 1495245659191197708) (lf 7231817308207136849932) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 1859795)) (node (node (lf 385035) (lf 1053965467167572064) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 9150593976835685220424) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 972878684514615316) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 85771907383428) (lf 119860995244116) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 891789700288266252) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612319) (lf 7305703374689027883040) (lf 140202699612319) (lf 140202699612319)) (lf 3424565)) (node (node (lf 10805829783) (lf 8634112140179386712092) (lf 10805829783) (lf 10805829783)) (node (lf 5704851525) (lf 720650712538939400) (lf 5704851525) (lf 5704851525)) (node (lf 1892553) (lf 999900283486847014) (lf 1892553) (lf 1892553)) (lf 3359079))) (node (node (node (lf 10000375941) (lf 1053928081825431563) (lf 10000375941) (lf 10000375941)) (node (lf 164929965760554) (lf 7822320312737077985344) (lf 164929965760554) (lf 164929965760554)) (node (lf 14966972615) (lf 891802895568650252) (lf 14966972615) (lf 14966972615)) (lf 7986667575)) (node (node (lf 1695879) (lf 128653330300956) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 9150593983432754987092) (lf 20669939732) (lf 20669939732)) (node (lf 123159866671304) (lf 792723704437407766) (lf 123159866671304) (lf 123159866671304)) (lf 3227925)) (node (node (lf 1269787) (lf 139652607492186) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 134702926430270) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600452128) (lf 882798996459388970) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3547567)) (node (node (lf 106113677910173) (lf 1008926169741606952) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 7231916385199915925512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458493610) (lf 8191264189316566958122) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 1144014369970962486) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 1144019866924793920) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 891789697402585100) (lf 14698569923) (lf 14698569923)) (lf 1040507)) (node (node (lf 9731940489) (lf 11543429164) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 1144042956669141078) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 7969885235038023893014) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 18143888236557) (lf 819740899860201500) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 7305541231908302716936) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 118759605174360) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 6644097059) (lf 1116987273641639980) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 7969876220142187741192) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 1071964475802632260) (lf 16040943791) (lf 16040943791)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 8486403093894271664182) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 7010429357724455305228) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1007699) (lf 8781541999571487998020) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 123154362794070) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1008916274136924232) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070629994644) (lf 90169886244884) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 140203706269886)) (node (node (lf 12013723795) (lf 128655746220096) (lf 12013723795) (lf 12013723795)) (node (lf 12819259563) (lf 1103463281693196296) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701911) (lf 765702107344224288) (lf 69825498701911) (lf 69825498701911)) (lf 3375405)) (node (node (lf 1302559) (lf 981870486714236956) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 7231799291609604079624) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 130852890460240) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 15704580202) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8634058111277509328950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 738678309214486540) (lf 5436465223) (lf 5436465223)) (lf 2040053)) (node (node (lf 647215) (lf 1144037459715145824) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 9371999941716876279880) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 882786896194338836) (lf 66526963769431) (lf 66526963769431)) (lf 3326217)) (node (node (lf 954848892909928580) (lf 136353669906516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 1103475377126588436) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161129118) (lf 7305793446681575456800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031)) (node (node (lf 12819095707) (lf 9371999917527620468764) (lf 12819095707) (lf 12819095707)) (node (lf 116561655931074) (lf 882795696045457416) (lf 116561655931074) (lf 116561655931074)) (node (lf 1925227) (lf 882796791798988838) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 13221666949) (lf 105562176487464) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 8633977051981774651456) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 999889286625738764) (lf 6510223433) (lf 6510223433)) (lf 17114783975)) (node (node (lf 7600842271574581133446) (lf 12885426216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 9150639019429028773972) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 972867689532555286) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 10404368998033136959498) (lf 139653010145376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325151) (lf 1103490771497566246) (lf 17114325151) (lf 17114325151)) (node (lf 15101313240) (lf 999892586771234858) (lf 15101313240) (lf 15101313240)) (lf 3227975)) (node (node (lf 123705863938193) (lf 1117021358502264872) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177416278150) (lf 855785093397463048) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941677) (lf 7305793455477668479024) (lf 1941677) (lf 1941677)) (lf 3539315))) (node (node (node (lf 9740205152083120300038) (lf 1035933476472012864) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719403) (lf 9150566950839874437184) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076869) (lf 738675011216424980) (lf 51133264076869) (lf 51133264076869)) (lf 2007277)) (node (node (lf 11879456905) (lf 136350985551916) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 828750302701420570) (lf 122060489179290) (lf 122060489179290)) (lf 3244321)) (node (node (lf 10478164982626875818004) (lf 9150404801462079504412) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557105825) (lf 5682263782215928414216) (lf 106115557105825) (lf 106115557105825)) (node (lf 23891558468) (lf 909831589339938878) (lf 23891558468) (lf 23891558468)) (lf 3375445)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 891787498379329544) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411994831) (lf 999907981276201030) (lf 131407411994831) (lf 131407411994831)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 8265096208204882935862) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436432453) (lf 666609716033650700) (lf 5436432453) (lf 5436432453)) (node (lf 679987) (lf 909835981749305414) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 136347495612427) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1144024264971305032) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 7231871355800711905300) (lf 52232641470487) (lf 52232641470487)) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 13422477384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466222563498) (lf 1103490769484300296) (lf 104466222563498) (lf 104466222563498)) (node (lf 105785658228184424664121374) (lf 909817295420342304) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506477)) (node (node (lf 6375612447) (lf 1116978477548617756) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 8191029983444245594120) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 828755801064947750) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 16643981323) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 8634085132875273601078) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 720652911562194956) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (node (lf 450611) (lf 1053958868151484500) (lf 450611) (lf 450611)) (node (lf 66526426865737) (lf 7969885233938512265236) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 10256777031044682629126) (lf 15435874390) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96114251527134608588390430) (lf 1103490770423824406) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690051153) (lf 8191327234213792120864) (lf 53332690051153) (lf 53332690051153)) (lf 3244351)) (node (node (lf 14966841503) (lf 1008911876090232872) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 972867688593031176) (lf 116561454579844) (lf 116561454579844)) (node (lf 13355992207350703931434) (lf 8191246172719034187814) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3539307))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 8265096213702441074752) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 7305676342096147333132) (lf 5839167571) (lf 5839167571)) (lf 206716307161176)) (node (node (lf 3288473613) (lf 14630469672) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 1053962166686400598) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 7305703369191469744150) (lf 50033349713947) (lf 50033349713947)) (lf 3162395)) (node (node (lf 10537361555) (lf 139653681234026) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 1103490773510832196) (lf 1581121) (lf 1581121)) (node (lf 15101264032) (lf 96768029753392) (lf 15101264032) (lf 15101264032)) (lf 3490121)) (node (node (lf 1008894837821505680) (lf 9150404810258172526636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 101164197216264) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291503) (lf 891817192172601406) (lf 69826438291503) (lf 69826438291503)) (lf 3424633))) (node (node (node (lf 109960357789828) (lf 981894675969933323) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 9150593972437638709312) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429731908) (lf 693635711844433940) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2089087)) (node (node (lf 1543675923) (lf 12214517814) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9371981937213971415130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 765702106941571098) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 88521223397525) (lf 8265006121918684200988) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305052832) (lf 6493920521460625080328) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2916420) (lf 891820489365307460) (lf 2916420) (lf 2916420)) (lf 3490133)) (node (node (lf 12013887651) (lf 9371981911925203976236) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 999873890375827464) (lf 14564270277) (lf 14564270277)) (node (lf 140203773452463) (lf 122058139484240) (lf 140203773452463) (lf 140203773452463)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 7822284278442500816950) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (node (lf 1941681) (lf 8191246185913173721150) (lf 1941681) (lf 1941681))) (node (node (lf 221195) (lf 981901273039798283) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9372062987713613070400) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 720657309608706068) (lf 119311307530389) (lf 119311307530389)) (lf 140204310388959)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (node (lf 16644513974) (lf 9150639026026098540640) (lf 16644513974) (lf 16644513974)) (node (lf 6510321693) (lf 7231889373497756303386) (lf 6510321693) (lf 6510321693)) (lf 3408169)) (node (node (lf 103914654638229) (lf 9150485866255372320796) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644342851) (lf 7453151213295266594824) (lf 6644342851) (lf 6644342851)) (node (lf 65427854647335) (lf 108862657658950) (lf 65427854647335) (lf 65427854647335)) (lf 3359067))) (node (node (node (lf 1597575) (lf 14630838362) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 981884780365398070) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6241787917) (lf 738675010679554060) (lf 6241787917) (lf 6241787917)) (node (lf 2023651) (lf 999917870841004112) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 11215841098488869093392) (lf 9371927884122838220872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 882806691967041556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567)) (node (node (lf 10182981046450943836164) (lf 136352864600136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581245) (lf 1103466580496564236) (lf 1581245) (lf 1581245)) (node (lf 140202833862863) (lf 747685504442744864) (lf 140202833862863) (lf 140202833862863)) (lf 3309873)) (node (node (lf 6375596055) (lf 8634085118581622439964) (lf 6375596055) (lf 6375596055)) (node (lf 4899512387) (lf 828750301493461000) (lf 4899512387) (lf 4899512387)) (node (lf 135805189808295) (lf 909828290939273254) (lf 135805189808295) (lf 135805189808295)) (lf 3457381))) (node (node (node (lf 10000343173) (lf 774704900767711243) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 101166076755980) (lf 13893198023) (lf 13893198023)) (lf 8523800631)) (node (node (lf 1695883) (lf 119857237147676) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 9150566961834990714964) (lf 1466515) (lf 1466515)) (node (lf 136903762026697) (lf 7305604289999667413014) (lf 136903762026697) (lf 136903762026697)) (lf 3326223)) (node (node (lf 100065692762246) (lf 126458467762266) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114341567) (lf 134701584252970) (lf 17114341567) (lf 17114341567)) (node (lf 53332287299617) (lf 972868789983707174) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)) (node (node (lf 10625612834976808796176) (lf 1144030862041055272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 747672310303211528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 7305793452179133595690) (lf 129207851638955) (lf 129207851638955)) (lf 3309935))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 1008911876090413120) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 101164465651724) (lf 14698586323) (lf 14698586323)) (lf 16712130745)) (node (node (lf 3288604689) (lf 17046683688) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 1144037459110920278) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825607806998102042) (lf 7305793441184017317910) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 7822194192156302082076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 5682227753418909384712) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 108864000524358) (lf 7181459523) (lf 7181459523)) (lf 3490125)) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 7305793433487435923464) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943847) (lf 107764488208452) (lf 16040943847) (lf 16040943847)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 900819986804178998) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 6272559594774731063308) (lf 129207314800843) (lf 129207314800843)) (node (lf 974931) (lf 891820483728162884) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 1117009263874179083) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 8634031099575349706824) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109332) (lf 101166076821524) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 140204243271902)) (node (node (lf 12013707411) (lf 12885606464) (lf 12013707411) (lf 12013707411)) (node (lf 12819341467) (lf 9371999958209550696550) (lf 12819341467) (lf 12819341467)) (node (lf 1826911) (lf 101165405175834) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 846764701413228684) (lf 8634031075386093895708) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97322144410151951708749891) (lf 8781316786604770230280) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007367) (lf 999910178957279306) (lf 15504007367) (lf 15504007367)) (lf 3490139))) (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (node (lf 162730942472200) (lf 1116992771199778870) (lf 162730942472200) (lf 162730942472200)) (node (lf 1495245658788495372) (lf 7305604284502109274124) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 1859763)) (node (node (lf 647179) (lf 1117015861950873696) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 9371954905720602493000) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 7231979442191768993812) (lf 48934106603593) (lf 48934106603593)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 123159530176596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 134701181468692) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479630) (lf 891813892027105312) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3473717)) (node (node (lf 12819112095) (lf 9150620974244193681436) (lf 12819112095) (lf 12819112095)) (node (lf 696389) (lf 7969714090555602108424) (lf 696389) (lf 696389)) (node (lf 16711999689) (lf 1071957877524906022) (lf 16711999689) (lf 16711999689)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 164929764409356) (lf 900825484362317888) (lf 164929764409356) (lf 164929764409356)) (node (lf 16040714439) (lf 909817294078165004) (lf 16040714439) (lf 16040714439)) (lf 17114800375)) (node (node (lf 1433759) (lf 136349911810076) (lf 1433759) (lf 1433759)) (node (lf 2523156) (lf 9371954912317672259668) (lf 2523156) (lf 2523156)) (node (lf 136354476007636) (lf 101166076837910) (lf 136354476007636) (lf 136354476007636)) (lf 3277077)) (node (node (lf 10404098780955983101962) (lf 126458870415456) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 134705073913950) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738332016672) (lf 909820594223661098) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457347)) (node (node (lf 123705863954589) (lf 1035947767908483112) (lf 123705863954589) (lf 123705863954589)) (node (lf 927851487757353094) (lf 7305703361494888349704) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071985919098699946) (lf 101166881570864) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627))) (node (node (node (lf 9740061023700435124228) (lf 900825487650652224) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 8265123235300205346880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 972854491232206860) (lf 14698569875) (lf 14698569875)) (lf 1007723)) (node (node (lf 10805715085) (lf 119858310889516) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 1144050653250650198) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 972859988790345750) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 630578719991365640) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 122058140057694) (lf 15772442819) (lf 15772442819)) (lf 3260753)) (node (node (lf 11208532131) (lf 1144008871808516140) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095364) (lf 8191237149027105013768) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718439) (lf 909835988728627270) (lf 17114718439) (lf 17114718439)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9371846809433940754486) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212746) (lf 7231790286609372577804) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1007667) (lf 972885277557784644) (lf 1007667) (lf 1007667))) (node (node (lf 3020136461) (lf 123154631229526) (lf 3020136461) (lf 3020136461)) (node (lf 12819226791) (lf 1035937872303800392) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 972867689398337556) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (node (lf 12819259547) (lf 666607519896076296) (lf 12819259547) (lf 12819259547)) (node (lf 53332690001951) (lf 101166076919840) (lf 53332690001951) (lf 53332690001951)) (lf 3391789)) (node (node (lf 2214846491) (lf 1008892084881113116) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 7305586267904576503816) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 999917875538673752) (lf 16040911015) (lf 16040911015)) (lf 3342687))) (node (node (node (lf 1089541) (lf 15704342539) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616842) (lf 9150566945342316298294) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6376005711) (lf 828750301761896460) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 81605370723245044590002182) (lf 1117021358502264843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 9372062992111659581512) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 8191237155624174780436) (lf 66526426882121) (lf 66526426882121)) (lf 3195149)) (node (node (lf 116558702747780) (lf 139652204838996) (lf 116558702747780) (lf 116558702747780)) (node (lf 69823350956087) (lf 1103486372243030036) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 882793493264105504) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424567)) (node (node (lf 14966579355) (lf 9372062967922403770396) (lf 14966579355) (lf 14966579355)) (node (lf 954873085387358340) (lf 891802895300214792) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 7969876236634862157862) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 123154362794024) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 9371846814931498893376) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416017) (lf 1071946880663797772) (lf 5436416017) (lf 5436416017)) (lf 17114783927)) (node (node (lf 1187857) (lf 13422362664) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 9371999948313946046548) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189267) (lf 999889287296827414) (lf 52233044189267) (lf 52233044189267)) (lf 3277079)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551833775) (lf 134703463465030) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958062240) (lf 101166882258992) (lf 123709958062240) (lf 123709958062240)) (lf 3260743)) (node (node (lf 123708011454621) (lf 1144042956669141032) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 882806691161735176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 891809488611885104) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 79174032212100) (lf 1116998269764829248) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 9371927879724791709760) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076821) (lf 828747003763834900) (lf 51133264076821) (lf 51133264076821)) (lf 2007229)) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 9371954915616207143002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 7231844337501482516506) (lf 120410617757850) (lf 120410617757850)) (lf 3277089)) (node (node (lf 10478164982626875817996) (lf 9371765730346996776988) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 5903624711100845686792) (lf 106115288670369) (lf 106115288670369)) (node (lf 2916450) (lf 104464611147838) (lf 2916450) (lf 2916450)) (lf 3391829)) (node (node (lf 11476983971) (lf 8634085127377715462188) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 7969885227341442498568) (lf 14564270279) (lf 14564270279)) (node (lf 131407411994799) (lf 111063023091786) (lf 131407411994799) (lf 131407411994799)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 13422362635) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8486457137089800208438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436432397) (lf 7969660049559096819724) (lf 5436432397) (lf 5436432397)) (node (lf 13651140118577370775602) (lf 972886377069412422) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 702640716170477700) (lf 136348770959446) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 8265123239698251857992) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 747678907372978196) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 1220629) (lf 119860189937736) (lf 1220629) (lf 1220629)) (node (lf 104466222563482) (lf 891787501265010696) (lf 104466222563482) (lf 104466222563482)) (node (lf 105785658223678075989245982) (lf 999889287967916064) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522861)) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 5903651732698609958920) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 828759099599880230) (lf 131407143526599) (lf 131407143526599)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 16644137080) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 9150593966940080570422) (lf 15772000427) (lf 15772000427)) (node (lf 7449731147) (lf 7969714092754625363980) (lf 7449731147) (lf 7449731147)) (lf 8121147479)) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 1117009263874195540) (lf 1499315) (lf 1499315)) (node (lf 66526963769417) (lf 8191246162823429537812) (lf 66526963769417) (lf 66526963769417)) (lf 3211535)) (node (node (lf 10256777044239291965446) (lf 15704342614) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732696719070564040734) (lf 134701181517850) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690051105) (lf 101166211170342) (lf 53332690051105) (lf 53332690051105)) (lf 3277119)) (node (node (lf 1318945) (lf 109956934729768) (lf 1318945) (lf 1318945)) (node (lf 116561655931012) (lf 999889286357303304) (lf 116561655931012) (lf 116561655931012)) (node (lf 130307900137643) (lf 972868784883367974) (lf 130307900137643) (lf 130307900137643)) (lf 3162479))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 8486457142587358347328) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 7305703363693911605260) (lf 6107603027) (lf 6107603027)) (lf 25233924214)) (node (node (lf 5435957261) (lf 15033172008) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 1117012562409111638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 891813891356016662) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195163)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 107760394567748) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 972874287541846064) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 1008911880453079196) (lf 8633941012189639344172) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 40136939708425) (lf 972878683709308936) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 104465953325118) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251))) (node (node (node (lf 109960827576454) (lf 1008916276754251848) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 9371954901322555981888) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731860) (lf 738678309751357460) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 69826438225983)) (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 9150639022727563657306) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 882795697253416986) (lf 761947) (lf 761947)) (lf 3227943)) (node (node (lf 88521223397517) (lf 8486367050803601473564) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194036617376) (lf 828743704423596040) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 107763146031172) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 15235113123) (lf 9150638997438796218412) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 1071931485487497224) (lf 119310502109321) (lf 119310502109321)) (node (lf 9372022478413690945710) (lf 999917876880851032) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p30478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa34fc05b01161a7c7bf4f9382d2076a7bbc3891eed3c2e78580b69dc709f47714f918ed611627c7c0910512035235ec05b016e1af43f386ab00e6001c7b94f8d856a03527c5c05707713c3605b8f0d0279106e049841a9f13019c14580d49f0f3c9c0e54f838342021c7c14f8585ae1c0a7c1c10505ae3c927becf7d08351b1605b86c50f2a1f1c2f14f7f8866016c1c48f7e9f03016c7bfc3e307911b0636080b69efb009c06a44178126112c20b46c18d821abc03946c78d8e02da7bdc67f067d3de602d813c9eef16dc2064e4f8a8a393a7bac6bd016d3dce106821a9ee319a41824f6f948214445184f6d85660df2392c6af0e493dae070822b04ee1c0a7b4c35f05513c4e2a284589de319fc2f1470380b63c4c3ca8703043200440038ef09e27016c35986d91e253c2e785821c867b19fc19e473f8f8a1cfa77bc0b71dee072a7b3c24705713d963ca87109ec7042c7b0414780ca051a7b0c065037605127adc06502163d6a7afc1f104d93d760328f5b835a05123adc7450eb53d66027825984b23d5e0f882028d7f1afc05b4e4f816e116472786bc9eab3cfc1b34f539e4e071a782c1ef1e093d4603281b902853d3e02d80d9013201c435786b89e9b13ec230851109c13b7e0338ede846702241194f4b85420d9a7a4c05b01c206640e3813b1e8f1b5437a4f4580c6011c7694f438e221e5435d4f4181e2098415c4f1d811a03c41308f1c9e7f1f743a44f3d8fb63cca79dc28b04413ce632f8f378ce61f6c3f787ec9e6b019408581469dbf0a2c76f4f338c76197a798c7fd0f131fbc3c44f2f8c82197a3cdc79b0a951f763ef87dc9e5b1b1405b47778fde1dda342c6450a2a1a12795c5611c891fe63fd87f91d951b2e36587e90d591a8607686a09df702dc77d870c8e171f9c3854f2980923a0237fc7d70dfd3c9e37a86af8fae1aba0a4c06502913c8602f822b1e413c9602e80b71e1a0502791c093082d028604680a09e4300ec03746b78fd21ada390c721054d391e30f86731c8e1f3278fc6a90d093c76027809c9e2f1fa43864f0b9e161bfa783c1d707011bee02f8f168d430234022809c8d3f1d6c05b86a10d8d1a6637d87030d321a7c35587591e0d3c6e36080b69e0f3c1c0394f19870a02dc1e486c10eab1f5c3aa4f1783d2086a78ac1051e113c4e037800502753c4602380769e1f3c3405b4f099e1202da36ac7d70da93c3636a8f0b8fae1b02784c6c31cde04ea393c69f0e4d3c1e00483c88da31f9c3684ee180de02dc77086aa9e0b0a5c03382e304411b8e3e286e29e07023404f4eed9dda1bea780c19f02753bfe3f386fa8dbf1fa436f4efd889214e23a8c7e70ea13bee3f486be9df31bc40e44ef79dc21bc277ac0bd05713bce07680768e03042c0a146d78dae1f143804ef1827601bc777c6d11ddb1f9c3554eeb8fd21b2a662c09319893ba634f87029dcf1ff43dac7ef0f69083638180b70d3e1b12102c205003e0832772c3ff00f93b8e0f482188e4302dc3908ee18fce1af276fc1ef044101f6031807c9dbb122c0994edb9c6a197276cc06907220f4a76bc0210066080a76ac6830d531fe435487eb8fd619ca769c0f300ed3b4622685389c6f18ec71b47398bde1a42353c6a70e713b3e0fc81fb0c651a9623f877d0cc21a943f14eaf8a0a3aba766c63d0cb93b2e31d8eb48e571fbc3954ec98fb619823cdc79b0d471a8c3ee865c9d8f1f74351874906c13b1606985369d87194c31a82ff0cd53b060fa80349d7f07c475ec04f040d3aee32386848e6b1fec39a4eb98ba219ea75bc1c306c53ad633686848e5b1cb41b186a30e913ace3fc87fb0e513ac61658e618ce639843964eaf88aa15223e7c7cf0c3d3ab637587798fbe1de2755c64f0d213aa62938e9a9d4f0db4334855c9d4b1dd43c3c7fb0f0d3a8e0eb855c8f031fec3c04ea1863e0c8416282449d3f3a643194e9d8fbe1cb274dc2b7055e035274cc02f006215ca74bc1ff052a091274ac32f0cf53a4e14882449d2312bc747c45d08f93a3600e8031076d3a2e0f981f106453a2618f8323012207c414982449d0f113472e4e85868e0c7a741c06301ea01da740c063080601f2299c3990a6539fe04984470732106a73ec12d005e082273dc329064539e605e80c10a6139de22681bb0a611cee3f3873a9ceb0cb433d4e73818203440ee43cf80d20f3a000c009000a000421a83e109360f1c09e8e718eae39be3e286d69cdb0f44735c58f0b3218ca734c1bb0a5e195c0a54e67818e033401a4e658afa398e33987a51cc31f7c3f841f583e607d43194e5f80d2111c1e74cc58892106a65fc45101a931ce6628c73093632fa72ec1b10a61396e07981ad03b939660798e5780c601da03cc0f300c60ffc03c4e55821604ba0f2c0bb019207820efc1e5017a077a729c6350c9e19aa728c063080201ea727c7e70ed514ce0498447082514be29980d10a5d393633983610fda1fbc3a34e4b89fe19c420484df1c9319cc3c38e478ff61faa722c65f1c8715dc720c7db0f471fbc3d14e3f849a38f6339871b0f961fca71dc67109fe10242724e3989f6138271bc65f0d0638d63ec8e338ff61fe2718c11b02cd38be32086609c5b11a423580349c171984703c611059136c67058e070b0a36c2715c1f7052208a2714c4fb0ce2144423084de87df12cc22a83c507dd) (ReplayFast.packedGroup 6 0x86a829c08b087e1e7a828c08d01de0352827c39107e20f3a826c0511e05412e0298208a0930f247ca8072a08f11340d5903709d60754298504584f20d7c19d50438ad21722820c27906be40fe7968741067540f601e83df079240ee7ca8070a0730074781503789d638c27f6c0991fda072281ac0f51ca3012c7284f5386be066c7a95033834a0b5c09d4fc184fa07a43868fc10d5540c61dc902f877a0ff4247502d8092100c03d502b80a20282790c1b9028915c62b88f208b471354298459f8b3e168c31950298cfa14e2813c5730c654096131867aa047195c347439d873a0e6c3194efb811209fc77d4eed9dda086a1bac3750cf5396672c81ad003a0512810c5f10d1d407e7458208a03b10dc3cf501b80ca06e406a5019805e04b280bc3710cf540561688148a0270fb403890118d6a1dcc22c500f8c0e19ea806c1bb0295402e02680a0a0131744803c5e90b993fd61ad832b1fe9401627d87d09f5301947d45003819e076a800c5610af53ffe1408f1a9ffb00647814ffb809a3c0a7f9c0f1009e3fca7fcc1a1029d3fde1ad8ff5857e0c8a1a2c34501a93fce13080a0997f06f465f4ff1870a0f1a7f7c5eb01a93fb635b86f29fd714243394fe985e20bb4319474f889a0f5a1c7c38f0e9d32fe14d8cbe9fcf11341ea4fe59e4e07227f1c3911fc311341e74fdf9c9238a27eec6dd02a13f6e164872b0e8e0d827ecc54703913f5e1f983ce9fab16541eb4fd38dae087a133c26904ce19ea7e8c391079d3f3e01983b89f9b18d433d4f478a8612640e48f4702793f2e25081409df31e7c77c4fc988f2049a7e3c16902593f161c883d69f8700941014fc18e1608e2152c0e304ea0224124803905493efe2bf83d69f7b1a743944fad85a20c027cfc38507913e0e0228f029f031a3414d835a9ef3398c2bd4f7781de02823c1c7830f993dd63c384de9ee706e40a44f6b87220ee27b4c04d01493d3e339874b06c50e561cb83950c653c7e0d1879e9e2719ec788c04f04d2028239ac2dd0e6a1ca2785c0471cad0bee1ec8fb4813f01340c2809e85e70bcc31582fa9de311147784ebb80be3dca73ec05f1e1539b63368f1e9cd301a4736469f88761a7a34cc0610d3138e621b8f129c6f09e47b447fb81163dda3fbc2831f051fd60428f4e8fe719b471b47f180a639f23f7c1991f591b0e03186c28fd301a47cf47e783323de23efc1991ed51f5e21a8f808fab014c10147cf8cda3aea3e5c0651cd101ce02d807280df016c037407180b601c203ac05b00e916f633785bc8b7719bc2dd45b98cde16e2273c67109cd138e33884e289bf19c426f414f810e053a10cc05f043108d6044823482a3021c0a84155810e05521e4c061079102660428098878f01841e343cd80c20f321e5c0610795054e0438152843f017c10f421b80be086a10ec05f0439050602e8140827b017409e413f80ba04fa09dc05d027508e60448238881b022c20646818cda1a02272c67109c9138633884e08f9319c471c46838cda1a0a11bc089046d1f1e0328f108f8b1f7c3e747af8fbe1eba39bc7df0e6d1e963ef87a48f7f1fbc3ea47178fde1c5a374c7ef0dd1005e3eb80168d9b1f5c366479f8fce3dd234bc7e70d2d1d363f387be8e971d343a547338e9a1cca38fc74d0e3d1c263a687088ddf1d34377479d8f3e1e723c7c79f0f1d1e0e3cf87828efb1e7c3be47678f3e1d9a3aec79f0eb91bb63cf86ec871f1f2c1c747b98f961ee23d8c7cb0f611d963e587648f4f1f2c3d3469d8ff61a723d9c7fb0f651eb63fd87ac8e8b1d143e447978e8a1e5a3b9c7450ee51e563ca87c68f0b1f143c246f78f8a1bda34dc7e90d3519ce3fb86728fdb1fd433947d58fda19ca3e9c7f30ce51f463f886728c3f1f5430f47cd8fa6187a3a7c7d10c3d1a763e6861e871f1d3c1c740178d3a005a34dc69b002d1a5e34b80169ea7038402d8f529f77068413f833a9dc7017c7714f01820a01747804f93832e3e4a79dc0671e753d363388f4c8d0b19b43424e9781223a5a749c0911d25104e0498412814b0234052422180ce088220ac0930829106604984188453019c114422580ce0892111c0670445089e0338226848b0244122448f8c6e123a1e8c06907a1052e032814a80ff018c03f409d811a0272051c08d014505160328144892b18dc24a44918c6e1242246c6370919124e31b849280f7018c03d466b8c6a19aa718c08f1c61059e047816687a701a41e943d580d20f5272fc3991cbd01e602580789c57019c7154ed380ca3b4a7a9cf5300dd1c0603287009f27021c07f816b029d3c862b780348e371cbc388c7cb0e351c360718f208d7706b40a4414380ca06b40a142a5846a1c3438887e90f2a1c8c35d82a501320d747c94ed3808a3b4a04fc08d01de027a7dcc1b10aa607727dbc55303bd0f5e03483d68e7b1b5439e4fb58cd2134a7d9c553036214da7d8c5e90d291d063ca87408e070694381475f8e8a1d7a36ec7e70db93ebe106821e9f5b03f409d4fab85323e660338f989f5306b406a4fa7817a3e9606085389df73bec11c44dd852a17fa26cc4dd09b2391a361c5ad00f502de36180b69de701140318ef29f47012472c4fa180923a0a7cfc3fb00f53e762308e4a80ef009400f80768103012c04046cf8f8a1b3a7cdc247054d3e662cb82229f2f02247924f958ea2)) (q (ReplayFast.packedGroup 6 0x9c8e8510d833e44328edc3d923dd47560338063179201945cd86570d0e195434591d523b62f925cfc7db16d31cac1644b6796ce2ddc5b2816d16e92d9e5b38b6902de2e7a5b3c17102d62d9a8f7c02700320ee28f6c3d923bf46fc26951d18ba210528dfd1bf23a20f648ef8669236646d28f5d1e117b147a615f82f8a09300540039048a3870cac8e151e7865a0acc1c051e587d2339a8f1c06923c60f8c1f48cb0a3c701a40318b8507b62e0a8f0c3e307d2378a8edc2d710d546fe8df91d18b6220728dfd1d1237e01a400c802523c20f8c8ed51e187b201a40318bf723bf16ac8de51dd80d2018c60083e31c49476e1048d889fb70af47ed4ccb8936332a81ec3852079476603480671a85475e8a282c8a3ab01a40318c030b0a2fda8e6c725054d46fe8df91d1003200948e651d386660bf28e8c5b1239f20ac40e84b3104947361048d90973b01a4032806318022e7424d8bf88283087c36b8140a397008c00c8132a393078c19781dca38f0d848e2c74b1001470e0b0818ca37f19a48df51c180ce01941a882bf05f946fe2d885ab00d237c48dec82f103a0f1441251bb80ce34fa8dcc22b1aad46de1158810a36b01a46b351b38032009410451b1880601fa8d7ce57003e08828d6c6b10eae0f8c1e3800900e141160cd90448d331a6410d42018c5a18c410051ab848a46a615f91a786520c7a8d2c1b30289468e1c283dd078d4686142821a8e2701143894ee580963b92016c021004e00b40198e2d0921467e22783d0a33b1674889519b81a203040f15199818202fc34685fea32f0e4c20951958cae1a428c9c4db02a93dee0d482871ef53d0e13a8f42a32301740d38f2ca31f0e84319518d89da14ca89fc27d043d1c4e076807a854701842c2808b0b6e07a4151821b227e1c12151c2a3046a1c4c89fc7450bbd0a8e151913f0bbd462e22585c1074210528c4c7d30f7216e28c3c14505f94616193831ea1970c9c8655183901a048c41051818fb61e8c2ba517f8c023aaa8bec3270cf545ee2f786550d1d011e023807ca2f3123c24a8469077145de8a282caa2eb183c3089130a2e7195c1a48692a2e30eac2ba516f835e4382805c679031e402c0c6516d8ac215d4215916b8ece1ea28b4c4fb0a26137a8b3c33706c5459602880a4a2c736746d385b71b5d45863e88e9d05913bb67768072a2bf10746d1515d8f0212a239cc6550e71456e871854aa2b316c426651579c923d3283ac63f20e9455627f8f38a2a71f6c32f50078ba2401a8a8c77d08f9453e04680290036023c8a6c133032132062048e2898ef320463b816d1825452e16587330fca19828a4c4c30919451e2bb91458f4e1cba8a1c2bd059544de197808d011e44da8a0c11f032144fe3ca8f2ca27b31fc0b68c0aa17742ec339513b8ac615da89cc093011e148c27a513783ae063a89ac40909bd44ce049808f225144c623f912f859644b6399877ea2570234047818ea253119c27b512788c238ea2c6c58d0c6544963d38574a0e741cc2dd50078126024480351238c820b7c33086a70fc9448628984e0986305c40b58c30a11b42343e8511fa15611f288ec29103ee088a88dc28b222544663068619094d07f60fe81ff0c65445e31981ff0645445604482751e59444e0f78222a22303dc1bb82b8a21f16141e5510d820a3c32885c28303523c6a884c5430a8e2ff2883c0f104ae0282882c6430d05440e07b81af01a9440607b90ff8362035287ecde907d237ea87dc44f07a943e61b187470e921cac3ee8e0a8ff31fe43ec50f78ac6391287ac5630af543ce87080d5011e0c8a878c41f21df107460b50ed9e6e38ba81dd03b078d3cc679884e08b9f104c2e750eb860219aa874c0ef18393d0e1248f42a1cf014c0994f4381323d0c11950e5833e04140a750e38f3a1fb27e4c0431f914386048829301a91b2e1f584790d9601c286fc0fd020a301a365c6cb024d3c3602e8f0ca1bb092486dc1e90465436602b8208a1af015c01a456b8ad6196431950d581a60304111801f00f5434e0d98113029542f622390bc9e1f0664787813ea1a316ec867c33304620c72866c26501e20282865c341057e0c7271ace351d6943262b08576a18f1174256847e826f1eb43d04131826e007409850c586661a12861c29306b543062908414a17f119c24650bd87320f4285dc6ef02f10efe19483bea17318d41df50b78f4a1eda85ac61b0af542ce31a90b186620efe2ea867a876b0ed401083bea15f0af4856c733059142ae3be87eca1531d9421750a788ce123a852c7770f4615d430c847ca147119c24950a182c2064284fc7d30f7216f284ec7b30e29426e3c590998fba197a84bc61d0595425611f8e7a8d4b12c435250938c4a19ea848c7770a2a1e642a4508f8a26138a846c77908fd422e31d8660a0bf141c82f508988ce13c27c6c2ad1f19421e194867aa10b420434a505789fa415a841c16109e542062f985f120f6156283fc5f301a941f679f8362a0f707540e780d4a0f3048c0bc50778e3e093a83ac4b120c541ce3dc87d2a0e308fc2e5506f8dd61bbc3ee906d8ce6182c330506b847e0c72834c2b30c11419e2f48690a0cb022c0449058a0c73cdc33050618d160c7a82fc087010a41760e18176a0b73d34351878aa0b3158c2de505788be139282ac05f0eb21d547748f1b001a) (ReplayFast.packedGroup 6 0x1f546c34be985ae1f7a0c3c1870cf52dce7f2806e8fab19a4012830b1cea1f52152cb5d07d22dd4034802516e62fa415281e91b922fbc6c34be980d232ea5b9cb5d07d22dca152c1eb16ba0fa45ba810707b201a433486071bae2fa411582a497d3143c2ac84d2854b032c06480bb00d2006401285d10baa18048e88245014238747118dc9054a31b25aecb7523b607ac08380691bc632c45ae82fb179a34d40c3867b00d2019c6d986071baa08ac5f44bef84b61f525f4c06900ce36cc06580c90176006401286070ba2175430091d11baa09140508e151c1a371c63581e9054b16dc1524bcd8a1e06fc2ac4b9b8fc2198a5bac3e307be476c0838065104a12846744b73a3b601a48fc4895819602ec80b90250571202e0bf8f028b0f0324011832b02cd0eee5bf8ca907c632aa0f6c63f0cc107ae0838063004a07ac0f683bb0b0e412c5de45878a1e0f642aa91ce87772dd4033806507ca0f8c6df8cef1bb2110402c81a70942202c151c0e3045609dc3cf8f0d0d56001403741eb83d607b603481ed054632f41f68cba85470f941f18cc283db01a4031920b170907ae083850f00c60094151855516e6061c0f681eb0b0e125c1f088950a862eb20f6c1ed07ca0f8c6c841ed80d207b2151c3d900d2403c15183bb17160f8c1ef83e51c2d2e2e5b183e916b9161e0328063175e2fec5cd8545094222520f5c50f00d201940318bab17ee44245cb84991129041e0f585871716041a5e5c1e91d752e3e1678b8da28a15f25b0c2a316c12e2e1f283df07c60f6401380190772385a083c10703d6161c5bac069004a2dd41f6904b1b0d2dd603483d91c3e0fa48f78e108df709f437d4b7384be1f525afc22b23b1161e0f583d900d2018c2c38bf717ea0f9c58dd1ef17cd161e03183d90b0e2fec1ed91ef17d9161e03183d907c20f748f78bea8af31fe47994187804600640c3812c877701a40318b21163a0f7458d42a3804e006431b83ba83d707ac083806316be0a8c5fe83db16ea2fba151c1070af207ac5af83d90aa62dcc1ed80630b0e0a8c5ba8bd68b0f019c0318b7517850a8e1518b810046006433d866924010a8e21a806500c6161c5ca8ba903320a8a5c3c43500c60a8e5c38bcb04fa18048e8860717e22fa41518bcc970f032c01285d50ba209125c0c023003218dc0994b7d82c20afc18f4b7383d6018c08391cb09160eac5f54b5f83d601a40318bf516e62d7c0f5806300d22f6433484ab107618fc32e87d90f02129c230882696e72d7c0f5806300d22f643348bf900ce2f140328b97019a03245b982d105ae2f8c29c834706092dce5b9886916ef195c8e04b73819a032429c4b5f8956018c0f5806900ca2e5c0338bc517b215e45fc85531756066407486690a460f0e02c880310762094420863f1e661f6471987811d6a1a04253828305ae10e42328f0883d715e408381eb07be472c26284ab23e507ae083806903d62dd48f08de683d7041c2bc91f116e6154c5bb84ab004600648e58637098a122c41281eb0cf60cac09641eb907618fc40180e100d2019c032805916fa383c6748db516be0f141e1849f0cba1f6408481eb050a180470d4b7d8c7e0f8c32e87db0fb21e8c3c091190ae92dde0348b7516ed2dee69883e31a5d2dde69a83e31a6d2dd624591ca96e701a4011801916e63b747094b7387b20f8c70c8587891647d22bcd1ed0af2041c2c383e307ca47fa2c3c57923e246fc45780cd01920194031858718022e6c5b98b751156225429b84a523aa197403480670fb61e8c90485ef0b512dd61e2889496e7018c5f683db17f515e68f6806900c615e42c38bf68af315e40348587162f38441f48e1e8af347c48df88af0af2041a44dc6110595161e8f891bf0b0e22ba2bcc5790b0f12dc44a457987b2009c00c83b7091601a4031802517ee412c0f6cd8907da361a083c10700d232ec8ed91e2820f07b4083438b8456215a0f6c3e31929041e0318b8d23e20f6408391bf239e134c5c5410780c6019c5bd806516e62dfc0668059241a2ddc0cc920f17162e248f1843507b603a43348107078a127c25281ed071607ac0458087170e2dd41c6c4ed232d0e2e031806716f60a1413b8b8f0c0a2df20f5c199016e3cb437b8ee903d507b60318b1700ce2dec0f681090f4215e20f5c199043e0b44184835d039504260f681eb0d39041e0318b1700ce2dec0328b7300b2202c44d838b071a0a0c16b8f1b1e4a1d54009810702120f342c3858324210e360318b81171d0e2e2c282851e361d541e68013071a0e2c79282db05aa484632e869d0fb1483e24d8824a41b154c905cb8b07c22e225c0cb810fe61a344505209874a157c2ba52078eae1d547378f1b001604f28f8c53b23e1481601180190cf60cbc09651f188aa47c40318019004a08245dd52038cfa14da900c12d065e0c2a8f8d1ed23e147f68fe87daa3f70a0c7c251f1a3e20f948fd845523ff00948258d90a3e346fc8f8845500d2387a8fec72b059d47ee22a8c95a36632528fccdf123ef0f7c6f351f5804e00641dd4ffd81763ff267cd1f519f205bc61d51f582e205ac61751f39076209431f86630fb61f64395878105961874253426384c60ae28efd1bf23be47c625f84b31135477e03491df00c647b45fb44cba37e132a8efc3db07c60f841ec806323b6477c5f651d1819a))) (q (q (ReplayFast.packedGroup 6 0x2c6034806523ca33aa04ecb1707da0fac70740178086041c03480b11a5e0274696801704ce09940348b451129099e05d80190141098e3038894802f01a401d8c3b01b2005c13186b90132091c34d8d1a84c7005c0348065199203f401d83d90d9a049c23991f51a6a0fa469c401780d230ec0328cc901fa019c692803b019602ec67c82631a66069414182d720661b643a08d1b06760d7415c824704a6005c6944263819602ec034836b063234a47b3801780ce01a469281e904fa02141ec8059004e0064119870f002e0e9c1dc8d34813b041c03480650162332407e80671a4a010c38682770d561c2c36890331a66098c04e8c3b19f20c6486e8d28813b041c02180b100d2098c0b480671a4a1c34359872704ee08ac07180bb00323e6c04e426380d2019466480fd00ce349438686ad1dd600ec1ec812708e647d41d48d348163041c021803b07b201a4033806504ce098c15280b10332066c66f8cdb19d633741f483ed0e1a08ac6738ced0d561ab43348eff1dd647d423981270022040410c912310750a96021810701c200ec1ec806900ce01941c58db919d6375c07e870d04561aac5b986d10a761f9c15282d51c3d0e2e021810701c200ec1ec806900ce01941f4845503921bd435786cd071e1c3466d838b1b650e3e03480651baa33741c5d1f501fa0b6e239812684c7098c0838069023e02ec16d838b16ae064c78991b487170e2c22a804304ce098c08380e100b20f0c0cc838f06d6072437a86d51f5a1fba1c7c26305b6010c1c583e90816041c1ec83c301fa099c01d811f019601a41c7835d08c611cc09381930d923d0436890331ae5118e1ec81070086099c1c583e904c6102c1e180fd071e0d7403480cb0176009c00c82b90baa0edc5c5867a881701a40338b55201d0f0e0348065167a403a1c7c0e1007601a40cc8f49038e0b5c37a8e030d9a049c23991f48717098c0348b63201d0b6e133880c85ab066407e80e100761ab43588eeb0dee049c0e484730a76132a133c043020e038405d806900ca00640b4817102d6099c6758c6d1a22066404e824705aa3c746c342d580ca01a467580671b72375c1c5870d04563e143558e050e160c6486d8dc884cf041c0b8816900d202ec032801904ce3c0c612426782d2041c0b880690176019c00c82671e06316a133c199020e03f40b4804307d2099c0b8826301c200ec03480591ffa2cb4595900f18be0e2c386822b0fbe3e1435586ad05b60b5463486d106321f9c62e80891f8212743cf84630816159c1c7438b80d209dc141827d1ba60c646e1426782d201a405d80190b0d098e021810701c201a405d801904c615642ae8267078605a40b584a30716161e7818cf8894701a463687d51a210f0e131853b0086041c070803b00d2019440684a319d60f0c0cc8b728947010c08382630aba156440682670a76038401d806900ca0e2c1e1806f0d621bdc0e48199032e331a1e1c32f0662032c05d8b1c871712ac287806900ce01942c387d50a46316c6128c63033219a41e14267820e05c4195880c84c7010c083803b023e21141c58263012a05c458d818b163e115403380691b72210c251822b0d36097c6eb4263908a0e2c083811f00d2098c0c58cf918da115442542638cee19e402182670946115442b8b15202e098a251c0691b0d0e2e021806900ce1f542518c6d18b611545ae838b18bd2d7603486770cf2032c05d90170572097c626484580d237c422a882a8947041c0b887d5163619e4021803b00d22c7c22a832b06520c4c42284a31b912c7e0cc80e1019602ec7f6884b16e6091c1978b1d85721a6c58a4b1b820e01a40328ceb184a115458d47d5817600640c187d4963705c4195884a8947092433b80690d36128c6ac4263819602ec1314b1596be01a46ac469b80323f0a251c0cb0176405c15c40438086209224ec08903d21a6a1c3d1d10cf5061e33e835a8087041c031806907b22fd40218bf707ce061c5f342fba14e0eda0c3c11f003245e48fa40438956018c0348bf5030e01945cb8b150aa62fe40d384a3093a10dc17d806900c62f6458e883b008619ec1b9830a8087200c1ec806900c62c6c031806917ea041c0328b9701fa019c5e28b1f00b2010c32e86070fb22f3c084827701d63c6c784801705aa0e1c34e4b15820e018c03481870a762eac5fa80e9162a2c741ec867b23de47445f3841d17e52c56031806900ca2e5c0cc80fd00ce2f1458a81c90dea1bcc36a86df20662f8c1878f9317452c56034806302e22db405d801902d21f56194809c84cf0064012826704050bee262882107b201a4031802700320edc1d48be6830f018c034818717b10a9625984b703d746fc457418780c601a41ec91cf1f6a2fda083c2a523b601a40318b9903d60bec15291db020e01a403187d516ea061c5f38bab170a2fd404f842516d9061e58a806500c62d745c18b951752069c0c38b8717d52d761c283db08822c54031805916ba2e245d681a70942061c04f8b6f0c0e2f445e6875b079a16143008bfe979b021413b80dd0d8d2e665ec8bd707b62f725c4c06500c62e541ed8b9896eb2f340834b5d80c6478c5c44b1580c6008c00c863702662c523eac2a523b601a40338063178a2f0c1ed8bc6854b01a40338b7516ba0fa46dc82a516ba0fa45ba91db03d601a46f88cbb1716) (ReplayFast.packedGroup 6 0x218607a87e8909b0c9c7424847836e40da29ec5c31d2d108e7818051114507fe0538085011217542e8850d108e07fc43085d50ba2029c286884703fe021c044853d08923c8c20a84ed0726341c2118d0883ff19e441b8b5f03fe1124791841509da00cc1d0839916c1211e0428089109a2c6c423453d8baa17445af80a7010e02245b180c12056028c050804f114633f46aa8d5102fe14f42ac888896c7029c2ea85d116be022420a803307263af46a684231aa122262848888814b17542e88b5f014a030405180a116e6008420c40a58baa17445af8f23082a2dcc01080a496bf223441b80a0814f1744053484b9d163af2053c84b014e021404585d5040a313a59ecf23082a119c42fc3930925029e2ea884b010a022405380c1111a1054019802110bd07fe04380850996220c069844b088e091401981ff083205842798c29186630bc3148b5e91073c8c20a839f2105029e053884b010a02242ea8861840a310a42fc20b1885029e2ea80a7106f007c01086c3848a034c20a40a7906e029c337808b01121b0c5b18830815f1a3c34a8629063213ca053c85f0baa132c42580a7015e02b404282450416034c14a8289082a0e646288c4d18ae2dac6208c4507c61614115869890bf21842ea84cb1096021c042803303e21054225844718a2313462b8b6b18aa309c62083e30632161434a8c49106219fc2d6888290a7161434c484b90c22cf442580ef0ab203c441b85d50116021404488531b9a372c69585451636217a429c0bf106e132c12281f110a5212e2ea80a1009e022c0448d4f014201340278045003e028c265824505260a240b48087011634046ad8bb9192635146ba817f0456212c68e4b7582c213d259ec86116ea03047918415006600841c9839f09e6175444680a50302124c052820b16792dd62ea902b0146028400f8021009e228c20c841501a6091459e4b738cf22dc60b08b5789e618c41914b3d810e022459e8cfd1aaa35440bf85591a2a15141d78888967b021c04481611a0d228e010804d21461062446c0bf01820914019841490c3021c04580850112143c5ab8861049e1c6438a871d1d3a1e1c3b384e3085e228c1d283af111a119c59e4b57810a0224337867320ee2d5a429c08b010a313c076885296df114414a80d490a7022c04280891a8a2db458d885296db2ee41158d5a96c7159484f4b61810e02142658245017e0a4c14a80a1063e30cc6178c290c562d7e2c285a910612d76226904e96af175440a48618baa21825aac6730dde05da5a2c62b06392cf62498b2d823e0b3a595c4c30aa92c860eb8558963f05842f74b1d83de088258dc24f213a419258bc2bf05e92c56262866a95670d248ca4a7d8516089a457c02f003a082244ac2e1044921ce0f7822490af3bbc038484b80763d4a34cd0490d3121160f4913e90870ebc87a482b8cb20f4a3efc5191f391f5619182531d111c361d58ab28e170fb42a384588d7303b47c1469b84a63d5a2f7c46709e515b631983950ada00d21c5c63b0715161e1ad83270645159e2ca919e899707dc74944a59a8608ac6ac44a3889213b429a449d81ee076c85882b888c7118c52e84b114f9118e25684b514c5115e1458222881703d48d843c380fe01f406083a780420f3a04ec63d0139041e15e8e46813b15848c0865e808716148d0401787b2005c02191ef00ca2e241ef83e319d1010e04e8043020e19a441d4107a3b602742558017020e047c1ec806900ce196c41291bd09a2128425284930cba18a431687d90b5238cc2eb86810bde21021c7c4fd08be11f21c5cedb0d010b9e871855085b713b40b342638332039c78641878bc60dac0c3409d87b2098c00b809d07c60f941ef8b610086032c2ae82db1bb2181c33d911104be364216dc067236e36fa16ad1bf1075098e00b809d07c60f941ef8e17020e047c1ec80cd019220942508e270a62429c8fa409d813a483c00b409d813a018c5fd84550aba20aa04ec043002e041c1ec806317f60f6c21a8bed07160b54131809d034a0b6c5f2409d81fa018c02c813b1e121b4c04280031dd602745b8426380c62c8406f80eb16e2098c5e942db80860b6c17391c107b2018c00b8bfb07b62fb4083811f019a03240d391dd23ea429c29c42db902e0b5606482d10086041c07e806317f6005c21a82d50196019c5e482d717ca0d6c16d83d907b62fb42aa91d51f02047c03491bd0b5247d4316848e85b7010c00b806317f6041c07e843505aa0b6c0df91df237e21cc87c88ae8717019c0318bc904ee0a145e9860518050b6e03180c901760b540f082db00ce2f2402c828305ae069422b8f0885b702140438b7102fe2e9216ac06700c62f2402c837706da2f4c5f2827701d60b5c0d288031e110a96314863105f9010e031804307b22f7400b83db23de2f5a021d1db0085099e0d380b1894204f2021c01707be0f8c6f3401780d2010c00b91db23c237c204ec0bb004e006478183b702d20b6a00bc3d923de010c1ec8069013a19a4269804300d2041c00b809d0cd220ec255811f07b202c40eb84d1101a124c2338825104e18fc338850120c502c600b804300d2041c04e8669016220ec07e84ab0076047c06480bb03b605a433187d904ca1e04410812709261b2422d88250da218fc25381a702760b447b842658cc61f6c1d785092149)) (q (ReplayFast.packedGroup 6 0x259c82c87b70f7a1e9438f90f50852093a634c5091625188e195816109e6188c33d4b13962631a47a08ad7131e19b41958fcd157a2b5431f8f1320c531a6589846304623d044f48c6915ad2ce685786729627337459c8b131e822cee7ce89b4967305848be862309e52c4e66e84630d8620dc0b4813516252cde8a18a489627048c5af84cb1d162c4a599c327057e0d0418f4b1386ba45f43118b1316722ccc59d8b2309e619cc0308441010a053418c86ef0e6605d459b9143033a036c141903e9a370cac0b0914c99bb118c4468cdd082a00cc1228289052a182266ec0d319870ae465d4c698cda025c622ce3d049d1b0e01780310d851a8e3f68767085d118e231832918d21a8c6618cdd210e0d4c31184f3063231144c5c5090a1a14144c546a398d20ca42318fcd080e1a8c75b85090e5a34b468d83290a1a264c8438625063a0ccc2b18f330fb61f943da874b0b720d842eb829d0c111a8e6348463080e08c41948fcd0a121cb43518d2d8a1a264268dc50d12f51cb6286898e8d4714344c985050c76262c82c87b70fba3e0c330446386523f34396832918d2346c7a38fc122f62d1477d8f3f06660d5462284630d45317e2558c5e88c719bc231899114c62b34696867288c719bc2318fe5131a262c31e9063096a2622231c66f14be18f423190629fcb19bc33987331a5a28747e1c2bd05913d3e0e18f4e9f831cb470e8ad715aa19b431d90631e262af2231c46314b134b6399836517c70aec164472d865231a468d8f4717c62d1477d8f3f06aa31147c0872d024626cc4b98d2d1f6b3854717472d9f5a1cb45834fad9a5a1dda695c3af0ae931160498cbd082a009c7c6826d20a215625f1cc69188a3e0469589b3136a19b46928be29a5734ac0918f9b16223e761d7866d1cc934ae58381231a561dda7cdc7771f0712ac2aa4c4598d231127a3c0bf01a60ab420a826d00423c0a75bc2b3197609ac1368415009e00cc10443658dde1d2c0e183291cf60c740a6833320ba0d9404a829d04d931167c08eb7162226cc3368123075e1fb43be8c4509053ade25d8eb709763d1a7c0c66f1ee31f4c1d78f678f4e43d27aac5d91c253d4e1d085729e9318f432f4f4782461dda7a1c46f02ca13ca7a0c231080e2fca5d2c45517493cfe1a38cc29db718ac4264d1b846231a419484071db63bec7e6917b17e6346c56a8ad11e7b1584742c63d1c89346e5f983af1a3626cc52381232286185639887330efa19cc30a84809a3745ec7428d1a950302745404d1b97e61ddc04e8d1a9e1f0ebc04e4efb86a2195c3494edb84620ca42038edb17e62b5c55e8f0f1df63c4e25584b50aaa2b2a787c6450cda418c77dcfcd15a93b6e1948fcd046231a42038bf31db63a1458889b315d619b409183af08ba3452742c4ab0aaa3a1276dcbf31db6048c3bb8b110cda0ebc76ed0ab09051dde8ba87769db726cc75bc99b136a18fc33690629d5b11748464e97875e447a2b5c2bf0ad53a4e28a915a9d170e6422384149d0b12ec2588bf315c531a60b08c689c73059c7fb4b45968a1a4a71bc2bd08c2391a711ca1b066e2b2270ec66f1c37158c70cce630aed385615e8b9e9c2719bc2b1918891133ab44444e0d83b61562702caf3096a2b72701d1fd0cc1375e0498e2d091a123c1c981290069375628c84de9ba7191428c8e6c8e5b26cc54181c30e59217e0498035025a217a6e6c0d106b5372e01083931b8d37263d290f49b8f124c6e1c10d0259220600b888090df005c4374db1866e317a6bac0311ab700840994d39804e34e26aacf550cc1354630e82c89a87191c19b86829a73033420d4d379f1a182269ac77d0f5134ce32a85a89a5b12ec695c4b115c534a619983372356291a3bbc6610fb61cac3bb8bfe98d70ccc63586608cc72e7c331472d86660d44523872d228531463368c509a4b12c44cd4cef96222bfc3368cee9a3b42643db4d1b824626b20bdc1c302f53456855848099df39246774d118cd22e9a684c6350c66469c329835a9a0f3a741674d018e520b2267ec12311a133be22f916899db117c8b4863b2135339e28c8ce699d7193c8104ce988be415c752847c997b32f481048bf824622fa673c3371b6133761aa8cc299b70d9c79f865e999343f45ef4cc780420822661c693197b188433d4cbb88961822352c45d0d4932c606781e28ff31fe43304c95875a3a42636c4c90aa931ae79f8eb698d313cc31190868d4b18fc3524c63897212b454c46a39596263c5308ad5157a3adc31f84b50d461d2262fd07d1c5d317674e82ca98b706ac06a4c518f7e3cf2624c05d1e1d31162568aea987718ec7224c33838605d2617c64f0d2530a60868134984b12e425d84ad1535300e25c84ad123907860d581e097e719bc5f94bffa12e11fa5f9c563213d2fc609190ba97df19b45f2c63b20c52f8e79b866296ab070c5aa4bd380ae40c25e8c19d1e8d2f3e0d08efa8e1703943854bcd81ca46b25dcc0f300fd2ea606e8f42974b0eac8b64ba380be442a5ccc0e103910cfe13f833e8d3f039434f4b978346464a5cac443221d2e2e1469102971313ec8474b8784fe08ca5c2c0e91c712e0e0738e368ff710ec3fd47f580721fd244ac1f911291a6e02b869a894706dc2514b6b836e0b6a5b1c11323492d8619b87ce914706f47c048898a06431a3f7c05d0fdd) (ReplayFast.packedGroup 6 0x15ae0bb80a50ad619d668d8ac68ad705dc68480a51cfe101c791841901a6112c019839f074238e431d8d1d1c9a15642aa81bf095619843ed87e50f6a1d2c82c836706c608c414e8333197619d433c856b161d393656184ff18a1347631d8d1d162538e668d8ac89b0b0afc1924d4d866e3f6a684c177014a34245638ad9159a144c7258d2988c22afa684cd091a3713fc70e4d0995822b242828c508d872b045648ac30a0a3d52216cb131dce32ba052c0a502ee10b43614afd8c7a18fc57446c39676029420b917b02ee3c8c22590210d2a18ac3108333077e2bf42ac8555095634240df841900663c8c0698245080e1b0c33c8323029a43e457f812189fa0482684ca83075e2a0257ec0a5167605dc79190210c56188431c83bf15fa106401980d3048a101c68486790646053468d8b0715d62bfc25681209a372bf432f87db0f7e184c7224d09814a105c0bb8f2320421884669c3bf16bd32465838aeb1c522bfa216cceb1e45105e0bb8347082e1a520ffc327068e1a545a2844b0be6263c20d4121875e33a2052c1771cfe10b42ea81ff014a3c8c20c80d301a210c42258033006200841c9820b048a04cc0a283af192235346c18d7d1896334c6bf8d8502420a0406f81a709423c32677ce6321e933b622f8e96961f0c7431589fd844216a2216c177161e27f459d842d1cfe33b43618ffd16423c8c20c844b197600cc0108393075e3cec10585ab1afa36146a08585135933b64fe8635210d2c3e0bb8b3b15fa27f42038419006600841c982090b5616c45878aa3075e360c28c851315c52a8e5798af9174a2a8a587cb09161e2e9455a49fd82ee2cec4fe895d1292256c27e8d090aa927f60bb8b3b13f92bf627e850315e527f6203850913fa2bf46768c51160d33b64fe850919da33ba57ec50918a22bfa4fec50916022c44584867108be12ec74b49fb95ee2a9c5d28afc93c727ec4f18ba513f934262558bee99731e943a44cb7829a08c41914caf8bb2190c3404c6988be447a5cfc66f1c912cde15e921093d33d9c3bd847c93273fd4750499189fa140c57b472d89622b9a216c42d08521cb24c7c03304891d8e5808b370ce23982396c40718d11b0e5af8f22885b05dc0b483290a1610640188f2301a603442259069062210a4010813502ce0e4c1d0839f006610b409186c319760a743968d09062a0ebc65c8cb70cfe32ba396c66d150634a472646c382ee10a42858c51085b142c580867108be048c1d78d148623059c71c832082ef101c18886750ec605dc8bd8efb204a02bc3618eb7131a25ac21689908d872b445108ad50c963caa216c64b21ed05de3b18311014a175433c84070d86264c56b872d0cda263c4f480970fa61fb438887650dda093c216823116ae05340bb81bf0ab22b2c2a2820518a9264e18885d50d861d8c5b989931ae626442038b9e96e7143470e497b8f6e220e3d290c88ec70c442ea8675080e346c8bd9025015e2cec3b189b31e1e26b23b1c97b0ec627fa057cb731106112c0575031a3a2175433c80930d2a2d1422585f3111a0352812c64f185e33ac347841523160e7c27983170c65349611890589a370c442ea84070d862cec68d89b50cda14246924d1b8baa31a23b1c50b0ec531a663481230a16346a634c1230a1631a2241d12f0905403e22e869c9ffb0afc86583410ca60bfc26582f49fef19640498b33219613bc41b81fd0ad600d27f6c5150d011b0e3618b729fcb288c50f8e858ac63a127e0c2bd0c961a725cfc5630b5615dc5cf898c9f5b45141674f9d857e196417c4f9b896212f454a4f4786563f32789cfc3147d2e7e3d087b31625262615e8b9f0cc1118e33087db0f461cac87a847b059d0c46188917b1df626242318f13131e26344b585651e8d3e0e327868e9e270c442318efb22f63c4c5688a210ac23d1e8a38fc29e830af479fcf3f0e5e0b22789cefb080e3ade75b850d1e253cfe2b187a70aed3c4e3378e130fa2175c74e868f0c9e3f0c5114eb78cde14343e88e130fba175c34786390cbd386e3258e449a5b192c79c44638622262477d917b08c62cec4d68973075e158415e8cd1a3ae15ea59dc5091f0126261958cbd1105118e1888efb08c610a44c449db885e45ac2bd49898246142c20383af0c2a450c68d89da92f7048c285897a8ec70ebc04b876292f73e6c7d644298a163e02188c42916e234b459d850913261cb42b1831121960c9c7e6896b1322191c722431188c610a45b88b3b0a1234b44c9872d1d1625ec6b989910c6a3f345af8415006600841cf83a1041613cc4c4830f062218cc3298cd112d535ce2b18c3a9a5b143459d4cd1a1a60cdc6688d7b094235ca59dc42916e22cec6968993131e19b470d4d2d88c62cec70e89e9012e2b5c203866d0fda1d9c21783ab151e31442d88ad4967710a45b88d2d1f022cea692c3af1a4a26cc3e887a50af615842d589ac9a4b19b43f687d10efa1e942bd86191a4a11f223cc47921e92dc61958b709a5b118c7c08123080e31a468dc097075e185421782cd0eca185c3e94cdd873e463a634ca01075e19b43f6877d090211744f54769864e3f323b1c123085e1d8c3b487790dde120483c845b029a13ca5afc0d30182330a589c5650bb216e23dec097085d10a6231840704622c4c634850d0d8610a44c746c38d8620dc5af8d1a8853)))) (q (q (q (ReplayFast.packedGroup 6 0xaf43868a41174a285a16fc7dd0b6202943ee8b1f08ce13cc4bd84071b96105431b8a590baa278c33c80d302c60ee400f883705be3d4c353835b12da0c7415d897d133210b419b850512fe2e944bc497d8ac6119c3378507162525ee20384671b96105431b8a590baa278c33c80d302c6371c249848d003e20dc08f84c71ea61a9c1ad831d057625b4282866f1d6125b64bd896d16e625f24f1c66f09ae1f443d28ad10cde135c33986ef0fa61d94233814d091a131c4f18a6311a129668be8cd2933329644cc85151af525b619b8a59129d10b64b8842d12d925ee51d8a2915a6284a216c51508591f76052863701261f7469c897b13271564791841901a60344019803100420e7c1c9899310be124c195817d0cf6175412289871d423fd4315902092f71f744bd8cda9b633f0c51b4cdb9c3a13fc2828af4997b140470e4c55946e29d419b8b0293fb191c4fe49a98a32144c572450198aa2bd428089a898ab13ec28389a29523132c18e49fd866e39b24dbc9870c5616a44fe84cb052e0c824c3c323063e0a4c122497b8fba34e405289871e4610642258033006200841cf856b132607fc4bd49939642217a4bdc41900660e4c1cf80211a723834791844b0ad6106401980d3048a0e8401880d1064e39fc203816716660c8c31589fd1c3a135c2b189b712f5261e3ee8d39014a2a44791841901a600cc010839f0726264c810862b18aa15644c3849302fa0cac1918cbd0baa091262ad0210c7231546eb84ab19b531563378c551e71264e3ee841907260e7c0198f2301a2034c0528637012636c42ac8987092605f4195867b0baa09144c94db18fba10641c9839f004200cc5488d39014a36c4706cdd70956124c08f866f1c1a226a704c5051c1138362828e091c1718ec7014e0989fe2bda6d8c66f18aa226a6a0c50509fe29ba66dc493023e380a661c61d138d2a463ee841907260e7c052850d0cde226a4dbc5010a0e28cc70d8af0935f05344cec3330641226e3e88e9d091a124c255811f1136418a4c3c0d1152125de0e18cda862310640198f2301a6091401880d101820c4433c8cc292eb143452f47dd92ee029423387dd163e19bc2038b730ac6261c4d587d117e6271c11882bd219625d24c3c63722fa2c7c2b185d508ce13cc0b18d1b136e47447a184071656261c1d5857b133a1eac5698733135e3fdc7e1897497cb0af4589c7d1138f3a743d282cd138e15ea569c6450ac6176458983c50f6e1ebc2c449778fba25dc70e49b19c82197230fc7d11d3a18ec8a1861f20c525de052846709e6058c31b917d1a3647442ea8f43163e14345698b2b13623fdc4bb863b1a5a12ac5f28ec89a5b119c24690a70726347602a83b892ef25dc2b186411c8926c658f8d731d0a26c2569c50d014a119c27981630c6e45f468d91d10baa3d0c58f840709ae18ec4bd8ff70a0a2b4c4b7497b8a0a25ec4d24d1b868e40c2569c2bd05922f9439787db0f4e2b4c330497b92f62c4a684c09720b9317683187d10c2231723eec0a508ce13cc0b18f43163e1f7470e8ac313552d5604b8b548fbb029423384f302c63d0c58f8d090fb92f962338be49a13119c561850d18a9317e7d690f498ab14144644be58f461cac87a89c7059d2b4e2558ad2923312ac5f2891894bf1fb404b86ed0ece297a3eec0a50cde1f4474e87dd0f4a2b4c2558e0a95a7119c2468ad1874a43d2561ca91082a00cc013802110bd2a460608e0c94c7025c52fc42f02f2271e1d2811f09251b0e25586c29357143428289a88a7f0cdc7178db10fb214fc71987ce8d87047c853456d8cb215b230fc11f0956123a26bc5050a1a26aa16fc46702ef015c0298492814b029416f8177158a13fc20c83a1073e19c426b8ad50d4e2ce451044d785be02940bb8ac509fe19c43e887dd1e922b448bd8f3315ad0b7e16f80a502ee3c8c20c844b0066008430f856b04163c8c20c8031073e0e4c22583a10b561a9c0698033045216c42b58245064e33ac068866f0126101c4e38e1d0d8615943218b13085a29643db83331d420c740b382bb1642135a361c4ff1585135e3e284d70d85271e5128a9115a6271c1d582151a8129662ec8b131dce441230fc1771e46034c16f8ceb01a210641cf83a10d4e0d6c2258e7f0b560294203861f18da387452c84ff14b62b0c7118ab9151617641e28e088c3f187c27f86c294b313fc5644a078c6a0efa30fc66f1672187a353c635057e194c31946759d3a3f0a20bca1b09f6287216fc2df082e02940bb8e7f1e461064069844b006600c401083a1072615ac12286750896101c06990cb01a20c9c3378a071642059c19182bb0c5627f435384ff22c1281e22590cb018215ac050820b140e190415e8b6922a5281e5128a1b143a144c6c98d830f9b109462a46a795923474561461f944a287c50d8a1d0a2610b22b5c5d520d10b7e052856b18be298c0528efb140e0af48bd8a5f0aca19bc0bb864114b6101c791844b09fe1a541998a5908c21f3430f869d0f1e1a9c3ec84df05be126432e4c5f8ad602940bb8efb22f63c8c22590210d2a18e41998d090cde317c5638a23157e158c27f8e3698bf15642aa8fe5037e317a684c66f1a123f948aa8ac1158614146964b0f99760a745874d098cde2b1c5668a23157e158c27d8e36961f3b1c32f456b814a05dc2b58d1b14b5) (ReplayFast.packedGroup 6 0x26124dac5111c9526ce33887eb0f0e32024d6c05d1e29269e2b285d921a244124d0c1d306f9267628a8a649337053418f4999a38e1a0a4cbc341057e461a4c9c0cf037a3a824c2c4fb0cde1fac3c387d30f72144c5c49169029a186430785bd1cda08c44ce498189fe28ca4bfc4611ba925f632982bf0ec70cac3b1497b9a0e1c624bbc66d0ce22c024bac7d10fa63a7438882cd049e02548a04973823e06fc0c6496d829a246615f8351063d22b615f83510639226e3388c688f9b1efc3a383668ec70c7c18e815902ba132c8c3460b8a0613ec56244df8c76190452443118c16317216fcf3304df39143ed861b16d107fe30891d682eb024c052863702ea34e44c9817508320e841cf80331e46112c73f82df080e07fc2b5831109be14143e6826e8d8719c47ef426f880e2bfc338826e89bf03440698af314f62c1c67585ab0d4e2b8c5848b0506b628f41148ce6862305d4791844b03fe15ac20c802100660b7c32d83110a0a137c81190210c720824181865f16963cda26fc2df02ea141426f8c511601137e16f81750a0a10641d0839f014a18dc33884df1e7218e43208633057e292226fc5050c7619c479c431195e619c427f8f390c7218ec8108b0883ff05d420c802100663c8c0608e7f05be029420380a104160c4426f81ff0ec6141436187cd8b5616c455186711fbe2ba45d28a988ec72bcc5838b090b5616c45718b05155614641e28d8a89bf10641d0839f1e46137c282876319d63bec57f8a470ce22ce23b1cf2308320e7c1d084df0a0a034c060802101420e4c0688093080e1b0c5af85ab0d4e19e41ad8493091a3a8408f84c7029a1d8c5518b890cda3922361c50515fe2c443388e650a261f346c944df95e62c1c33886a709fe2ce451e431185be05d420c80331e46034c12283a10062112c0688e7f014a024c2038311064e07fc86584230a0a137c0b38ea1136e0ccc3618b0115f218ec79546c38ce21fac3c38e2915da2bf42898e6c89bf141420c80331e46034c12290cb07260e7c0108d391bae124c255811f0ec619b462e442395e628f433884ff16710c4616f8175083200cc79180d3048a0e4c1cf80310896034405284df02ce1b0c211831120421a54315863906660c8c33c8b0f091a29cc255867120c51b0e26f841907260e7c57989a70ce2143444d44df88320e4c1cf8021006634e46eb84930956047c26f85051136182e3058e0289bf2bcc33884ff18b9108e28384fb134109be3f58787192105d6052817509ae029431b817508ce13cc0b1814d163e0b7c137917d1a362cac4668d2d0956143426f895a84df02940ba846709e6058c7a18b1f158505d6052846709e6053458f82df0c6e101c0ba9025077e09bc7fe8423134e26d44b9861f8cda15b62828b38884725442838467084619b43f686ed0ece298c479426f814a18dc0ba83bf204a2c7c16f840708ce13cc0a68975119a141c4ae866d0fda1bb448a88370d86141c33681c322b6145449f4175814a0b7c137846709e6058c31b917d1a3617540a68b1f080e25d40ba8b11136627fc4d5866d14bd05d623384f302c618dc8be8d1b163e05d44da866d0c7614143e88e9d20c612ac59690a682eb119c27981630c6e45f468d85d5029a101c28384df0956429c246811f074a108c33687ed0dda1d9c0ba85470855137e31b917d0baa119c2038bef0847280404b8423023e124c1d2842f13b61d9430987d288471c340bc426f814a2c7c16f863704de3bec1df917b08ce13cc0a6842313662a0c58389ff13562c345238d090ac20af44e386ea884745ec21184df1e7a26b226fd17b08ce13cc0a68919023e429c59e84930956112c81083a50d2a18e46358a8088473cf4582426f85be029426f85d512b60ca42338f43163e18dc049856d0c3e12ac25a90a7091a01541c984150182399c211823d04de09b40fa829d133629a431c89768c3f024c2b6861f136a19b431d89788c3f024c2b6850717de25722b6c4670c6e2c244d388ad0cda18ec286889b0c3e418c1d28a3d0956027415f90a7160a01542b644df814a0b7c58f846709e60534203897509be2c444d98a8313fe26ac3368b5489bf101c05282df08ce2c7c279814d12ea137c25584b5214e047c4cd89198a0e1c3441b8179012e277a386c6eb0dde3a7433986170595137e20380a505be119c58f84f3029a25d426f839322ca105406081e10e1a26d44c0863b12d91c3623384f3029a141c38689df150a025c336891918de31c42a28c3e8e1b141c5f7906f1a12280226fc493091a047c26f866d0e1a18ec283896d123125d658489a713ee19b44ba496d92da26d433689798a0a418a4b6c6610fb61ba428390631a1219b450048378a0e30ca3eec4b5097e2a62386ce0b1365137e5428b11136a070c283906f02e90b7e05287dd05be135e2628554885b118426f42df85be02943ee8f2308320e7c1c9848d098e0e842d586a719d6101c2168e1d0a0a13fc5788adb15a62a7a216c5630cde38244fd842d0c3a0af47b78e4a885b382458942df8fba029431b90250fba16ac052846709e61f7458f8dcb082a16c431b8a590baa19e420382df1ffa158c2338b1f0cde10b426b85050e1a3d54465470d8cde25f43f58bf31c260aec15e8e330462176418e90c51455135e5b98997134a2b4c4c2442d89ae1f443d289c70af6)) (q (ReplayFast.packedGroup 6 0x18047c149b383c63d0a4c2c1610656261453d89d6930b058431a832b130a119c8998c3f15a6193c08f8e2f0576334c165498599de158c3378e23085605841958a5116be0aec1638cd115a63d0c190811f037e0ccc16587290e561d1c1b18a5d1412299c326900e913713ec59c468186562612215c89b136627ac215852f0a0a1a024d7c2bd0f8a116c4e346818cda3ff43e88e9d0d0228044d78fc3145926be33687eb0f0e1efc3fe832b1e9a38a44d7814d13fa08c430d897511e51a0619589850cda1f4474e8ffd1d0a19b43e987110f4e1efc3fe86450a2a1a040ba820521ea363c21085b7049e23ba500cfc3146927be15e89749367226c7fe842b13d625dc70487d113de25744d98675146127be33a8a388f8b0af432687c493d710ac4ebc32b02c230fc318846713933d4c4c3475d8eba1ea24ced0d3028e00bc1638986913710ac71b899d09f625dc195889b13ae144c4c287bf0ce61fac3fe871f0f0e2d844f78a2d057e29b411889c914ca27aa4f7c4fb0fd61e1c3df87fd06561a14714833313fa25f42b085ab1485275e27d89770fd61e1c4eb8a01190227ba4ebc4fb12ee1fac3c386730e661c7c5028aed1e9a3f0c0a68a49057e0c8c4eb823114cb0a841264a0589f638724fec4fb0fd61e1c3df87fd0c8a1a147a689fd09b1226e4bb889b09f60cac4c287bf0ce61fac53487fd0e661e1c3428f4d066605345f1831e93fb0ccc0a682bb063d26762158e3712ee267450285050f7e1ff475089fd11fe25f41998685127128167048e1d160126764bb850514ee29cc532899d0ac619143df87d31cda1ff43d38333195e210c4be8a71136a16bc5024a6d8a2613ec18e832306660534736860f0f9126be7a689af0d09226e5368a7711362a127bbc3a50af53dbe3d190f49ecf13ec8ab44178a06105a7aacb611d673acc7e14ea18a26145449c499d8a262672569c32b031a2b4c06781af1d4116ee2b185ba92f725ec1274e37885633be6778c3e9c5f445c4c340a5814a13d261fc1610656420c27b8993187d190e3218e6c9a4b1c7c3d54cef88ce38ba669d1452275334616283151ea9318e10a858a973f2e7c7a64be59d5611446174a518656334c4c34a4d889214c2508cd3521e910ae1958e370a0a10aa482d147059110ae2d8842b124a2414309861707563342482ce230fa23a747e18904885719bc21583ab19dd26d61d590f492930584894442b8b62252421585630cde388c3e88e9d142205843e8832b136a119c58f84f70a56105401989870576271a508cfc3142126d64da8a8a940b29445268a0508ce2f92215c66f085619bc3f58787081238a448e442b8fda1d9c22a83ab081210aa4a4c5b108e626d4631894918d3140c7c04c638a0619c422f83af1676318c88f47b982c230ca271c4090ce21fac5f98cb709c51dee20483af071e31a43bd814d0f7234941914d5b8c9e43aa637c3af18dd26d619581611c5e3d4c84184f7130e14ac29682c7082a356c569489b88c226d2238c3af113507f64c38323005e00cc23881fc89c71e1c3d984e29eab3aac14a82449ea7007c0178eb68f1b42a43c64f43831a063c79cc04d02653a46748891a9d933b244904f378c7e416a799c5d70a1e3e0a78ac117028d3b9e2248f229db73bac3a94ec9895e24ea748c4b3125512e625c90911d213b1e20a80211d6f04cc6ea4e859f86289a717c161065638ba71dcdd500a20642271c4091c76138c30c850f0b72175c7c14e7f85c60c72732cc3f09ed398672680bd035e402a726c32321860c7a724c643152d334e00f802f19a538e6017803308e138de53d8161150138be318846f130e007c6694e2386a225f270dc0c10a6d29ee1a38a7a9c1b19b43378b109c17112420a47e18a1e2dd23d8c7e10f62162a703cb0b1352392a6f0c2bf063e0ccc7038eb49baf25dc8768dd69a730cac69c4d0986563422674c50919d11d963b2877a9baf2fbc51c4d39923205640ae8d389bab06347bb81909b97117c71d4dc7803e00cc1db4d39a196132c32b89969a1324640ac8d089a3719c43378af29a130d4477d91951a0f17c42984ce98a0a13fc5604a8d8a0a2a324bbc66f12ed2a8e555873315460b22673c45f2241336e28184fd15e9334e0998c3299230a841b049938186264a637c45d223d207600b881c98d313f46744c2596260c7225fcc69184a12fc49a4c6998de3e6c6344c7189f62b1a637cabb159a12dc5464c6b811e00ac4c3470399c636ac5ef8dd11bc20a0c16b80e30e0531a655684af15c931760a282f29503193c1a389f71d56114429880c315013146791844908963e0a61fc4490a6d30ce1958ad3063e06bc0c64ba5863e0c840488b129713023c0488320897f12d425f891c96e7187415e8ac296bf02e406181e322552d561958b13006a2cb60ae898694b30cac48c815d0656246452c815902892c4e16282c700692c3e047808d032129ee190831f012218ac53d4b0d8a0a029a582cedb13ed2bf61a3837a95d33d3447f4ad3831a064407781e295a319c43378afe958728dc51789b5148d2aae3f2906c9547185c308906295230a241224a81836e264a53dc3471d420c84531c2950d21297e31f86411451296615f83510cae27fe54882fc93f7034c298453d863a14f431949f7868e1a4a4f1c66f146626044efc7eb136f1e1c71d49858812) (ReplayFast.packedGroup 6 0xc7c19183330462186461d872d159d186630c863b0f69186653f8ae70c7e1faa09cc7811c66118428c84a91d6a04e48e940a58656186405284fb0c9a144c31d86710ff1193634086190c9a12d405284fb0ce22ce45768a5914591a0605286810fc11fe673687d10fda0ccc74e878f063e0b240a6861d09c11f8632680a509f619c43f084ab0fa23a743d282cf21ea047c4ea465d89f62fba326c0a50c3213ec551460b8c761fe220bc64d0aed029620b861914ce02944e3860b0c76197487b8e048cbb19748658b33099605644cb8659139a2be42b08e431d99197633e85051bad182e05289c70c32226c30c80a5138e182c580884315c1182e30c8417014a271c69c897f0cba262451a40a58c321f84052897313ba182c5f749dd92e6273631d865c814b18643f0832b02c20c7c199850501491ed633087db0fb21ed471990591d96101c28784f4882f105c30c82df8c760b7a4b9c4b509762ae23f5d0f912e6380a052c1610c7639b428780a4882f1f844e384170c3229644bb8ae1096a18fc704906288eb45743ec44178c3227344ee867d0c3227b433687eb0a06105c25a847493db0cac0b08e4d132602924eec7e10c3227364e385050fd526161d28975a3ae43d23f5caa3096a38144c28a268fbf1f443e4c7a51d3a0b3c164811f0c363ddc2494675857a280230cc9cd09f619c43e781fd06561f443f587870cea144c53682310fbe05343e4845b0c32330a3efc6710f7e1ff4195831f0666374c75a89ed0c2225d233ac1fd139a19d43ef814d03fa13ec33884d50fd61e1c7a68d0915dd27561d284948fbf0cac48c895e8ceb27340fe8675029a275233ac4fb0ce213543e886750fbd27564e6832b064608c427d867109aa07f43e88e9d13aa3f0c4ee49d586562dcc4ba49c782c2271a4e6c1fd139a05844a549cd8f9e07f44a589c786560c7c31b8467163e30fc3458e2e935f12d479b497f8c7e1904513489b896a24e229fc14514d625fc19989fe882f13ec20b853f14b51f863e781070fc2140c4d747e195ae141470e47cf913614240fe87cf160e3e0444d47cf8f9e07f447a47cf9136041c3e781fd0576140c70691608f9f273444d850303fa041c706832b0fc2257c6348aff0a261efc3f587fd0f0e339c0a68b33063e291c19987ce8fc3140c706832b02c22ccc18f8323066608c44ea87e1138e291a3f0c32b02c20c8c118831f0666140c3df897517e61ff430884070fc23ad24eac9ef149527360fe81071c1a226c28187eb0f0e19cc39987bf0ffa275419589cd16222bfc7e1851319ce291c0a68de093ab07f4083889b0a063834195816113e20c7c4ea833314061efc3fe868513d927c60838631187d27560fe81071c1a226c28186730e3e05841958323046227345418a6513a92736634889a8e2f1c5c3a349c782c2191c15e832b12ea39b4118850f16ad226e0fe8acd0a0a387456a4479859e11e4551464d8f4e2e6a2b6c641166d11de1648733155511d650c889b15710b3651f89eb1e25041e2b681fd0656271c08382cd08ee19bc23a864c88ef2b8c51e84b11f6911d652f846388c611d423b8c5e8c9b1f4483a8e9d1f8628a2083c1fd06562c1c5728107147e0b3648c81611a11041e22e85630cde0af432682cd020d271e5658acd1576210e2b1863f1c8915b62b68503108626be25d8aa2908715b442181fd1a12140c56887d11d3a36c422f8fc31585210e2b6850303fa0cac0b089191086291c57582bd095a11741648731075e4542421c56d0a0619bc3e887a5108615b60fe856d138e34244d784fb082e2ae432084b51311271e1958161123214144d7caa3096a2af450c89858cde2ce22b6c32b157e2b543378985123215b45114985829a05847b38ac692a308c4126465d8cba390489d47df948e28bc5cf8a368e5344b4240447b8be63a6c4d080d488573dd43d041fd885625444c285630cde10ac19581fd1ffa2a044e6847b0fbe28a432382bd09fe1f447238f7108b6271c55d469d8a32392a23dc5630cde2b6c5198645057a26bc67482c90e5e1ca43d3869d21ea116c1d28a39098e1232166c5630cde117434e87a10e5243d423d82cc935f0af43e88e47135e117456049cd940a2bda4c8c991159d25fe32284610a323cc475a41fd930a10ac19581fd12fe0afc4be8333148613fc4c2842b03fa25fc4be8333148227c42d889cd14720a8487a8cb906c1290e272866f0fd61f4c71987b30f4e269c5218dd321ea0eac2d88a94948716ac57844e58cde2bdc5738e0908c21fac204878709c929066a08a50930313fc537497f885626140fe8a41130213fc33787eb16721e1c514840912fd26063378a430b622602537c3371ba529065208af694cf0cac0178b2c89cb139465b8bf294a329fc5378dd314cd29062b1866f140b29045028ae694872ce451949e3865639820fec1fd130a0534711842b0b62278c4c0c9811f861cbc3d390f509fe28e61d58a9e93c719bc3e88e9d1f860b2430e89e2940b0af42308a018c9a3ef47e149fd985e2f9429849eb8c9a0af47de41fd8c6a2614337832b03fa19ec4fe82bb19a20c845af8ad306660d5408f82cb1d621cac3a38d4106c606fc4f5900a93fb18d4711832b0c9e38bc619848721d507f64c281fc9367024c7be41fd8c6a0cac33d864f03fa33441908355058e26cc4f5c0c10a62))) (q (q (ReplayFast.packedGroup 6 0x256c020852711463c8c30c404182d245ec26f868f04520234301804086a7041c31b80a5098a296418284c311020cac4ce867b18d60d4c18e84cb210a108c2a981930e26187c2498ebf0b71187e028902b077202fc4c745b98c521a443018478884702bc31b80a5065631ac84285271e46130c39c8fe7063a0c7c095848709160604211862707462d540f88d69188e10846b24353815e0cac6358107014a130c2628a59110216e41a9818d0ab20c6429388a31e461314182820512b618666a58d710b6e35a21a9c35309861a042a9907b0c521954344817508a63b6424945b98656029426184c511021ff41a986370cf604ac24385b90ab2149c34590f31c5e060430c40419a7e355c6238d4b1aca07a40208ba88c3301f430380f88b730d4c1958c6b014a1a040be855320f61954344898702ea114c01983d28a7f158c2dc44799766333c69f8d571ac62fa468b413994d229cc09c8a8488c7064c0278417832602841c7cfa50ab104e63228138858f29d454384ff0a7d099605281d706560994312862b071e19ea132c0a5226e075c19587fd068e0c741be82af048a2c840128ea8820f0b1c1328106858f0b1c15f8107082e1dec23c441789fe2a8a163c10708c6105c16389330c3214245f7461992da2a8a163cad712660b1c5f744e38a1e156223ccfb51435118e08380af09c61864231861f09fa2a8a231c4e3015e118c27e866f08f1118e551897f08c518662718107082e3ed451044e38cae0d443b14417820e158c20b44718cc6186c20b42cd86a24652163c4ff1589041e08382c705990e3e1a3837d0c061a42166c2bf0c620e3c706877b05990e3e052847715a20b36166838f15fe291c1d78618871f158c1c783af08e10e3e56f845d0f9d0b365688abf15aa288c56384610ce90b1e052832b0b620ed415f82c70cba0b340eb8f43040a05340b089c712ee1f1459084fd08be143c270878b0ef20ebc1c742cd8cba0aec3bd82cd09c627041d7838f215a1dfa271c65d059a1dec2718992859b1dec2d882bf0fd60b3455e8ad714c22604510465d814a0cac7e68843014a0cac7e682c70cba3d0c18b917e8cbb0afc31590eb06560b1c32e862b0aa61a046178019062e3ada3bdc2c70c6202941958161210613dc2908ec68d03154c26f465d803604cc58746199f8644b41c744e389fa186223bc523210511c6508838e820f138c2388e0d0656041c499889b0cba11dc706877b0d01041e706832b157e2b64499889b020e2b1a499c32b02c22722238c0a508e2075c7fe8991029a05844bb820513360ed44e387c509fa117c49983af12ba0e3c3ba878709c2146449f493386561dea3e2c9330f8a28643f08a888f8b11844e6851909fe11843e249cd8cea28923e2c4e10f8a1e2a4e3c7eb075e35943348d80933713242ae4471865626440b08977133627044e384fd08e1271e56b864d157927064bb8add13822b124cdc99102c225dc0a6899309fe19cc27287331aa1264e4c98b3b1571264e4bb899b1326270622e89b5875e142488f4993814a279452d899312fa27042d8833305422a2c1b083ab1ede1d1a4c9ca1b0fd6264c7aa499b95920ebc284845d13d1264e2878c6c93230cac4e44989865605644c949739a4a09424b6cb0109fa2b5a41cc6451da9138e05784e31072226e27f8509158d20e605788389087075c1a3837d0c063aaa41cc4ff0a1216c471187ea8ceb158c33a47fd86560d540ac831e8f8b158c3d287c5136a28323fcc3ab0af91fae5628a1b15161f8615e87df875625d23eec3530be61a423e7ca3713d636c2320c5270d29138e32084e308ee19c419586810ac61f443bd84770ce22afc3e284e512da288a340ce9715a9138e7118671065619cc39984e319da3f0c5104641815e19045688ac70cbb31bc56f4641815e388c70e8add158a28d47e183af0e621df4747452ba0f6157226fd0810d1d11de22f8d28884714f434841fd86a6298c18e40af814a148c5ba80af0c45041e28c8680814b07f405282bb057e041c2118b07147a0b2439987e51e5d041e052863103fa108c08384770956123c246812b12b61f741d8883510722c4a23bc1070846029415f84df0a5611dc27d861f9f6a28d223bc0a509be0aec23b452b857e0aec3188161210613dc2248b3d023e452c31f86411459137e0838423014a18c40fe84df1c1a275c29544df884607f405281070c62137c568852b95fe13ec3ef44df83fa041c05282bf058a18c41958161210613dc53d852b167a04ac282830504162d2c3ef41078846029415f81070f9e137c25d8a210c3e2b5a26fc0a5057e1f3c211810709be1f843f589771672292432e8a348fd727c405247e18a06262451047b59d360e0230cc2bb0cde4582211c0a5059b0aec79f40a5814a0b3430c89c715e6346c1958ae308462964584864d8a3213fc34044e58cde13fc4ef41ff83fe15da166c2cd1ae618644e380a5065613941668563014a296432642cd814a07f430c89c715ea158c3378ae508c20b3452c8e068f1f1ff4396c7a322751a0623087ed1ba61e3c199899b09c1186605286190f9e041c16f8b088c9b297c72246198ac61f3c61d8619020e02944c88e1c8c3318643e780a502c22ccc52f90f68c33029408387cf0c3235cc3378acf132211e63e88e9d0f4a11e230cc1070ac61f3c052832b02c2) (ReplayFast.packedGroup 6 0x149c810498f86f22606147910092ff07641be497d8a4615622a5c32715f9140e0e185070a9512e628184b8823b18a4315811c92ef03b4050496d94a6176452a495d8dbe1ab249fc32f03ae064a499c45f090122d62848a8c82532c4c09447cf9af21f3c6cc4129825200d2454c0bf1961226e195867a9103179c2e54843811e0244191482b8a12141456647fd8e921822173c50505cd1fae6ed8deb0cfe37b23a3c0930e8d1f860de831e8fbf357c62982491aa51f3e33f8d968f8b0cac85047b7809201f2062c0b9018a0ae23c7c53709e91d2606987488ef7012c03e4763819e3bd23a4c0c105711d1e1c980348e8717843a287428e5b04f4005879e8d3b03f409e468b873e104a340c2f91e420bd233ac9a915be145457a46638542274232ecbdf1ba208ac6d5464d852e088a30fc29b0bfd055e0ab818d035a047230cc4a1221918465bd8ba682bb11bc0af815d0c07382c27b415d89e213cc20a815f1ccd056e0ad84f2825304a40ae8c328b7b196423c86328b7300ec038457b976646e469f452b85f2139608b863289bf18ec84583331c6911e61608478897b02fc06085fe88f30b0c01a44778532088a151c05f054511c645a88a90a222282231cea1128a146449d445398063a4220bc94d074714444a1435380aa04ca1a2c2c305e90b7e7598d42858f07a45e742c58136063a157c343068909962e98e7483e311b420a4107820e24d20e7c4bd1255041e49384af12810106052832b020e18dc02081d70cf607c40e783410c0e0df20e7c265014a075c23b84c305be073c5248ab504170eac15e8b8d0591073e2b18fb51462073c50b41f1814a041c195804103ae09940f882bf21962ccc1a08ffd08c608c40ac837d053a0abc122855d003e105c24388f50f921c6412641f18082029408381d70aba099405284c3098a07c415d895b0fbe249a0f8c46312b607c410589270fbe187415e869d145d082e52587e1156d07c651b87e1154901062388040839f18fc4d89170815f13fc3e84041820e02bc02086310c560b1415f848f025643ac10583051ad904e60b084f68083010408380a508c6299c19580af08ee06fc0e781390746158c0f88353091e125426f8629074a05343b1857b06661eac3a58363058d0d4e195818502fa3a244c38c53006610646c8841f1b1907c6052846308ee073c2298305091e12546b6846900ae10641dc820b165607c429c84510b7104e602080af020e18dc2318477037e0cac33d8479091e125426f862908d20e9433590eb083218044be820506660c6417183530afa1e843d5874b06c604e223cc5ab0c6e0294231847714ce0cac33d845302fa3d74329897d1d12261c7a285b10cd60b8c01986010c0e10641e98d471b3236346c88d0319aa2ef46af8d8904ee16140cf869e88ef15740524463814a0cac2338161130e00cc23144538656073c0be8e4c871f3d1420240af8082041c052832b098a02bc15f838f09be05340b083a30ac6114c18e8763046218a432c84930f920e943db87ff12ea16f430e8479134e102457d445b89fe252a229c107014a02bc15f838f09be0ccc1958041098a05841d18159029a114c0c984170ab20144287849308b611e42728adf0c8a11da23cc4e51605114e19580a5015e0afc083838f09be05642628333008205841d1814d14ce06fc22984930f920e943a489750c220d8c5358a75150e146423b4453866618a415f83a3058e0d8c3968746871f0cac02080a5020e131405782bf071e05841d1811f08a511de3c78eb488a7334c167438f890e0cac15f8c6b014a18dc33d84c509860c7c4c383231c5e0d3c1a68025006608c4415846307461064229838f2015114e2a9907b08a6175c2dd87c90f6d118e58f90c109ed02be05782bb020e02942628f3f12b502be08380a5098a0c14195899d0082130c23b84df02b205841d180af063a132c2958193082e118c389801f152211e2295c32b0082029408384c508ee137c0b083a3029a06fc295913b1e7e31543d0861d136d02be0b08159060a0c641ad80d305363c8c057452ba2763cfc3d582bd0e960d8c5054477820e029426280410656047c23b831f02c20b3c39787a722760e8a23bc107014a1314182832b0c6e19ec02089e302b2058418c835b01a60a6c79180af0745108e05f80bd06b50e8e7068aff1622193457540af840a1862020c107014a0cac02080af084618c431582c5091e1f7412283a30641108e052832b015e0c7c21186290746123a211c32b063a31ac05287dd0d26091429380250a5502be05283511ab602bc318831508ee155429388a31e4616e2057c0a50c6e02bc24783a3014a0cac717868b0aa902be21180a506a202bc6ad84690912155420c88a309be0c642dcc3051c0237e46e285b712b5137e1958987003e3752211c0a506a2123424a862921d60c141d1832b1d1235b21d1c17d0ab90d4e6a98d8d0b6e366218bc5550aba149c83d4041814a041c31b832b0cf6130c2628a59133a220418283530c6218ac16284770fba091402087390d261a4419082291fce149c2a98603011e3c8c18b81930e263af423c43178c5e18c4095848b07462c4a020c3530c56029408384c3098a2204195831700822c3c340818c80830d4c16280a50c561f74122863108ee041c31b84c514b20c142618881065619ec095848b0416)) (q (ReplayFast.packedGroup 6 0xe7c274841a85f30bd417c81b90a56051250dcbbb07ca361a508c01f1f9d282e2d581ff12a5281607981dc930311444c0497788a2112482147e1836e1f82015c0330056009400f832b184915d631b867a88bf01144bb442b89fa117c2b183af0aea102421549ff80aa12324eec461226922062b48880935f27fc4d789dc9407043408884f29403179c82149ff82e22772429c44310a527c68e2916693df27bc0b7816b187127be616817119ed277e4ef8c1893d3008403d49e598f205b464149df990a05b463d49dd986e05ac61549af82de33d24d6c22704460bac7674099807202624d2c1050279265e0fa904a92f30cbc0c7438d88920e324b1c4d512bb11248cb48a183ee3e6244cc4d502cd21b61cb83b890d709e477b4869877200c40964867871210ec1e44851807201c2424c09711e920de892872e906b00c400e83b8904f06ec0a4481b81d23f62406c96f12c608544d2480983ee0a4411045838b06089c08b80cf0295201607981e28fc7111c1cc83d68fb7003c00a8eba8f3b243c0e188c48f370e4c705465f888a1792306c52309e509be14c822683ff09bc30681fe84df09bc32f478981c6473403946e98c5a13cc27b83a11c151b2e22484128d8338b42464661997617ac2e4465b865a3db231dc0570e8d18e60c081668c17016c36045839d9e08922a8c59d1f89153e01d80ff02d603842a4c15112ba01c22a1c4412345140e21a849b234513ee079855c893f10ec1c483c688eb03fc0cb815088e3150c0ce8b988717044c5b5438780761b2a16ac1a71f9507ae2f485ca802f20948df81eb05aa005a1b3c11f23850b5625a883a802f005c41d8e1503d907162ea8e748213038c03940278b6221ba00bc01716ee205a00bc02706ce0b5423a80170cb6032403380230616265c1834017895607ac0f687d91c6603340648537070e12ac08481eb019a032429b80670046005c4cb886c802f07b43ec8e33002e01a403380650a2a1a146fa8dad0666277c179886b0b5a219a084c1eb03da1f6431f80cd019214dc034806700ca016423884fb10d22024436886516b60e2c3058ce51bea36b40e2828708860ce424f89df02123eba27dc1eb03da1f6471983879082019c28a83870d09137e2b489cc88eb0d9c16a88a10c7619b40f584ab12f111c6033806523d10d9e1b380cd019214dc0f5806900ce0194420866d05aa18ec4f8908b0fb238cc41285150d0a38946e08cf118e627bc141849f13be03f40d2813b02123f4a1b3c84100460064099836710490e1e4ee8dac86cf0d9c23880cd019214dc16a802300323f1c0118019025a19140f584b500ce37040328cf100d2389424f8475173a0e1c0708199104e12d4322860b0506140a1c3c64503d612d40338dc100ca33c40348e25093e11d406480bb1a7a078c0be835d1a26067c082838702a21b94305874105060cea1c3c4b50c8a13ec3cd4367819a032429b846700460064841812c804f46fc01389e910750796315862902c2420c1959060804f0b541c3881b09be07ac4f284df0c52143c01381eb0386420c406402789be07ac1c385050c7207ac33087e50e960d9c3f1879d0aa203ac02c836304f206a421b86290a1e1f6c37485490f3e1aac279814d09e2005c0668063004e10542c181e50a9e417441b803f00e22c6483145838c52143c841454f8666143c7d888510a2a21222a4d05f1009140e33087e30f3a1f643c087db0f1213ec23089af1c5215242548087086626b20e2c7e50e961f8c3ce81c50a9e03ac1b3446581fa119425444df89be19f40f583870c7218a406680c91036198430587e3066e1e7440b85030cb2203441788250a6e20d4841882689bf209426f86571081137e26f863903d60e1c33087e30f3a18ac40d88170a060af4406914b023e1ee22b6c16106560c7a26fc3870192196c06685311082195432b830500d2019c0328b5b19ca37d46d6849f105e205c2c1856c870f226442089f109be0e1c0f582d5104a18ac4ff8826906b18e4313866107161f6c2eb85d90f1220d471485d1080e17224ffc60b135e0ccc0a6918493e30b544f4c9e903d5137e0f582d513d2226426f884093df019c0328dc105ae33c24f5c5c50829137e06680c9113214dc31484f1070e0b54310862b004e137c193831d082a16fc8be489985aa226431c86550cae19843ed87a31f6a432443548998caa07ac25a89eb113122ae302837c870f07ac16a8387115527b60919142900b420c40249eb8c723caa1c3c38713d312d441243878cae195431c86290cc21f6c3958387102e0064011812d105e450c8c18493074a02721c3c50f065e0e1c4f2c8250a22209a1c3c6210c520e1c27848ab915607aa4f1c45d094d277e2c2838a88eb182c16b847503d9277603282d719c9275e07081c711273c9c038447183d611c428a8513112522ae4208515104921a6434851510d921fe03480671b4a12846d641eb83d621fc79e88aa90ff005c2d6887e93ab0ca483549cd8ba641c24e4c5a508ed271e21a8bcc867f068419f48818ba2220226cc67109b127061438ef0936f017478449b1833641024d4c05d240d1f9e1f4803d00e10ac65e683e31cde1f9c009800520750aae15882ab01a9269e1a3837d056229ea2fec6550bfa1a424cec50919291ed674d87b50cf218224cdc055076d264e2f8907e9323) (q (ReplayFast.packedGroup 6 0x30546038c2118120a0c04380e9027e2d941f18b06827f04fc5e64b7b87b63fc209fcc1d016230140d98c07010e065403b8c0d00be06b460480e90372305414181bb18420f6458340b1983a10d403b8c0d032a04fc60480e90162128461081bd036e2d6e60a8c0721be0a0c16b8b9c8fef1fdc5b240b1983a04fc604843501d20ac45b280b1183e1fde05e91b0827f307421a8077181a2b3c0d581b1035e2d946038c21182a039425087f68163307421a8077181a126c0588c09159e06ac0d78b65180e305407287f6816330740748b5b00ee303409f80b116f52ea62208ba918312f3605e807e9753111421e8c2318360e642b34b9f9dde01d25cdd04f182d2e3603b8c0d00be06547708087180e06cc0da8a8918292dee16b8c1496af039c0718afb98122b3c5b240b1832a06e40da81bd180a437c0588c2083ef06e40da8b7b180901de03b80cf16ae304a03bc07703ed27065608c1480ef2f341688b9f1846301405e80cf00ee30645cd857f0446007c0198afb00f501de067807703f3167411141f7980a2e3460481af182a06c461081ab180e033c0fb822304422ea42bf82d118463c0436c8795138107de60481af035607e40fb8324973f2e7c5d443a7874e01ea5e6c0bd019e46ba5cdc0bd1ca2305c1688acf18123074221838501d20f6c5cd83c9182a1d5c0da81bd1cde437c16a8c2095f72b3c60484031ca22bec60f8c171832307409f8e710a052f2e8898c0a9753033c7cc4b5785d22d5a5d3c43918390f2e25083ca973f07bc6054b8d971a302a5cdc195050e110c5cd84a1184206dc60390df173b021c4db4b9b935231240448b99801e303c1e6857f22392e365b280e1019e07bc8ce9113183215fc2cb8c23088640f486c8c1696f73c046034b7385a208825b0ce5716c92d6e53487730db52d5e110802f028d2d5607b8fa8966f09dc596c60518212c962bf8c1d0522303c044828b18220a64611805d04e6034c06780eb08721b1c35f87450dbe177c2f185b70cfa19fc60d8c210a7213542768c0721be05520a0c1a500ba0b5c0068f1b1e4a1bfc008821e801b002c006814096330a5c606877118152c46796874105a24112177c199033630141778c1489cb04542724b0f98361f8c60c4b0986d6228a56dc4a115b52c1e21b8e4e960306f434685c509ee14e257ecc131e0a302a396c76d0ed61b543964afb87f6167486a83d095f3018c07a80d495ef066c13c879e95e7022413f8f1a95e310cc21c8c191836308c2ca87e295db0e5486b4ae782260512570cae715c23042575c60518452b9e81a90f095c32b840cc819715cb3014571cb63180d2b864508061011610cc074879f0ed62b840748a69183d2b8677290f0914309cc13a827704f6303c60688a118452b761ed8c1700960f6403e4adb8296301256cc439184501de03b80c107f600cc1e74ad7879e030403d4ad58632303a569cfa1181512760d7849c959f03cc72b804918152b2e1bb8c12959303940394ac581d61162561c3e307c20f6c5b28c1f00f2305a3e0c2950896171420a8033077e091228bc771181a07bc075874d0ed61f043aa8795088601841f184590a2e15fc88e9113181e0a5c88a8c15034a301411286a385d2304a28bc3e308861f5c7bf83cb0d46306c28b84a318410e7e224839e95830b8c6094abf87ea020255ec08917952aee6078ab78632301a541cc0b183a1dc61428585088603ac55a8b651e523e8c60f8c0914d20f843b687710eaa1e541e483cb0bbe0e0c1c4849715052ad6075828504560f8c4294aab886a30724c3c5b50bbd1c8613b805f1d763cb439081e703d21e541238c0f0bbe0c3418c85b5062a261a552c5df0b6a1052548cc0901f2066c65f8c14951b000c0068eec9517397c60d4a899f0a3012251c43509461f043aa83c907060e145448c168947065413d80eb086a177c2f185b50cfa2a2c1e487550eda116429d8e0b094600c460381a1033e305460282ef02952a2e1c18e0a951325742748bd318151a8e007827b01d610d403086c70ee61a8c22c4a87a23a303a351c50507120e1459286a2950b0d7c60a4a838b6a306c7058c208b2706540a4458d8b261632540c3f30acd29fe53f8bed07c6385a53fc3db07be2fea4d7c9af18ed29de67e893694e743c465a4a6f94da33042108c1c94db1094535c41d1835272622789c90b4a00cc1eb413f8332126c09f4a69886a151c1f0845894cf10e452f4a63809a04d2530c8d9024622ea52fc0e52025296e22783d694b33c344d48a5580260f1a46ac62f0b86161a29ac8df11aa070c45d40c38a6a030c06a49f18c8a392244bc0f50101222e07a807e910b015425dc10b026512d625a84b10976225a25ac885096a222a3c7c4c30ab9031e4f88b608187031c0618093011e1e3a421c3271085294e2838f4e94a344f463a4a4b986a33cc0b78c7e89c3118427047cd83861f324efccf913bd29260b681c8948f1d541e44a438122023c520c327064128fe0788f028f7f141c3df4a3d91f6048c45e4a398f4642d45b44a3589da3972392c725055128ce30d82c8945f05845994a2d9f2a127a514c23f2195288e2b08f78944303943f34463918a048c495441788c6105c4aa4207847e090c103498f8c96318a2a5c34717ca30bc75583270a9514f618d88470a79152e4c7854a8a5718dc198867a873f) (ReplayFast.packedGroup 6 0x1a7c172836b0dc61e5460d842302aa19f426a85e50b6a106a16cc5a7181a09141038c15022e0454591858d05b2303c20685ff0c0a17146088c1d183608ac5b28acf15c23022206c115022e1634018802f0d122a4481342d98062044c08a8117048a00a4011807701aa2c8c2d38c0d0b1a1f5406b8207182a017c6038087016a03ec11882d30c660b643468c21034602dc3718b9718360cfe2e0841485b301dc2c382e518250b4e34482f10b0d0b1e05b86e3172d091621f8207182a091460982e50b25091621885a7181a017c0898c07010e02d405b8f2d0dc61e541228c23058e111c2248c190b0a261c0ba42c78226301c04380b50862169c606805f016e1b8c1228c231e361d5406080fb003a306c5cb8c21089a306460e858507123dfc1e48b6507b201ea122c0fb058d081e0898c0701f6081c32f86e3048a0b1e228844b13823082122c207022e0454591858d0cbe1b8c103843f0226301c0d085a7181a03ec01887d5160e091460d8b01198a13540aa42458062081c5838a5b183210fc0898c07010e02d40d085a7181a017c08a81170faa1b1c3af865f0e7e1b8c19980fb005e2c8c1c482c7048a17fc607867d0d0e0cfc319815505b20b4c2af84d8858f017c03b8b230b6a103426a8b0f0c66170c1634b0f8d0e14e2583c207087e044c60385a7181a00c43ea865f0dc603ec61089c1180e1054580c05f0b6a1714163c2c7181d2bee52d8c188fab296c351caab1831197e103843f0226301c0d085a7181a017c0438117022a02d459180b7183a10d42198c191836167c3f14569886e3072103c207087f07dc60e4207984615a40898c07010e02d40d085a7181a017c21f8f2d0f2a3ba401882071842197c2c28c190fc60f4c60d83f321de307232fc67f0666169c6068115022602d401780770cbe16d41228c0f202a2112103c43f00621d3c60c88270b4e30342c2805f0226301c04380b503423cb47748333003a00bc1688845181e46ac1038c0a887f110c21f8b0e8ad301dc2b48659029115a60898333022e04540178b230c6615a41928245a34e09122d3c6a30fa916862d085a70c652bc603b814895cb00bc11147d5805e088205ac0b504e600bc3ea822093832e5c60d47d5816a1f54611828713812b761f18add16c91f5605a8273005e3e6213ed1a709960c9205ac273004600a40178077181a09dc13e8c11181e1f5405a8f8d048902d6606827d181e0a0c60a83190faa0a146118077016a2b8e6108acb8d1a2c042378538816b303413e8c0f050a308c2e28c1b0b6a0a0c60a8319180e09dc6088077005209cc3ea8af916ca008c5c58c09016a03ec01884db172e1b8437386af0ebe103400483891832159c1ec81b48fab30341428c230896306c2278c1907121144610802304fa303c13b8c110506305405a80fb006200740148b1306320c3460384db172e1b9c3af840d0b6a1f546054a918d12170c3194a87834e068c5724a8580b610dc0fb8f1b0d5e1f9a536c1451809291e01987e307a6291c60d4a67833a2c1a523c3f321e127262db8c0e93530d6c33e85e290c3069402e81f710c226a435586af0ea21b4409d800b0026215c61189c9183210d43eb8af30afe2a1a4d4c1f716461f9c60b839500e20f641f18c190b3a0f4a430c1a500ba07dc0018009000a04ec60586db0daa446c3ad857f0fae30642d28c2310af10e41438f1a8fef069460281a115c50e9e03b8144821308ac0844271982e30641c2843500c2024c1ec81f700ee11243028c2304e230241d3806301ea2be47c48f8f051a30346078c150b0a066c5238af2874f18146118c19182e2d941d3857f0b0a303488d8c0a874f10d40fb903c84e301dc56780f7080a154c56581e2837307dc0dc8a69183106e61ec81b9170a30820dccc170a8e0fec0dc8b65184600f453341b98a8e06fc0fb844f00d20a741fd85951f8a2d9407c8c170fce1ac437b8a6d01262a4465f8a850395006e2278077051e2be400d8860836b038403841b387b63c620cac32904e104fe4d483c681633ca46054077827e2d9403b83d90162306406880bd074d04fe03b8c1d0162306406883ed07d22e6c60f40ad8fce305a03bcc1d00ee02c45784077983a065457d8c0900ee30540dc81b5037a301486f8c21015a307c24c813d166e1b6a056c8570fed01de60e81f7027e215c5b280ad15f6302403b8c0d00be065414181b3180a06ec5838c20836701dc606805f183a07dc056819505063c6c37f82d7043e00444db40ad983a07dc0588c1900ee3034068808b010e02b460d8c07073206cc0da81b7180a3054610814109320f3c1fc8c1e90af30740fb8077181a2cb404380030016301c0d981b5180a305442b9032966f1dcc5c24b2d80ee30345c68c23166e2e346118c1d03ee04fc03b8c0d032a1af41158b2c971b30740fb80b1183201dc606805f032a03441428f1b0d5e1f9c60b8b5b87223f5a57dcc1d03ee01dc6068195035a06ac0d78b5b18092bae5758c1083ef03940748afa827f15fc0588c19027e2d941fd80b1183203441ea413f83ee04fa10bd0f1183507de03b8c0d0506085c1098c15173e07da09fc57f01623064068813f1f8a305a09fcc1d00ee303402f8195007a1f9c5c686ab042a1b443cf80870016301c09d81b3180902c660e8077181a017c0ca80b1180a06e40d981bb035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30546088207021106e60558ae4823b006c35140ab805e02ac14b8ac1044102ae21f857f0b22165c055801b1832308c2218043029a0474602819f010e017405a80fb006200740118029005e2c8c3638f250eb6128424d8c21183e06e46088f3b0816307416185bd05ee2d9471686691efe134460d83fd04e106e62bf8c150b2e308c2c880ab00363064221814f803630640218c05010e067c07d80b51e4a126c60f84a11842017479687410d7e1b7c4d8833b029e30241ae81691f6d042600d8c1900863014043819f01f602d4792849b183e1284610805d1e5a1d0435f86df1ff23eec0b489b106ba3edc60440ab803630646118443008630140cf808700ba02d407d8031005e01dc16882d918222d5c11088090d7e3cb40698c0f0dbe1e540aa84d50b9e106c60d85b7172e17948148c20803706e45b280ab0afe006c0218c05016a00c40118029043a303416b8c15021202a40d38199033e30846048c07089a0c645c58c0f182207a4115821b1dfe1aac12241098086301400d821d181a304c16b8c1503722d9408480ab0afe0b4402e80b500620074011802900ee2c8c14982d318220dac60e835b03ee19f432a8b130b1e16543198c230236301c04386c485a706e45b28109015615fc05a803116ae08ac169844f079e0f6454686bc85a702d45ab8109015615fc0dc8b6504562af46078043180a006c16b8c1518461c840438ab685270a341498c11181e2d5c1158abc843b167405541b987f600c400e8ad6823303041e741098156307421c8595184502ae01880ab07ad02b620e918d183502ae0218c05016a03ec218844d088e308460d8c1d034e022c0fb8f0d183a07dc0218c0500ba10c42268c21034e02d42238c1b01161e7c355803109320f4c60f83f107f2305c3f38b648037006c2268c210086301421881a7183a07dc07d80b5088e306c04589b6803700c41e781191cde1ac400d8b65015630340568c11183a2d5c3f38551182d02b601782d305160b92055c01b16ca046473786b10db23ba41ec80b5021202b460880ab05a5006e08c86db0ee62b3c1fa83f91812307460f81b918220b4c00d8ad8815b0fcc0568c1c80e7087403941098456042410ec007043104661ec8043180a103460a843d015202cc0d38199033e0b4c6108c09180e3044567811902362d9419f8c0d0456307405a803100ee2c8c1eb857f0b3e087461187050ee61d1422c85e30a76480a19fc297067d10f60218c0501f604ea206c043180a03ec0d2813a85a7010c602805d016a00c4206828b051a0a246068c15181e069404482d3087e3c6a211c6d7108910360218c05016a03ec0188023005201dc59180d515f2035c07b8b651812066409d89b71cde021c00186b1180e01c408c811b07b239a219fc029004601dc06a8043180a00bc59181a70332067c6108c09180e411c08c85a104450b965d38c230b4a088a16cc28b005e2dca169c6ff1f7e2112163cf25040f0b44112405f8dca1d047b286e10dfe07a416b8b8704320a847dd40438062010c61182d915f6081c0218c230532303402f8295181e007405f828f182208e477182d115e108e61158b6080bf081c0218c230532303402f8113180e0a5460781e9051e30445ab82c701a6021c05a80fb00621bf437f8f170dbe3c6c11c8155087616d416942d98086308c08b811516461632021c20700863044089828d0512045419242d389aa106c60d40438086303460982e915e1010e10380bf003a010c1158a8316ca1fa460c424580ea0f641e74043974e017c5ab82c7040e044c6038087022e045405a80311e5a1c9c7748043182a09145b28acf17063022122c2c70226301c04380b5040e034c0188077048a30642c290151cf909161eb83cf0afe0f6435e404381a60a4c60781e90086091460c42c7840e034c05f8113180e045c08a8031004600a40d18197034230846048c15197e2b3c5c5829718462d946088c0d048a306455a8c1c848b2c8c1634207822e04540188b23048a081c60c82c79cd60f5a154cc1b0afe1f8a103c2a918460b64014802300ee091406a80d7040e30542d38c0d0226301c05a858508860b1c604819705c90b1e06b8acf21d22b0c4298b6485530b6403b8207182a169c6068113022e045405a8b23058e0cfc2da82a90c66170c46a8c0f05a207a477186fd1e2e08e2154c2c7048a2c8c03b8113022a045c1038c15067e103460d82d90052008c06a80d7180e02d407d82f105a60d6c1ae8e9b18220aa439186df172e2b8a206c5c10b8a0b4c319433f858e09141038c15022e04540188b230c3e15fc2cf8c19067e105460d433f85b200a40118077048a035406b8207182a169c6068113180e02d421d82e5032e302456790e915861a645b242e5810e39f41688f72858f00a40118077048a035406b8207182a169c606805f0226301c0438117022a02d407d803116461a2434686331842068c19f8c1b087a0b1a16cc029004601dc12280d501ae081c60a85a7181a017c0898c07010e045c08a80b500622c8c16c8c191cd20f641f983fb182e30745b2803d0456304c60882e506d62e2c2118c09032e06d454286ab18421e7c3468ad885b300a40118077048a035406b8207182a169c606805f0226301c04380b501f600c416c8c230b0a2a0c2218c1115f22e2c5b28c09183a065c60980b71e5a) (ReplayFast.packedGroup 6 0x308c2c28141182a0a346088b19183905560a7811b181a010c60280b501f60a6c14a8c15181e069416b8f96829f10fc00d8c190086301424d8c1f023630340068c2100be301c011802902aa06640d28c09182a2b3c2a9814f16ca308c0af8c1d156a3044880836f2335057e2a980bf01a63ecc72e834b02be07820aac11b181a006c60c8207182a0554146829b18222a0c611415582aa04240c38c2282ab010c602811b181a055460982d1040e305400d8c190936307c0068c2100ba02d403b8f1b0d8e1abc3a2820d043a06e46088b0906d626a461141b9845606e210ec11b181a017c60380b5157a2b52106c215078a01d40dc41558086301405a80fb02a9081e0218c050236303405a80fb05ae05560aa8c23021226da0dcc1b9181505560aa811b181a006c60c8043180a017405a8585030e3c6c3aa86ff1506087c60880150792302c60e83e31f422d920c3c01b1832046c60685850bae0034610805f180e00c4011802900ee02240458831181e306c22484ed083603547d385c71a65055608d8c0d001a308402f8c0700363064018807701a60554044808b181e306c14a84ed0836308c29c85c70b0a34cc418415582aa304405f811b181a010c602805d016a007478d86ff030e308c14a8c0f04723b8a0c3c01b150630620aac11b181a006c60c8043180a017405a828f0512308c607858501120834422411b823605540218c05052e30540d28b2482ab0034610811b0522303c14c8c23011202d41458c1116ae010c602805d052e30540d286c70ebe061c3cf86f101a601dc0aa8c0906be0694298853b0395061e02f8c070036306426a84ed0ff6306a0aac11b0522303c04480b5051630445ab8043180a017414b8c15034a1b1c3af82991846034c0068c2100be301c00d8c1902aa126c60f8553023a397460d84d50ff5055608d828b18222d5c0218c05052e30540d28291181e022405a80fb005e0b1a08dc05f180e046c018801d004600a40178b230442088c2c885bc829f11443468fb2823b112451a40f9889202ae2768412801b00bc0068c0d01560a5c5b980ab008630140d3801b1832128402f8c07016a03ec21f8f2501122b52055cc150036306407d8043180a02ac16a86db0eb61b540068c0d034e128402e80b5087e3c945798b988157003460682d1008630140d3802f044a2c94110400d8086301400682d701563052006c01b183203e46118585008630140d384a1016a03ec21f800d1e4902ae0558c110036306407c8c230b0a0474287807705a2304c1b5835b1f060c2208ec01b1832010c60280fb05120a346078c1505ae108c16a40f981f2042602f8c070062042207cc43f01f102ae0218c05034e006c60c84a1016a03ec5ab80ab16ca2b3c6048f0d0112303c02f8c07003630640218c0501f60c6460a82d705aa1cf482240ab96ae010c60281a700363064250805f180e02d4018822b0156161461180f9021302240458c0f1836112c2e28165083503e60218c05016a069c00d8c19094203ec78640aba0aa1f6c1e6405f803630640218c0500ba02d4043819f015630340a78c1101f22d5c2bf805f1842128422086c70eb60f2c1e683d9002a0e1475d8c1704561dec5b2405f8036306455581871846042460a868d0052053c608805f004601dc5ab811d01aa010c602819f010e017405a80fb0d7e1b7c0aa84d51f4d06e67948b648213053c60880ab181a010c60282d70211053e0c38c23015630340218c05033e021c00d8c19016a03ec21f8c1d086a304c30c89b718420b4416b8b09182904760c38c23008630140cf80870036306402e80b50862112c22886c71836308460e875b023903e60c38c23008630140cf80870036306402e80b518222d5c0a786c70eb603e422584511836308460e811d8712128456e83c681f330445ab8043180a067c05a808700ba053c36387970156303407c8c1305ae3054168805f030e308c0a68031003a008c014807703723084103811d003630640218c050942067c018867d0a3e135426d84131835081e00d8c190086301403b814d030e308c608805f01f20b440558c0d05ae305460981b918421284014802301aa2d5c0cf80b5010e01740a786c70f2e1afc36f80fb0062081c33e851f09aa136c60d85c50835081e25e85c5138106e6014802301aa00c400e919911460da45898acb0645053e0218c050156303407c82d7182a0b44608805f030e308c0a6801b183200c400e8023005201dc2188441087603546108c1b0d1a46642e2811d9626161a07cc01b18322aac6088109182a2d5c0c38c23008630140cf80870036306405a80fb004600a479284a10936308460f8451197e1a347d980b101f104265ab811d029d017e5ab8187184602ac6068043180a067c00d8c19016a03ec018807701a60a6c14a8c15181e0b5c02f810902aa110421d84d51842306c20d85fb0a71061e0558c0d003630640dc8187015630340218c05051a305416b843f040d061e21f801b183202ac606818703732a0c6084187808630140558c0d040e304c16b8c1500363064221819f016a021c02e8f2d0f2a06e42c28077030d081e00d8c190886010c602819f016a021c07d89b68373006c60c8443008630140cf8087016a03ec168843f136d02ae01780ab03722d5c22b8c10837302ac08e802f03720a4414b828b181e)) (q (ReplayFast.packedGroup 6 0x3032055c03701ae02c45b2801b180a30540d2807723f6303203bc011181607bc01b80bf0441017e01b80bf01622d9411582211819004660a801100be3032039c5530239017e02f8087180e022c60d8089181e00dc0608b23223a304c2c8865905c218cc277868a80bf006c60281a5006e035c05f80b116ca016c78d8755183a017c60b8c0b233a444c60c857f02a9017e01b80bb017200345918c1305c20bac60581ef15d90046168801b180a30540d2803701ae03040588b6500b647ec1158c0b18223074005c00b0f3e3c6c4db86ab0dfe001400887e700e2087c60b83e30afe3f1460c400b806e307400d8c0501ae02c45b280890016303c09d869b1cde305c35887e680870fb403a403780e630640218037089a2a1c610403780e630640588b65037200dc606822b0086006c60281a5182a01dc03490e1181e09dc5ab805f0d561acc77f87270df60a9c2bf824718163b5c1eb405f983a01cc60c80b116ca06e401b8c0d04562d5c08d8075182e0f647e84043983a017c0398c19037200dc606827701622d941158b570086305c01e83e90c162a3404582a88087017c0398c19037200dc606827701622d941158b5700b60e440218f1b0116306c055857f151a05061ec8e5e815701cc60c808b1836111c7e2404380e6306405583cf0156017c0398c1901622d940dc8037181a08ac5ab844f088e308c60d808b07a615fc0218721182902ae0588b65037200dc60683d90155046e01e83e91591010e02f81b9006e303413b80b116ca08ac5ab800d00ee010c73e405f983a15a461081b9006e303413b8b5701622d94115801b00be30540398c1900d210e42198c231836024c65f40b58b2a43ea039cc1d078206e401b8c0d04ee02c45b2822b16ae01dc55a807307c610d461180b5181e024414a80d500ca30140a08807023505060d281b3182902d601b8c0d01622d940dc822b156a308c1e08073001a02d460a829b028206cc602901b011e301c0d1818683672c8c0cf8c0702bf1804187867a828300dc6068089086a02c45b283e3037209dc1158b570237016c3cf81f6816b00dc60681e9011210d40588b65037209dc1158b5700b6003403b87f71e361bfc10c804385ae29b201bc1b916ae02c45b2805b028209cc14c8291052e308c6078c150112307421c80b518320f8c60581ef0a2e00dc2bf85e30bbe19fc2db8c211836436425181b3182d00de0588b6503722d5c0a082730532308c1488c0f183a02d460c8c0b006e10e40448c13008619a42d940b5806e30740a080d30aa2167460b90bd14d500de0a082730522303c60e8089016a30640f08036816b16740af80b5184100de60b80b116ca304c0a0829918460a446078297182a0f646058c1d0872034c02d83c1070a10140fc8873006e0ba41758c09180a046c3aa83c7094230843488fb283f302c45b2805b001a01dc2bf87d7028a1d5408d8c0483ef1aac03a41e1981607bc86c4141983a06e40588b6500ee2c8c0a08c19086a2f2c2bf85970b361644611827b1816304c28b8f05163a0ba42f185df182a0b8460285b50cfe18cc0d28c210d3e306c22484e9136505062ce8140837330446058607164619ec12f820482bf0fcc60b80b116ca2a1c542414f9d9e088a09fc27b1e3502c60a78c23016230641fd8567004201f2058cad31822228460e81f7159e302400d8c05001e02c460f400f886a06641f0849b027e003c52c414f95a630444508c1d03ee2b3c604801b180a066402e8439037230640a78c1f14d2126c396414f983230740a7815e827f0f8409f41b987f62a2c60e877b21e1061e7b08c20827f066424d813e82ab10d41ed8f9e829f100c5678c0915c2306c21a840b00fe01f40a78c11017e030400f80210eb209ec11187950afe2a920a7c43500fe3b9403e80bf182e007c1ed8385044615fc1e4407398323034605827700c207dc21880c1001a01dc3b88c230896114460d8c2101160e2456e8a871e5a1e7c78d8ee90d561d541e38adb092e0b4460f8073205a2d920a0ca4703f102d622680b507ad046e0fb829705220a6460a8c0f184606940448856816b0e441cc8216806f304c01b8c11016a307201bc27f01120bbc07082d100ce016c0068c0b162207bc2188141006e01c408d8c1700ae053a01bc43100ce003401b803d182e053e3a38551183610ec60c41418d561cec822411b87b20f7c5d48c19184216747f34109982602d616882e905c60bac1708c0510c23052055c22b16ae1abc03a405f980a06945444043983e0f947828873182a0ba4602849b034a2962014c3911501006e1d3800d8062006c60c805f180e00342188441087602ac610400d983a00340218c08801b00a421f801b18322b3c5618b65001a1d6c35a8074801b006c60c8ac30282308c0068c21029e114402f8c070062127c055c0ab183500a60a08c23023630340068c21004600a40218c09159e26045b2822b1821010e0a08c23021210fc0a78043180a02d407d81991e19050621f814f003630640218c05003a061c6088c1d028230241588e8316c905060aa800d1842008c0c38c11183a053c0218c050236303421f80b5003630642c28141182a00a4880836f158611243a48b9518361d64605879504a627242ef41878036306408d815f950630320aac14f0236303400d8c190086301405a843f02aa) (ReplayFast.packedGroup 6 0x166401853b00ce019403180590666069416b82f3178221fc40b8553066a348c6d480e1086a3be2238c53b07b220ec238882485af019c032833305ae0bcc40b447180ca018c31f84b103da338c5ef87e50e9611c40cc869f81c2224c0e4447180ce01940318d5506c60a7419984708d3311cc343802300321a6434f8825026612c4656469f8d0e20ea34cc4ab0d3220ea34dc55323851a6628487768d17122c1a946518ca219aa343c5b1103918f603380630af5009e43780270b5a21d2013c02700d2019c31e91b31ace34fc2c28d708c7b1a1c032802700ce1a2c19982f310ca175c31e8855042a3d242b087b08d17175c345886516ee1a1c3f988788d17009c42a8215236646ea343c86f0b6221da33ccd61177e08ac6a44027804e0c2a162c1d3058919862e990932129197e2338e3086370c6c319428b864e0d1c5c4828a8c2b355c3348d5e8597185416586170c3a345232ec35120cd196687a853fa16e14fa31cc63914a11916322816f02da321a322c00702d630f2047c08f18b518e6525817102d6309a30fc097000d04661c883f50231186627484490d15182e194831c8c0b130c24a45ff887211622f3c55d036215521c7c38f0ab9179602782088bc7112c4f545cf81222dba2e1c0871e3d16f62898511153916de193831c8b533d8417e45a782ea42222d2c04b0779103e207852109e9168604482751e35167e30a82ca8b3b0a84106459b83c22cf22cbc52322f514c64bb85308b27030406881da8b2315848b8458f851216a209ac031004204d22c3c2ad0c1115a6091892c8aa324d409188ce850738cc882427f850609fc6ce454f822a3d4219ec6751605036e0cb80da835306a419e4543832e153a129c03d04a5003e074800e8a3f03a453445178c8a3fb2277c32f1341137e27f89dc89bb1744330415d805e057226cc50b20f112f6283905c896f10d45bd44a381b22142249c4970a8511d60b5847483d717440f5421f82fa087a23ec5d1140111c632e870288af142c5f8415d803a05720e7cb812409041e0e7810688a7300c764443f864e29ea21ec3910736124a211ca93154e145454f441b864e2e92206c0ef2099100e077880a830f13b40c3405380a63b0206dc0db14910fbe096813100aa42fa1e6c19f134902661248098879701441d3c39307710cf6143833c870f06a433f86c482ab055453f83e507c20f745f5415582aa0e1c1f583e717e90e1e70783ed17cd05560aa8e10870b47ac6f84297852e089a1bdc75d07dd0da62ea852a85bb1cdc16e40c78a2a031a1adc6310c5227dc275884c867f0c9c4d340c78386031a187d0c919723d2a17ac4c5091d0bbe26281450216045c24742eb8ac2398c8b842e98f2a177a172c847135905560aa8e1e85c7148c7c14251812e143471e8250839f0b8c25b81ce85c7246c258891c85b3114c764892e85ab01542458e8d02650b4e7d690c885170d1c14589f6858f1ebc4c742b18fa619cc3d3873305610ae63d1872b056328cc2bb42a988ce1f22056c4ad01590a9e195819285473a6c0054299840a08242ea8f5e852306f4346829108a2058429c4295886a0ac2149c19903910a46195818e851f165c137428b86f60de44c0869085130e741e74285817e400a13bc8cb024624c2138c0ef0145097e2f48ab284a70fac2388f270369091607f83868323014c02781908473137430f831c81570cb4055421f821a06ac0b3421d873a0f4a10dc6751615086641b82ce842f1754805420d92e615da103c52f037a1ce20fcc34717c907de2f384de83df17b47f741e9866206320f0c031004204b20dcc093089243fa0d9c67906f1061e0db8a4c82ab29fc1f48bf6827f194c09dcb6305ed046e2e8886d0b91042604b850d188902c6125871b059102b622e83af0a1211f2055c5d50ae901de0de853680bf336c6388acc80870cac2ba40378c5e189c17a401b9d2a0ae2008c10d0c710036073813e80170cbc1be400981d24072003c0070012303413b828515d5002600380b116ca2bf460a827918223074084805e800f001c5558c19006e03045d38c1d184610cc60d83991fa9001e005800715fa3032003cc0b001200dc06b8011182200341ae8725001200dc06b80b116ca01bc0218003000d00360088c110012002c00d8c05006e02c45b280ab000e067c0d38199180e308460490e900861aac77f800d18322ad461188a305a23b8c56a400d806e006c6028199181243a40d38c21033e301c00480c1017602e40068077015a305a03bc057072200d40f3821b0afe3f12021c037003630140cc8c0921d2069c61080d701622d943f38075182e2b0c1f68c1916ba307a003c0111822002400d8c05006e035c06080b116ca016c3cf8f1b1dc20a8c35586ff000e01d410d83d9078a15fc1ea8c188023002400580ab0036301401b80f71812066460e80d7018202c45b2805b0f3e3b84355803d00ea010c0088c168013002c00d8c05006e035c06080b116ca016c1158c1101ee3074604819901561e7c78d86ab0eaa1f9c03b8c17001200144db82150fae2d6c60c40ab8112021c55d4077806e035c06080b116ca1f9c0388c1707da00461f18c1f209e3062005c01b180a00dc06b80c101622d9402d8c15034a00446088c1d00ee303416b800b1815017e76f8c0a802300440588b65015608ac02f8c0b03de))) (q (q (ReplayFast.packedGroup 6 0x576018815c85db0bb42a7453d863214f217fc66f20e504fe17f813e8e5b016c77043658a0e0d92073c0e715ed00260ce8008862f18a418b472b80aa0ef2393c5090a0a270a392c1471e6a11ac2474723823e428a382c5090e09137e28784de8e430af4372471b82ea13d2382c50d13191c0e282850914391bfe28686fe870f11141c346ff8a0a25ba2cfc2bd02460ebc2cf46fd812e314a37dc765085d1b96285812309051b6606789fa85570aac0ec832d06f917ce1ab85f323291aa628286a90a2d1b5e06983d68d8b0dd42ac46c19196070c4a743258cae22b4265832488f7195c1ac847a821308c408445e5817a386a1a6c34d069e035209dc2bf162e04ec13e426b84d6179413646bd93fe123a359d17308a22aca192c2bf06a23bec17e852916c60514192802f23551a9615f832b12320d44351cb6305f91a6e1a880b28c03117409191308407080c58f45f78846144c28c8a948beb075c005459b8bea17dc06a42e58b36382a0fcc1f90a620b9419383471d5618042ba44719ca63f34753917e85cb14c432781f90fba11c41a88efb0e72419c34d82e505de0afc1a8864f0c6e27f423386a71d32051417e89ad05ed0bbe15f81bb036e09f417e42e5857e0d443278637098a14a472982ef05fa0b9413e469ba2fe010a238c4710a62193c0fc820521d6131400c890b03be0c0468b88c103862482238c1f9085718dc1df41bd8c9e17a48338f83037a17542f49007085511862308470819b17a42e890671f6218ac31380cd063d1a6631b917c8a6307fc493401986d218dc00c4207a2f6081c29845bb839e148c2d34019865600622c7c7a10f6616ea2a5ca0307dd129e0c98051219907360e981cd1cba005c0b08a4088431084253841f083a3182253cde5084a3192210cc671bee10846f3448184ea367223dc5290d25114e6968948887f01441dc43178c5a18c42c741f9862e0d1c52184a70c9e152c17f906703f228347a08a8e83f30c5c19383471486129c7558c2f090207e4327906708f61f7431a8641040a10fc0db853d097e0df42df8453099a1f7c47446418c6a0712240c529090225fc330447b868e290c193847b039a196c4c445cf82462302240c2b70901129e18b83470e7216ca240c4bf0cc219021b1c34706c627da05dc52301750c5e48d8317116a12040f687d10f4a1de486485ab094d005e00b85ce811f005c047428b802e0a2a029c01700a5106e00b841a8a97005c2a541b9802e06e2151c017054507be00b81ee8c77005c31d40c3802e030a34ac0170d810aae00b82aa8d0f005c3da4661802e264a094c0170251196600b8746855f005c1574479802e11e223dc01708f5195600b8b128c7f005c42f463d802e45ba310c0171f1d183e00b91008b83005c5c545bf802e41422bcc01720f515c600b90808adf005c65f44bf802e3a6a06ac01701a900d600b8034895317a411f856e893b17a44e6823f0c5e189c8048e7b030e1a3a240c317097e22d424e43639a0e1a4218bc571062e048c285864f075e16fc1a88efb0e72419c29184a906c611742bc84808b7f048c285864f03da43ac2558edc8ae30c5c2b888c086c72a841b18ab08af334d480045718c9e18d4195867b09a212ac8bf835121d515be065868e89a30cac8588eb900810c5e18b8509124e230409186a512390c5e195914f062e249c7878922862f19543ee84d1062d13962918efa89532a641b18a92862f005c18b41f18a4618340f884f4893b0ebc0f687d1223e1de430790630939129e55480ad152d073e2f48523024a073c7d8862903d60c64306449d955a02b454d44718ac20af47e08d008857005c4c88d368197402406581ea86c70ebc204842b1e66196216bc3290cc1080e34d90a683db185c3098904839f148c316862709e2170409241a596ea188c2df8b708267005c2b841258a461a3a066c1870b91032e2b786ca819317a42e88608817727dc3108629068e1a541938b450f8213c2033c5d30cf501961b7849c80c713940a240178d0e005c4084027865e3c1a00bc0171039009668b8d6f0a8a35aa011c607202d006e73789c680333ae40524017802e009c033806500320cb415985d50aea46cc0e78e750c7a018c3128621060e460c17e8b2106660d2428781248033032c05d8019004a032418382030c7a008c3038b490035032609980c900470064011812d004a080c0138607019a460c5979017191d0336013863706ea1e3a064c019004604cc09680250406009c06680c90c7a018c8c186370f1e130c8538b2b06e614e433d8601156504ce01380bb004600640eb878f0266028449f4125907615e4420406380ce018c6458b7904563232071d0b10141009e40e85b1004d02ce1958b7c815f0ccc2b6409d886a0f1a034c4d50825009e185802680b319c40574027903a01a40138821002e130c02c838f0c090166343883b103a0e9404e85ad105d009e40e8687004e1a6400b812502460f6403380650a7611c4255883b104a18fc0f6845d0fca1d2c02c850f034a038c059887f19b102ce03886b10dee200c0348065094e02cc22081c919be0b5c1b140e381c2038c6aa44a780e21ac435786f717460d8c19ac19d03910696034806500c62e4c2508bd880b312ac0f687e50e961f643c0863f0a76129c254805906c60d840cc80e703921bd436a8fb50fdd) (ReplayFast.packedGroup 6 0xafc0d4805f1452081409f816302b215d409885511931058e5a6867a82b316d4168816302b106a642183270fc212fc3044163850e11147bd867f0e8505665a7867a811f017c51485d1064e04fc06082b680bf432c01b85c50b8e28a4102825f0ba209041218231057e210c5998341064e04fc2da835d05a228bc0ac8699011e10c426e844708920a740ff8b210fb6017c0b181d30352366c6ca81d11a41074e68c8d7b1aee07462a28e3f13f106a614381d10f861cfc19d81a90336347a0e8c2870bc2177c33f857f1b160c742c28d4882c744445a4917c811f0a8c0e980d4806f0afc4218b33068200dc0ac808f0bd607bc25f84ee811f0c9c8658243057e11f418e8341047a17442e48627042500de19390cb04860afc23e831d0682023c3138213006d023e19390cb04860afc23e831d1452081412f85d10482210c5998341027e17242eb85eb011e058c2ba84bf01aa0df40e880f3026207fc2a88b3119162de4646822b0465023e19390cb04860afc23e831d1452097c4218341027e086c1a083270bd6432c1208b33011e22aa15bc57503fe187a10dc205056e3e9c1be81d101e607fc10d867911c908f61a08327057e1f4a119c9d313b21aa44e5422f847a0292109c32704230afc3ef86a2826f21dc0fc8a9d13e22a5c2b08875153217644df85770b1e14fc09b87a10f5608c424f87ad0e121d4c3ad85650b163c5c35a8a0f042608448658233149e0a842ce84a3045d21d643a89bf0c6a21e452785d110fe0efc4f0487f90ee2a5c2b081ed061e167415881731e8e260a43cc8750ba21da243bc5ab10eb07fc54d486f87c61d7a3d8c7b114360fb41f08bb68ebf1d7c038486d80c2022c21d8f1a90d316c4023486588021dea430c3690409217e5ed8be109b62e8206ec0dd0b41215e36887510942110452a826690ab00f40388a2101c2349a426ce3903e9051e0a38149003a02f472b44a5909a12945db849b17211296252822b1995214e0d781b1185d21366ac849b19991e763ce893a8bf70a842fd47d98fb222f227dc4fb00fd21160aa8667043909be14b826f1d5519165b3864507c6277a420c3d507a603044f4483b8ca619aa21ec43d07a520de5d08d0f07c63432347cfe721f61a3a417c3d31be50b0e1618e9e8ffb195c1a482f322e50be631482f88c9b0f5487d87fc800f001c4ef83db0c8b191467d8645186231f223bc64d08ee3aaa18ed11d0c9a0c72400c6531629187e47a81310aa2028c30f88ce8d0b0e947bc45e7865224621b2c23f13aa0d9419988010d090dd62e8863709861e3c1ba85e6904b07e452b48219a5634d4056481d91be236c470837b11ad18b63368e92887b078421e42f7805e0b0417b406380c63a640a2413f857e0d0409f8b328a5b04ac29642f98c5a18c417c48178a1207ea1bdc3ab06f6164225cc45509712046282850913cd202e6be8d7f07c616f2401c657100504ee32b83510275201e2848a5c90070d4458b47e583721f923fdc033198d0766376817883a307440ec438f89860e3a141d0c905061e823fbc29d0191025e04b8c4c8b3f14342cf47f38a121434461446d875611b229ec48f0d7a21a424641cd88a20732172c44905c90c4e189853c855702e41554387850e0e1a3f7c0e914cd1a9632b86a4840f174410346018a161802032c28d00c9152e2a590a684cb18dc13247e98c0e1a621c7d0bf071d1f9e19588ac8cbb195c32e46a3857e1a8c18f4345894a2eda179c3451ec20bca094c24302511ca6091872913d9033619383470199179e304855d0bce07660ec81ee8f7b14343de47dfa23a39fa38bc66313e909c6138855c8bfb10244a545fb849a1c5c648458f8b1e44ea254c23f0fbe12a20c8c1911ba917e62fd85f901a9002e53e800a86970d2c2fe41fb875e288a0f5c225101207ec0f547e588961a3a17bc65705ee3d84349400793de279400347df8c4e07aa296c3b32145056e296815a8fbb143417547d38fa60c7a3edc66d0ce22c0a360c48d0d7a3daa114c0d304511a0e844841688db0ebc48d441182c211b420884f68b13034c6e641378ac2162409b857685bb191c34182dd0ffd19d625989008a231b0448944b5896a224445984ad113d0cf673284f2843719d410d833d0a222bba3cac3df1b0d17362e687948fb3085446547d594de29cc65947d396c60bca2e5c5cb17811f064a0894b0a32257a211c52f08451ed65e283dd178517362e68bc707d636d22e6c3ed07ce2f0a2e5cda507c636a2211c4231bfd04ce2e585cd012604ca3d9cd47177a08ac6af47b1977a36441f18d888f5f0ed40aa47958f2a2f223d1cd6707c635aa3cacdb707d236fa3bbc777178e0f845e2477787ca0fb46dc47718ee22f222cccbc91b760f8c6df42898b320a223b8cdb707be36ea2fbc0bf019e07722decbb717760f6c5da44238bee108c2de8aae8a7f14fc89d475f807600e400341cb81c2072a1c2c3850ebe47dc5ee47659fce43ec7c1475fa3c20f6c5eb475d8e0e08ba3accd11175d1d1e28284ff0a1a267a1c7c49516560e3c2f38ed08e8b119c301839309ed15962b285d9131d1d0607280708e7b13b40db8efc8c07119c30185ee8e7722fc486473794fa09bc3044285850a16fa0abc147029204540ab45ff87361232177c34f05dd0b1619682c48a9f03ac2ff409981b2026214ac0e10529)) (q (ReplayFast.packedGroup 6 0x2f040778d230d6a1dcc3854249846e368c0608b5a846f00a46d581191782046c62c80ef1a4636a42a380f11b3e005419d805d10aa1ad43b9854f083a36bc6d383990b2a1d3a08dc0b90182005405f811b1a46183c6cf81191782021402d850f067636a406b841f084e10946d38da307261e6c07c85b51a0a08dc6d7843904f6128c355874d0f3e17842ef81a10c8508de00a8da9083e369c2128da30f3616d405c80c1017e046c691860f1b3e04645e0833b063a367413a8249046e0964387411b82322f0401c80291b56005419d8da90a8e06d435886f701b6341405b8da3083e046a11cc2db193504666d480ed18b204640b6c4251b4504660b681191b4905b60768c5901e6348c0148dab002a36a40e88da3083e369c1c9895d01f21354682816d032e08e40a880fb020a3d8466c42398dce1dcc28f41d181da037605b8c588053037462c80290383368c05bc4251b5100a60e080f31a4603d46cf80dd18b202146d480291b4a10d4030801501ae030402583ff083e369c1c9895d01f20edc26a8d050916065c64d847503a21b8c6d780b7063a12020e0c01501ba31646d4841f1b4e10946d1879b0172030405f80f71a46183c0648fb281ef31645e08da904ba1b8437a84251b4603dc0a9c0db083e341408dc38d1b4d03de6d4853b1cf2135420f8da709da34140b6819702a5037601480150676035c0768bc100ba368c06e80710076326c1fe82d481bb36a400a80291b4a01746d184350676035c35586b50ee6116429d805101de348c0788d9f1b5210d4030833b01ae030405e80b907fa03746d080f71b5e1a1c08d83cb1b4d046e13d875100c2101c4339053023615fc0e0896d104903de34685e481bb0ccc1af80e706fe21c202ec0ed1782369419d80d7007a01c435586b50d5e1dcc6d480ef1a4603c46cf843500c20cec06b8b51083a11646d3853b030e3414043819701ce00342d08da11b5e0e7c6ce4029802a03045a883f705123f9a00acda901822d446d680290a8236ac00a8da507ee02d41ea83171cd5005605e80bf018236a46d685451a4616fc62c80f3178200e407b8d9f0a8236ac19d805d1b4e109400a8da31b5e0e4c13d80dd0f1215ec11ac3fd1f1503766d484251b46367c12382491a7e367402b8f5680bb36a42a28d23017a02fc06085bf08f900a66d48dad0052369402e8c5904fe348c2658239002b03dc6cf808500c236a421b833b01ae030405e8425063a368c6ce8393232e09d420a85b5002a3c5c7b286bf2322068c66c8ae71a09005612482750726018411a81e7002a34fc31d846f094a03740d181a71a0a044c66c44a58eaa0f1c2508bd307073d6c66c427f810a01846d4833b0fde08e46d4827f178203d46cf82751b3a132c6d4831d884a178c1c98da284ff067411c85d71b5210dc0608b5304ba1e4c20f8427084a369c6d18393232e178c26a827f0a3a20e428d425d8676096211ccdaf0472367c07a8bc101ee348c19d8da9170a1db412cc6af094508e604280611b5210dc19d80d704f6153c3b5879f0b86069c18e405d805236946d6805d1b4e36a46d6841d1b46369c04580ef1a4603c46cf80611b520cec11c82411b3908e602882591a7d01766d484370676035c22c80ef1a4603b45e08da90676035c3b68755001203c46cf80ed178236a40608b5104f209ec13a8da11b5e36742e28415111a0e0c66e825d0fae1a242bf8238805301740148da70732129462c80f109dd12966d6805d0052369c1cc84a5178203d4277cd9f04f609d46d785e31b3912966d484370676035c80884a489bb05b468244a58676128a014cda90052367c078847d883e3162014cda904f636bc014915e80bb36a46d6843700ba316407680f101de367c23e8bc11a4636a419d80d70013016c3b6876b0d5e0024001807088fb0cec5628da880bb36a46d6843701ae0304042847d19b201740d386c70f2e109420f8da31b4e14cc26a851b0932413c6d5447d9b5236b421b80d7018202fc05c847d1a4603cc5aa8bc11b3e016c25285c316c63412252c33b1b521dac2a784251b5e00a46d1447d810a36a46d6847d00121294265c41f1b4d129602d8bc107f6397a23ec33b1b52035c3558425083e368c6d38e5f07ea21445e0433b9b5203041ec833b1b560f9c1f08da31fa2369219dc33b018211f48278da288fb36a41f48bc1088b03b4221c42518b10e9e20e8da686770f646d485cb1b4a03b41ed8c590676368a1cfc5c5062a0e7c2c691988677012c20f83a71b4d0b6e0b4816d1a0a043416d431d9a0a2d8c66c42d78ed61c2a168ccb921910a8e32b85a9185d0a4614882d105461c9c674898b05ae1c0c059c32b057e05840598323066608c42fd42d785220b441518727054233a44c58fc31fb61cbc1998711065605844a8832085a307fc4c5832f05a23f3441542d18ba20a4412380a513150a4614881ff10550ade0b082d6854714144034291902242cc4c5428786623ae212fc2bf2352179c84a83331c1a294a121c3510cae1f9c35290670995090613a87ee847b038477c42338f5e07e210dcdbf1bb208ac5fd42138b9e246a0f7c4a50f65074e01d8a5e83a305bc07f808700c2110c13d80b70dc601a603481508353007c80c416381123ffa0acc7770b31023e2b7808d0521017e26a852e806f07fc04790cb064e0d042e880370b8a) (q (ReplayFast.packedGroup 6 0x36941f0843500261f1c66c401383320a4c24d80130de1006e1fa8fe2800b037c6d44001813e04146d18055097633646d4801b1b5600042a38d23039636b40828da3046e0f640358da5093610045e0821f138e39bc1e68d0509da369c0e88238800304146d18da9046e027c4428cd9000210d41f98da48003072c6d681051b46006c6d580010936054a000c005020a368c02a809f00d63694000819f1a0a05f4614406b820a368c1f982368003006c6d58da9046e0f6400080130d5601ac3a08bc080d73d14002c1051b46006c6d58da9046e0f640018d23000a0fd43e38da519b2126c21a819900261dac28f40138ea21b441e380130279001669181051b4601540028259025e3162002cbc11b52348c0e58dad020a368c00d8dab046e0f640858c591a7e001466c806b02a7369450583910e9d042e25186b10dee054a002c10b02d22f040e58dad003636ac6d4823707b2027c0018b51030206247888d05032e206c37a86f30d5e1b7c0da800502a213543e58f59040a21347f9826a8397027c0e58cd9021604141a98da28397006c6d5849904ba36a2097c09f185213744644075978200265c2819d01d21db43b780090d5e1bdc25180750396316414f8d3f1e3a367a082c01b1b5636a4001812f1b5a0924691810519b21f1c5e0821704a5041607482751a0a041410b8bd084eb06140c08442849304bc6d6801b1b5636a41248cd9093209762a0893a8493000c0d68248825f000c0978d23036236a4124c25d03b904be1d2801b1b5636a411b809f00062d442a3824919b206ec3e38bc1080a288473b844d0d6214dc38086f7083a394c0978da7096a34141cc87e309d2036c7358c59009a11e212cc0031ff5092612c8249178109666d4801b1b56151c0748a210d621bdc149821782d20612097c187074d0036001800d04f236bc2b78da0803736a400d812f04b1061600184251ff63162097c12f1b46027c001842518b206240c08217099d04be1fe8236803736a411b83d9013e000c13a8da300aa0ffc1f88bc11b4a06147dc812f1caa36b407d8cd90942006c13341859b522f046d28169030a05f462c8d0509461aac36e841f1b4e1a2c07680fb19b2067c42b815112c636b213ac09f026209760c2844284b3027c0984217842e3f3211bc237013e0b646d54237899a027e6d4825d1b56027c13a8921046e369412c83911b5209746d5809f0a823f846d6427580060f9c1f68da31782015403d421f938e01ac7378d23079a087c682423784ba36ac6d483e1013e09fc09b409f84ba36ac6d4809f1b4642fc13a8da504fe109411b8c5884eb10742998da6846f097404f90bf1b460f646d58da908e608dc6d283fb17822884358878504ea130211bc09f1b460f6412e8dab1b5211cc1e084b7080a1d5c3c284c10a8e15046918dad03620614502409f87b209746d58da908e60ec420083f3178236940f98c59013e348c2a3827f127507ce25186b10dee07cc24b849b1b5a33647ad8d230a8e036c682841f01f2369a0f9c4a30d621e1435586d1046e13046d385470a82348c6d68f5b01f207cc66c4289886e150452f427f892e126c6d68f6319b109d62a385411a463a1c6d6425d891609666d18da90006109462c804d1ff60da4050424980063c2a120c52f082e36b211cc09f18b108de1f281d083e70f3468241d1945a128a08dcf451a450446098812d0222123208cce51178103de17c8e6a81db042c34540d79eba336205ccdab00ef3b946d18da9084a00a67798c58802b000c03f4011883a36a2001c02918b203b45e080f11b3e00546d680111a4636a419d80770006367203bc05b01120902001c02918b203b45e0805b01e2367c00a8dad0022348c0ce8da90a8a10dc001862f0c5618c406b8b5106360c546828da1010e0d7c43540299b5210940148da280bb04547ae401580060cec6d480d70022348c06e80151b4603dc5e08855007a1aac35886dd0dee01746828077084a275c0e48c590a7603c473c8d9f09aa0d7c0a88da1020a02e203bc07718b20044691805d1a0a05ac64d804d0006043c08c812c80ef00546d180111a4636a405e8077074d046600a8da31b52111402e8d0502d200546d180030022348c06e833b1b52035c5e08855007a109435586b113ae316436e86f701e207246cf853b06be39e46d084d505da05440828cd880bb00546d180030022348c06e862f0c5618c419d8da901ae2d4407b8bc100b6215421286af18b203c402e8d9f063646346ce8da70866168207bc01503a2368a029c3ff008d00566d48053178203b400a8c5881cf107c1c98da681bb066c0cc8da101730bb466c407782e208e2035c49b0529014e03580111a4603dc02880031a7e07cc10440118022368c06080bf017a16fc62c80299b52005620f8da70726000c05c8d3f00ae1952008c0c1017e02f42df80dc801f151c7c381b4800708dc6d180291b5604645e0811b18b203bc6918da90a8e03c46cf805b002a0cec06b80bd01722d441248da5086a01dc6d7827b0a9e003c52f876b19b2000c01d80e70f3e052464d8d3f1b42065c08582f11a0a0e5402984eb002101de6d482491b4a10d408d8c59005236ac08c8bc101de348c0788d9f002a0cec0608259036a000c12e8da10d1a157403b425d80b6039c16b42599b5209246d28435023631640148dab0232) (ReplayFast.packedGroup 6 0x2d740088da28013000464d80291a46002406d8c58801300a4691803f1b4636a40748009088e11246d28dad009e0f6c0ce8545039205a435c8074801300246d480291a4600e40008c9b009a014c6d285331cbe463426a83f91a0a150c5e04053801200a40008b5100a62f0435c845f066207a403384ed1dcd014e6d4803f1b4600240148d230002326c51086ab0dba014c29d818700d33e4c68240539b5200fc6d18a210d621bdc21a8061001200a469180e90126000464d800300a6035413980691a0a13b407c85391e4600841d085f9139a0282034c087032e05ac11e40098052348c6d480e9007e368c6d6819d0a8a013c0e481690d722f041f48008809f00fc6d186f50d5e28845e080770071013601f8da307b20f6c72f8da4805300e46d4804d007e368c0148bc114421abc072805b009e316401c800300d233647ae8045035a052400e8d05010e01ac0d181a11b5a368422481b906ae3eca035c4350126000c78d827301aa112c6d7816304f636748838d9e80d310d401c8055007e368c0148bc114421aac36886af01ca016c00182671b5a154c0c381b91a0a09cc043819f1e3501560008c9b01f603f406b40298052013e0008c9b01b200e40228cd900e636b40008c9b01fa00fc6d18da9009e01360268da4809f0f6c21a826709421b6c3ad8ff0807f00e40008c9b007e31640828da51b52006c06f817102de348c68280791782172c3af86ab008a336442b80731b5901160898f5c807f00e41fe83ca807300040358c590132011401c803f1b460fd4040403f807e05a401c8399088e027c682804f1b5a068c0008c9b01fe36ac7e486c90dba01a201fc06b18b2026402280031e0500e60358c59013201140018f03009e36b46d58da5092e02640008c9b013e341407f816900aa368c6d4803f0071026602780991b59013e22480011936027c68280ff00d631646d5800301ce368c02780a30142117c0b4802117823f2412284130d9202a426a8fdc809f01ac62c80b7009e34fa05bc0e71b46186422480011936027c68280ff00d631646d5800316a23c0c0b48fc90d921b7405b8d2302323c8c0ae86e909aa05440cf81a119b236847f48142816f000464d8dab013e341407f8fc90d9a02da08cc33116a2019a073c06b18b2000c5a8902b0f360a1c826409f80d6316400180e71b5a027c0b4903916d5027e6d48dab01ce36b422484ed232e368c0008c9b0232336407e8fc90d921d44281809e8233039c6d681b70892024c0018113201a0d3462e40e79b5201ac62c8dab0a82039c08c817f1a46067407481c90df21dcc01f8b84823301ac62c86b90131039e0358c59013205a435c406b8002326c03580db1a4501ae0008c9b00d60366682816f003501ae07380991b5a13b45e08dab00d636941f2844901b236a400d81690716397408c8cd880d7039c04c8dad17820e640a0806a81cf039c0e0810b80062afa073c01507b236946d58001193636a400d80df02d205bc68280e719b2046408e8dad0a82042a08cc53b021636b42768b6b00621b2a085c43510ae3e42073c38b0aaa396a071c0011936036e0b8801a813336ac0008c9b178200ec1448da881030e4c17d8532807f0f840a08da4803736a40b68da90996036c1c880811b5636a40008c9b007e006c6d68541086e297c5e0853300960fd417d401b81b605040408dab1b52006c691854701322f041fa8e5e8037036c0a083910006006c035c093094614cc07c84d500d6341206dc0811b5636a406f8001193600fc04a8da5083e369c049839301b6348c07180f90c322574682848f09aa039c5e0806b10dd039e1c985a481c736a46d284351b56000c6d6854114be046206dc41f1b4e037c2a3851f0ede1bdc0e480db033a341407c8dac810336a40b680e300060ffc04040e39b52037c0008c9b178210946d180e709461aac35a841f0dba1dcc6d38093020a369421a84590a76038c6d6818712ba341426a847500d6348a071c0df086a11645c288571a4633647ae811301c504161f88e5e81cf36a42e58141099501ae0008c9b02de03fc35586ad0dba1adc0a88001193605bc00181a3034236b46d084490c7a170403540e3884a368c0008c9b1a0a05bc001853b08aa39445e087f5048e06b40008003028a47240ee801d1ba902de0008c9b0dc23e4a04fc5331b4901562498edb1f91014e0008c9b037606c40db8cd91a4634140b58292809b0fdc72f4005874e36a2000c0050002368c0c28da8800336a4000804d0e56001409a404d800a000c02683931b4e413423e404d88e6369402a8bc1009a36ac1f0805303e6316202acda5009a36ac1f0827f0073100409b400180aa000c0008bc107ea01ea000cda900a6316401c8391009a36ac000853b083e369c04984470a663a2c52f8003086e10e46d68daf0a4a166c1eb4053800600147fd404d80a636a40268da3091601346d18005000641344cd80e718b1014e0008005098604c2026c185000b2d440028c5900060134071401b957e2f02002c00102d214ec05b8da3000a2f0400d8d231b52014c04cc0d90946042c3588dad0dee0cd2035cd9d0132367a029c55d0ab22d742e5401b800a05a40be8d050706004c6d48bc10d56107c2518da707b2397c2e540138dba4392002c11b1b52000405b8da3000a000c0298dab02d214ec0df855b0036))))) (q (q (q (ReplayFast.packedGroup 6 0x25c47481f9125216d4485801311f20394059891f00ce13fc70940e5812e242c15081ed04a2230206fc16101bd038e28282b081bb078468e40d98b6214f204bc0db012e141446f85ab01ba238204bc0d9012e236407188e50962236a071c09711b216ac470856103f6185c4824097812e036e0ff88e4812f16c406c84ab0b56238446b85910f421e1c46d881d012e3d1c2e888e308a6237426f8554812f036425585ab11c2235c40e88db078a22ec072843d11a60814138809681b3039c06c80e9117629842d885ab11c2207407180db11a6081413886fc81d3039c31a84d081cf2a8c47240d9862223942d588e101b20bac2c8861722ed039606d85ab11c1038e26284c71039036e46d857f01b616c446b8591103a1e8400181bd09ae1e1c46e84df11c5036e06d88e681bf1d1485f40dd8a1213fc46c88dd08ce131417a90bf023e0e947d6900081b722ec286866d05d603662d888d681af25944dd87211389024e0d580928027191c00940bb875212e205cc6371ce902de27e89328123024409440a983ae0732051c50b0e51028617087de813f02f4155409d852e0002046c7a31765001615082b90eb9000e2cb897d2272148c046809d03aa05f430684f50c52000c3f28004813b02342dd8130811b139429181cf011a18d467582e3185e057c0f8408d813a027c0d780bb03fe44e429185f1053615c433085c101e60c142dd822700021544046409d839e148c04e8124813f073c2918693013b18a40ba84f0813307fc2a8409382fe0a12046cca316fe08ac4724077885607fc263808d12b623d403b88cf098626ac02880930c2615844ab81091101024e049895f0fee0832049c66d1c31023626381ff00ee130c4d5894112a619bc2b186850b6a233c02880812146047c0f082cf0c061cc40a681d8810316d44a580610d8501e615e890680ef130c00c40759d460292039c6a706a20afc1528117054501c62848c951a6a1642035c30b027501a61098277078a118a033c91f08122492030c5fd12b501762938529097d016e2ec8d7080ab089c88e8d8480a714343e840519092233a027c6770c4a0c8a026cf351e2a055a022c32f04da0c644bc403f860e00d201cc32704760d0c1904035842a0002014c7490ec6188200dc6071f99005619986a280270a8419b8998802343243d587330592185c158400d87e63b62004c3ed1ab900162bc80038a46049414d86928003003469180051b46000c0098da90012369c20f8c59081a0e44028801117820f640008c9b0076039403886ad1dd605a42018d0501fe049c23983bc802736a40048da722be000c1c883cf0ace3b640068d2316a2004c02e80f70d75004e001844d1b5a00445e08da901ca36bc218857f0002326c01d805b0012369c0458cd9034e00540098d9f04f60e1c3968da10af60c6402b830d203d00560088bc101ca36bc0048da7011636748b1828105d24642009cdaf000611346d68011178203942bf805b001a348c0048da70116004c1c38da080270dbc8bd8f9d0b110046001810b0051000e00183d9002a172a001c003001a348c0b4801b18b236a4008801301ca00d2009c0091b4e004c6d2849f0eb61ad4001800d1a4605a400d8c590022000464d85b9006b3b4c5e040138026000e008800d1a4606b400181db02922d8c5994013801a348c00881ad0012369c0008c9b02d2004c5e0803b006a3d7402a8045022e052468280390aa636b46d485cb0346136c07285488073003469180030072078a01ac0111b4a36ac24b8dad006a00747b040359b5600346918011035a00045a8803502920be441d848f020d00e63fe833d048100d6009800d1a4600440d6800116a205240a2840505f200c48174013801a348c72c801199b236a40048da7001a348c001841f083a31646d18051081a40ac20181691a0a00440758d9f04c234fa008c19f0002326c07e8da5001a348c0048da700221b4c36a86df10da054413984db1b5a06c42df84511b5e09ec1408d9f04ae3672008c19f0002326c6d2800d1a461a7424d8dab00f22f042e5803b00e2004c355400d800600340ce8da901c603a42a28c59000a368c826816903921bd401a80e318b200146d1805100223daa01ac01101c631646d280350e26172a01ac0091b4e0e2435787551b5203a40008c9b013a00e42dc8bc0802336a40048da722be00fc6d283d901c631640068da90a8a06740008c9b00060fd45e08011006900fe1ec80e318b200346d4819d0012369c0018389000a368c1fe8dab092e02743ab86f70022206a01cc00d092e02e201ac03b0d3d00360048da7001a10cc6d4401182d24132006c00d1b56000464d8da90a8e00440e98bc0802336a40048da722be1004071803e801b36b40088039001a038c01f85ca801b000464d8dad00ee2f0401d80e100e21aac36e86af005200446d280e318b2014401a8cd9033200340db8068806b36b401480e318b201440468039026e00446d280091b4e10ec1c48001193601dc5e0803b01c201c435587510792192435780610956022c0018b5116a606ec006819701ba066c6828da10226434c2b782f11b5e0e542c0803503ce1a5c08081030f061192006c08d0012369c21d80610116000c3cf8273001a03546cf84511b5e058c8838d9c807f1c4c62c403987fa00a66d1800580120012008c0091b4e) (ReplayFast.packedGroup 6 0x19ea016c32b16be14b420881610122195419140238a1e2c143e0400f82ee0822005c80b0b7a0fa43ca40078b5616c40058ef3000e04443bd87b705b236446c0842518a5002e00380f70b62002c10287fb021604ba005c05b0cce044400382d9012e18d4009884502aa22547f383d3016a1a3c3d98d7506d6181c44d811a800f016c0078007091a1254234812b00160db40be841a801716ac007832f0c6a3ae4011800f000e123424a812b065e44ac34a8ec300160804088822e800f3b0c02d8007005a16bc081402d9d86001c5088074800f16ac4328023001e3b0c003832f009a025c00687e903dd008e430800f801e008c02488650165008e007802300ae1fec2d883b8804716c402d8013001e18d43f884910c6216ac422400f8046152c08880071d860d7406c802d082e043479a886901d2335c6cb8d831a3e2efc0708199007a0fac0078d92821b152c20b84911e2a335c6cb8d830936362c2998d8f083a364a074c05b035207840038ec31e6a044404b83770bee39cc07482210b5e0f5c0f7402d80b6044c1b8836b005a0ecc08c812d021e043418f41199d86016c0898377005a0ecc51f80070046152c06c85ab0222046431c814d082e0e943a381290f1604cc7e1872f0f4e13848008946826704440038ec315d22402094ce9d0f4a3f0c80089028233234446388cb117a19b4230402d8b563b0c089812901b2008c2a58ed90222025c0038ec30232105c009802d0966253c1e282151b7904a653e8f3b0b5e2842089c1130b563b0c081805a8227044c43280d90046152c0888097000e1ecc0f783f3082e004c5df83ed1b25044e761872481b3008c32789f68047016c31a80230222036423386d90a5e11a47618113163a088409481a90929044e08880d908ce14bc73c8469022619041024113800e044c7618827012e04a40f78f0b0929044e0898fe08253001c7618827012e219409481ef04de16bc1a58a11044104a61f98fe0823b211c35e8dc3091d04462aa81111d8616c402d855d06ee04a47518117000e1c9404b86350a7a11a42338fe1038a0474102853903de034c2d58226825306c42ae41119d4616ac09885b1012e001c76181290786397c1ea81111db20f4c06080211e0604cc00985cd042a28f43ea41338e0a09dc009890312620af41d484af090504be0aa8012825316c41da85b1002613ec0aa4125855e0c7a08ec05b06e611c208dcc970f9e29da08cc4171b2d044e2d7874e81d3025c003805b1d860ddc2fb8e7304420f3c0f740758b560892016c6750025001e04b85ab0b62016c7618137023223f43258215000e03a403a802d10823b642e6402d9d86016c47e81190c96085400380e900ea04dc0168113008e047203ac333023500b676188fd000e450c39787a702320e94800400782323b0c47e821500ea231409b811f024624ac003812507a63b6401641259d86016c09b8159020738ac44a8102800f1dec389807f1082124405e80f30cbe001a08ecc9f19420f9c64e411b9c5622542db4119826e3b0c1058a2a822f1dec023849480170a5c005410b8ace15aa03ac32f0c6a3ae4859807480b7042c33586290b62045c02d848d05b1016e085805b0cd618a4751848d0c8204c41028c8e822f16c4085805b0cd618a472981171d4612343208131040a325a08bc117084632b46b690bf115e439a08bccad008e3322089c7710f6a0fac1f28db282230f4c1ea80330451042e02d83a5171d03de2d883b480e316c427d405b80b601c432885b10416248a02dc66b023e18a4247805b00e219ac31586511d8603dc7158103852e16da07bc001042a236205dc29714fa0de202dce5308e6016c08180f70175040e72989428177016c72980bb095a255205dc05b00e2394c47386511d8602ea07bcea314ed016e07b8ea300e219447618123012e0854000828f1c560a5c439822514fa007c01781b30266016c46640f788e616c416c80710ca23b0c04b80bb842a00044398d6c80e316c408f866b0c521944761807105ea240448188fd06f6004a038cec300e216c45068651143e28641bd892f1d46042c4b540718b623b0c1da88fd024616c403886511d86040c50a89711d4602ec07b41038246040c4b48ea30ac220845094103895e0eb46f440718cd6047c31486511ca63b0c5188a450b62285c08180711449040e17a837b0205042e761812311f5037e25580de821342fc8538745021a05841f740d58cc20354348828d0c11041e2ca8fe11f0504164298804820716c450980f7875603dc080c6ff0afa1eac39982c90c36185c7bc40f7803224bc07b80fb875e15f43d587330592185c40b40f98baa081207bc5ab147503ae3d390c881d30af439a91428127024c0bf859281c719b407140e780ee134a072c2d1192102ce088849480cf281c05985d111e6158c2bb87a90efa019c4768013133a23ac26286c10b560e6c1e94067940e004c10288ed0b56019c47840b38026281c2d588f111da08142d5863500ce193405a8fe70d8a1822033c3c500ce19a46b3406789f61ec2009c53100ce242c00989250ba207b41588fcd065e1434460406783fe249c00989250ba207b405988e90b56248c2b08097061e0ac42ce81731f9a0cac4604013802614c40fc89290bb2019a009c0130167281c29840678b56248a009c531002604fc7a088f88027)) (q (ReplayFast.packedGroup 6 0x59c4d788c680a319a4003404f899a011600390ea80830ea4372403d898a001a00bc94d03fe07e400b85b10b5a00f406690070b5a16c4064803d00ba0d1c7d8403d8cba07ac01e4017929a07fc0fc85b10b5a2bfc4ab90c90f561ccc0208017003232f200bcfc3146e005c035404195fe2cec563403f95ea1f3453a403d92ae27441818035146d00de2b488c6805b193c34982f708ee0bca005c1ff0015008e32983511df6197417789fc802f11ec559834922e61acc32b8327219600dc15f81fd002e027c192400b8016000c01f803c8017000c148893512a600fc4ad866f0fa21de40568940800700fc029800b00060184011802d0aa204c430f80c11e46324a016c03f0016000c020802300a20184467850d00a6256c2b189db189e3da40274023805a245c0558022808310640198031004211a431f4023926a002c467803f0852256a001c0030016233c0168917007e256c41f8429126a119c2d3832705ca148429284f7097e047403b8fb300260df41d5834100f225d2005c02d122e075c020800b07561e3c493400b80460584011802d122e0cbc020846703ae014c01f818f0c061d1427b83992292004c389800a804700fc016891703ae0cbc4a5845b00c201140c78095085e1d843c38941004610b2022c03f12b605340228dc90f15011601f894b008a256a020c041023e00b448b81d7007e256c49a83af00ae02544bc814d00b2252c05b8ea51b950166016891703ae015c04a816112f1015e0208d750e5624d41d7811f00a600fc02b815d1e72312a02bc509007e252c03086fb016d0106020802d122e0cbc0eb818d029a24fc04a803f12b6470c4a5845b00c2015c1b4893480af0ebc3c68dca808300b448b803f008212ac751405380a61eac3998057005a245c10280590aa202e412d90cb1f86241a02cc0530f421e1c02b811f040a00b448b803f12b6075c49f81e9238609a40a6894b0a56372c49a40579f5a014e01f913b12b5013e1d283ab0c0a249a022d127128100fe0168917006e1744483804512ae1cdc01f80da808b241c2d6820b002500b6022895b005a116c70e4045805a116c4a58671008a22040fb823111ea19cc38f8a6511c901164ab802d1296220c02c402d809e257c00189530a0a00b449a83af0596047c2a8835d0006011434d832b02c20adc18481911c763592016c04f12be000c1ae804500a6039c016845280a7013c4af800301ce233c027895f0006254c2828045214e152c08e811f07de1c340bd810f212a0142027c66d06ba20fc02782c9059e3f0c15d811f120e015c0298161238615b43dc87c501de103c1a64053919e1544154805280af19b44ad8045167624d410184670f92014c467404f8e663a747f58053126a233c31b832b09a23ae406f404592b600f459d8934807b254c282895b1282039c084808080730a843a5871f06c2433c126402983fe20f40148039008a21642d5883100b6349486440298052011440a4029902600a40278818805320f42d58045040a20f43298635007a021c0458085011220c40148c43189e309c88e8c4100ae315c2c28c4d0b6242f202bc5c5062605d2014c045040a00f401c808b01121a8403a80571a9e44746a2881300522db202bc045007a1a8402b40758b6220f202bc3cb217a002c40f404f857a021404482a10161011619490b9107900f641e803d008901363298210808b0cac4168505009900a60788028807b42cc2d8803d06563f340538045010e021428484ff076a21ec44383ab02c233fc4258c2c808b011422980850112093c38c87a509fe1fe443e404588a613fc42e403d86563f3405384c5007a154c2848fcd014e13fc4438161034a1c6a01ec0a700ae013c42d4039807200f400384c5008a208a027c4ff110e0214044836712f5011600384ab008a013c40740578a12029a027c32f0a1201360538fcc808b142c02286eb1d3a1de40918bfe808b021c04284d8807b00f402688b720ca1eec02b8863008a02e4447403d807a013c427405b810a0224127404d807a213c02783270099013e28680a6809b0134431867b010a022431b888f008a1c74127404d807a213c0428089065a09942e9888f047e013433d804f1652059453181231669013642780870116021445290570f221bbc26c4045807a213c04380850dda136201ec04d007a00e40eb85d50566011404d8559011e1822026c863009a22dc02bc08501122c6a026c03d065e021c0448eb9040a2d1c18c8b3e807b00e40eb865b007217d414e81d7010e022c042808910c6092c05887150c3a0aec3c3856d114a138c2734039807220f40038829007a208c2638013027e082c40c403d8116021c00384ab024100e601c803d105900e602d8057109e0cbc0268087011602940b08039058a071438d862516861f8422480c280b7015c42788b1082214140538161065e020c043808b010a02248be86230c4a2d045a18b27089204942f180f10c11015e4588507009a22e43368087010a016c43186730fda115c3778767111e05e402b872280b7013445c866d00b602ac447405b810e021422b404d905a00f40264057874a022c3de404d864e0d1c1ad889d009a213c0b0813903ca420c0ad83210d22005c05485c5067d013604380850a0e029c2ba888f0246222426c403d807a203c28380a70ed100f631a832f161a) (ReplayFast.packedGroup 6 0x2c01e8007099a0164094412d8ef601fc03e8ca719560304010801307a232a2094c081059504261e88066804f017c08d8d6e8037002c00b832f007a001c266801b004d023e5bf80eb195100f600580070cd2023c00585ab007a003400384c701090266353800a807b002c00384c70212002c09680c50b56001c3348129098e00f4004805f00ce397c1ea83d301a200c444c8098825b002c00384c70b5604a40f083d30cd2019a095c13f001504a6005803d003104961e9806682473b646ed80e71bbd046e08d83a312a9046e28c811a8243002c2d583d48237144c49d41199b16365c0788d928227388471380e917f9044672f80c2821f0364316410d80be37f2061c0c70185042e0678ec48133026402b80e710bd042600386691772102c1938380820f1d645d680f11755041604c885f01d637d468684db1bdd040e0818bd701d6378a081c01301ce2f62077cd1d091903260d58898813f03745ec4099820637da027c04f019101865bf80ef1951016604f8105020e023c04f81050132001c1028099076a018402c4107816e026204fc09f1d45041601e800a813f12ac04f41039bfa136c6874101818e123a07bc66d0561004e1ed801281e30f8400940ef87be004a075c3e3002503a61f2801281cf0fa4009406d80da004a071c3eb0025037e1ee801281bb0fb400940db878a004a06cc4b30025032e26a8538800713cc00140c989ea000a039c4f90005013e0b08002805b00fc08240238c2a359c6478ccf1a2e35bc22080fd0942008a004c00b0b62193c00480cd005a0064027402d805a002c2ea800906623f32016c243001300b40098009019a0eac1058100805b002403a802d01aa03342d8820501960324181856116963862004c01701aa16cc77d82bf06a20b3400b865d00ea17cc32b80d50eca0024334880304fa211c0534009802616cc06c807d003e00247d5807281b308143d8408d9a5e19a469d4085840a004c432808c801f021400740d58b56002a066c03f0015032e0ff8956819307fc4d540c788ce000a015c809044a0a5c01540af815e000a062d0a30005030e2788002817317bc00140b78992001a038d1c30005015e6f58de509b6342a01fc03f099201c400980750cd2081402b4071807e132426283b4807f01c401f800d07220fcc083403f80e2219405887b1007d01c62d880710b561d9405640b180ea0812056c155080a004a055c0871a39017602e82f881530174161406380ba018a053c05d029d029602e821c80cb0174032409f80ba134204dc05d2161025602e8996812301742c1408f80ba0712045c05d1135022602e839c810f01741ca408580ba07d203cc05d0c6500e602e867a8013007c01085728007000c48880790016001c25580170072004c47f8945057a002420b8b690f323aba03cc00b000e005c01c8013098a23fc4968939133a42bc3bf4067870a004a01cc00b027e000c488403787a600342ff40178b62002a001c00b00f2005c477800b0006025c1508d4d11fe0cac15f80390f5643243fc89470b5e004a00bc05d2162000e0ff80170006025c01b89110012253433688c70b6216ac033894701070ac42b0830f02e61672040c3ad002501d602e83be80833d842aa4017802e01d44a6403f8b62004a00bc009006e005c0ff8a74802f005c0ff8af4802f07fc4d1803701022b4457f8501007e1c5c4d1803714a60ccc3df87990ce61ccc37785630386010411882ff17e6005c4a68c550cfe097c2a6814d083e12f200bc67d0e72005c3ee8956810307fc04089f5010612744a640838ba2268c0418a37018e2b7a041c2bf06ca2b7a040c1ff0a02268c01b80810cc600fa040c6170fb60b24103872f01d6255a020cbe30c1500de005813f006e01040ff89a3146e167c563404183fe00dc51b82bd114e0104040820b00260dd41c7898515fd010601b8a370a020104040c67d0416005a020c7db167100de0038081098a00dc00984ab0106289c4ca8ab9057a0102041c0070956020c46388ff057a1802041c00701021314496408180ea01e6004894c80eb038c4a24037800e0f6426384c9002e00dc49689390522001c255866d1d5901ae1f3801280c30eac009405d8c6a002a02dd1d7219101663348d6480af0eac6b24053a2b2001a016c02d001501463389004805300a477c40238052098a004c023040a16ac004867d005a008c06287630e92005c327805100a6181c06a80f50119014e32786070cd2035407a87b080a319f400b83d90ec90026011867d0012005c02882050b5600b41ec876511ba244449c82a1078a3562028c02311dd00262d5802d004619f400b8a7113e608144e780050542002430a402d8c9e014414540238cfa008c320802d002e16ac1ec87650cd2014c215823280a719a427d40238c9e014c1b1802280a7214c0298023805a008c180405380a2479a016c05306aa19f400b85ab07b2014c2548c51005a09bc0008853017a30bc7f38529036e015c1b4807f070a184406e904d0a6a19143ec402d8b560d6401640538c6a014c2f480c91f06032c12a8eb880a7314402980578cfa005c1ec83b50b561d941c287130841014e33e80170b560f6472985d5098a0da43b281df00a60ad402b83850e261edc0ca405787b220d406e886502ce0eec308883702d6231a029c3d900fe0e1441a80dd209a))) (q (q (ReplayFast.packedGroup 6 0x47a400082230006017400684cd001604445b180130062045405483d3212a0214033401396c605147b080d101720f5403386590209000e0008111003a000a005c001022201fc03e80bf003e00741118003857e1a02000c017002603540108013001a051c01690d3104e3c5406a810301da049c04880010d76002c0018025079626bc2ac87d9026d000e01681030316000c1e58104804b0414039402187a60f5401880d10295004e06a80250026038c04b802b01dd004e04b8013001a01dc0138035004224c201ac00d00ee23ea013c027127a23f4010c0210091009e01380351eaa012201ac0390cda003422e84ab1369009e0258025004e00d40278097120200844a7404f821e038401580d6806b025c01a8900804f009c04b8049804a00e401ac00912b200ae01580348073002448440278a2a01bc49e809711fa008610a833700ae0002009c097002600843fd800d046a0492010c025002600842bd860701150086113822501a600cc508810880270094013800d005a3b947408021002e46c406083d11ace004c6b240279de601241028fa106620a62012c04b001a013c03b80fd01aa009c389804700fe1edc03e8083017e02f4060801d1132168c11389af00020094406402781aa00340278077004e07842458124804f02c4006804f00d2012c04b800900ee15ec0138607018a028c01c8329010901a6006804b01fa002406a84ab013e29f4113887304e6042c011404f802e012c0274057852e21cc6b1404f899a0032025c0d5009e003409580cd009621041ea813d02462f52025c00d0176012c02b8a3d04ee013c09580691bba027410a8a6080af003405d804b026204ac096800d0176012c098804f194a0334095813d07aa015a027c00d0176012c098812b019a013c0968b7f025e033400680bb0096013c098812b025a015e047802c809f29dc51e83370275012e006812b019a012c5dc87131dca011c2ac818b0e7a1082025c04b001a02ec09583b480970034095802d00ce012c72f806b0aa6013c006812b00ce397c016805717ae10745ed4057801a154c016812b01ce015c049842080d70cac066855900e2063422681b70195012e00680bb025635d4025810301aa0f4a025c00d02560b52006c017009613ec006802d00f603c403580d9022204d46f18121027a046203dc865009703540a1400d81aa005c03d80f3016a00b46f9800d002637a4728804b016608246b6407b802e00b400680f5112e01ec6f48021002620ba0a1c00d005903ce30480f91ad9027e112822700661b5a006c14301e6003404f8df28287050c03580dd17ad050e6f480e717bd04660788de3089e11346f587eb0a822552079c0f101d62f7a059c01f00fa046401980f3003e157400c83b901650466060803301aa0f446e380ac820f0814004811b0231002e08380dd01d6002a079c03301820f3c07941138226050c5fc80f11801050e06e80eb1c4903ce0798a110159006e0a1801b0f6503a66c880e91b0d050e10d834501d22eea0a0c0d5006d023601680db1b21002e046800a820f041c00540238046002a026c04d0015001e00388a88127001c049413f9002002a09ec0070b1104ee003873a8273135c0054137800e14d209ace53001504ce00387488257132400541298cce002a093c66500150446329800a821f001c53c410d800e243207fc00703b503f600381de81ef001c48a40ef800e244a071c00711ed038600389bc81b719a400540d98cd6002a06bc007141102ee262800a816f00fc4b04095807e25aa037c007121d00ee06380ef020100b600585b1005a37ec037803b1be101be06a806f10822f72037c0d5005a37ec0718ed91bcd00ee07480df17ba1dec6f3402d8076379c016846c80770ed4016c0070016025465584c501aa02dc6f8803b018a019c05d8713005a319c06c8d308077002c06a80b71be21314255803b01ae036c037894e81af24ec037c1bf16b20b9a01dc00b000e035405b8df1098a34c401d81690f3a036c288403b801621945ee8d31012a32ac01d84c508e601bc68780ff024e1b2436e8475001202ea037c00b098a035405b8df11a62035c04a847310ca2f7407b80e1195600ec5b1818319c200e407e8199094e0f2c0938dcf1bee1b34367886d0dea1ac40e3829f00dd03de6988cab18ce03660b882a701af001c3ce80db119502ee08d810c812b0b546f3846d0016199424380951ad502de0058e5f098a3f9c3b286831bf9028e7f1811081071dec02380c480c3001c2c981b101950166003830080a7002449b40458cda020a01fc045125e1fcc005803f01ee24da022c0070fe624ac486853b0386005c06c813103be13346448009021e29da01ec0450015006e0788344800f002c0038669001600f4003801b00b2456200dc00b0b62002c09580530252006c01e813101aa001c255812d16fe04bc654806101b6035a029c00b0252014c22e80d50012006c00384ab007a028c148847f0eea1dfc71987810e660c9c09f80bb00021f644f691751206242448085170a2a16144f140a3801604a422e801b007a04c406a80b7025a2dfc0978ca900c2036c465813f0146240a029c00b0252006c01e813101aa24c402980b7025a036c5bf8ca9025f003465380e71955014e005803d00a504a6094803d125504a600585b1003604a428588c48253) (ReplayFast.packedGroup 4 0x44a007c0cd003e02f406085550196031c007848c8053007c247846b020204740648556804f007c08b4025818e007c24680c3072600ea011c0d5006e011c0078002800b002c2bf85d7000a01d401480170ba2008c1028027012e00ac0128bb7041e037c1168a390e0d00ae102801f01ba03a2014c01700ea001400f857f0bae17440118205177a00a46c48027857e009a014c0eb0119009e2e8801d0112182409983d08047005c4458608800b005c2ec80750bb6177407b8097106623cc01180052192011418782d3067201b43d288cd005206fc08f805100e100965d88585176d008e07b80e511e50006026800080430284000401f81b6000200ec1110015004e07e80610271003e0008129091234741cb8079057e00f2006c03f12cd002e02c8000800f005c00680070015003601f88c280170b3c39787a7010215f2003c13b01aa09dc530800914ee19b402288171185000e00080db0159000600480070002000c09f80d5001a04ac00583b500cd001e0008003001a04ac06a8111057e0292001c0d5002e0004005800d099a04440038003005e00cc16083d30d02019c24280a6800f003426680010016044406780d3000e042c1ea8067090a003c00980630ba217b42c380848027003403382d504e612ac04282ad0045000e00081110446)) (q (ReplayFast.packedGroup 3 0x1c0064001802e007c00480030002002c01181010026075400c400b80060004004800b001e1794012400b803e009c0018001018202f400481010aba032c08d81128007007c0a04001804e00a4000801b0006002c15f801d0155006e195800b057e007c00e84950326021c21f40018052010c195800b004e007c06a8001004203e4032801b012d00a6014811f0016009c00183a5091202642af8218804b009400f802c8053007c080802b023a00a4016c075020d00ae00f800b057e00ac1a791a7091e11ac080802d03760104083402d80160d3c06782bf003a0bf406a80548057007c0808009004e03fc2ae811b00be) (q (ReplayFast.packedGroup 2 0x2400189590cda14241584001800224c2001c0fb0016001402d82bb001a000a002c00101f604340058005001e001c2bf809b012a04441948021002a0a0a007c0fb0016000405b810d000a0b7c4dc82bf001b0014008828309fe02ba005c00101f6014a003c005042a0cdc6a182dd0ffe186c16340038002) (ReplayFast.packedGroup 0 0x6a80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30478 : (runProg 6 (evenMask 217) (s30478,get4 s30478 0) p30478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h18 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h102 h104 h107 h110 h114 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,Z5309,Z859,Z859⟩,⟨(R u116 Z1860 116),Z6878,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7765 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4506,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5643,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u58 58),(R Z7072 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z395 1),(R (R Z4806 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5834,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z7314 u18 18),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3503⟩,⟨⟨Z683,Z4987,Z683,Z683⟩,⟨(R Z1658 u128 128),Z6739,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2625,(R Z7542 u18 18),Z2625,Z2625⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5469,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1931 38),Z6898,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2949 121),(R Z7824 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4618 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,Z5682,Z1193,Z1193⟩,⟨Z2207,Z7103,Z2207,Z2207⟩,Z3328⟩,⟨⟨(R u26 Z450 26),(R (R Z4842 u12 12) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6014,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2429,(R Z7410 u18 18),Z2429,Z2429⟩,Z3545⟩,⟨⟨(R u7 Z719 7),Z5032,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z6769 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z7588 u28 28),Z2655,Z2655⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4046 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1064 93),Z5493,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1995 7),(R Z6946 u18 18),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4739 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5761,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u12 12),(R Z7158 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3385⟩,⟨⟨Z519,(R (R (R Z4874 u12 12) u76 76) u107 107),Z519,Z519⟩,⟨(R u93 Z1580 93),Z6246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2459,(R Z7493 u18 18),Z2459,Z2459⟩,Z3611⟩,⟨⟨Z768,(R Z5149 u84 84),Z768,Z768⟩,⟨Z1765,(R Z6808 u28 28),Z1765,Z1765⟩,⟨Z2757,Z7627,Z2757,Z2757⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4239,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5613,Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z6993 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1369,(R Z5795 u107 107),Z1369,Z1369⟩,⟨Z2318,(R (R Z7252 u28 28) u104 104),Z2318,Z2318⟩,Z3445⟩,⟨⟨(R u93 Z635 93),(R Z4911 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6614,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7519 u18 18),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3671⟩,⟨⟨Z808,(R Z5249 u107 107),Z808,Z808⟩,⟨Z1823,(R Z6845 u28 28),Z1823,Z1823⟩,⟨(R Z2849 u56 56),(R Z7737 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5436,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1879 38),Z6886,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7781,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4563,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5663 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z7078,Z2171,Z2171⟩,Z3255⟩,⟨⟨(R u1 Z402 1),(R (R Z4812 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5849,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7338 u104 104),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3515⟩,⟨⟨Z695,(R Z5012 u107 107),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z6743 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R Z7548 u18 18),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4019 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5474 u107 107),Z969,Z969⟩,⟨(R u38 Z1942 38),Z6919,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z304 7),Z4646,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),Z5688,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2212,(R Z7130 u28 28),Z2212,Z2212⟩,Z3341⟩,⟨⟨Z473,(R (R Z4848 u12 12) u76 76),Z473,Z473⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6054,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2437,Z7427,Z2437,Z2437⟩,Z3563⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1723 38),Z6785,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2665,(R (R Z7592 u28 28) u104 104),Z2665,Z2665⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4086 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,Z5505,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z6950 u18 18),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4744 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5767,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z7195,Z2285,Z2285⟩,Z3412⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4879 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1586,(R (R Z6362 u18 18) u28 28),Z1586,Z1586⟩,⟨(R Z2475 u64 64),(R Z7498 u18 18),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3616⟩,⟨⟨(R Z780 u12 12),(R (R Z5161 u84 84) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1788,Z6814,Z1788,Z1788⟩,⟨(R Z2766 u125 125),(R Z7668 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R Z5621 u107 107),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z7002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z343 7),(R (R Z4772 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R Z5807 u107 107),Z1375,Z1375⟩,⟨Z2332,(R Z7267 u104 104),Z2332,Z2332⟩,Z3452⟩,⟨⟨Z652,Z4954,Z652,Z652⟩,⟨Z1633,Z6716,Z1633,Z1633⟩,⟨(R u121 Z2544 121),(R (R Z7525 u18 18) u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3679⟩,⟨⟨(R u1 Z823 1),Z5273,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6857,Z1831,Z1831⟩,⟨(R u120 Z2853 120),(R Z7744 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z5446,Z921,Z921⟩,⟨Z1914,Z6890,Z1914,Z1914⟩,⟨(R u57 Z2941 57),Z7799,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5671,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R Z7087 u18 18),Z2186,Z2186⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4830 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1479 93),Z5871,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2402,(R Z7378 u104 104),Z2402,Z2402⟩,Z3524⟩,⟨⟨(R Z703 u110 110),Z5019,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),(R Z6750 u18 18),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2643 116),(R (R Z7557 u18 18) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4031 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5480 u107 107),Z1023,Z1023⟩,⟨Z1977,(R Z6927 u104 104),Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z314 7),Z4667,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,Z5698,Z1222,Z1222⟩,⟨Z2245,Z7145,Z2245,Z2245⟩,Z3355⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4863 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z6115 u18 18),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),(R (R Z7448 u28 28) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3569⟩,⟨⟨(R u71 Z740 71),Z5050,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,(R Z6793 u18 18),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7602,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5590,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R Z6954 u18 18) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4750 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z5779,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7206 u18 18),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3422⟩,⟨⟨Z621,(R (R Z4885 u12 12) u76 76),Z621,Z621⟩,⟨(R u93 Z1592 93),(R Z6410 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2480 u64 64),(R (R Z7507 u18 18) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3642⟩,⟨⟨Z794,(R Z5170 u84 84),Z794,Z794⟩,⟨Z1814,(R Z6834 u104 104),Z1814,Z1814⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7693 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3839⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4423,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,Z5627,Z1128,Z1128⟩,⟨(R Z2131 u107 107),Z7031,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4779 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z5818,Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),Z7287,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3469⟩,⟨⟨Z663,Z4961,Z663,Z663⟩,⟨Z1643,Z6727,Z1643,Z1643⟩,⟨(R u121 Z2551 121),(R (R Z7530 u18 18) u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3694⟩,⟨⟨(R u65 Z843 65),Z5285,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z6862,Z1846,Z1846⟩,⟨(R u120 Z2859 120),(R (R Z7749 u28 28) u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3991 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R Z5464 u107 107),Z938,Z938⟩,⟨(R Z1922 u102 102),Z6894,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2945 57),(R Z7809 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,(R Z4602 u107 107),Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z5676 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z7094 u18 18),Z2196,Z2196⟩,Z3318⟩,⟨⟨(R u65 Z430 65),(R (R Z4837 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1487 93),Z5971,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2413,(R Z7402 u18 18),Z2413,Z2413⟩,Z3530⟩,⟨⟨(R u7 Z710 7),(R Z5024 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z6759 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R Z7563 u18 18),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4036 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),Z5487,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1987 7),Z6938,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018⟩,⟨⟨(R u71 Z318 71),Z4731,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5753 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z7151,Z2253,Z2253⟩,Z3375⟩,⟨⟨Z493,(R (R (R Z4868 u12 12) u76 76) u107 107),Z493,Z493⟩,⟨Z1563,Z6142,Z1563,Z1563⟩,⟨(R Z2453 u107 107),(R Z7469 u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3579⟩,⟨⟨(R u71 Z748 71),(R Z5092 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6800 u18 18),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2740 u54 54),(R Z7613 u104 104),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3806⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨Z1108,(R Z5608 u107 107),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R Z6961 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1359,Z5788,Z1359,Z1359⟩,⟨Z2304,(R Z7217 u28 28),Z2304,Z2304⟩,Z3428⟩,⟨⟨(R u93 Z628 93),(R (R Z4897 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1598,(R (R Z6551 u28 28) u104 104),Z1598,Z1598⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7515 u18 18),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3649⟩,⟨⟨Z804,(R Z5192 u84 84),Z804,Z804⟩,⟨Z1818,(R Z6841 u28 28),Z1818,Z1818⟩,⟨Z2836,(R Z7723 u104 104),Z2836,Z2836⟩,Z3858⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4466,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),Z5633,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z7060,Z2151,Z2151⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z386 u104 104),(R (R Z4801 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1391,Z5828,Z1391,Z1391⟩,⟨(R Z2347 u125 125),Z7300,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3475⟩,⟨⟨(R Z677 u30 30),Z4979,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1654 u128 128),(R Z6734 u18 18),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58),(R Z7535 u18 18),(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58),(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z6866,Z1853,Z1853⟩,⟨Z2865,(R Z7755 u28 28),Z2865,Z2865⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3895 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5312,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1864 116),Z6880,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2908 120),Z7769,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z194,Z4511,Z194,Z194⟩,⟨(R u7 Z1146 7),Z5648,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u58 58),Z7074,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z396 1),(R (R Z4808 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5837,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),(R Z7316 u18 18),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3505⟩,⟨⟨Z686,(R Z4993 u107 107),Z686,Z686⟩,⟨Z1659,Z6740,Z1659,Z1659⟩,⟨Z2629,(R Z7543 u18 18),Z2629,Z2629⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4011 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5471,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1935 38),Z6900,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u121 Z2952 121),(R Z7826 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4635,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1194,Z5683,Z1194,Z1194⟩,⟨Z2208,(R Z7118 u28 28),Z2208,Z2208⟩,Z3333⟩,⟨⟨(R u26 Z459 26),(R (R Z4844 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6030,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2430,(R Z7413 u28 28),Z2430,Z2430⟩,Z3546⟩,⟨⟨(R u7 Z720 7),Z5034,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z6772,Z1706,Z1706⟩,⟨Z2656,(R Z7589 u28 28),Z2656,Z2656⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4050 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),Z5499,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1996 7),(R Z6947 u18 18),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4741 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5763,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R Z7163 u104 104),Z2279,Z2279⟩,Z3386⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2461,(R Z7494 u18 18),Z2461,Z2461⟩,Z3612⟩,⟨⟨Z774,(R Z5150 u84 84),Z774,Z774⟩,⟨Z1770,Z6810,Z1770,Z1770⟩,⟨Z2758,Z7636,Z2758,Z2758⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,Z5615,Z1116,Z1116⟩,⟨(R u57 Z2097 57),(R Z6994 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5798 u107 107),Z1372,Z1372⟩,⟨Z2319,(R Z7253 u28 28),Z2319,Z2319⟩,Z3446⟩,⟨⟨(R u93 Z641 93),(R Z4914 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6634 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R (R Z7522 u18 18) u28 28),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3674⟩,⟨⟨(R Z809 u76 76),Z5257,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1825,Z6849,Z1825,Z1825⟩,⟨(R Z2850 u56 56),(R Z7741 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5441,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1883,(R Z6887 u18 18),Z1883,Z1883⟩,⟨(R u57 Z2938 57),Z7795,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4564,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5664,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,(R Z7082 u18 18),Z2177,Z2177⟩,Z3256⟩,⟨⟨(R u65 Z415 65),(R (R Z4826 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5852,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),(R Z7354 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3517⟩,⟨⟨(R Z700 u110 110),Z5014,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1674 1),Z6744,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),(R Z7549 u18 18),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4022 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R Z5476 u107 107),Z976,Z976⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z6922 u28 28),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z306 7),Z4654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,Z5689,Z1210,Z1210⟩,⟨Z2242,(R (R Z7132 u28 28) u104 104),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z484,(R (R (R Z4859 u12 12) u76 76) u107 107),Z484,Z484⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6074,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2441,Z7428,Z2441,Z2441⟩,Z3564⟩,⟨⟨(R u71 Z733 71),Z5041,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u50 (R u38 Z1724 38) 50),Z6786,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7593 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5508,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u71 Z2019 71),(R Z6951 u18 18),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4746 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5770,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u107 107),(R Z7202 u18 18),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3413⟩,⟨⟨(R Z545 u107 107),(R (R Z4881 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1588,(R (R Z6363 u18 18) u28 28),Z1588,Z1588⟩,⟨(R Z2477 u64 64),(R (R Z7502 u18 18) u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩,⟨⟨(R Z783 u12 12),(R (R Z5163 u84 84) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1790,Z6821,Z1790,Z1790⟩,⟨(R Z2767 u125 125),(R Z7673 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨Z1124,(R Z5623 u107 107),Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z7009,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z4774 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z5812 u107 107),Z1376,Z1376⟩,⟨Z2334,(R Z7273 u104 104),Z2334,Z2334⟩,Z3454⟩,⟨⟨Z653,Z4956,Z653,Z653⟩,⟨Z1637,(R Z6717 u18 18),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R (R (R Z7526 u18 18) u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨(R u1 Z825 1),(R Z5281 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R Z6858 u104 104),Z1833,Z1833⟩,⟨(R u120 Z2854 120),(R Z7745 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z5447,Z924,Z924⟩,⟨(R Z1919 u102 102),(R Z6891 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2942 57),Z7800,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5672 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u110 110),(R Z7089 u18 18),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4833 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1481 93),Z5883,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2404,Z7392,Z2404,Z2404⟩,Z3525⟩,⟨⟨(R Z704 u110 110),Z5020,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),(R Z6754 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),(R (R Z7558 u18 18) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4033 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),Z5481,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z6931,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),Z5701,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2247,Z7146,Z2247,Z2247⟩,Z3357⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4864 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R Z2450 u107 107),Z7454,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),Z5052,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R (R Z6796 u18 18) u28 28),Z1753,Z1753⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z7605,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5593,Z1103,Z1103⟩,⟨(R Z2024 u104 104),(R Z6955 u18 18),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,Z5782,Z1352,Z1352⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7207 u18 18),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3424⟩,⟨⟨(R Z623 u29 29),(R (R Z4887 u12 12) u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1594 93),(R Z6411 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2487,(R Z7508 u18 18),Z2487,Z2487⟩,Z3644⟩,⟨⟨Z798,(R Z5176 u84 84),Z798,Z798⟩,⟨(R Z1815 u107 107),Z6835,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2807 126),Z7698,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3840⟩⟩,⟨⟨⟨Z164,Z4442,Z164,Z164⟩,⟨Z1129,Z5628,Z1129,Z1129⟩,⟨Z2136,Z7050,Z2136,Z2136⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4780 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z5819,Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7293 u18 18),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3470⟩,⟨⟨Z667,Z4962,Z667,Z667⟩,⟨Z1644,Z6731,Z1644,Z1644⟩,⟨(R Z2556 u114 114),(R Z7532 u18 18),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),Z5287,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1847 116),Z6863,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2860 120),(R Z7750 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3998 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5465,Z940,Z940⟩,⟨Z1923,Z6895,Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R Z7811 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R Z4614 u107 107),Z287,Z287⟩,⟨(R u71 Z1175 71),(R Z5678 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R Z7097 u28 28),Z2198,Z2198⟩,Z3319⟩,⟨⟨(R u65 Z431 65),(R (R Z4839 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1490 93),Z5998,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2423,(R Z7404 u18 18),Z2423,Z2423⟩,Z3531⟩,⟨⟨(R u7 Z713 7),(R Z5025 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6760,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2648 116),(R Z7565 u18 18),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4042 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1051 93),Z5489,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),Z6939,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5754 u107 107),Z1235,Z1235⟩,⟨Z2254,(R Z7153 u104 104),Z2254,Z2254⟩,Z3378⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1574 u29 29),Z6158,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2454,Z7470,Z2454,Z2454⟩,Z3606⟩,⟨⟨(R u71 Z749 71),(R Z5097 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u114 114),(R (R Z6801 u18 18) u104 104),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2741 u54 54),Z7614,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,Z5609,Z1109,Z1109⟩,⟨Z2083,Z6964,Z2083,Z2083⟩,Z3071⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1361,(R Z5789 u107 107),Z1361,Z1361⟩,⟨Z2310,Z7220,Z2310,Z2310⟩,Z3430⟩,⟨⟨Z629,(R (R Z4899 u12 12) u76 76),Z629,Z629⟩,⟨Z1604,(R Z6559 u28 28),Z1604,Z1604⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7516 u18 18),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3651⟩,⟨⟨(R Z805 u76 76),Z5218,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,(R Z6842 u28 28),Z1819,Z1819⟩,⟨Z2842,(R Z7733 u28 28),Z2842,Z2842⟩,Z3859⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4475,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),Z5634,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2154,Z7061,Z2154,Z2154⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z387,(R (R Z4803 u12 12) u76 76),Z387,Z387⟩,⟨Z1392,Z5830,Z1392,Z1392⟩,⟨(R u62 Z2351 62),(R Z7302 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3498⟩,⟨⟨(R Z678 u30 30),Z4981,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1655 u128 128),Z6735,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),(R Z7536 u18 18),(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58)⟩,Z3712⟩,⟨⟨(R u65 Z853 65),Z5297,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1854 116),(R Z6874 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2866,(R (R Z7759 u28 28) u104 104),Z2866,Z2866⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3899,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5431,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1866 u104 104),Z6884,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7777 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5649,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z7075,Z2164,Z2164⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4809 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5843,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7322 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3506⟩,⟨⟨Z689,Z4995,Z689,Z689⟩,⟨(R u1 Z1663 1),Z6741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7545 u18 18),Z2632,Z2632⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z5472,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1937 38),Z6910,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2953 121),Z7827,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4643,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1203,Z5685,Z1203,Z1203⟩,⟨Z2209,(R Z7128 u28 28),Z2209,Z2209⟩,Z3337⟩,⟨⟨(R u26 Z460 26),(R (R Z4845 u12 12) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6031,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2431,Z7416,Z2431,Z2431⟩,Z3547⟩,⟨⟨(R u7 Z722 7),Z5037,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6775,Z1712,Z1712⟩,⟨Z2658,(R Z7590 u28 28),Z2658,Z2658⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z5502,Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z6948 u18 18),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5764,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2280,Z7167,Z2280,Z2280⟩,Z3388⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4876 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1582 93),Z6322,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2463,(R Z7495 u18 18),Z2463,Z2463⟩,Z3613⟩,⟨⟨Z778,(R Z5152 u84 84),Z778,Z778⟩,⟨Z1773,Z6811,Z1773,Z1773⟩,⟨Z2761,(R Z7648 u28 28),Z2761,Z2761⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5617 u107 107),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z6995 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5800 u107 107),Z1373,Z1373⟩,⟨Z2320,(R Z7254 u28 28),Z2320,Z2320⟩,Z3447⟩,⟨⟨(R u93 Z644 93),(R Z4916 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6713,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z7523 u18 18) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R Z810 u76 76),Z5269,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1827,Z6852,Z1827,Z1827⟩,⟨Z2851,(R Z7742 u28 28),Z2851,Z2851⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3974 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5444,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1897,Z6888,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7797,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4575,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5665,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u110 110),(R Z7084 u18 18),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3257⟩,⟨⟨(R u65 Z418 65),(R (R Z4828 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1475 93),Z5864,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z7355 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3519⟩,⟨⟨(R Z701 u110 110),Z5016,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1675 1),Z6745,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2640 116),(R Z7553 u18 18),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4023 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5477 u107 107),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6924,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z309 7),Z4658,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),Z5691,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2243,(R Z7133 u28 28),Z2243,Z2243⟩,Z3352⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4860 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),Z6075,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2443,Z7437,Z2443,Z2443⟩,Z3566⟩,⟨⟨(R u71 Z736 71),Z5047,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u50 Z1726 50),(R Z6788 u104 104),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5588,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6952 u18 18),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4747 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5772,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7204 u18 18),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3415⟩,⟨⟨Z599,(R (R Z4882 u12 12) u76 76),Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z6366 u18 18),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2478 u64 64),(R Z7504 u18 18),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3620⟩,⟨⟨Z787,(R Z5165 u84 84),Z787,Z787⟩,⟨Z1791,Z6831,Z1791,Z1791⟩,⟨(R Z2769 u125 125),Z7675,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨Z160,Z4366,Z160,Z160⟩,⟨Z1126,(R Z5624 u107 107),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R Z7017 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z5813 u107 107),Z1379,Z1379⟩,⟨Z2336,Z7274,Z2336,Z2336⟩,Z3456⟩,⟨⟨Z654,(R Z4957 u107 107),Z654,Z654⟩,⟨Z1638,Z6724,Z1638,Z1638⟩,⟨(R u121 Z2548 121),(R (R Z7527 u18 18) u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u1 Z827 1),(R Z5283 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,Z6859,Z1836,Z1836⟩,⟨(R u120 Z2855 120),(R Z7747 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3983 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5449,Z926,Z926⟩,⟨(R Z1920 u102 102),Z6892,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2943 57),Z7802,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,(R Z4594 u107 107),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5673 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u110 110),(R (R Z7090 u18 18) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4834 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2407,(R Z7399 u18 18),Z2407,Z2407⟩,Z3527⟩,⟨⟨Z705,(R Z5021 u107 107),Z705,Z705⟩,⟨(R u65 Z1694 65),Z6756,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),(R (R Z7560 u18 18) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4034 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5484,Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z6932 u18 18),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z316 7),Z4670,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),Z5704,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,(R Z7147 u104 104),Z2248,Z2248⟩,Z3359⟩,⟨⟨(R Z491 u90 90),(R (R Z4866 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1558,Z6122,Z1558,Z1558⟩,⟨Z2451,Z7461,Z2451,Z2451⟩,Z3572⟩,⟨⟨(R u71 Z745 71),Z5053,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6798 u18 18),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2719,(R Z7607 u104 104),Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4138 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,Z5594,Z1104,Z1104⟩,⟨(R u38 Z2041 38),(R Z6956 u18 18),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,Z5784,Z1355,Z1355⟩,⟨Z2295,(R Z7211 u18 18),Z2295,Z2295⟩,Z3425⟩,⟨⟨(R Z625 u29 29),(R (R Z4888 u12 12) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1595 93),Z6422,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7509 u18 18),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3645⟩,⟨⟨Z799,(R Z5188 u84 84),Z799,Z799⟩,⟨(R Z1816 u107 107),(R Z6839 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7705,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3841⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4450,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1132 7),Z5630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2147,(R Z7054 u18 18),Z2147,Z2147⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z4782 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7297 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R Z675 u30 30),Z4964,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1646,Z6732,Z1646,Z1646⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z7533 u18 18),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z6864 u104 104),Z1848,Z1848⟩,⟨Z2863,(R Z7751 u28 28),Z2863,Z2863⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4002 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z5466,Z942,Z942⟩,⟨(R u38 Z1925 38),(R Z6896 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2947 57),(R Z7818 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4615 u107 107),Z294,Z294⟩,⟨Z1182,(R Z5679 u107 107),Z1182,Z1182⟩,⟨Z2202,Z7099,Z2202,Z2202⟩,Z3321⟩,⟨⟨Z436,(R (R (R Z4840 u12 12) u76 76) u107 107),Z436,Z436⟩,⟨(R (R u93 Z1495 93) u125 125),Z6002,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2425,(R Z7405 u18 18),Z2425,Z2425⟩,Z3533⟩,⟨⟨(R u7 Z714 7),(R Z5027 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),(R Z7568 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4043 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),Z5490,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R Z6941 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4736 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5757 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2256,Z7154,Z2256,Z2256⟩,Z3382⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1578,Z6206,Z1578,Z1578⟩,⟨Z2456,Z7483,Z2456,Z2456⟩,Z3609⟩,⟨⟨(R u71 Z751 71),(R Z5120 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6802 u18 18),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2744 u54 54),Z7615,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z5610,Z1110,Z1110⟩,⟨(R u57 Z2086 57),Z6975,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z5792 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z7241,Z2313,Z2313⟩,Z3441⟩,⟨⟨(R u93 Z631 93),(R (R Z4900 u12 12) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1606,Z6602,Z1606,Z1606⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z7517 u18 18) u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3658⟩,⟨⟨(R Z806 u76 76),Z5220,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,(R (R Z6843 u28 28) u104 104),Z1820,Z1820⟩,⟨Z2843,(R Z7734 u28 28),Z2843,Z2843⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4483,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u58 58),(R Z7063 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3211⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5831,Z1393,Z1393⟩,⟨(R u62 Z2354 62),(R Z7308 u18 18),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩,⟨⟨Z679,Z4984,Z679,Z679⟩,⟨(R Z1656 u128 128),Z6737,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58),(R Z7539 u18 18),(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58),(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),Z5306,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1858 116),(R Z6875 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2869,(R (R Z7760 u28 28) u104 104),Z2869,Z2869⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5433,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7779,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4559,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5652,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R Z7077 u104 104),Z2166,Z2166⟩,Z3254⟩,⟨⟨(R u1 Z401 1),(R (R Z4811 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5848,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z7335,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3509⟩,⟨⟨Z690,Z5000,Z690,Z690⟩,⟨(R u1 Z1669 1),Z6742,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2633,(R (R Z7547 u18 18) u104 104),Z2633,Z2633⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4018 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5473 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1939 38),(R Z6918 u18 18),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2955 121),(R Z7843 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u56 56),Z5686,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,(R Z7129 u28 28),Z2210,Z2210⟩,Z3339⟩,⟨⟨(R Z462 u12 12),(R (R Z4847 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6038,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2435,(R Z7418 u104 104),Z2435,Z2435⟩,Z3550⟩,⟨⟨(R u7 Z723 7),Z5038,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1713 38),(R Z6783 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2659,(R Z7591 u28 28),Z2659,Z2659⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R (R Z6949 u18 18) u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4743 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5766,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2282,Z7181,Z2282,Z2282⟩,Z3390⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4878 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1583 93),(R Z6354 u18 18),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2472,(R Z7497 u18 18),Z2472,Z2472⟩,Z3615⟩,⟨⟨(R Z779 u12 12),(R Z5156 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1787,(R Z6813 u104 104),Z1787,Z1787⟩,⟨Z2764,Z7660,Z2764,Z2764⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R Z5618 u107 107),Z1119,Z1119⟩,⟨(R u121 Z2115 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,(R Z5801 u107 107),Z1374,Z1374⟩,⟨Z2321,Z7265,Z2321,Z2321⟩,Z3449⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6715,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R (R Z7524 u18 18) u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3677⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨Z1829,Z6856,Z1829,Z1829⟩,⟨(R u120 Z2852 120),(R (R Z7743 u28 28) u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3975 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5445 u107 107),Z917,Z917⟩,⟨Z1911,Z6889,Z1911,Z1911⟩,⟨(R u57 Z2940 57),(R Z7798 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4583,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5668,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u110 110),(R (R Z7085 u18 18) u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1476 93),Z5865,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2401,(R (R Z7357 u28 28) u104 104),Z2401,Z2401⟩,Z3521⟩,⟨⟨(R Z702 u110 110),Z5017,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1680,Z6747,Z1680,Z1680⟩,⟨(R u116 Z2642 116),(R Z7554 u18 18),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4030 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5479 u107 107),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R (R u38 Z1949 38) u54 54),Z6925,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z310 7),Z4666,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1217 120),Z5692,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,Z7137,Z2244,Z2244⟩,Z3353⟩,⟨⟨(R Z488 u76 76),(R (R Z4861 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1542 126),(R Z6114 u18 18),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2448 u107 107),(R Z7446 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3568⟩,⟨⟨(R u71 Z739 71),Z5049,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u50 (R u38 Z1729 38) 50),Z6789,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R u116 Z2700 116),(R Z7596 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5589 u107 107),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z6953 u18 18),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4749 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5773,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7205 u18 18) u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3417⟩,⟨⟨(R Z620 u29 29),(R (R Z4884 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),(R Z6390 u18 18),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2479 u64 64),(R Z7506 u18 18),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3627⟩,⟨⟨Z788,(R Z5167 u84 84),Z788,Z788⟩,⟨(R Z1813 u107 107),Z6832,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2771 u125 125),(R (R Z7692 u28 28) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4422,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1127,Z5625,Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R Z7027 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z4776 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R Z5816 u107 107),Z1384,Z1384⟩,⟨Z2339,(R Z7283 u104 104),Z2339,Z2339⟩,Z3458⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨Z1640,(R Z6726 u104 104),Z1640,Z1640⟩,⟨(R u121 Z2550 121),(R (R Z7528 u18 18) u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3692⟩,⟨⟨(R u65 Z840 65),(R Z5284 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u52 52),Z6860,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2856 120),(R Z7748 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3990 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5453,Z935,Z935⟩,⟨(R Z1921 u102 102),Z6893,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2944 57),(R Z7808 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4596 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1172 71),(R Z5675 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R Z7091 u18 18),Z2194,Z2194⟩,Z3317⟩,⟨⟨(R u65 Z428 65),(R (R Z4836 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1485 93),Z5959,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2408,(R (R Z7401 u18 18) u28 28),Z2408,Z2408⟩,Z3528⟩,⟨⟨(R u7 Z707 7),(R Z5022 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6757,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),(R Z7561 u18 18),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3757⟩⟩,⟨⟨⟨Z35,(R (R Z4035 u12 12) u76 76),Z35,Z35⟩,⟨(R Z1047 u29 29),Z5486,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1986 7),(R Z6936 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z317 7),Z4715,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),Z5707,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,Z7149,Z2250,Z2250⟩,Z3373⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4867 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1560,Z6134,Z1560,Z1560⟩,⟨(R Z2452 u107 107),(R Z7463 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3575⟩,⟨⟨(R u71 Z746 71),Z5056,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u102 102),(R Z6799 u18 18),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2735,Z7608,Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4162 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5597,Z1105,Z1105⟩,⟨(R u38 Z2043 38),(R Z6958 u18 18),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u121 Z3057 121)⟩,⟨⟨Z334,(R (R (R Z4756 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨Z1358,Z5785,Z1358,Z1358⟩,⟨Z2296,(R Z7212 u18 18),Z2296,Z2296⟩,Z3427⟩,⟨⟨Z626,(R (R Z4896 u12 12) u76 76),Z626,Z626⟩,⟨Z1597,(R Z6542 u28 28),Z1597,Z1597⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7512 u18 18) u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3647⟩,⟨⟨Z800,(R Z5189 u84 84),Z800,Z800⟩,⟨(R Z1817 u107 107),(R Z6840 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,(R Z7713 u104 104),Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4462,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5631,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2149,(R Z7058 u28 28),Z2149,Z2149⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4800 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z5822,Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),Z7299,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R Z676 u30 30),Z4965,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,Z6733,Z1649,Z1649⟩,⟨(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58),(R (R Z7534 u18 18) u104 104),(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58),(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),Z5294,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1852 116),Z6865,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2864,(R (R Z7754 u28 28) u104 104),Z2864,Z2864⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4003 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5468,Z943,Z943⟩,⟨(R u38 Z1928 38),Z6897,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7823 u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4616 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,Z5680,Z1187,Z1187⟩,⟨Z2204,(R Z7102 u104 104),Z2204,Z2204⟩,Z3326⟩,⟨⟨Z440,(R (R Z4841 u12 12) u76 76),Z440,Z440⟩,⟨(R (R u93 Z1496 93) u125 125),Z6003,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2427,(R Z7408 u18 18),Z2427,Z2427⟩,Z3534⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z6764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7578 u28 28),Z2651,Z2651⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4044 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1058 93),Z5492,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1993 7),Z6942,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4738 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5759 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2259,Z7155,Z2259,Z2259⟩,Z3384⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1579 u29 29),(R Z6238 u18 18),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2458,(R (R Z7491 u18 18) u28 28),Z2458,Z2458⟩,Z3610⟩,⟨⟨Z758,(R (R Z5129 u84 84) u107 107),Z758,Z758⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z6803 u18 18),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2755,(R Z7623 u104 104),Z2755,Z2755⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,Z5612,Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z6985,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R Z5794 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,(R Z7250 u28 28),Z2316,Z2316⟩,Z3443⟩,⟨⟨Z632,(R (R Z4903 u12 12) u76 76),Z632,Z632⟩,⟨Z1614,(R Z6611 u104 104),Z1614,Z1614⟩,⟨Z2507,(R Z7518 u18 18),Z2507,Z2507⟩,Z3670⟩,⟨⟨(R Z807 u76 76),Z5243,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1822,(R Z6844 u28 28),Z1822,Z1822⟩,⟨(R Z2848 u56 56),(R (R Z7736 u28 28) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4486,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5637,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u58 58),(R Z7068 u18 18),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3231⟩,⟨⟨(R u1 Z392 1),(R (R Z4805 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,Z5833,Z1427,Z1427⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7312 u18 18),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3501⟩,⟨⟨Z680,Z4986,Z680,Z680⟩,⟨(R Z1657 u128 128),(R Z6738 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2613,(R (R Z7541 u18 18) u104 104),Z2613,Z2613⟩,Z3715⟩,⟨⟨(R u65 Z856 65),Z5308,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,(R Z6877 u104 104),Z1859,Z1859⟩,⟨Z2877,(R Z7763 u28 28),Z2877,Z2877⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30478 ok30478)
