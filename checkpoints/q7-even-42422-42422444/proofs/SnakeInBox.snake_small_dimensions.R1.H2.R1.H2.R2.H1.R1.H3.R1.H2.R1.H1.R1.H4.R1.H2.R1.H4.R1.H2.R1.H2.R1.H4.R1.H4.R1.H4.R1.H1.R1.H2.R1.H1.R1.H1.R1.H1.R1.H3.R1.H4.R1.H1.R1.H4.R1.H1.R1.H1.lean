import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s38289 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564711235595) (lf 7453232280287582666764) (lf 90117)) (node (lf 99517413499043) (lf 981877083783774248) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973270537) (lf 105558888153146) (lf 5973270537) (lf 5973270537)) (node (lf 974931) (lf 1130507970409906202) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 9329000506) (lf 6494019608349008805910) (lf 106507)) (node (lf 95669055742114) (lf 8855247897879028072492) (lf 95669055742114) (lf 95669055742114)) (node (lf 1071978770998051014) (lf 1116998268758032448) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3383707) (lf 1130507971886301232) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 1117019159478976523) (lf 1044931881579446308) (lf 10134659219)) (node (lf 97318390276241) (lf 1116992775226589236) (lf 97318390276241) (lf 97318390276241)) (node (lf 12765570287405265141786) (lf 131948912394326) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260743) (lf 138004280361054) (lf 3260743) (lf 3260743))) (node (node (lf 10537361557) (lf 864776896133988380) (lf 8191327239711350259754) (lf 10537361557)) (node (lf 434221) (lf 116560447045690) (lf 434221) (lf 434221)) (node (lf 131407277777063) (lf 1130534357481406472) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391859) (lf 7305703361494888349704) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335429) (lf 98965106901044) (lf 7453340366678639755276) (lf 1335429)) (node (lf 10847144907794593103878) (lf 7822338313941447966760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 6711590970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1103478676735262756) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 1035933474257109003) (lf 891795194960723990) (lf 112711552966797)) (node (lf 97318390243469) (lf 94564711350316) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1117004865827684428) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 1130514569895690302) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 8855193845887406506012) (lf 1071984265669754916) (lf 117108525670547)) (node (lf 12282405043) (lf 864790091213045812) (lf 12282405043) (lf 12282405043)) (node (lf 8265136760400524181660) (lf 1080987063388242016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490125) (lf 7305577260705321746440) (lf 3490125) (lf 3490125))) (node (node (lf 1564831) (lf 1080949679992782876) (lf 127555160637488) (lf 1564831)) (node (lf 4362592305) (lf 105565330948160) (lf 4362592305) (lf 4362592305)) (node (lf 136355549880550) (lf 134699570298892) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408255) (lf 7969876220142187741192) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630585349) (lf 12214951994) (lf 1044917586854330388) (lf 4630585349)) (node (lf 22542605918217) (lf 1080956277062549544) (lf 22542605918217) (lf 22542605918217)) (node (lf 12248998395249496195084) (lf 126450951569466) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136356019617974) (lf 1130496976098770982) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1302673) (lf 1035944469373550603) (lf 7453250302382673575962) (lf 1302673)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1035944469373567060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178789) (lf 1130534361507938372) (lf 3178789) (lf 3178789))) (node (node (lf 12282159251) (lf 7527082315773431414812) (lf 7453376409769309945894) (lf 12282159251)) (node (lf 105015642841255) (lf 8486457135990288580660) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177917086) (lf 1103458883646619656) (lf 122610177917086) (lf 122610177917086)) (node (lf 3318163) (lf 7305604282303086018568) (lf 3318163) (lf 3318163))) (node (node (lf 12953297041) (lf 8486276985408123666472) (lf 1044953873557159998) (lf 12953297041)) (node (lf 8338874188302428700867) (lf 116560447225940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957301805228) (lf 1103490770289606676) (lf 131957301805228) (lf 131957301805228)) (node (lf 1080949681536499740) (lf 1071931485487497224) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 7231862348606289805445) (lf 131953610252400) (lf 1044942875622146068) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 8855473075661373751336) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 981890277923536960) (lf 5436465227) (lf 5436465227)) (node (lf 137455329968348) (lf 1130534359494672422) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 5435957261) (lf 123154362826848) (lf 8191264180520473935898) (lf 5435957261)) (node (lf 62126769446957) (lf 1035922479409578028) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 1008926169741606998) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178801) (lf 138004280197194) (lf 3178801) (lf 3178801))) (node (node (lf 50029725442067) (lf 100066027929628) (lf 7231979454286396899370) (lf 50029725442067)) (node (lf 171531867521076) (lf 8486511179185817124916) (lf 171531867521076) (lf 171531867521076)) (node (lf 195719848542276) (lf 1103486371437723656) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359083) (lf 7231871349203642138632) (lf 3359083) (lf 3359083))) (node (node (lf 12013854883) (lf 100066832891944) (lf 8191327255104513048646) (lf 12013854883)) (node (lf 6912860231) (lf 123157516943456) (lf 6912860231) (lf 6912860231)) (node (lf 1080995317645164718) (lf 1130511268676403222) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1035920282332479528) (lf 666609716033650700) (lf 1035920282332479528) (lf 1035920282332479528))))) (node (node (node (node (lf 286727) (lf 94565113888779) (lf 7305676342096147333132) (lf 286727)) (node (lf 99517413499013) (lf 92366090747944) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352457) (lf 105560230330426) (lf 5973352457) (lf 5973352457)) (node (lf 2056437) (lf 1130512368456482842) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 136348770959418) (lf 7453277321781414592534) (lf 1155211)) (node (lf 95668988559498) (lf 954863188104085548) (lf 95668988559498) (lf 95668988559498)) (node (lf 7583965261) (lf 1080969471202246720) (lf 7583965261) (lf 7583965261)) (node (lf 3260681) (lf 1130514568956166192) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 6346436651858344083484) (lf 7453367401470543560740) (lf 14161207443)) (node (lf 132503030833297) (lf 98961818337332) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029609626) (lf 8486511200076538052698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457353) (lf 5460866824533992112136) (lf 3457353) (lf 3457353))) (node (node (lf 10537312397) (lf 864776897476165660) (lf 1071984266072408106) (lf 10537312397)) (node (lf 4362592315) (lf 12214632506) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 1130488178260787212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 8191147077034557440008) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 98965107015732) (lf 8781532961585907662860) (lf 1597575)) (node (lf 127005338443943) (lf 9150503887250951602216) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439491) (lf 136347495612474) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007253) (lf 1130511269615927332) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980976582794) (lf 1116998270033264704) (lf 7969903249436533407766) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 7822284272944942678060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1008918473428697164) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 1103512763341062206) (lf 3277077) (lf 3277077))) (node (node (lf 14295408773) (lf 7084324429206577840156) (lf 7305703377987562766374) (lf 14295408773)) (node (lf 12282388627) (lf 9150449850652492824628) (lf 12282388627) (lf 12282388627)) (node (lf 6510338135) (lf 9150621011627589025888) (lf 6510338135) (lf 6510338135)) (node (lf 3391829) (lf 6124994647185017716744) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 1116978477548732444) (lf 1071984266475061296) (lf 14966579355)) (node (lf 1597507) (lf 112162400550988) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465768) (lf 134705744805900) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 123154362793995) (lf 7453376393276635529224) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 2483200005) (lf 112162400985164) (lf 747678907372978196) (lf 2483200005)) (node (lf 3288670245) (lf 981877084857778216) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871749) (lf 1117024657037197370) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905775456473) (lf 1103489671985922086) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433739) (lf 119855827861590) (lf 7305703371390492999706) (lf 1433739)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 8265123246295321624660) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309861) (lf 1103500669249847366) (lf 3309861) (lf 3309861))) (node (node (lf 10134659209) (lf 8264952078723155656732) (lf 7969903258232626429990) (lf 10134659209)) (node (lf 135802505322647) (lf 981883680853770292) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818520) (lf 1103464381204840456) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473761) (lf 8781343808202534502408) (lf 3473761) (lf 3473761))) (node (node (lf 1843393) (lf 819754099502645288) (lf 909834882237677636) (lf 1843393)) (node (lf 5704884293) (lf 123157516910678) (lf 5704884293) (lf 5704884293)) (node (lf 7584211047) (lf 137998642053140) (lf 7584211047) (lf 7584211047)) (node (lf 774711504212951080) (lf 1044957168468213768) (lf 774711504212951080) (lf 774711504212951080)))) (node (node (node (lf 319495) (lf 105557411708939) (lf 1044953870738587668) (lf 319495)) (node (lf 1044928033423917192) (lf 9150666016837537234984) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 105560230510656) (lf 5302214727) (lf 5302214727)) (node (lf 210014640521278) (lf 1130511270018580522) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9731940489) (lf 1080987064931844192) (lf 1044953871141240858) (lf 9731940489)) (node (lf 91882494649641645491191848) (lf 9150666019036560490540) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120901717) (lf 1080983764853276758) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 134705073340496) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 864776894657544220) (lf 882798990822244394) (lf 85231410240267290920763402)) (node (lf 4228341803) (lf 1035926877187637300) (lf 4228341803) (lf 4228341803)) (node (lf 195719848296484) (lf 1130512367248523272) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506539) (lf 7969741112153366380552) (lf 3506539) (lf 3506539))) (node (node (lf 8338730055520019054755) (lf 100066833121320) (lf 1044953874362466378) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1117015865104990304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713616) (lf 1130514567211335702) (lf 202317723713616) (lf 202317723713616)) (node (lf 92368305733672) (lf 8781316788803793485836) (lf 92368305733672) (lf 92368305733672))))) (node (node (node (node (lf 548875) (lf 98965106671668) (lf 8191120057635816423436) (lf 548875)) (node (lf 810740302977712260) (lf 7822284270745919422504) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1103500666297057306) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 105562176667712) (lf 7453340372176197894166) (lf 1155085)) (node (lf 26941055131661) (lf 100067101720620) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 8265096220299510841420) (lf 6510223377) (lf 6510223377)) (node (lf 3244301) (lf 1130525564072607792) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 7084306414808068325404) (lf 7969903257133114802212) (lf 1220629)) (node (lf 7084346957107568115856) (lf 1035926877187293236) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853205) (lf 119853881786458) (lf 14832853205) (lf 14832853205)) (node (lf 3244363) (lf 6493884492663606050824) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 8486421093999130017820) (lf 7969876242132420296752) (lf 2080595991)) (node (lf 105565935550638) (lf 136351656640570) (lf 105565935550638) (lf 105565935550638)) (node (lf 8781695141208057757862) (lf 1130494775330652172) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3449251) (lf 7305766411889671651336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 1035926877187244043) (lf 8191264172823892541452) (lf 1335443)) (node (lf 6715398561535624495238) (lf 954855487093506088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 981896882577490058) (lf 119853881704506) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147495) (lf 134701180911652) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1035940071326973963) (lf 8191327228716233981974) (lf 253963)) (node (lf 1062946280693858444) (lf 8486367059599694495788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522515988) (lf 1117004865827799116) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 1103492972534120516) (lf 3277079) (lf 3277079))) (node (node (lf 7822230220957683957892) (lf 8264916049926136627228) (lf 8191147093527231856678) (lf 7822230220957683957892)) (node (lf 434197) (lf 8265060178308352278580) (lf 434197) (lf 434197)) (node (lf 6376054863) (lf 1080990361923141732) (lf 6376054863) (lf 6376054863)) (node (lf 3359063) (lf 7305586267904576503816) (lf 3359063) (lf 3359063))) (node (node (lf 1302685) (lf 9150666010240467468316) (lf 7969876249829001691198) (lf 1302685)) (node (lf 13624713411) (lf 112162400714828) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 1130485979774369812) (lf 58830516477995) (lf 58830516477995)) (node (lf 810733698323546123) (lf 1044943974328483848) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 11074084997) (lf 119858982379610) (lf 1044928581970771988) (lf 11074084997)) (node (lf 97318121824421) (lf 8486511172588747358248) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 9150503900445091135552) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521933528) (lf 1130514568285077542) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695879) (lf 126450683002891) (lf 7453340374375221149722) (lf 1695879)) (node (lf 11745452199) (lf 981879283478380588) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 1008922871877861460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260711) (lf 138004280164422) (lf 3260711) (lf 3260711))) (node (node (lf 14563860617) (lf 8855247889082935050268) (lf 999890383050244134) (lf 14563860617)) (node (lf 1107986125593821334) (lf 98963160743988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709958095064) (lf 1103472077786349576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391845) (lf 7305649318299359805448) (lf 3391845) (lf 3391845))) (node (node (lf 2617548835) (lf 7822230227550390878248) (lf 999906875724660804) (lf 2617548835)) (node (lf 117111747289283) (lf 131953610063958) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960527) (lf 1130488178931875862) (lf 7449960527) (lf 7449960527)) (node (lf 864783496760524840) (lf 6051198665889813790732) (lf 864783496760524840) (lf 864783496760524840)))) (node (node (node (lf 1368199) (lf 5771837451) (lf 7453178242589612261398) (lf 1368199)) (node (lf 32438747504683) (lf 7527082324569524437036) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 8486484164185122619456) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 131950455947364) (lf 8191102056431446442020) (lf 11879456905)) (node (lf 91882494649641645356941328) (lf 954863188640956468) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 16711885013) (lf 123152416637014) (lf 16711885013) (lf 16711885013)) (node (lf 3277113) (lf 134706147213392) (lf 3277113) (lf 3277113))) (node (node (lf 85232590957989897410068490) (lf 981870486714007580) (lf 891806190077001770) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 1035926877456089140) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400242012121219142) (lf 137997836746760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309935) (lf 6494019600652427411464) (lf 3309935) (lf 3309935))) (node (node (lf 55528357437477) (lf 1035927981128466472) (lf 127558247759952) (lf 55528357437477)) (node (lf 126457193447558) (lf 126456051875942) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192074417) (lf 1130525562327777302) (lf 132507192074417) (lf 132507192074417)) (node (lf 810742494416699403) (lf 6272586616372495335436) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028363) (lf 792710505600253964) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 864783494143279144) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829979607107) (lf 116554944118842) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1130534358689366042) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 1008911876090232843) (lf 882787995705966614) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 918828887084318764) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 981896874993303628) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 1130534360165761072) (lf 3211535) (lf 3211535))) (node (node (lf 10182981059645083369476) (lf 8043537106642709839900) (lf 972867685371740196) (lf 10182981059645083369476)) (node (lf 8855301943827497287824) (lf 7527136372163099492404) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101305037) (lf 1080983764853407834) (lf 15101305037) (lf 15101305037)) (node (lf 3375437) (lf 630578719991365640) (lf 3375437) (lf 3375437))) (node (node (lf 6375596055) (lf 8486457122796149047324) (lf 909823887121399856) (lf 6375596055)) (node (lf 105015575691422) (lf 981890284097585216) (lf 105015575691422) (lf 105015575691422)) (node (lf 136905372803303) (lf 1103489670241091596) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 8781505937789120135176) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 1116991672695062580) (lf 1044953870201716748) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1008898681950879784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 1117015860944044090) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 134705745002532) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 1117004866834595916) (lf 7969732114849716273178) (lf 647199)) (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195163) (lf 1130522266879852612) (lf 3195163) (lf 3195163))) (node (node (lf 1252047976952643590) (lf 9150359765465805717532) (lf 7305793449980110340134) (lf 1252047976952643590)) (node (lf 134152566751396) (lf 9150503893848021368884) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008928926708908190) (lf 1080990361923174502) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359067) (lf 8781325793804024987656) (lf 3359067) (lf 3359067))) (node (node (lf 15101075615) (lf 7822194198753371848744) (lf 909831583702794302) (lf 15101075615)) (node (lf 14161600707) (lf 981901279213862996) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 1130496974890811412) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 864776894657298443) (lf 8781559980984648679432) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221601413) (lf 126456052113510) (lf 7453340371076686266388) (lf 13221601413)) (node (lf 128104984289447) (lf 1035920280117870632) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472097464460) (lf 8486457142587358347328) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056413) (lf 1130525563401519142) (lf 2056413) (lf 2056413))) (node (node (lf 7600842271574581133446) (lf 1008926169741606923) (lf 7969876230037792391194) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1035922479141126188) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 1117009263874310228) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 138002265931850) (lf 3195179) (lf 3195179))) (node (node (lf 1777801) (lf 954863187030343708) (lf 1044957170481479718) (lf 1777801)) (node (lf 8120705077) (lf 981883681524891700) (lf 8120705077) (lf 8120705077)) (node (lf 7181492323) (lf 1103475376321282056) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 8191093033839028895752) (lf 3359079) (lf 3359079))) (node (node (lf 11476967587) (lf 8486313014205142695976) (lf 1071984267817238596) (lf 11476967587)) (node (lf 112163408068740) (lf 1035947773277290586) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957436235982) (lf 1130496975025029142) (lf 131957436235982) (lf 131957436235982)) (node (lf 92368305569832) (lf 7010429357724455305228) (lf 92368305569832) (lf 92368305569832)))) (node (node (node (lf 9740061023700435124228) (lf 9328951354) (lf 7453223278585886048278) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8264952087519248678956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1008911876761583680) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 1130522265135022122) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 126450951569419) (lf 1044928583044513828) (lf 1812111379)) (node (lf 106114751783081) (lf 100067638542388) (lf 106114751783081) (lf 106114751783081)) (node (lf 1558297154224275530) (lf 136347495727190) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 134705745428568) (lf 3277119) (lf 3277119))) (node (node (lf 981870491076804746) (lf 85769020981276) (lf 8191264189316566958122) (lf 981870491076804746)) (node (lf 483357) (lf 1116991671688314932) (lf 483357) (lf 483357)) (node (lf 131407277777123) (lf 1130525561388253192) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457393) (lf 765686708812726280) (lf 3457393) (lf 3457393))) (node (node (lf 88253503491431971867082756) (lf 864783491727310888) (lf 1071984269159415896) (lf 88253503491431971867082756)) (node (lf 5973270597) (lf 136351656640618) (lf 5973270597) (lf 5973270597)) (node (lf 132507124990128) (lf 1130493676758532122) (lf 132507124990128) (lf 132507124990128)) (node (lf 864785690750451723) (lf 8781343810401557757964) (lf 864785690750451723) (lf 864785690750451723)))))) (node (node (node (node (node (lf 155653) (lf 94567328940076) (lf 7969741114352389636108) (lf 155653)) (node (lf 99517413531813) (lf 1008898681950650408) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 981890277923356730) (lf 5973352517) (lf 5973352517)) (node (lf 811091) (lf 1103489671180615706) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 131948912001035) (lf 7453250300183650320406) (lf 221195)) (node (lf 783720904639398026) (lf 9150395803058917769260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434573) (lf 1035933474525855808) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178761) (lf 1103489672657010736) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 131948912394247) (lf 7231979450987862016036) (lf 10403094675)) (node (lf 132503030833321) (lf 864790088797077556) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610379350219) (lf 136347495776342) (lf 122610379350219) (lf 122610379350219)) (node (lf 3342663) (lf 1130534363252768862) (lf 3342663) (lf 3342663))) (node (node (lf 10537361549) (lf 8265006121918684200988) (lf 1044953872214982698) (lf 10537361549)) (node (lf 434205) (lf 12214517818) (lf 434205) (lf 434205)) (node (lf 135805324288199) (lf 1103463281961631756) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424627) (lf 7453277314084833198088) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597573) (lf 981883683873701940) (lf 7453367388276404027404) (lf 1597573)) (node (lf 100616656707747) (lf 918826688732299304) (lf 100616656707747) (lf 100616656707747)) (node (lf 113813212455107) (lf 126450683002938) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 1130500274499485732) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 105560230330379) (lf 7969885235038023893014) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1035922479140782124) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 8265123241897275113548) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 138001460625470) (lf 3178773) (lf 3178773))) (node (node (lf 12147990677) (lf 6641602571436743295004) (lf 7453250308979743342630) (lf 12147990677)) (node (lf 12148170915) (lf 8486367063997741006900) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 1117015860944076896) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 7453151213295266594824) (lf 3178833) (lf 3178833))) (node (node (lf 1826975) (lf 1116978477548617756) (lf 8191327243009885143088) (lf 1826975)) (node (lf 532529) (lf 1080969475899916352) (lf 532529) (lf 532529)) (node (lf 1117024664621465768) (lf 137998105182220) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3441023) (lf 8191237149027105013768) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409392645) (lf 105565331185728) (lf 7453178241490100633620) (lf 1409392645)) (node (lf 3288670247) (lf 1116985074618384424) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 1080990361923141690) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2039929) (lf 1103478676869480486) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 1080980467862077524) (lf 765696604417376282) (lf 1433745)) (node (lf 4228243495) (lf 954857684774584364) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 116555346788436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195173) (lf 1130514570432561222) (lf 3195173) (lf 3195173))) (node (node (lf 12282224791) (lf 7822230220953321111580) (lf 891803991053746214) (lf 12282224791)) (node (lf 105015642841239) (lf 954862084163272756) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 7453178234893030866952) (lf 3375457) (lf 3375457))) (node (node (lf 15101075613) (lf 774711501998358568) (lf 891820483728162884) (lf 15101075613)) (node (lf 1613893) (lf 1080980471016194132) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1103492969312894996) (lf 1957999) (lf 1957999)) (node (lf 1116978478555529244) (lf 8191327221019652587528) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1105927) (lf 131953610285168) (lf 909808493958610964) (lf 1105927)) (node (lf 128104984289417) (lf 9150620980841263448104) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1008911876090413120) (lf 5436465223) (lf 5436465223)) (node (lf 7449862207) (lf 1130500274902138922) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288473609) (lf 123152013983755) (lf 1044946174559731738) (lf 3288473609)) (node (lf 62125695672337) (lf 8855473077860397006892) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901719) (lf 119853479051350) (lf 8120901719) (lf 8120901719)) (node (lf 3211569) (lf 1130534361910591562) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 1035927980323160092) (lf 7453340383171314171946) (lf 50031738724379)) (node (lf 171531867521064) (lf 1008905279691817012) (lf 171531867521064) (lf 171531867521064)) (node (lf 195719848542244) (lf 1130507969201946632) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391851) (lf 7305658325498614562824) (lf 3391851) (lf 3391851))) (node (node (lf 15235080355) (lf 864791195288076328) (lf 1044953874094030918) (lf 15235080355)) (node (lf 6912925767) (lf 1035951071812173920) (lf 6912925767) (lf 6912925767)) (node (lf 131407076245678) (lf 1103490770423824406) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035920280117379083) (lf 7969660049559096819724) (lf 1035920280117379083) (lf 1035920280117379083))))) (node (node (node (node (lf 548871) (lf 94567328989228) (lf 7453250294686092181516) (lf 548871)) (node (lf 6641602578041397330052) (lf 1080956277062320168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1477229061658427460) (lf 1080969471201902650) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2007267) (lf 1103492969715548186) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 918839882200645643) (lf 7969786155846221561878) (lf 1269899)) (node (lf 1417261) (lf 100067101556780) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 1116998268758081600) (lf 5436448785) (lf 5436448785)) (node (lf 3293449) (lf 134701986218032) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 6641584557038233780252) (lf 7969876235535350530084) (lf 12013756563)) (node (lf 132504104607913) (lf 981883680853540916) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224362949183415074970) (lf 1008926170412744794) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490121) (lf 5534653800828964536328) (lf 3490121) (lf 3490121))) (node (node (lf 14832345229) (lf 8855301932278463594524) (lf 7453340386469849055280) (lf 14832345229)) (node (lf 4228341791) (lf 126456051843130) (lf 4228341791) (lf 4228341791)) (node (lf 135805189808295) (lf 1103472078054785036) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375481) (lf 1044931879700398088) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204363) (lf 98962757812235) (lf 7453376395475658784780) (lf 1204363)) (node (lf 127005875314855) (lf 954855485751328808) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043708269824413548682) (lf 1008926169741606970) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007221) (lf 1103490771363348516) (lf 2007221) (lf 2007221))) (node (node (lf 253969) (lf 981896878281670732) (lf 1044946174291296278) (lf 253969)) (node (lf 1062946280693907620) (lf 864785692227010604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 9150593979034708475980) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 1130534361105285182) (lf 3162391) (lf 3162391))) (node (node (lf 14295670933) (lf 7527046286976412385308) (lf 7453277330577507614758) (lf 14295670933)) (node (lf 1482805) (lf 7822338320538517733428) (lf 1482805) (lf 1482805)) (node (lf 6376087639) (lf 1080987063388291168) (lf 6376087639) (lf 6376087639)) (node (lf 3424597) (lf 6272568599774962565128) (lf 3424597) (lf 3424597))) (node (node (lf 12819095703) (lf 1035913683316555804) (lf 7305793463174249873470) (lf 12819095703)) (node (lf 5033730115) (lf 981896881167351884) (lf 5033730115) (lf 5033730115)) (node (lf 136355549880488) (lf 138004279689228) (lf 136355549880488) (lf 136355549880488)) (node (lf 756690508365234204) (lf 891787498379329544) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 4630683653) (lf 116560447463508) (lf 8191102047635353419796) (lf 4630683653)) (node (lf 26940786647049) (lf 8855419032465845207080) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 7822338327135587500096) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521933528) (lf 1103490771497566246) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695883) (lf 123154362794070) (lf 7453277323980437848090) (lf 1695883)) (node (lf 11879702695) (lf 1008900880974135340) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 8855419056655101018196) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162407) (lf 1103503967784779846) (lf 3162407) (lf 3162407))) (node (node (lf 14563860629) (lf 810733701544968220) (lf 1044946175365038118) (lf 14563860629)) (node (lf 855784546461073558) (lf 1008905279020646452) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457315920) (lf 1130485978969063432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490145) (lf 6125057697579801018376) (lf 3490145) (lf 3490145))) (node (node (lf 15101075601) (lf 810740295796162600) (lf 7969903274725300846660) (lf 15101075601)) (node (lf 6778626117) (lf 12214632534) (lf 6778626117) (lf 6778626117)) (node (lf 62129856897103) (lf 1103500665894404116) (lf 62129856897103) (lf 62129856897103)) (node (lf 810740301231980584) (lf 1071984263790706696) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 581639) (lf 112155286781963) (lf 1071984264596013076) (lf 581639)) (node (lf 1044931881915957384) (lf 819754099771080748) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 1080969471202082880) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 1103490771766001706) (lf 3162371) (lf 3162371))) (node (node (lf 1187981) (lf 1117015861950873696) (lf 6494001601647080685604) (lf 1187981)) (node (lf 91882494582086001678942224) (lf 100067638198324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 1117012562409111638) (lf 8120967257) (lf 8120967257)) (node (lf 3178809) (lf 138003608223824) (lf 3178809) (lf 3178809))) (node (node (lf 85232590831888008332066826) (lf 918820090991296540) (lf 7969876238833885413418) (lf 85232590831888008332066826)) (node (lf 4228341787) (lf 98963160858676) (lf 4228341787) (lf 4228341787)) (node (lf 1892455) (lf 1103492968507588616) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 8191102041038283653128) (lf 3162479) (lf 3162479))) (node (node (lf 1351717) (lf 981884785599922216) (lf 1044957172897398858) (lf 1351717)) (node (lf 127007486173379) (lf 126456051843172) (lf 127007486173379) (lf 127007486173379)) (node (lf 202317723713584) (lf 134700241387542) (lf 202317723713584) (lf 202317723713584)) (node (lf 1080956277062172679) (lf 6272568601973985820684) (lf 1080956277062172679) (lf 1080956277062172679))))) (node (node (node (node (lf 286739) (lf 98959939239947) (lf 1044928581433901068) (lf 286739)) (node (lf 810742502000967812) (lf 864783493203755048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50032947060803) (lf 1117004865827602490) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 1130522264061280282) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 105558888153099) (lf 8191210135125922136086) (lf 42334217805837)) (node (lf 24741897609229) (lf 1080963977670688812) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 8486457149184428113996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293453) (lf 134705745100848) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 7527028272577902870556) (lf 8191264186018032074788) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 98963160514612) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853197) (lf 1117012562409193562) (lf 14832853197) (lf 14832853197)) (node (lf 3260747) (lf 7231754255613330292744) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 9150503880653881835548) (lf 7453376415266868084784) (lf 4228112411)) (node (lf 105565935550622) (lf 918839889314283584) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076843046387410583718) (lf 1130496974353940492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473785) (lf 7453340364479616499720) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 98963160465419) (lf 8781559983183671934988) (lf 1597587)) (node (lf 8486285992611741450374) (lf 8855392010868080934952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 1080983764853276730) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 137999715794980) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 112157300195339) (lf 1044953870872805398) (lf 385035)) (node (lf 1433647) (lf 864785693569187884) (lf 1433647) (lf 1433647)) (node (lf 12544182333624451366932) (lf 8855473095452583051340) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 134703328395332) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 774704904525938716) (lf 1044931881713664038) (lf 1237015)) (node (lf 3557072917) (lf 918833286741590068) (lf 3557072917) (lf 3557072917)) (node (lf 6376054815) (lf 1117019159478976612) (lf 6376054815) (lf 6376054815)) (node (lf 3408215) (lf 7453160220494521352200) (lf 3408215) (lf 3408215))) (node (node (lf 12953313437) (lf 6641602578033813061672) (lf 1044942878440718398) (lf 12953313437)) (node (lf 14161584323) (lf 1080976072969683020) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 1130488178797658132) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100066028216348) (lf 8781541966586139164680) (lf 100066028216348) (lf 100066028216348)))) (node (node (node (lf 13221568645) (lf 123157517230176) (lf 7453277320681902964756) (lf 13221568645)) (node (lf 92919941079177) (lf 1008898682622050344) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097464516) (lf 954868679890862144) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905574121688) (lf 134701315129382) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1433759) (lf 131950455947350) (lf 855768596964950042) (lf 1433759)) (node (lf 12819226795) (lf 981879283881033772) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 8855446078252865290324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 1103512763877933126) (lf 3309863) (lf 3309863))) (node (node (lf 1220745) (lf 9150395794262824747036) (lf 127554489548838) (lf 1220745)) (node (lf 1107989974220062870) (lf 1080962874132316212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859683) (lf 1130493675550572552) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 7453223270889304653832) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 810740297675210792) (lf 127556502814788) (lf 2885984291)) (node (lf 117111747289221) (lf 136351656640598) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 1103472078725873686) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954855489039663144) (lf 6124985642184786214924) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 1630343) (lf 119852807700491) (lf 8191048005539336503318) (lf 1630343)) (node (lf 58827831877675) (lf 7822230229749414133804) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 981890278997311552) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 134701583564842) (lf 3227907) (lf 3227907))) (node (node (lf 1450129) (lf 131948912345099) (lf 1044926384021225508) (lf 1450129)) (node (lf 97318524526761) (lf 100067638427700) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950553) (lf 1080987063388209238) (lf 16711950553) (lf 16711950553)) (node (lf 3309881) (lf 138004682096720) (lf 3309881) (lf 3309881))) (node (node (lf 711654513434574986) (lf 1008892084880883740) (lf 7969885246033140170794) (lf 711654513434574986)) (node (lf 532539) (lf 8855473082258443518004) (lf 532539) (lf 532539)) (node (lf 13208400242012121219110) (lf 1103500665089097736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375473) (lf 7231889363602151653384) (lf 3375473) (lf 3375473))) (node (node (lf 55528894308389) (lf 100066833285160) (lf 1071978764487606352) (lf 55528894308389)) (node (lf 126457663250566) (lf 1080990366620844134) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507057856689) (lf 134705744887830) (lf 132507057856689) (lf 132507057856689)) (node (lf 810742500255236140) (lf 7010456379322219577356) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1106053) (lf 864790093830291508) (lf 7969786150348663422988) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 8486367057400671240232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1080980466318344250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1103473179177041956) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 105562176782400) (lf 7969876227838769135638) (lf 112711552868493)) (node (lf 97318390292621) (lf 954857684640153644) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1008918473160179788) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 1130511271360757822) (lf 3244303) (lf 3244303))) (node (node (lf 10537312403) (lf 8264898035527627112476) (lf 127554355331108) (lf 10537312403)) (node (lf 8855301943827363070096) (lf 7822284277342989189172) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832804045) (lf 1117012562409242714) (lf 14832804045) (lf 14832804045)) (node (lf 3391821) (lf 8781280757807751200776) (lf 3391821) (lf 3391821))) (node (node (lf 6375858207) (lf 8855392004271011168284) (lf 8191264192615101841456) (lf 6375858207)) (node (lf 1581121) (lf 1008911881861857344) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 1103490769752735756) (lf 132506789404841) (lf 132506789404841)) (node (lf 3416479) (lf 7305793433487435923464) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 1116991671687872523) (lf 1071984264059142156) (lf 872488965)) (node (lf 1384489) (lf 92365688324136) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 7114358842) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 138004279885860) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 116557292945492) (lf 6494001596149522546714) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 918828887755554860) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 981901273039814740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244315) (lf 1130525565414785092) (lf 3244315) (lf 3244315))) (node (node (lf 1252047977422446598) (lf 819754098697338908) (lf 7453367402570055188518) (lf 1252047977422446598)) (node (lf 134152566751380) (lf 954862082821095476) (lf 134152566751380) (lf 134152566751380)) (node (lf 123160269373598) (lf 1117019159479009382) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391835) (lf 6125012661583527231496) (lf 3391835) (lf 3391835))) (node (node (lf 1286289) (lf 774711500656181288) (lf 1044946176975650878) (lf 1286289)) (node (lf 15235342531) (lf 1008922876978135124) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 1130500273425743892) (lf 16175177933) (lf 16175177933)) (node (lf 85770967367708) (lf 972852292208951304) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 11074183301) (lf 126456052146278) (lf 7305793440084505690132) (lf 11074183301)) (node (lf 128104447402121) (lf 1080956277062664232) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 954868681233039424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 134705745018918) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 1035947767908483083) (lf 1044942876024799258) (lf 1187857)) (node (lf 16040583343) (lf 94565114347564) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 1080980466318524500) (lf 5973401685) (lf 5973401685)) (node (lf 3244331) (lf 1103503968053215306) (lf 3244331) (lf 3244331))) (node (node (lf 118757323341960) (lf 100066027814940) (lf 7453277332776530870314) (lf 118757323341960)) (node (lf 8120606761) (lf 981883681927544884) (lf 8120606761) (lf 8120606761)) (node (lf 15504007363) (lf 1130496974085505032) (lf 15504007363) (lf 15504007363)) (node (lf 3408231) (lf 1044925282630533128) (lf 3408231) (lf 3408231))) (node (node (lf 12013838499) (lf 810740299017388072) (lf 972886377069412422) (lf 12013838499)) (node (lf 116561454579844) (lf 119858982109274) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957436235950) (lf 1130500273559961622) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008898684568207400) (lf 7231790286609372577804) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 11342520453) (lf 126450682773515) (lf 7305658333195195957270) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 810742497637990444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 9150593972437638709312) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 1130525563669954602) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 1080990363466727526) (lf 7453277329477995986980) (lf 1812127763)) (node (lf 132503030849705) (lf 1035927981933772852) (lf 132503030849705) (lf 132503030849705)) (node (lf 1558297154224275482) (lf 126450951569494) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 138004280311896) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1080949679992553500) (lf 1044946175633473578) (lf 981871590588432522)) (node (lf 532533) (lf 9150666023434607001652) (lf 532533) (lf 532533)) (node (lf 128108608643271) (lf 134705744773128) (lf 128108608643271) (lf 128108608643271)) (node (lf 3482023) (lf 1044928581165465608) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414891845003001860) (lf 918826688061063208) (lf 1071984269562069086) (lf 88255274414891845003001860)) (node (lf 4765294601) (lf 1117024661198012528) (lf 4765294601) (lf 4765294601)) (node (lf 132507124957360) (lf 1130494776270176282) (lf 132507124957360) (lf 132507124957360)) (node (lf 94567328825388) (lf 7969732107153134878732) (lf 94567328825388) (lf 94567328825388)))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667403) (lf 7010528436916257636364) (lf 286725)) (node (lf 95119098552453) (lf 92365688094760) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 1008911876090232890) (lf 5436383241) (lf 5436383241)) (node (lf 1666396739890462770) (lf 1130511268944838682) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 352267) (lf 136348502523962) (lf 7969759134248457289750) (lf 352267)) (node (lf 95669055742090) (lf 100067101327404) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510223439) (lf 8855473088855513284672) (lf 6510223439) (lf 6510223439)) (node (lf 3211529) (lf 1103490772168654896) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 131948912394251) (lf 7453340379872779288612) (lf 10403111059)) (node (lf 106114751766673) (lf 918833285130829876) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 1117024657037197398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408201) (lf 134706148212846) (lf 3408201) (lf 3408201))) (node (node (lf 86322065875085) (lf 864776897073512476) (lf 1044957170749915178) (lf 86322065875085)) (node (lf 368669) (lf 119858981978170) (lf 368669) (lf 368669)) (node (lf 128108608413863) (lf 1130484879725854732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473779) (lf 792708306576998408) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1204359) (lf 981883680853491723) (lf 882782498147827724) (lf 1204359)) (node (lf 127004935774371) (lf 918826689671823400) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410416455883) (lf 7114244154) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 1130507971080994852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 1080969472745799744) (lf 8191246163922941165590) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 94565114003500) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 8855419052257054507084) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 1130525565012131902) (lf 3195157) (lf 3195157))) (node (node (lf 14295474325) (lf 819749700650762268) (lf 1044928583178731558) (lf 14295474325)) (node (lf 12148170899) (lf 864790091615698996) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034775) (lf 1035951066711900256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342673) (lf 666607517010395144) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 9150593952646429409308) (lf 1044953872617635888) (lf 10671579287)) (node (lf 12953575601) (lf 1116998272918945856) (lf 12953575601) (lf 12953575601)) (node (lf 131957033582760) (lf 1103500665357533196) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473791) (lf 1044942874816839688) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483134469) (lf 105565330604043) (lf 7969732111551181389844) (lf 2483134469)) (node (lf 26940786663433) (lf 981877084455125032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 131948912394298) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147481) (lf 1130500274633703462) (lf 8121147481) (lf 8121147481))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 7969759136447480545306) (lf 1695889)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1080980466318360660) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 134703462613062) (lf 3227941) (lf 3227941))) (node (node (lf 819742003734659206) (lf 810733700605444124) (lf 7969885243834116915238) (lf 819742003734659206)) (node (lf 105015642742935) (lf 8855392017465150701620) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 1103463281693196296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408225) (lf 693629114774667272) (lf 3408225) (lf 3408225))) (node (node (lf 1581201) (lf 8855211866882985787432) (lf 7969885260326791331908) (lf 1581201)) (node (lf 46734412128323) (lf 1117009268035223636) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856929895) (lf 1130514567077117972) (lf 62129856929895) (lf 62129856929895)) (node (lf 774711497837576199) (lf 1044953869933281288) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 73735) (lf 136351656763512) (lf 7969903248337021779988) (lf 73735)) (node (lf 792726454291169416) (lf 1080956277062713384) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 105559827857472) (lf 6376005711) (lf 6376005711)) (node (lf 210014640652382) (lf 1130507971483648042) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5435957257) (lf 1035951068658057312) (lf 127553684242458) (lf 5435957257)) (node (lf 62126769446953) (lf 1080958476085968940) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288981) (lf 1035947767908483158) (lf 6510288981) (lf 6510288981)) (node (lf 3244337) (lf 134704670638160) (lf 3244337) (lf 3244337))) (node (node (lf 32437673615379) (lf 100066027978780) (lf 8781505956480817807402) (lf 32437673615379)) (node (lf 1405189058732654632) (lf 8855446060660679245876) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1603336999258325028) (lf 1103489669972656136) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 7453232278088559411208) (lf 3441003) (lf 3441003))) (node (node (lf 12013887651) (lf 918834390816620584) (lf 1044957172628963398) (lf 12013887651)) (node (lf 56630151012419) (lf 123157516992608) (lf 56630151012419) (lf 56630151012419)) (node (lf 1974385) (lf 1130512368188047382) (lf 1974385) (lf 1974385)) (node (lf 1035920282600914984) (lf 8191020978444014092300) (lf 1035920282600914984) (lf 1035920282600914984))))) (node (node (node (node (lf 155659) (lf 100067638829108) (lf 765688907835981836) (lf 155659)) (node (lf 810742502202319010) (lf 1116985074618155048) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477229060987322376) (lf 1116998268757737530) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2007251) (lf 1130514567479771162) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 954868683179196480) (lf 1044931880639922198) (lf 1400971)) (node (lf 26941055131685) (lf 100067101671468) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 9150666030031676768320) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 138000521101360) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 819747501627473948) (lf 7453376408669798318116) (lf 14161240211)) (node (lf 132503030800529) (lf 1008905279020417076) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956382669815962) (lf 8855446081551400173658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162443) (lf 5682227753418909384712) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 9150449837458353291292) (lf 7453367408067613327408) (lf 990878240020267148)) (node (lf 11732417495893935505438) (lf 12214681658) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266394310) (lf 1130493675819008012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408249) (lf 8781442887394336833544) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335435) (lf 98965375451188) (lf 891789697402585100) (lf 1335435)) (node (lf 127005875298467) (lf 8265096200508301541416) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 119853479051322) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 1130512369127571492) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 1008918476045942860) (lf 999881586957221910) (lf 385041)) (node (lf 1062946280693907596) (lf 8265006130714777223212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 1035940071327170636) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 1103490773510832196) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 792724799251415078) (lf 117108525670533)) (node (lf 3557187621) (lf 918833285802065972) (lf 3557187621) (lf 3557187621)) (node (lf 6376087631) (lf 1117015860944126048) (lf 6376087631) (lf 6376087631)) (node (lf 3473749) (lf 6493929528659879837704) (lf 3473749) (lf 3473749))) (node (node (lf 14966579351) (lf 8855473069064303984668) (lf 7453367415764194721854) (lf 14966579351)) (node (lf 5033746499) (lf 112162400665676) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801099) (lf 1103512759985618956) (lf 61030076801099) (lf 61030076801099)) (node (lf 774704907143184412) (lf 7969885227341442498568) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9463472261) (lf 12214919254) (lf 6494019607249497178132) (lf 9463472261)) (node (lf 2751766537) (lf 9150566937645734903848) (lf 2751766537) (lf 2751766537)) (node (lf 121509793849485) (lf 918839882871832640) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905708437736) (lf 1130512369261789222) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302663) (lf 123151745466379) (lf 792718202181648410) (lf 1302663)) (node (lf 12819243183) (lf 94564711579692) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 1008922871475208276) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211559) (lf 1130525565549002822) (lf 3211559) (lf 3211559))) (node (node (lf 1237129) (lf 8486313007608072929308) (lf 8781559997477323096102) (lf 1237129)) (node (lf 1107989974220161190) (lf 98962758090804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556769360) (lf 1103466580228128776) (lf 193520556769360) (lf 193520556769360)) (node (lf 3514795) (lf 6493992579054663139336) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880251736208) (lf 7084360464600666636328) (lf 1044946177378304068) (lf 1008911880251736208)) (node (lf 6778691653) (lf 126456051843158) (lf 6778691653) (lf 6778691653)) (node (lf 7584211023) (lf 1130525562193559572) (lf 7584211023) (lf 7584211023)) (node (lf 100066833522728) (lf 5534689831825006821388) (lf 100066833522728) (lf 100066833522728)))) (node (node (node (lf 1122439) (lf 116553870163979) (lf 6493947550754970746902) (lf 1122439)) (node (lf 1044931881915941000) (lf 810742494819418156) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 1116998268757917760) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 1130512369530224682) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 1117015860944044043) (lf 7453232293481722200100) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 864791196093382708) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930389) (lf 123152013983830) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211577) (lf 16443572304) (lf 3211577) (lf 3211577))) (node (node (lf 85232590957989897477251082) (lf 954848888547131420) (lf 1044942877098541098) (lf 85232590957989897477251082)) (node (lf 3959775259) (lf 1080962874132430900) (lf 3959775259) (lf 3959775259)) (node (lf 61029808365639) (lf 1130514566271811592) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244399) (lf 1044926382142177288) (lf 3244399) (lf 3244399))) (node (node (lf 55528894275619) (lf 1008906383364194344) (lf 1071984268219891786) (lf 55528894275619)) (node (lf 113263053914246) (lf 131953610063972) (lf 113263053914246) (lf 113263053914246)) (node (lf 1657386792661942320) (lf 137998776270870) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1080956278606266408) (lf 7453160222693544607756) (lf 1080956278606266408) (lf 1080956278606266408))))) (node (node (node (node (lf 548883) (lf 98965375107124) (lf 8781415867995595816972) (lf 548883)) (node (lf 810742502202318980) (lf 8043645199630836695080) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979623499) (lf 116554004594746) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 981890277923356683) (lf 7305793441184017317910) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 1116992774689718316) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 8855392030659290234956) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 138004279984176) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931262867980292) (lf 7822176177757792567324) (lf 1044946175230820388) (lf 10182836931262867980292)) (node (lf 8855234388183685070992) (lf 1080962874132086836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853149) (lf 1035947768177016922) (lf 14832853149) (lf 14832853149)) (node (lf 3293515) (lf 7305541231908302716936) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 954848888681562140) (lf 891809488611885104) (lf 6375596059)) (node (lf 105565935485086) (lf 954868686333313088) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870068535266164902) (lf 1130500272888872972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506553) (lf 855758701360300040) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 1080962875676033076) (lf 972854491232206860) (lf 1597603)) (node (lf 8486322021408760414342) (lf 9150539916047970631720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 1117012562409111610) (lf 1679437) (lf 1679437)) (node (lf 974951) (lf 1103500666968145956) (lf 974951) (lf 974951))) (node (node (lf 253959) (lf 1080976068271767563) (lf 1044957169407737878) (lf 253959)) (node (lf 3288719403) (lf 8855301941074556616748) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 9150621000632472748108) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326231) (lf 138001863278660) (lf 3326231) (lf 3326231))) (node (node (lf 1252017190627065862) (lf 8486276978811053899804) (lf 7231979452087373643814) (lf 1252017190627065862)) (node (lf 3557072917) (lf 8486421107193269551156) (lf 3557072917) (lf 3557072917)) (node (lf 123710025195727) (lf 136347495776356) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424599) (lf 675614716265152520) (lf 3424599) (lf 3424599))) (node (node (lf 1581215) (lf 774711498777133096) (lf 7453376422963449479230) (lf 1581215)) (node (lf 15235326147) (lf 1117004869988712524) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 1103472078591655956) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85765799510027) (lf 909801896888844296) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 10000375941) (lf 12214919268) (lf 1044931880505704468) (lf 10000375941)) (node (lf 128104447402149) (lf 8855446054063609479208) (lf 128104447402149) (lf 128104447402149)) (node (lf 990904631520952460) (lf 8265096213702441074752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056411) (lf 137999850012710) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 136348502523990) (lf 8191210137324945391642) (lf 1695903)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 9150593983432754987092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326247) (lf 1130534361642156102) (lf 3326247) (lf 3326247))) (node (node (lf 1777813) (lf 100066027585564) (lf 8191327237512327004198) (lf 1777813)) (node (lf 9076653868811560468630) (lf 1116991671688151092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 1103473177297993736) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 738665111048454152) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 8264952085320225423400) (lf 8191327254005001420868) (lf 2886000675)) (node (lf 116561924366530) (lf 1008926175513018458) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507192058063) (lf 1130493676490096662) (lf 132507192058063) (lf 132507192058063)) (node (lf 954855489308098600) (lf 6272559594774731063308) (lf 954855489308098600) (lf 954855489308098600)))) (node (node (node (lf 1122313) (lf 119856096297018) (lf 1044919786011836438) (lf 1122313)) (node (lf 58827831894059) (lf 810742496698466348) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1008911876358930496) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 138000118448170) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 136348770959460) (lf 7453250307880231714852) (lf 1204243)) (node (lf 106114751783085) (lf 981884786405228596) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 1117015860944044118) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211583) (lf 1103503968992739416) (lf 3211583) (lf 3211583))) (node (node (lf 8043492070650799079562) (lf 85768618328092) (lf 909820588586516522) (lf 8043492070650799079562)) (node (lf 483381) (lf 9150620987438333214772) (lf 483381) (lf 483381)) (node (lf 13208400238163494748198) (lf 1130522262853320712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408241) (lf 7305676339897124077576) (lf 3408241) (lf 3408241))) (node (node (lf 55528894341157) (lf 1080963977402253352) (lf 130857453862992) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1117019163639873638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507124990184) (lf 138004279771158) (lf 132507124990184) (lf 132507124990184)) (node (lf 94561892663307) (lf 7453178237092054122508) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 1138821) (lf 918833285130780683) (lf 1044931879968833548) (lf 1138821)) (node (lf 10847144904496058220550) (lf 864783494545932328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 1117009263874179130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 105562445217856) (lf 1044942875756363798) (lf 95118293049477)) (node (lf 130304007577771) (lf 94563771826220) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 112156897624140) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 1103490773108179006) (lf 3260687) (lf 3260687))) (node (node (lf 12147925139) (lf 756690506016423964) (lf 1044953871812329508) (lf 12147925139)) (node (lf 1466419) (lf 864790090273521716) (lf 1466419) (lf 1466419)) (node (lf 14832803997) (lf 1035951066443448416) (lf 14832803997) (lf 14832803997)) (node (lf 3440973) (lf 6124985639985762959368) (lf 3440973) (lf 3440973))) (node (node (lf 1302683) (lf 1008892084881113116) (lf 8781560002974881234992) (lf 1302683)) (node (lf 532543) (lf 105565330899008) (lf 532543) (lf 532543)) (node (lf 136904835915945) (lf 1130512367516958732) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359103) (lf 7453367386077380771848) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1409359877) (lf 1116991672963498036) (lf 7305586274501646270484) (lf 1409359877)) (node (lf 26940786663461) (lf 1035920280117755944) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 131948912345146) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 1103512761596231716) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 116554004594699) (lf 7453232287984164061210) (lf 1187979)) (node (lf 3154468903) (lf 918828888695078956) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 1008922871206690900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277083) (lf 134705745264708) (lf 3277083) (lf 3277083))) (node (node (lf 10256777031044682629126) (lf 810733698726395932) (lf 882796791798988838) (lf 10256777031044682629126)) (node (lf 1098977826827436180) (lf 8265096207105371308084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 9150666050922397696102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440987) (lf 6272586614173472079880) (lf 3440987) (lf 3440987))) (node (node (lf 1581213) (lf 8043555127638289121320) (lf 127556100161598) (lf 1581213)) (node (lf 14161633475) (lf 116560447176788) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 1130507970007253012) (lf 16175177901) (lf 16175177901)) (node (lf 1008892087498440732) (lf 999873890375827464) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 13221666949) (lf 12214919274) (lf 882786896194338836) (lf 13221666949)) (node (lf 97318121808009) (lf 1116985074618499112) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970472097415308) (lf 8855392024062220468288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007261) (lf 138004279902246) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 119853881704455) (lf 7453376403172240179226) (lf 1140957193)) (node (lf 1450033) (lf 1080958476085919788) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 1117009263874359380) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260715) (lf 1130525565817438282) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 981884784794615836) (lf 7969786166841337839658) (lf 1269787)) (node (lf 8120705065) (lf 9150566944242804670516) (lf 8120705065) (lf 8120705065)) (node (lf 15504007331) (lf 1103478674856214536) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 6272640657369000624136) (lf 3424615) (lf 3424615))) (node (node (lf 15235063971) (lf 8855247895680004816936) (lf 999907975236288582) (lf 15235063971)) (node (lf 116561924366468) (lf 1080983769551077466) (lf 116561924366468) (lf 116561924366468)) (node (lf 1080995317645164718) (lf 1130507970141470742) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 92368037249064) (lf 7305577262904345001996) (lf 92368037249064) (lf 92368037249064)))) (node (node (node (lf 11342585993) (lf 7114014727) (lf 7453232285785140805654) (lf 11342585993)) (node (lf 90068884532267570048622602) (lf 8486313016404165951532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 1035933474257403968) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 138004279935018) (lf 3449251) (lf 3449251))) (node (node (lf 3422773267) (lf 1080990361923141643) (lf 7969786163542802956324) (lf 3422773267)) (node (lf 132504104607919) (lf 100067638591540) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224209946) (lf 1080990361923141718) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211591) (lf 1103512765085892696) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 1116978477548388380) (lf 8781559999676346351658) (lf 1286173)) (node (lf 532525) (lf 105565330604090) (lf 532525) (lf 532525)) (node (lf 135805726957799) (lf 138004279656456) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506545) (lf 8781415865796572561416) (lf 3506545) (lf 3506545))) (node (node (lf 95119098552483) (lf 954855485616898088) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352519) (lf 918839882200645690) (lf 5973352519) (lf 5973352519)) (node (lf 132506990739632) (lf 1130496975293464602) (lf 132506990739632) (lf 132506990739632)) (node (lf 981879282806915079) (lf 1044925282898968588) (lf 981879282806915079) (lf 981879282806915079)))))) (node (node (node (node (node (lf 548869) (lf 1035922481624170540) (lf 7231889365801174908940) (lf 548869)) (node (lf 99517145063557) (lf 1035920280117526568) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973254153) (lf 105559827677242) (lf 5973254153) (lf 5973254153)) (node (lf 2023669) (lf 1103490770692259866) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 136347495383051) (lf 7305703369191469744150) (lf 614411)) (node (lf 94569476931722) (lf 864791195556511788) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510223437) (lf 9150620994035402981440) (lf 6510223437) (lf 6510223437)) (node (lf 3227913) (lf 1130512369932877872) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 1117024658043895920) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 132504104607917) (lf 954862082686664756) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 1008926170010091610) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424585) (lf 138004683096174) (lf 3424585) (lf 3424585))) (node (node (lf 121506572230797) (lf 8486367050803601473564) (lf 8781650071668893925418) (lf 121506572230797)) (node (lf 1564735) (lf 123157516910650) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 1130485979237498892) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506547) (lf 7969786148149640167432) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335431) (lf 1008905281637974068) (lf 7969876222341210996748) (lf 1335431)) (node (lf 100617059377319) (lf 8855355982071061905448) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221763) (lf 131948912230458) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 1103489671851704356) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 1080969471201902603) (lf 909809593470238742) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1116987273641410604) (lf 130303739076749) (lf 130303739076749)) (node (lf 981901281160872082) (lf 9150566957436944203852) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227925) (lf 138004280098878) (lf 3227925) (lf 3227925))) (node (node (lf 12147925125) (lf 774704901707366428) (lf 7231916401692590342182) (lf 12147925125)) (node (lf 12282388643) (lf 8855301945472603127860) (lf 12282388643) (lf 12282388643)) (node (lf 6510338139) (lf 8855473106447699329120) (lf 6510338139) (lf 6510338139)) (node (lf 3375445) (lf 8781316786604770230280) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 1080949679992897564) (lf 1044957171152568368) (lf 12819095707)) (node (lf 12953567408) (lf 954875283403079756) (lf 12953567408) (lf 12953567408)) (node (lf 136355080093864) (lf 1130525561656688652) (lf 136355080093864) (lf 136355080093864)) (node (lf 3506559) (lf 8781532959386884407304) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630618117) (lf 105565331218496) (lf 7453232284685629177876) (lf 4630618117)) (node (lf 2751782921) (lf 8486484150990983086120) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 136347495776314) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 206716307161176) (lf 1130507971215212582) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302667) (lf 1117009263874179083) (lf 1044928582373425178) (lf 1302667)) (node (lf 7449600047) (lf 954857685714108460) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1117009263874195540) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260709) (lf 138001997496390) (lf 3260709) (lf 3260709))) (node (node (lf 1237141) (lf 8043591149838238384156) (lf 909818389563260966) (lf 1237141)) (node (lf 135802505322663) (lf 9150539922645040398388) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457315920) (lf 1130484879457419272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440993) (lf 1044919785072312328) (lf 3440993) (lf 3440993))) (node (node (lf 1843345) (lf 9150359772062875484200) (lf 1044943978355015748) (lf 1843345)) (node (lf 55531042021443) (lf 119858981978198) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584211051) (lf 134700107169812) (lf 7584211051) (lf 7584211051)) (node (lf 774711497837576203) (lf 8781623031379431981064) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 188423) (lf 136351656640523) (lf 127553281589268) (lf 188423)) (node (lf 1044931881915957412) (lf 1116985074618548264) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 1035933474257289280) (lf 7449747535) (lf 7449747535)) (node (lf 210014640652350) (lf 1103489672254357546) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5436219409) (lf 1035951066443415563) (lf 8191327230915257237530) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1116987273641803820) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 119853881704534) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260721) (lf 138003205521488) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 1116992773615976476) (lf 7453367404769078444074) (lf 50031738740763)) (node (lf 4228341811) (lf 9150593965840568942644) (lf 4228341811) (lf 4228341811)) (node (lf 1603336999258325028) (lf 1103490769484300296) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 747672310303211528) (lf 3457387) (lf 3457387))) (node (node (lf 15235113123) (lf 954863187835650088) (lf 999910174259544138) (lf 15235113123)) (node (lf 56630687948871) (lf 1080987068085960800) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856716849) (lf 1103492969447112726) (lf 62129856716849) (lf 62129856716849)) (node (lf 92368037298216) (lf 1044916486805815308) (lf 92368037298216) (lf 92368037298216))))) (node (node (node (node (lf 286731) (lf 100067638149131) (lf 7969759128750899150860) (lf 286731)) (node (lf 774711505958748292) (lf 7527136365566029725736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229061658411016) (lf 981896874993221690) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2007219) (lf 137999044706330) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 954868679756480523) (lf 8781442895090918227990) (lf 1663115)) (node (lf 3288703019) (lf 1035927981396901932) (lf 3288703019) (lf 3288703019)) (node (lf 7584096337) (lf 954875276960628812) (lf 7584096337) (lf 7584096337)) (node (lf 3195149) (lf 1103500667773452336) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 756690503197851676) (lf 909817290051633188) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 98962757861428) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 3195211) (lf 6124949611188743929864) (lf 3195211) (lf 3195211))) (node (node (lf 1302559) (lf 8043699236229295472668) (lf 882802289357127728) (lf 1302559)) (node (lf 106115691372719) (lf 131953610063930) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394278) (lf 1103473177566429196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424633) (lf 7231979435594699227144) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 1035926879402246196) (lf 7969885229540465754124) (lf 1597579)) (node (lf 127005875364007) (lf 954855486690852904) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 1035947767908483130) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991351) (lf 1130514568150859812) (lf 991351) (lf 991351))) (node (node (lf 647185) (lf 112156897542155) (lf 127553415806998) (lf 647185)) (node (lf 1062944631225090188) (lf 864785693166534700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 1080976068271964236) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 1130512371275055172) (lf 3227927) (lf 3227927))) (node (node (lf 117110136348821) (lf 774704903586414620) (lf 7969786164642314584102) (lf 117110136348821)) (node (lf 434213) (lf 8043699249423435006004) (lf 434213) (lf 434213)) (node (lf 6376087583) (lf 9150666047623862812768) (lf 6376087583) (lf 6376087583)) (node (lf 3490133) (lf 7231799291609604079624) (lf 3490133) (lf 3490133))) (node (node (lf 14966841503) (lf 1116978477548781596) (lf 882809985938522174) (lf 14966841503)) (node (lf 13356277955) (lf 1035940076695896140) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 1130534357749841932) (lf 61030076604459) (lf 61030076604459)) (node (lf 810733703893778460) (lf 8191246156226359771144) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 10000343173) (lf 119858982346842) (lf 7453250299084138692628) (lf 10000343173)) (node (lf 3288670217) (lf 1008898682219397160) (lf 3288670217) (lf 3288670217)) (node (lf 121509793800333) (lf 918839883811356736) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905708437720) (lf 1103492970520854566) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433735) (lf 126452897726550) (lf 8191147086930162090010) (lf 1433735)) (node (lf 16040468655) (lf 1116987273641639980) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 8486511196778003169364) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227943) (lf 134705745281094) (lf 3227943) (lf 3227943))) (node (node (lf 1777815) (lf 810733701947621404) (lf 972868784883367974) (lf 1777815)) (node (lf 1107989974220161174) (lf 1035926877187522612) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321433) (lf 1130488177992351752) (lf 15101321433) (lf 15101321433)) (node (lf 3375461) (lf 7231862342004387381256) (lf 3375461) (lf 3375461))) (node (node (lf 1335331) (lf 7527082322370501181480) (lf 972885277557784644) (lf 1335331)) (node (lf 55531042086981) (lf 12214681686) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960551) (lf 1130534358286712852) (lf 7449960551) (lf 7449960551)) (node (lf 100066832744459) (lf 5682263784414951669772) (lf 100066832744459) (lf 100066832744459)))) (node (node (node (lf 1237127) (lf 9060401210) (lf 7010456384819777716246) (lf 1237127)) (node (lf 1400875) (lf 7084360466799689891884) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 981890278594658368) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 1103492970789290026) (lf 3195139) (lf 3195139))) (node (node (lf 1187977) (lf 126450683117579) (lf 747687703466000420) (lf 1187977)) (node (lf 91882494649641645491159056) (lf 918834391621926964) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101272277) (lf 1035951066443415638) (lf 15101272277) (lf 15101272277)) (node (lf 3227961) (lf 16846225488) (lf 3227961) (lf 3227961))) (node (node (lf 85232590957988797898440714) (lf 85767678803996) (lf 7453376411968333201450) (lf 85232590957988797898440714)) (node (lf 34638576050203) (lf 1116991671688265780) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 134699301863432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 8781397851398063046664) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 100066833236008) (lf 127557845057616) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 136351656640612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723467824) (lf 1103500666028621846) (lf 202317723467824) (lf 202317723467824)) (node (lf 1080956277062172683) (lf 1044917586317459468) (lf 1080956277062172683) (lf 1080956277062172683))))) (node (node (node (node (lf 548899) (lf 864790093561856052) (lf 7453277316283856453644) (lf 548899)) (node (lf 1368103) (lf 8265006128515753967656) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1008922871206674490) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 138004279803930) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 1008911878707740736) (lf 7453367393773962166294) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 864785690750566444) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 1103512762401538096) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046450943836164) (lf 756690505076899868) (lf 8781559996377811468324) (lf 10182981046450943836164)) (node (lf 8855301943827497320592) (lf 1116991671687921716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101305045) (lf 8855473103149164445786) (lf 15101305045) (lf 15101305045)) (node (lf 3342667) (lf 7453115184498247565320) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 7969885249331675054128) (lf 4228112407)) (node (lf 864796144030826654) (lf 105565330784320) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870067985174806694) (lf 1130507969470382092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 7969849198544423469064) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 1080962874132037643) (lf 8191327223218675843084) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 981877083784003624) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 123152013983802) (lf 44535388921925) (lf 44535388921925)) (node (lf 974935) (lf 1130525563267301412) (lf 974935) (lf 974935))) (node (node (lf 385055) (lf 1080976070084001868) (lf 7453223280784909303834) (lf 385055)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1117004865827848268) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 1103500669115629636) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 774704904928591900) (lf 7453340380972290916390) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 8855355988668131672116) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269373646) (lf 1117024657037197412) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490135) (lf 8191029983444245594120) (lf 3490135) (lf 3490135))) (node (node (lf 1843359) (lf 7084324435803647606824) (lf 891817185193279550) (lf 1843359)) (node (lf 13624729795) (lf 116560447062100) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 1130494775867523092) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85771235573788) (lf 7969903241739952013320) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 11074117765) (lf 12214952036) (lf 8781442893991406600212) (lf 11074117765)) (node (lf 97318121824393) (lf 9150593959243499175976) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062962225558880396) (lf 954868680830386240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 1103500667102363686) (lf 2056429) (lf 2056429))) (node (node (lf 1695919) (lf 136347495612427) (lf 882790194729222170) (lf 1695919)) (node (lf 12819226791) (lf 1008900881242652716) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1080980466318475348) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 134703731048522) (lf 3162411) (lf 3162411))) (node (node (lf 14563844233) (lf 864791194482769948) (lf 1044953871946547238) (lf 14563844233)) (node (lf 4362510377) (lf 8265123228703135580212) (lf 4362510377) (lf 4362510377)) (node (lf 7181475939) (lf 1130494775062216712) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 7969732104954111623176) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 810740298614734888) (lf 1044953873959813188) (lf 11208532131)) (node (lf 954875284410613892) (lf 119858982060122) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192058031) (lf 1130494776001740822) (lf 132507192058031) (lf 132507192058031)) (node (lf 92368037134376) (lf 6493920523659648335884) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 2751602697) (lf 123154362794042) (lf 7231862349700968775702) (lf 2751602697)) (node (lf 58827831861283) (lf 8043591158634331406380) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 8486511185782886891584) (lf 14966972619) (lf 14966972619)) (node (lf 3285391) (lf 1103500667370799146) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 126450951569415) (lf 7969759141945038684196) (lf 1543675923)) (node (lf 132503030849709) (lf 1008906384169500724) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 131948912345174) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 1130525566756962392) (lf 3244351) (lf 3244351))) (node (node (lf 981871590655615114) (lf 1035913683047759900) (lf 7969903260431649685546) (lf 981871590655615114)) (node (lf 483373) (lf 1080962874132480052) (lf 483373) (lf 483373)) (node (lf 13208400242012120989734) (lf 1103503963624030216) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3441009) (lf 7453250292487068925960) (lf 3441009) (lf 3441009))) (node (node (lf 55528894275589) (lf 1116992774421282856) (lf 1044957173836922968) (lf 55528894275589)) (node (lf 5436399685) (lf 131953610063978) (lf 5436399685) (lf 5436399685)) (node (lf 1085498367919587504) (lf 1130534358420930582) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 94567328596012) (lf 8191048000041778364428) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 1204357) (lf 954862086109429812) (lf 7231979437793722482700) (lf 1204357)) (node (lf 10847144907794660253702) (lf 8855301938875533361192) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385855918090) (lf 123151745466426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 1130496975964553252) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1035933476472012864) (lf 7453376400973216923670) (lf 112711552835717)) (node (lf 95119232770189) (lf 981879282807029804) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1080976068271849548) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 1130512370872401982) (lf 3293455) (lf 3293455))) (node (node (lf 14295408787) (lf 756690506419077148) (lf 1044957170347261988) (lf 14295408787)) (node (lf 3959857203) (lf 8265006135112823734324) (lf 3959857203) (lf 3959857203)) (node (lf 14832738461) (lf 123152416669792) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 7231790284410349322248) (lf 3457357) (lf 3457357))) (node (node (lf 1302679) (lf 85768618557468) (lf 999895880608383024) (lf 1302679)) (node (lf 4362592305) (lf 1035933479626129472) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803241) (lf 1130514566540247052) (lf 136905372803241) (lf 136905372803241)) (node (lf 3383707) (lf 882780299124572168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 12214919226) (lf 7453160227091591118868) (lf 2483101701)) (node (lf 2751782949) (lf 92366090977320) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104516) (lf 136347495727162) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781943) (lf 1130534359360454692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1044926383350136858) (lf 1187975)) (node (lf 4228243499) (lf 918828889097732140) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 116554944135252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293467) (lf 1103512763743715396) (lf 3293467) (lf 3293467))) (node (node (lf 10671546515) (lf 7084360458003596869660) (lf 7969876236634862157862) (lf 10671546515)) (node (lf 134152566636692) (lf 954862083760619572) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269275294) (lf 1117024657037197418) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473755) (lf 6493947543058389352456) (lf 3473755) (lf 3473755))) (node (node (lf 1843357) (lf 8264916056523206393896) (lf 8191327250706466537534) (lf 1843357)) (node (lf 15235375299) (lf 1035944474742407252) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 1103489670777962516) (lf 15906480301) (lf 15906480301)) (node (lf 1035913683047514123) (lf 127552476282888) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 13221798021) (lf 12214952042) (lf 7969876226739257507860) (lf 13221798021)) (node (lf 128104984289445) (lf 1035920280386322472) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 1941725) (lf 1103512761730449446) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 1117012562409111563) (lf 909811792493494298) (lf 3288473613)) (node (lf 35737416605737) (lf 1116987273641754668) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288983) (lf 9150666041026793046100) (lf 6510288983) (lf 6510288983)) (node (lf 3309867) (lf 134705745313866) (lf 3309867) (lf 3309867))) (node (node (lf 32437673631771) (lf 1008906382558887964) (lf 1044931881982099498) (lf 32437673631771)) (node (lf 171528109326376) (lf 1008905279289163828) (lf 171528109326376) (lf 171528109326376)) (node (lf 55531981545509) (lf 1130500272620437512) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457383) (lf 6494001586253917896712) (lf 3457383) (lf 3457383))) (node (node (lf 11476983971) (lf 9150395800859894513704) (lf 127556637032518) (lf 11476983971)) (node (lf 1630279) (lf 1117012566570106970) (lf 1630279) (lf 1630279)) (node (lf 131957436039342) (lf 1103489670912180246) (lf 131957436039342) (lf 131957436039342)) (node (lf 92368305684520) (lf 7453151215494289850380) (lf 92368305684520) (lf 92368305684520)))) (node (node (node (lf 756683911430455428) (lf 7114014731) (lf 747680006884605974) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 810742498040643628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1080969471202197568) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 1130534359763107882) (lf 3482023) (lf 3482023))) (node (node (lf 5570256915) (lf 1117019160485757030) (lf 8191147092427720228900) (lf 5570256915)) (node (lf 106114751766697) (lf 1080963978207559732) (lf 106114751766697) (lf 106114751766697)) (node (lf 1558295504352788506) (lf 1117019159478976598) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227975) (lf 1130534362850115672) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 999892582073499690) (lf 15944730714125)) (node (lf 532509) (lf 112162400469050) (lf 532509) (lf 532509)) (node (lf 131407277777095) (lf 1103512759717183496) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359091) (lf 7231916385199915925512) (lf 3359091) (lf 3359091))) (node (node (lf 99517145063587) (lf 92364748570664) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436399625) (lf 954868679756480570) (lf 5436399625) (lf 5436399625)) (node (lf 974947) (lf 1130500273828397082) (lf 974947) (lf 974947)) (node (lf 981879286095626284) (lf 6494001588452941152268) (lf 981879286095626284) (lf 981879286095626284)))))))
set_option maxRecDepth 524288 in
private def p38289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c2a0428181ea03ec56641ed9bee019c05a839b03da0acc16682d31d3239fc042821483db0e6c94c8f031bee06843e380b50726195430e861107320d440388223050239fc9618e1901f607dc0f683a9258a3b8c0479236a58b106440592c483db1ab4338866f0d5619b434680fb010a019c0f680390032074c71f805b00ae094c6e78daf1b0203740bf809483ef019c09a41ed8736019c35586ad0cda19c4375866f258e084c1af81f71c7e07b400c52c787360cac1af41f784260d7c0fb8e3ea58b386420c83ad154a3b540b1847b126e070406c52c380ce195430e8609011605ec00f80f50206373c19d8213026a38fc35583330cda1bac1af52999bee019c0d080b50caa1874304852b253213dc70c808b02f64aa400f803101ea040c73f8dcf027a0cec35582130cda38fc960c6c103a64afe199804903f14af635981d52577086495cc67b0da54a66293852b03421954771808f255239fc5658a9d06da38640bb817b006610cc946c0d703860e523e3c655137a1f1c0d7928d1e051f1e3e3861d0c224a641c892b7872a0b5c1a847638f361d8a94cc9c3136a1f249548e7f04ea4a623e3c7c903564a843e38e18a56b1b4c05d867b0d3d4a8632a92a08f8f06ac4e189b50f924aa473f827525320e441a287c71cc14aa616982848f8f19544de89b502c624243e287c7138602d40ea827504321b3c33a869b25320e5406b82cd1d324aa4959cf03252a02ec957c0e71de54aa632a92a5837e14f294cc7c50f8e02d41cd8a77874a3a6410ad2991de502d605a80b7031e4ad470c81911bee085495492b307320e543708345074a19b47308e990d96086495792a5039e39fc3e4924a842b4ad470c81911bee0e4c0a3823b0c3a182453b833b041b0834010821494ef195430e86091c7e0cf40f98a7702ce29b295ac18f016202ac1c98655011605dc0bd818102fa060c00f803101ea373c6d78043012a1a3c34886710cea1b8c35392b30476083c71f81f302294ace0c780b701564aa41ca839b074a0b9c74c52b181164a82952c18f04764aa41ca839b073202dc05880ab0caa0b9c37086e30cda19c4365868f254a032c14292a31cfe3c0c23b8ef31dc64abc73083451bee064470c81770302060c6e78daf0872010c04c52af816e02d4956c1d504314a960c78655254a38640ca92a6a54b063c32a808b254a4aae951853d1e054aa60c786550192035c95192a78a823c0a952c655038605da951c655033206546fb8e19254304140bd529f85ce4a7605d86e125371e5c34b52998caa039c17386e10cda1a5c05d846108c64a4a94bc05501454a5632a846f08d64a4e76a92491dc54a4606680cf07314a3e32a89bd251b14ac4dd528b8182030c1cc528980e24a1e16b921583ae08c23bcc07105ae075c119467f8cfe1de256cc62f0cce2b4690a8646959b3864563c6551007022c0bd467d88f615022a5c47b0aa10e4e2a583930cfa1a0630e861106a10e4e2a5839315be0e1c31786670f3a1a043c592871dfe2a8432a8ad11006196430d860903560504566817b09ba38645638163097a0494499467d9e0e152c1c98adf070e18bc333879d0d021e2c94387a30cfa1d7410b834525120f7c2c2857715b14a266fb8eff1daa132456652878c5e135c3234393872613cc30886090c9d152e94383938caa2b4456b85271e0606bc2a580d70a790e461c980d307214a1e5508803250e034c0e48392a50f0a141cc8e7f034e0db470c528585b6178c06a8394a507195c18585fca50313ac24792588a9706bc2a5839883c707840f18624a4ff13c4932527d8c5219822a5c38715ae148c2a58adf0c5e49e43ce86810f1613ac323527b8c62191a93cc62f0cd149d60918adb8c5649d22a5d27109ae2b341c38ad70a4618dc334879d0f461a0433e87430e6a1d7456d8ad924c62b74247854a95b718dc1f192770c0615c42e78adaa4ef18e41f184d0a4eb0c8419d5273835e49ac1ca52718c7a4992937d2670a91192e313864aa4db18bc32341db83b600da935c0d70a7d49a62a392678e521e6c3a252658c4e193a3c1c7830c091cae3c8872aa4c7189c2cc863b0c991ce63cf87388c971664325526189a2497e39387318f3e1cc2187c30f05fa036292ec2d10505496e33285e90f3a1e7c3b952598c8e495e2a392558f1e1e443a3525389b6494624b84aea49f409c14b9190a49b02340ec924b85a60a0a918c47b246110ae1db842aa493023c23a83b70865491e3158338a48b0bac921c6cb0f2e1b8229cc47b035a14e2920c3fd1f6148fe03983ec8e031c0491ec76f0d6148ee1f7857b0b0618920eec0cb01a200da0edc1db03ba189291cc07308ea0fb291bc477086548d623f80d8a467146422c5231834614e2917c63b0ca148b601983b3076a04c419b8624a457146422e5229817e03340e652278b7e1982329c6270ca5489603680f104ba01fa911c06d04c201fa910c11d040200da215c08f08ea10aa90fcd6d09ee35e229dc073075e0fba29bc53b01aa14da90ec51f0cc1486e3c687518f361d4290cc5190cc1485e2c4920aa42b1e2c909c79f0f3948460868174a41f483c66984dd19e5483e27084e71989483624f84a1006d482e0ef82d1047148262929207893613e2902c4df090e47f2901c4e309d6318a900c4e309d62f228ffc489091e32aa8fec3e30815) (ReplayFast.packedGroup 6 0x376c07d930d04aa3a52986c06703ae04d4355866d0dd60d7c1958210a6174c1422f800901c64c2c12982551af94c2e038807f2601002615d865505ce4a7c370800900ce01ac3368dd91bca1b5c924827b0b5e37a2982c083010a37f2980c0e701c635c2974c1d700ae187430492970676084a53bc2d701124b9403880b50cae187430482ab25d206841ca839907360d1419c80eb01b24b9c978929714ee4c0498583331b7636c46d982bb03224c12985c9b314fe08ac2e78a7ca60b020c22f806701f64a7c07393031b914c066fc9305260129de53b9305260e0a34984cdff0322376a983cdfd03223762982cdd5032237e253bc65705564a5c1cd930514ee37e4980c08326014c166ff8e231bb636ec07d9302a52f02240c49296a607019c199835f026a4bdc3754a7781120a346fe8dd900ce03ec0de80a30072013453b8d5aa603117c32b82ab0112187430d8e231baa37e470f806701f64c0405380a3086a062408781dd0752108c09a8e2f0d5a16bc338870f08394c060338039009a29dc6a952f78f2e1aaa978d2f7009a4bc297fc2491bfd4bf612d8e94a5f701e494dc0bb25361a0a97cc4cf02794bde32b82d701124b94155839525eb03ac979c1bd01454bc69778e23049e354a977c249049a357a974c0210cae0b5c04492e5055603ac05192e901aa4bb60de8394a5d3022416b807125ab068406c4e299c52354c1fd8e2ca55706841cc40b58cae02d496a808925560a0416b92cf05564b960ef828885034aac71f8e61047e4aac71f8e6103a201a405a828b0cae0a0405580b7031e4b3c74c82ab05a60e54970c39b25b10a0614092cf1d314a3617f807e85034aac71f8e6103a24b5404480b50cae0b7415b82ab05a60a2401892c51c32020c94692df01c636040d08280a51b0b4c96a80890512009c946845f252a03640d78f02a5bf0adc96ec06925774aec05d52b38d9e0862955c1a125aa02d41508e99053e39fc15a808505164b7c0be92cb1c324b7495582d707320e541a2839b1bee019c0c88214a5574b5405a82a11d324acc6c080e3053e39fc73081d500d24b7415a808501120a2c32a92e107220e641cd81c901ae4aac10a52e19cc201a430e861106a20864970827584ea1b2a959d2d5016a0a7c73f8e6103aa4b7496f817d259638641508e99056a0a06034814d1bee0a040c892b2a5bb4b5405a82a11d324b741218e60a5bb4b5405a82a11d32093c96e8d80a5bf4b5405a82a11d324b7c6c0824f25aa4b9c70c92e525be360403280b505423a6414f8e7f056a4ba433686ab0d964ab473083451bee0a04975c19102694ba697292d5016a0a8474c92df1b02038c14f8e7f056a0a2c30e86110d061b8497082e707364ada973c18325954b9696a80b505423a6496f8d8101c6019414f8e7f056a0a2c1c8839907360b5c730824f03aa4b62971c03d00f14b86032814700f200f46e752df8caa4b7c1c8839901ae05340de8159039237dc77f853d1e06131c4ad52dfa5ba1874308814d06a14b7696a805700da4a3496dc25300fd4b66173924304314b5e3cb86caa5ab02d4969d2cf255d4b463cc86b8a55f195c15682b125470234169816ea51b02d432b80bd0182030c1ca830501d60ab4158816f83b20a2205ad2371cfe02d49678e99052236bc07592371cfe4b3c74c80b5052236bc044828d1c7e015c05181831c3205f405a92371cfe4b3c74c82911b5e02241468e3f00ae028c0c48dcf014e0ad404280f9255e05bc6fb8067032204d435786750d3602ec29c8ee30e271184779416fa55e02d491b8e7f259e3a641488daf01120a3471f80570146029c0d0816f0a723b8c27b8f03034219542a0928d0a6d14e632a924908963b5476083f71de505be74c82911b5e06246e780f9056a021432a816f1dc6492476a8ef300d6118c29c8f03032a05ac05d86b90cef1e6434c45398caa11dc952416f9d320a446d781891b9e03e421a82b50112021432b86551de617e4230800b25463c0c29c87130cee1af40b782731a3206f41708c728a73021432a841b075a3b540df8538801705ac35c86bd0ce219dc34c87130176002c20d52afa59e4abc74c52cf83420b341d28394a5774aec34f52cd809a01fa965c6552593022c0bb52918c3a1844037807106a24a42963c66d0d0601e2962c1a7158d4b0e0348245256704d410c92a98d621dbc3684a7781c61ff609a807904ef1aac13ac7970d0507b63cc86a4816b09d405a823b03da083471f8249074a3a620f6c1a1016a08ec30e86110c120ce419d805b041e075c0f68e6107320d4412381491b0109d60d0839503db02d416b82cd1cc2090c74c40b5816a48dc73f80850caa07b43fe8ad3153e09dc13a81a114ee0e5406b82d7059a398474c82190d9e19d434d92a90caa1ff42a08f03252a4acc05d52a983424aa453bc39b246e39fc32a81ed153e2b4c13a87fd016a021453b41eda46e07b473f52a9872a0b5c3408390a5331e7c3bf5237811a4aa20f6d237073607b40d080b5010a4a641cd8399068a398403481d5057a0864365866d0dc20e9474c82e71d324ace071814d1b014a6615982d7059a398474c8069042948de0f681a1016a0e441ca834501ae0acc16682d31cc23a6473f806903aa086404286cf0cea1a6c9598acd8caa15023e3c63524b507b60d0865525323c0c0f683950727)) (q (ReplayFast.packedGroup 6 0x4d2c30886190b2e02d434082bb047617e49b093631a72179c72a81d525de1b3433886d90b8e09ea69cc089057619544d68d391a2e310c0a680a10ba24c0421780d726914d8e04286551db24d5c72880e70bce075496f8d1702ce310a9b0c5af06da3102922ce511ada4bbc071924495c31ba430886190b2e02d432b85f915c12b8e9578e790dd2184430c85970d0202d432b85f915c20a446ce8da307fe05346a14ae195c2171c5714e798dd205349a88e6d1ab610040a78e78a6bf1a5c3cb868ca6a30234169828526a24aba9aec0df052e0baa9adc089009a028a9acc5c7188126b632a8d171886058c4d6535788da11c476153558cea4d4e34d80baa6a302241698285053e09929a4c1ab14ee0e541cd82ef0dc219b434b86cb0176087c9a4534f8d964bba9a6cd39188609cc175534b80d201ac726534982ce37ea9a2c4770a814cee0e78288a5df075410d4681a5de1a040a68d5f01ca3a3298cd31904314ba697486d08d031ba472280b50d0206849a48e6303aa376c97780ab058a01a411d92e7043237fc98cc6d101f64ba2984c3ad099e0fa2977c681011202d495086e91c8a0b14034823b25de063c0d38dff01064c22977c68101121ba472280b5268a4d24731934b019e035c98c92ef26754c660ea92a1058a01a411d865514ee37fc9a6821b0ad615bc743924926323a2405d85af0d3219c43878acd1d2213dc21083a907dd4d3653b8dff25420b1403486cf0cea1a6c05d8195159a3a429a5c6e91c8a02d434093491cc60754044934525420b14034823b0caa187430c861107324a4407583510432036453b86cf1bfe19d434d80bb032a3a4423d84770b2e3a1c744856f0b5e31040b38d14a693022430e861105a60a1414f839906a24d1e0a68264a68b020c0428dff1cc62b1c169934380620a2299dd2a1058a01a411d930981761a6c33a86cf00d2086495681cf1cc64bf61698288a5df4b9c9844681816a4a843748e45058a01a432a92af1b2a48dc0408e630d020e4497792fd034202ec1cc80d72632376c984819925963a44991c1c30a794c6632a8a771bfe06542a08e90a5fb075404082c500d208ec32a86970d321a6c33686710cea1a0c36c86cf043615bc74a8e8724923a242d7827b0526388c1308d5f007601e2977d3231b291a0637480b50d023a32950c65508da11c4572ce8924923a1a403c5af075a13dc21046819c8a4abc91b8e6303aa0b1411d806904321b3c33a869b1b2a020407084670176063c3408a771bfe06544038e9094ef022c950480780d2020423382c50d9e19d434d80e10176063c36686710e1e2b3423b847b1d123a1c2d78439075a1072374c0b505ae29dc95787ff26761ba40c7839507320d141158807264a4c22403c39b058202144038291031e195c2fc8ae30bce37b4777819104aa096c7078e33259605f49774ae395c6173c5724807831e4c646c346e9816a4cec16080850ffe08ec53b92af246e0b5c03881a1072a0e641cd834504564bf44038d870dd20a346c682531a864cdc2338da28dd3361c03382c1010a1ba2403c39b0caa0a44004845f08ce11cc40380d9039614f477548079016173c40352fd8582021411d8d951bb63a34233934125fa357a9a0c0670076037497d4009810a0a4406f8008a67f4924766533b8ffe29dc9579237016a398c6c9933f01be020415d823b05ae068499d839507320e6c1a28dd900124cdc14b8d5b04a6387a99fca77255e48dc16b818f072a0e641a2933e8fff29dc957923705ae02d43ff8e631b260aec04080df03420e541cc83451bb24cc499d933d267f4c94983533d80ce4c7a99dc4671ce94cc607a80fb258a37f2994ce09249238323ffd329016a29dc95782d700e2195c0d0839507320d143ff8d8726620a346c685f91b46179c99c8d43049e29941398a0aa67303bc97f533780ce038c127933581761a5c34d866d0cea1a0c357933380f2000c09a533180ce0e6c160808526321ba63748da2a65f014491146e981ce119c37442ed85da02ea98cc191264a36223ffc65705221ffc996931780e24c4412480ef1baa4bfe028807e8fff0a441cd808500e2019c97f8191265e093c3ff80ef2632119c6b847ff81be0a4416080850caa4c5c06c87ff0fee058c0de87aca62f03ec0c8806708be4c7a97fc071264a4cbc12792ff1a9e37e40778051262d4cbe32b932d9386171c2fc89c4a5df037c02292ef012a0b9c995c68f0f321b8a994c0b514ee0b5c6ca81a1072a0e641a28ddb00ce0b040428e8d01c2119c9928dff26124c9e07d931ea64b06f4965532381c23a3253bc1a114ed4c8698a80baa63f4c2c05d531d8f121aba644cc890b9e321298dc07100fd4c5635787890d354c2e34e92e9a47a04d253bc2d701d629dc02b808925ca01c405a8395073203641cd834508be4b9c974828b260a4c2c11d9315262e4c6c7318ddb0582019c07d807f1abe04d435786750d3601dc05d531b847601c403f9311049e019c22f931985764c046b886e98176179c176c69f05da19ee33d86e8a62f08ec6ff824f00fe353a98ac23b261201fc98881912627093c6a75311849e352a985c6570caa4c2c9839309261a11dc2fc9311032237b46f485e70b5e31140b38d18a623383c70685e70b5e2994987c2551c2d4c369868e1503323742986c191032a37c2985d30b1bfe) (q (ReplayFast.packedGroup 6 0xb4c68892490866165c01992c519f54a2e07380ba99f71954924839b047633ec7368dfd0ade2f645c58163037a258a67dc06905764ab4365866d0dc233ec0738c890ade2e2c2e3827305d1344637482e311ba0b4c308861d06a20e441cd928b00d219c400480b50d020aec11d86571a22075410c86cb0cda1b847708cfb01c6037c6b68d9f04c20aac9b84cfb857623de2e382ee8ce30b8c374861d0c2219c41a883908ce30b8c374867119f623dc6ec4cfb8ce2002417186e9016a195430c86111a2249242cb8cfb11ee3902979c0d5073133ee32a92490c3a18441a88cfb05a64c1c7364cfb8caa4924047839901aa06bc2198035051239b473d856f099e33ea688c8f71ce119c600482e3016a1a0415d823b0dd21874308808506a24a2c46e80c91a2237a4728806703aa4ab436686710db209ec145828d052238bc9798d9e9a231ba417180b50c22186432a92490b2e195c2fc8d10a60f15bc5f84d118c2218741a89340991319549248ec695a7320c2e48c888ceb075403493668013344405a846d05c61a0411d86e90c3a18441a88391251623741cd80c905a619d46ec8ad30012361c983828b051a3754979c05725e54c1e043936895a702d417186e911ba0b4c33a8dd90b5e035c0d086110c3a0d441c886810caa4c1c96592e703864abc6c3853d052237c42978ad2a60f02ac05a82e30dd2237416986751bb216bc688846d010e1a0415d823b0cae37442fc93511bd919d637482e311ba0b4c0d086110c3a0d441c88681016a195c33a8191264a4c1c2d785f91c1e179c5fb53518bce4dea33ac6e905c6237416986110c3a0d446888069016a11b40438681057608ec99b93512706356c95686cf0cea1a6c98080baa707237416986110c3a0d441c8839b251611b411d865704c20aac9b88153270616bc0048a91270b0a346c65383a662387c9818db8a6e306f49ad53518cae186430885f70b1e4d042d78e7ca6832fdc2e48bf09a2302d4236808705c61a0415d823b0dd218743088dd711ee39042d7835107224a2c0d088dd0736035c68893232682355c1308e5ca683019c07180bb253e4d0434b828b1b2219b494b868325c636da991c655032206646fd8e5926464b2a688ce410cae187430482ab1c3a099419c828d14fe0ccc0a98db691ef0b4c46ec61d0c2206841a8839885c71ba446e82e28adb39442b78ec285c70b8c0d58a77016a1ba498293510ada344447b8e510b9e4dc29c0c7990d1d4a7694e82eaa6e31ba43409375016a39742e49370a6eb039c72a5371816a1ba432a92491c9a11c49a58681057608ec32b938105d61b84336937126e94e0632a92491c9a0a3470e826126ff355c9bec3ff1ca923de05a86e9035629dc171856d1a224d449828681047623dc05a81d500d21a0415d823b26fa4d9c2e780b4a6fb02d42b78ed10d020aec11d8657051a38b413085f91d8e4c0423385e70b9e4dee03486551a3231140b3937981764dde34d936f8cea1b3c9564d118caa37ec706856f249238222b6d351035629dc17186e9016a195c32a85af0ada37ec2b78e0915c638542e485f91a3214ac680456d816a4d440d582e30d021ba41c3936f14ee4c142d793771cb22b8c726856d269639742d7846d057608ec32b8d11051e0db49b88aa50cda0aac10185c90dc22c4c1bd82e89a23195c32a8d1103d60a341558ad2a6ef195c32a84f70b924dd62fc8d18a6e705346ab53718d2e1b5c13d827d03a6059c70e80bb04c2038c6ab536f816a4d440d58a77260a1a0414793689a23195c32a85c91a3217dc2cf8d1b1a22158c93c936da4261d3a9b5cec715c63baa9b4c1d500d216bc15d823b26cf09ec9b2c6d90ce21b3495652998ac6181494c874ea6c70db46185351835629dc98282e3016a1a0415d823b0dd219547208dfd00d215bc736924915c64d8c7388e7b08da065427b80bb0d321a6c33886750e1e1b3c10c86550ade39b49248e7108da005c2e7842095c3015c05142e3835629dc05a8681057608ec374865515c2492457182e311ba390473d8dfd1ce211cc9a8534da69a02ea9a8c1ab15c639ec0ca808700d24d4405d936381c64d860a68d5aa6a301a49a6c69b0cea1b3c10f48dd829a4d42171c1ab15c22b8c53b80b50d020aec11d86e905c623dc2d78e791bf6237472c4e79810a01a40ea92ef04f61b3469cc7990db1237605a86e904761a0457081ab05c623dc2d7846d04de021415d86570caa1864308819509ee237468a8ad30b1e167415582031a3609845ad930106b24a7a47bc08503562b8c32a924914ee38347288edd032a075423992df01c61db60a68d6c85c702145718655249229dc15d823b0eda179c17188f71c1a394476e819500d24bbc23992b491ef19542d78eeb11ee01a473c88dc91ef08ec2368eeb010a23dc33a86cf25de395247bc69b01760654707476d95c629dc15d823b1a7211b42d785d30eda19d436788f71cb2240e03492ee91ef08ec32b8655120617dc2cd88f7269a3452481c655120634649a6d2ef1cf313dc6fd4d39810a2b8c32a924914ee0aec7068e511dba01a49778473032a1b3c33a869b0176039c76c4ae388f62b32570c6811cf20a3c73c86e92696184430c8597035629dc05a8681057608ec32b8ae11bf64bbc365866d0dc217e470780e70bce4d32570c6571cf22b8457180850dd2) (ReplayFast.packedGroup 6 0x29dc7408655033a05ec0bb92e70062040c0be8d971b7a020406f8043012a1a3c3cc86e315220a2415982d505d63aac2f38ea2952318743088657055a0d3c54852f585123992972ca7725ea4b9430e8611069d4bd630e861125db0d3c9424ab3815e380455992ed250b0e6c9428b8ca5db02bc7008ab315a64b961d3929095672acc057861d0c22089c1a652b38bce311270ec0691bfa4c140ea9366956702bc5698881156638746fd4ab39c02202c97292b3154a0e241d38ab2a567195c98782aaa5234a146044e1d95a602bc10b83a71c39202e32b808d01120ab44054e1d95a637fc0578e0126ca02bc700861d0c220d349424c3b80d24ab410c933b1bf902be93c80af05e306841ca40af95a6220461d8dff05e237ec15b8069015e4abc044800924f20e6c94880eb0342036423c8e0d1c1e021c073867505ce37f437282890f12073c95942f1815e4abc044927925ca0bc261dd2790caa022c9764ad391024b3c61d8e1d1c020e2461d8e1d1c024bd417f928505e60c0c30e861115a64dce115834c95a7176c5698e18a5eb387430e861126fe2a42942c3891741387653b808b0caa4d2430e8611069e2e841b98c3b954a0c0c17f82f318124e9c6228391072a03540d585df016a4dcc2e4822b1881220630e861106ee4a144409279187629dc9d181a7072a0d44185822b188a31042ed8e1c987722041459237250a0ddc43f887d1bfa30ec6fd82bd03aa4bd261dc6090c3a09446fc833918762c4a9b9c61d0c220d445c64881a50a0ddc9d4828b11024e9c60482f9050a37f430e8611171a4dcc128834ca74f182430e8611171a0d341288259067219345898359188d4a161bb928527524e9a61dc1f518754ea653b861d0c220d3c5c653a786ee4a147008dff074e4d961d08c08a5eb4d9413f5285851648dc9d38dfd1bfe0a341488df91b12015c00492790c3a184497a8391072a4a140d58350a5eb220497a53a7a4f2220432a92ed834e4bb40bb53a58c6e14a4334539f81164e7a9d1d2792743069c1cc539f850e0a1401880d3158d4e760e78286a7370cec9ccc19d020605ea9b9c28b0c1218743088df9051a0a4c6ff8d8906724dcc9bfc34d04b2385a9b9cafd066627046d95349833a06f40bb5339833a4b9a996ca77069d4c5e14982911c4a09747404a77834a29da941c08b0caa4a0a978c08b0caa00ec01e8d971b7a4a0e081818502f149e616d82cd001138762e480b495ab069c53b861d0c220b7400482db07320e541a8822b0bb64b9c94182552645270607592968f3b0ddc0e546a58f3e1e7493c43718d4a1e6434241cb85ba195c05781cb016a0dc499649bd9bfa16bc706437185ba072c37480af2522090c124824f1c3a4ce46ab41cb8c3a184416d81a107320dc41a881cb0486093c9b949b5848639423e4c2431bf51f1690f8d4e8a5b090c72c41cba46e0684308861d05b60e641b8835114ee4c149ca8395073602bc9488655136a26f43e487c51382178c2ef80d90ad6179406d81c103964d24484853d0a5a058c70a49c188be11e423f852f253e039c7758ed909ee383a297c1670a5e38521b8c2db03420e541cc80af252248dc1c38655068a0dc42ed85e30466179422f847d08fe00c40eb92c5260a4c3456a89bd1376270429583e31d992b561cc834505ba0e541cd931725e2019c1248e1f1b1a38cc15a80e105d90dc616e85c30c1218442c485810c9a4c041b8931705ba4c0478086110c1219342e1865526fe2b542958acea6ff3c0432c8ed11dde2b6426784d70a8a15445654371938e18bc33387a10f361cec3c08370a603195c23f85fd0bbd0dc64e18655137a26d44dd852b1cf60dc49928e1486e3126c0b18371121218140e185b1241226fa057c2dd00120b6c955923705e20b7400482db0c3a18441a881ab072a0e6c057847d0bc615fc0a6826a815f29dc982939504764d2c9bf80db015e037c0738e75272e032c23c847f260239546d18e0f1dd63b6476392ad009a029c1d684f70da610d43a0871508354e5e30c86110bc6177c2cd8592a72b0ad415b8e40a6ff05349bf5393866607e29bfc23b05ce1b943c486cf26964dfc9568d5b1cda4e261ff8e74a6ff4dfc726533188fe14f2178c2dd00120b6c11d9285073606841cc822b068a176c2f185e5250611f423f825504b64c049c982f10dca1e2433986af26620ad49c4533180ce39ec736933103324be29c4c06705b6178c23f847d08f202149c4930d03324b147668d791c6e3b7407a81d3007e0eb400c53939bda37941ff8d4aa50b0e441159284a72311bc2358680a71f092c70e538d81d24d6a9c5c10325894e262ed85e30bca117c1764677817619dc36c53858f2e1b5a991d323270a364a9c3c6551ce24924736537980d20aec9bc5383811a0b4c14481cf25bd4dee0ea856f04414dd603492ad043e15bc73653718f121b3a9b4c1351bb14d4611e82451aa54c8e14b82911c3d4c1e3c486869a2301a412292e299f716bc72846819ca24924726467180ce19b605d931502790b8e32a8cfa80131ba405a823b0d020b8c00486710cda394267dc4cf0a823962336c655249239342388dd700ce4dd415d861d0c220d441c881a111ba0e6c06b82d32646390404280bb0d2e395433685e70dc20bba338c67105c602d434086e90caa187430c861106a20e4446e80c901ae)))) (q (q (ReplayFast.packedGroup 6 0x30ec36587970dc2198c70c85df0bca4fc46ff80e305dd4fc606a80d30bbe06742f88e16a72319549c88b84a6330bb4123819d27e2380417681330c3a184498c53f9a4860bba9f4c133033a034c9f493f911ba38029fcc2ed048e04cc9f482ed0c3a18449f8931986aa4c629fbc79b0f031e043025319a5ea063c032931901aa034c06386590caa195c15b82bd058a3a047328eab05120a149dd85df006a365c18184331d461164750843913c94fc609980d311b94fa61cd82ed0266067430e8611070e0d5494293e927d6068c9f853f581c61ff220bc18f01aa034c32a93f5043e1b4c3a0869f0176105c2e88edd1e0649249cb53f581aa034c9fb53f1a7e20b0c0c780d501a601949fa87410da6087c9fbc56b0b9e178c78153f580ca1acc9d5530f812a4c3c36953f3871227829f8c0830586063c06080d300ca08ec12282411d2238dc780831106324ebc70985f1051639ec6d38f031dd607541b780dd08ce19dc13c53ef83aa0dbc1458278a7d7068c70a53e9a79e0e249c8c527036e2e1a176c133033a035406980c70caa18743088dfb11ba068c1aa8e471cb20bb49e784f71ca249242198e4d006a133c1448e4106de2e0a176c1a31cb24e44069813311ba391c30e861106aa06746fd8083031e035406380650caa4fa473085df0bca4fac7208289050a00d414584331ca213dc9f683071c8a038c15c82eca7db19545cc53eb83463964069813311ba391c0ce8dfb0caa0dbc0da8c030a5630029f4c1a31cb2034c09988dd0cc6391a9f3c065048200fc03c53e586de0e329f1d3070dc94bd606980c7039e075497a53e1875e0fb29efce7f275e38fa9eec2bf056a3a0275dc4331d9a0ec41fd8ebaa7b70354069846908da3b3478193d98b12178a9ebc5af1db94a0e2bf8e5c9b6f00ec01e8d91250636da9c8c65527214f561638e7e9c53035406380750caa38bc9248433076238a29e9c0d501a616042f147fd80ca4ccc3a086d30432004c00287fca667019434586b326654ba697492aca7a311cc94a53cf8caa0e245c253cd8cc639fa9e5c28b06214f269dd8d86a78f1954235846f1bd249246f253a1859a4e829e2c0fb27870644042836f02d24eac98e86baa7834a1460453bf8e821b7a711c5f10bb505be7118e63011a05ba9ded3bd1c314ebe0ec93aea77b0dbc73f47038df61c0a9ddc08905360a129dcc5f10bbd4ede9af80baa76b1a6405d437186e204529d9ce6306de3a029d8c08d250d4ebe0468299050d4eb69838690a75703ec09a44fb8936149427d53a980e22aca9d3c1a725a70b341ca40af82ee2d6c96980aea7370dcc58952d394ee1874308819d25ce4b4c1a752c58baa195c2fa40afa58a4e9c5ad8a7702ee02bc30e8611069e4b3c1278e22a58b2d6c04580af047605dc30486550c3a4ea4962939b04154b1653b861d0c2200c40eb92c506a94ea60458655003e06740bd53a7849a02ba9b3c65705620abc989c2c9051136ce3b786dc96b74d9c6ff8b5b1b6602bc0a99312a73303c403f5367a59e4d9a9bfc3ff1c1d4d9e0bb861d0c220d3c5ad81471b651c9630e861106991a5639286fb0d294d9636f930f8e821a4a709c0ed05420c425adc177015e2d6c1ab835b261e384a9a4c08901da0a84570530f8c3a18440ac814f1a9e0d3c12792b7a59e37fa709c1110cb21824308861b097a193c66e8c8b022606f44d74b5b82221874304833b0cb2186c95b8b7916b612f470984e916852d6e32a8b5b261e38542a78536a61f14ac5a852b78caa2d6c30486110c9e13cc5a885370a563852943c1df05a20a2242ecdf10cc637da3cec2cb046105de3ce9285252219545ed885f10ba06f40da81c902ee2f942938e150a7a11ec90ace0f07fe382242ec85d0f3a217c32a928525224d246a7485d90be21743ce92852522196430486550c3a186c0de81b502b225940bb833b097a36cc57e81131781217632a885d01164e6242ec79d250a4a441c383a702a6353c42e80af0476091c1268df9156637ea70ec5c30b2d2ace1659214901749542a4479d971a1e7442e80af0476182430e837515fa0ce419d938b250e1f246fd8dff048e0b346a7839902ae05240d78e131ba238542638bce8f3b217c3ce8ba10caa4d2470047ff83424b3c304861d27164b14973833b0062007c957820a8e771e6c39d479d8f3a02ba3f3d31d0db51e761cd83910c121954308835d17f22f6c32784f3179e14dc2958ea4815f02bc4f98ab302661874308834f0f3a06743f38ab30266187430892b68f3b02bc50487e7143a0e2470092cf03420e546ff82b305a60b5c6fd8e1d05161e723f3c0af13e6202c9878e01015e4b3c308861d156604cc1a887ff071e068432a8a490fce1fa40e481c514a60364293847f1c294c3e32a80af0fd24d22405cab3026602bc30e8611070e202a3c7c7910f1d2ace05786090c3a184455989db06764c3c4f98147069d4c3e0578ab313b61874304833b02224c3a99dc69f01754c3e0a38880a5cb380453b8ddc95670cac0578a090fd219545598dd1033a4b9c0bd81770062007c0818db10666375410581bd143a0e249698ddc956729dc05786590c12184430d814f028e193c70984bd14ce28c426e8a3e910337449c58db08e531e6c394480b869e27ca057c88115a602bc4058ab29523195c2ef85e30b3617f2405c80b25ca) (ReplayFast.packedGroup 6 0x1be6176819d01aa034c32a86f9100e382492493d92835201e37c819d05da4ec4982818f01aa034c03293d3033e06840d1940527b602ec34c87990d721b64387942f27b2509c0b59429100d509e32a942f24925094a16942701f60de40b8542d9bee50b4755542f9bca39b474f942d81f60dbc0b8542982d605b407d836f1bb9509e6ee8de9083250529ebc66327ad5096a118e648d431a8405d53d38df2067417693b1260a063c06a80d300ca19540cf81a103463a6ca028e2927b60dbc05d86990f321ae436c93d328124924a08941d284a03ec0b45425a83e50863318edca83f0dbc2d7838504f950766f884f71bd1504678184f72525502676a86631d995016a0282bf05823a7c9ec8eaaa80b4ec47328e6d27b24f521f6c3a907d919ce3c486729bab4f546ea53db81aa034c32a940527a23b349ed940aa80b4f6476684651d8d4a4e32a9292a7a71be417680d501a64f4c9ec8ed09d37195474f8ea5249213dc7504e29a70e13dc73d46f98df2507a6d8c5af1d41201e07d8dd88df3201c37c93e905da4ec432a81a1252a39947558db11bba133c75085af09ee339a6eace6505823aaa403c6f928124fa40ce82ed27624c140c78065026606aca028e651d560b0405d86990f321c3c6d888071d4136c637c80d5018e1954219885d87f60ec474d46f9a8124fa437c819d05da4ec4982818f019a01941c393d501761a643cc86b90db2507c0cf81a310ba38a4a0881692846004c07c80fb04f236c41459421138237541498d86a8230bb49d8819d277a0dbca08485da60a50740b880fb10b950769de836f281d38a60be819d05da4ec49829409031e01949f493d50176507c0d1819f0d321e6436c86b90df2058ca119425284e50a4a0e942b051638a2a15c0d50182031c32c86550cae028c054802300b210cc2295429a6925076a0e86631b5d509e048817f283a198c6e74e29833a0bb49d8930504f209f40e98e3f0b5e38a2a12c40107fe05547735423a81e39faa10c61d0c2209441a78ab2a83f4fa40ce80d5018e1954a0d939108650e361cd838ca83b37c46e68da701f605fc0b4541b85da4ec40ce9419815e505e4de8e18a82b16bc21054138cc63b8aa08c1a3281f198c73d53d5857e4f52a06c3fb1cd150269f4847108de068c78153e985da4f4c950c3ff1ddd4a560d181a11d491be617686f9252a3a049f486e8a52b0bb437c929525423a649f4d3d31d29106615f836f002a005c0b8841904fd4a560ce82ed27624c1437c8e63057e063c03280bb1d2a1a6c3c486af033a1be46ff82ed031e01949e98e990cc63a440d693ab1bb537d63318e908df3067417693b1260a063c06a80d3018e019432a86f90bc64f4c2b58589252a0ae40cf81a327d202ec34d87890dfe3b447808df52612133c77083e9075210ca9f4ced108de3c0294ac6f905da4f4c0d08ea68df3067417693b1260a063c03286e928021be40d18e011d563994752819f281a377405d80fb0d3250243cc84f70d720db40b846f9a7d20bb49d886e928024a5437c940d88da503237cc1a305da1ba49d8940127d24a540ce9305031e019405d869d0ede1be433193eb27ca39ea94ac19d05da4ec4982818f00ca4ef40d18f03252a02ec34e876f0df20e329f4c065033a0bb437493b128020e849f4540d8caa11cc23881a3267d502e9248edca7d34ec4982818f03463804752819f27d2377405d80fb0d321e6435c940909ee0dfc0b55409831e4fa432a8ea124923a7ca03c4cf0ce14d5e9ab8ed508d23b8aa02cea5035a3772a01c697017550069ee82b91cc90bb60cf82eca7ff4af478053fda60a37f40ea92b4a6531954235846f26514b1e9638696a7f73a542bf8e86a7e34af470b53e98caa11ac2378ea124923a7a9e4d2bd1d4d4f1e9e382c5058e391a9e3ce6105863aaa9dcc3fb1d814cfe99f8edca7230ec41fd8e049bc30ffc74f44178b5e30c2176c1a305da06740c780d3018e01946e88dd71be2020c20b93c71bc23764144803503b2375412093911bee0b149dc92b501c603749e48ddaa7730354066856b0ade0fbc6f2539185da06746e881a31be2031c06a80d31bc237641448dd703b2375412093c7082e020c0c780650bc615ac9dc92b5058623746ee52b5a56a086a6f0c2ed034637c49e38dd7082e06746e88083031e03540698065057a37846fb85e30ad64e4410d86d30e821a7c05d93b981ca37b29c8c2451bb64af46fa4de185da068c6f8819d1ba219546f08de909ee4d8e2d793629bc303540638655249210cc6f283b107f6378298cc24704354af606a80d32771105e06980c7039e07541448dd885db1874308813305da4fa498c838706aa091c9f8841727f603740d182c3031e034c03293911d22369c9dd93ab257a39ea9c8c0fb0586035406980c700ca4e441b781b9043e08642b581cf0bc60a249e641b9831e195436987410d6604f4294852b27da06e45ea53fb848e0b0c0c787fc882f0bb49f4931902661874308838706aa091c9f882c300ca038c9fd93fd03463c0c04182c30caa4ffc73d836f170a2e3420b89e0a7ff063c06a80d3018e19541448285006a0a2c219929f08da3b729fec0650586091c07193fb27e2020c0ce818f01a6031c9c88663042a4ef41458284a7f7035406985e30bbe15ac2f293f9a7f2087a9f8c2c3033a035406980c727d6)) (q (ReplayFast.packedGroup 6 0x5a24d5ca910a723c0c23680830326019416380bb0d321e6436c8e59135639ec2d7836f03aa09fa4d5c5391cb22a44781846d0106064c03282c7017626ac74882451b62179c7754db1858e02ec34b87970dc20e7c17749ab811a1a643cc866f0d2e1e5c34685390106019416493bb050a0a246d3828b039e00ec209d2bb012a104c0b0c161003114e65488ebb258636c429c80e513563a8a29cca911d764b0c6d885390dd250da29cca9127a2020c0ca85391d764b0c6d88eab0582019405d869b0f121abc17682cb26f63a8c1cc8345275637b2961d2c3258e038c0728ea3259e3a32963c53915224b0c75582c10caa3aec92493d1032a020c03280bb0d361e249aa93b90d9e0ffc96353b99d563934a148e86a6ab2a449e88083032a14e49618eab0582019405d869b0f121b3c32a8ebb24924d549bdc65524920ffc9bad2cf1d3d4d5676392c7858201949bd8e54a5872a4475d8db18cc636c271fc3b101da11726d8c65524923b544d6c3ff1de52176a1c84328a732a4429c885d276239944d5d2cf0dd1217629c8ebb011e19546d889ab01ae0b4c219885d1d3526ae6d88a910a723aac75d92c313564f1c15d82c5259e39124d5c655011e0a2401a8431086a0a141458611249218642cb93d1032a020c032865701761a5c3cb868d0e464aec71f93bb014217e429389ab135a124c72a856f1d8d26ae2e385c926b2058c4d54eab816a3aaa6d8c6551d76492454893d1032a020c0328e7f1c820b146d892c326aa4b1a6d8cebb011e195406b8433076236c2963c6cf058a091c9ba45398a72035c54886551d76492404784330762198c9dc8ed48a732a44961853927624f32961c0e301ba039473a8e8d2776368a29cca91070e4f1c75d93d1032a020c03280bb0d2e1e5c34686630a714aee01d80989c7f368c1ff8d9c8a73023c04186551cfe0a14144828b006a07642188e3f086a14e401f80991b5d3aee27b8a9127a206540418ee31d764b0c73892c71d420b5c16692bb28654b1e27b8a9128254b0e75d8a9109ee503295dc0e328093aee54884f71dc63aec73882c127a206540418065257602ec0718e89259e4b1a95dca9109ee3b8c75d8e710582065417680650d361e2435786cf28264aec7504ebb952213dc77193d1032a020ca1a8ebb258550d607180dd1d124eec6cf54339ca23a24a14c24526f1503677182d3258f198c75052c380ca023494382891ca2009c01a81cf03b20b147178241256a15ac1f7856ca5770e6495d92c31ca14aee032824725593aee0658a9109ee3b8c9e881950106019494382891ca207641628e2f0176090401f92c69523195454892bb011e492423c8ebaa5772a4476e808300ca3bac0728461281a035c15982cf05b20b6c16a8e911cb23a9473d824503aa064c95d540d95223baca069428a48709141779243255950a62f18a9107fe3b342bf8f00a81b2a44775847d07fe3b32961c345275650726cac0e301ba36526d8c4f7281a4e1a548ca9105b20b3c15980d7019213dc0ca80830caa36c4961924908660ec4a1483ff080a3abaa14ceb51d8d4bb60ea92df848a4ad2961c0651db23a2472880e508ca075412292bb81764ad434b856b0f2e176437085e5051e0baa6d8ca9105aa033c27b8db095234bb417686590caa195c96f94292576023c924842f086600d401480230762036422e809b01da2a44107943507fe3ad61fd8eb4a57750a42f185df25da4b7c27b819501063a8495d941d01f64b3c32b85fd1d12160415a8e5103aa4b0aa14d2ed25be13dc0ca808308be11f423c8ec31d424aec76c941d01ca03ec2678671056a501296fc4f7032a020c96f85df28524f4ca19542985da3a8476c8e71072a0394232808d250e0a1472883071d1209149c152df8106032c22f84791d423b6496f8e70a5db0bb432c86550cae4bb40478479085e10cc0149428a5db4bb415f84f7032a020c0328ed901ca119405d869b0f121b3ca1e85e30ad60ffc76193d91ca2075411052ed89ee0654041865525da50ec0478479005210caa1eced908fa0ffc761543b89ee065404192ed27a636c66d89386a5db39c4046928705121be40e781d925d950e601480d8a86f3a8c1ff8e9aa86b3a6c7168e87051a072aa19d389270d50c615a9336a85f4b3c748542981b20ec4075845ca5773b6423292baa84f0ffc75152bb85da01947508ed905b603941cc83451ca20af40ea82472575506e07580d8a5bf4a1c07282891ca2073c12392df280b4b3c74453d3811a0b5414480350caa11e421952ed80ca3b0c76c8e511c5e11f40728465058609042f1856b256936c627b82ed0cb2195432b86f9011e11e421784330762117407583ff01b20b5473a46f987fe3b62176c19d0df2039470786f901ca0bb406a80d30caa06840d193d319124bb49f494051b623a9476e8f0306de105a6d8d40525da1be407293d31912068432a941b1862509c3318db0a84f034c06a82ed0df203949e993e91de5506e0d086f901ca50141b78ea2a80b034c06a82ed0df203949e993e9034606849d89424a5db1be407280d527a632240d181a105da034c74d93e9282250849e981a301a6035417686f901ca4fa4a0893b11c52068474d836f033e187430885af036a4bb460453e9a7b23b1a9edcf03099e37da9e9d3e90346068437c80e51d46201e77986631dd5) (q (ReplayFast.packedGroup 6 0x505277fc2cf0bbe38ee2f88ea69b5719542328461267d005e98c83ff1b564f1ca04944d0caa4924041819300ca02ec34c87990e1e058420480171c7651440c9808302c21a643cc86b9285a053c77f401780e6020c0c9806501761a6c3c486cf0752005c72ec3ef0ad6088271dc6990f321c3c0b08083289e4eea6d5c2ed0caa4f3416785df0bc601cc92485f10ad6514c71d8e5d0326058404182ed00ca195416180bb0d321e643878ee11cfa106c21c836f1b5621d407680d89c7738ec72e5453811a0a14a24c30901b138ee00b81930106019416180bb256a1a6412087991dc238ec35c86d908324ebc73e531987fe058404180650caa117c98c8ea51d3e0654924847d1d424f1c75580bb0d321e6435c870f282a00540b8837902d55056a0a841b1cca10e44d58d96a633117c1ff81610106019432a819328924f1c05d86990f321c3ca04924928964c64a279451a82a5082a27c6631dba39ec20d89ab0872369a98cc3ff00ca0584a24845f0106064c9e380bb2812513434d87890d9e03441d4801707e215ac98c544b8d321e6436c86b90326020c94993bb0832512aa26ce590cc63982a25c6990f321c3c35c819308be0314065816101064a4c9dd841b06de10d421b843902da3b046d7817d00b20292a24c19308be035c065808308f211f47618e4d058602ec34b86990f2e1e6434686b90db21c3c757841b000e10649f7ce6d13560a146ce828b01313abe16180c50196020c21a843708723abc6ce89ab00b239b49f780a6a88f39044d58d90a88b365c4d58e64a8870d340a253f98cae17e430c86111c9a3a1c2cb82450bce5102297c2ed00ca195c16d83950bbe178c1cd85e50bfa15ac2bf93fb1c9a09149fc41618caa14bc17681610a814e2632a9375811e10ca52fc655271105860b0852f0c32184432b847b08fe3aac52f8e9f1d724dd474385f90dd200242f38e4d0b2e0914a20ca610b9e29929bac1610a5e11ec9ba8a5f82c214bc23f8eab08f61864308865707fe3a8ca208e8d0bf21ba40048e550b2e15bc1228a5f0b8e2982a20c16107fe4d669678ea2988b310c2e48c4498874d646214db185760b1472241618a5e0bb40b080e51b62504aa1fc5af1719504e291936a9d7311ec7634db18a5e058406e80e51b4602240718e8d28760dbc06d82ed0caa504c29e943d1b6210bc225854f1d7150f603882cb01b1504e2978477282536c61ef93cd1db23bcc2d78db0a877368c4d58e74a87339fc4d58daea79b186430893cca827058407280dd01c614bc23f84131db23a346d189ab1cea0dbc2d78db101c60394746807714123bbe12c8eeea80b1ae436c94129b630f7c30c86111b6239529ecc2d9280a177a75ac08f0caa11dc21983b11d693ae620083fb1d710e4e047865508660ec4014842f0cae0b2c06c80ed245505860b08655072614ba9c4c2ed0a81058629782ed0caa058422f8540a5bf0b649ec46f98c32184416785df0bc62b8c9c4416182c20afc0c9852f01060bb4032865501761a643cc86b90db21be4a1c941325bd50e637c94390a5d3b4616c93d90bc6160476854398caa0bb4a1bd37d0a8150d616593d90bbe17c4768543380ca15ac95a824527f514e60c980830a7150be2ef941f8be23bba9bec47b08fe3b5237cc161057e020c0c9806501761a643cc86b90db24df437c941386de0afc0c980830b5e09fc13e8013070a05a2a02c5e30b0217f29e6c2cf0bbe178c9c4c5f10b254df629783ff05da19542a0841388fe3bca0b0c52f082605824d6d3ad0131104e32a839385da4d120b0c52f05da4b0c9e6852f05da19540b093b1280a4ec49c44161935a0b1c0c9852f281a05842098392a5bf19f476143938a5e064c04183931c5b0bb432a867d1c990e4e163806501760bb432a8393011a0bb432a828505120a2c0e781d90cfa1a5c3cb86e10d820b1c7438e2d048a00fc0fc837b05cd104e16381930825363600280788827020c9be808d00ca0bb432a856f07fe150406b82891d1a073c96f4161811a020c03280bb0a5e0bb416493af13560a14144828b039e05845718ec30d321e6433786970f2e1a3404180651c5a367401f841282c3020c03280bb0d321e6433786970f2e1a346c6803f282639446c883ad02c1504e032856f04824ad26c6c6990f3219bc34b87970d1a020c0328e2f1b1a0eb401d816182c20252a06c2ed0caa4e24a02c67d1cd926b629792c313594f365719356935b0bb432a89ad0cfa3b529ddc6970f2e1a0c73f808d250e39849f393dea77309143fe537ba6f63b0c2308ec6a6f711a42318ed8a6f30ae41618e44a6ab195c16a85df0bc615fc2fe532780ca39347368e87011a0b541448245039e086a961c65505da4b0a963c655258711fc2a0453981f619c2297c5390a5e19549248ecd07fe3baa297c5390a5e03947754ebb9cb23c0c30c86111d9a36c62cb8a918ade31024d5c2c9277514be54885391e063b74236808302ba0bb403289ab1d4a36c473d82c10b5e14bc72c82d707320d149869327283914be54885391e0636c473d808302ba4b3c7488009048a4de42978a089b630bb4032808d250e0b4c91b8e5905120e5414582c5039e07641cd8e370482086436587970dc20b9ca1749ab952214e4781846d010601940c982c701761a643cc86b90db226ac9d88e7b0b5e0dbca0f827f0026) (ReplayFast.packedGroup 6 0x17e407f8681032602ec34c87990e1e1b6435c815d0caa10621c9c41705da19549b180fd278e03fc00386570bf20ffc0b0808300ca0e4c7558e470d02179c7688245011a15ac94e92b505164e721c9c0fd278e020c03280bb0d2e1e5c37080ff000e195c2fc83ff02c219541c985e70cc630cc1c482ef048a38b472c439381fa05841ff80070cae17e407f839300e6105c20293e11d81105e07f80070cae03f42fc83ff02c2106c9d88dd50d02064c20b46818caa3aac74f8e650bce49249f444178106019405d86990f321c3c36c86b92762001c32b80fd0bf20ffc0b0815d0caa1a0423d84168d03195476a8e6d0bce0dbc619441b81fe001c32b80fd0bf20ffc0b0839308f6502432a816107fe03f400386570bf203fc1c99249278e035c065808300ca106c7558e471d42179c1228d19253a16bc14582851cc9106e0b083ff01fa001c32b85f9072611ec06b80cb08360a240e7852f289915963318e588a5f020c03280bb0d361e2436782450431106e041806501761a643cc870f0db21ae4003865701fa17e41ff816102ba195420bc4170cc610669498e7f277a1064619848908350e4e30c86111daa165c76840ff800e03f41ff8e811d0e3a6407f8a5f1be903fe003847b1be903f61ff80070106057417680fd05b60e6407f839327624f641a2847f08fa4c346f294311cd90e4e00380ff072614bc9ca82b726aa39321c9c08300ca11fc23e8e4d1d9a091415b8195270602ec9bb8e6c81ff3a1c23e935525be14bc1c98e6281fb0ffc00381610106019407e80ff27624f64a00847f08fa502474f8e6d01760dbc34c87990d721b640b88013051e09e207fc3ff01fa0bb432a80ff26c60ffc07e80ff000e058404180650caa159474f8e4724924d5412282b71d42399405d81d50d3250cc3cc85e30bb21ae438780c90186179494e828b05220a346cb8e2500ae029c051843502fa107c139816c8acb0ffc07e85c3000e058404180650caa195c15c80bb0d321e6435c86d90d0217f43c0836f186205c4202801304f20a347348c2f0ab218d42b887590f3e1d3c2b28c2c9cd315fca198e4c8f03001c32b86810bfa020c03283ff01fa0ae405d869b0f121b3c07f87811cda01cc2bf840507de0ebc734478185aa4d542f1856b264d1a06041806507fe03f415c80bb0d321e6438786b901fe001c0b086550bb21e041b781711866005400984892866106c340478187fe03f407f85d90ad6177c16a808300ca02ec34d87890d9e001c993857f1cf903fe003808300ca032c06b847f08fa50247268e9f0586091405d869b0f121b3c07f856b0bb6179494e828b050a4ab473640ff9c9a0194977932681fb170c00381610106019432a8e811d0e064c924847d26aa3a2496f8e63276639149bc81d5186250cc05d85b1185e1a6431a87990ae21ae43ad81710f3603fc07e8780a827171c68a4ed18bce3b429ecc65727b14fa675085af1a314eee2e38c32a6b33a442678dda9da3195468c85cf1a2d292e2f3824f149536c69e38db105010e4e15e8e44800f0bb400393b105963b4422f935927764fa49e894131d5611b41c95413a7a205841769413082d4eee9ac845f08d211bc1c9c6551dd63b641c9853ca6b3117c32a846308ce11846d592930a7a4b7c1c98ec29da33b449dd819326b150b63318416a83f11f476353bba59e4eeaa05c47f1dd54eee76880072762058403280831d464eec73a53638a825022768d2cf2816001c17683ff26c63b44a0f8ea515c63a7aa0fd3b102c20bb432a94158a82105e32a8ecd1cf63c0c924836f082e3b729b1c00707fe4ec40b08655283e50549b1541fa81650d40035415a816001c16593b100e205840ae82ed0caa03cc06c88750cc64ef2455c4391155502e967940a99cf342c2948ce6a8170ffca058193281211ec74f540b87fe001c9d8940b02c21954a0a93639cca3a7c755924926c63a82a0ac0072762502c6ea808300ca02ec1ff81610caa195ca258663282a0dbc61885af0b8e173c6198c2f0bea161476684771d85505673d847b1cd9502e00393b102c2020c032847f08fa50241ff8e9f1cda4eee1b782bf01761a643cc86b90db205b40b88013277550260c981951d493b9e05a93d108e24daa75cc45f08c62b346d54007a59e001a638c065048e01e400282188df30af49564007800e3a8c00382ed18e2117c75c86f9282611c47794eb98caa3ae49e88f0308e211b4a0594089d73117c32a93cd24923bac2358ed898e33b9c0038a5f02c2195430c86110196035c23d847f08ee104c75c8e551db2165c2b78d15185e16bc1c485c7281a31c468b93ef860e0a12773c0071dce201c167942e9dcf001c7738806a7770e1413c4ee781ae064c003808300ca11e423e8ed91dd6395476382c301761a6c3c486ff002e4c246f68401029e3b9a00bc56b283e176a003c007002e0bb432a854108f6378298cc6fd0f321c3a003c01705da001c22f846308ce118437c9292800f005c1768655000e150277fc08d05920362757c08f085d0fb61b78874800f005c23d847f278e001c1ff8e4c800f020c0c9806501761a643cc870f0db21a5c3cb868d08ee11ec06b80cb02c20ffc9be8ec31d5e107c20d85af000e4fba00bc1610106019432a83ff263236ac00b8ea51d3e065403992491d423bfc9e38eab01761a643cc870f07da))))) (q (q (q (ReplayFast.packedGroup 6 0x4b9c6c94c89800e058432a808b05da05ec07a8a7700ca39fc7818da3010a4f44358876f0d3a322405d4de1800e0bb47048e19185b2b8c6164c2f937a19541768541002e26f400382ed0caa3784047843300662b1c6174de1802e0f7c9e389bd000e02bc17693571866297c1649423010a4f5c6d8c65501160bb40bd80f514ee001c0b08df727b619c4644c0dd1911297e32a8a5e948f001ca0c49bd937a291c209c0d70196001c05782ed0caa104c23b8e0f1db205ec2d78031051239d2523c017100e26f622f80d701a2032c00b800705da019432a80e507fe291c0b08de127624f544de8a7702f600c407a8a4b1b624ec400380af09021614a118f070b5e0e4e33183929bc3001c1ff8a4702c2005c9e38de0948f035c0658007015e0bb49be8ae308ee291c2d78ec29bc3039422f80d701960bb40328655137a29dc0bd803101ea0a246d58db1882249249c38de5010a4c7a6d5c45f000e02bc0328d19010a02ec34d87890d5e368c2d781351bd1368e03281351bed346622f80d70196019447b808701764c549b449bd81ca117c06b80cb000e02bc03286551c12386492489bd1c1a4ebc4d58285010e37e46c4828b017600fc21c935f0131345e1a7879c9a2b065c6fb8de919f716bc6ec4c89a5ce36ba639ce7f0ade3902619c007185f3864616c6631c292b9632c86550cae022c044808f1b1211644558e0c94971874308834f047129261618e40802f0b3c00382ed0caa005c7008ea3011605ec0128a4b08fa378200bca01059e001c1768655002e29247078a5f811605ec0128a4a9493280400b800705da0ffc52f92df1c12022c5244a5f859e280400b85df0be2001c52f808b1c2d297e5008017279a01cc16782ed149703cc06c4a01800e0bb406e80e51b464b9c7074017800e11fc0b0847d08be032c00b82bf010a0bb4032865501761a6c3c486af14960ffc707940b14ee05ec5008dec9497001c17680650caa382453b817b1bca03d409a4a0181ea4be200bc2cf000e0bb400b93b11cea37f40458a01149303cca1e4a01800e37f4045847d07fe291a43ac00705da19547008e65011621d200bc2cf05da005c9e685e30bbe01cc2bf94531cf9005e52482cf000e032c23c847f08fa280452388f702c20b0c00b4a4981ba0394a1d4017810e117c167800700ca02ec34d87890dfe0ffc707940b002e29dc9848dec948f001c17686551c1221d47364a01800e0bb432a8dfb10ea390247bc00705da19547068e7110eb4d0c0bd4161832e066c6f88a771c29001e00380e301ca3a3496781608e4b391c75586550c3218442cb8e9f0ade34520b0c00701ca037407181610caa3a34751943b06de1c9443a8eef140121d603b80068e4b195430e8611069a2e122b2c06524851066744846b1d2103f639283a7082d001e00380fd05da195420c8ec724923b64235936a8833001c07e846908de3b6475a8eea882f4f3c9f643938caa4cfa140c45f27a64d549bd4007800e05841408393083202d437480091b62105c127806500ea195430c8611140229242e782730b5e171c52392452492165a20bc393050203f473a82d3082d10661c9828101fa001c17682db0732106415a8565010639541a293d91bda507ca05868181f60644a0345658502106415a82ed07260b6c1ca839b01fa020c0328245255a1b4c36587410f2e1a7c37080bb05de06542f2940b0bbd10661c982db050203f420bc2ed072a0e6c0328e75011a4a1c91b82891caa0a2c0e78245056e4b621c9c0fd1d460e4c20b80fd000e05841b786551862195c2fc93bb1de50e4e20b80fd0832020c0328281000e0e4c9d8940101761a5c3cb86e102c239fc73294010caa0e9c1d0824f11ee31ca20bc0fd0832020c0328281000e0e4c9d8940101761a643cc86d90d72105c75180fd000e0584041865506de21d40b8816d002603e40be827905160a441468dc91b4638cc9ec805b018a028a20bd3b11ce90e4e07e84190502020c0328417278e02ec34b86990f2e1e6434186b90d020e4c751816101fa19541b78c311912159467d8e608acb03f420c808302c20dbc0b8800300ca091403c439381fa3a8c340841707263984716856487271a0407e84190106019420b93c701761a5c3cb86e1050205841228a4b07264d3406780d70ad6297c32a85cf0b9230c41c482ee94bf0fcc76a4a4b8d02105c0b08e7f281a50b21c9c08d07260a02340c0fd082e001c0b086808f030a1c145929c8e1f0a2c14381cf04310e4e1c982888d03184430c83df0b2e195432b8e550bf23bcc2b794131a2d14be03280bb0d361e24367841a8833064c75144178832105a20dc2452559106600380fd02c2195430e86111d460dbc1a683a7279e300a20bc28101fa395473a8ea30586023416a828903260e4e0e7852e850303f40038e8c81fb03f4231846708c236ac961929282df0dbc5c240ff8caa2b9207ec00702c2195432b80fd0bf203fc37482810012292c1ff800701fa03fc374828100124fe46d886570bf2020c17680651c8a05bc05d819515c63a420b7c0650d321a6c3cc87890e1e1b3c1c98e63011a0b4c144816f039e090410c43938caa49247448161010616bc20f84891a3103fe003865701fa17e41ff816105da195407f841707264ec434084190cc6505220cc0fd07264ec46ea808300ca05841ff80070cae) (ReplayFast.packedGroup 6 0x37ec04380ff0176117c75c942f1dcd03fe34b869b0f2e1e2434186cf18e1005e00382ed00ca195400b80ff1c024b940458a7702f63464018803301ea0b8c750924908663a7c06b845f08f211dc43a82891baa3a9404281990e2602ea171c00701fe4b94700865501160bb40bd80f5002e3464057808705c6391c9d88e65185e16bc75583ef08320664752841b88fe4f6220cc065083202ea1f7c45f08d24b7c74f42e3810e001c07f8e010caa022c176817b020636f4965817d002e34649788e811a221a143cc868f1d464b9c6cb8439012d03fe00b800705da195417180ff276230bc336852f0caa49240478411000e0bb41f792931c1205ec019843308ee0e4a1f7c655011e0bb403283ef083605ec68c803301ea10cc22f84770e2602ec04280811be91c4e032869b0f121abc1ff8ded25f23baa1f7c00714ee0fba336c47927b103fe32a82e3000e0bb407f852fa68a058207fc01726f2195417192490822001c29780ff1c1239340718a7714bd14be171838b0caa023c176852f02f600cc21983ff08ee201a297c38b0837001c1f7c3ef27224e221f7c47718650e2e32a9249000e0bb423c938900660ec45638e0507f63822171c007015e0fbc1c593b1148e29dc68a83ef07164ec4523865501160bb40bd80f5002e346453b93d500ca0b8c6f48e71010a106405d845f27a2150476e441980ca4c2a171c3ef07164ec4523865501160bb40bd80f50066005c68c8a7727aa0b8c0328087083202ec22f846b08da4a9a20cc007015e4ec4032869b0f121abc20c85af26d110660388ed51e0e16141f8438b85c60fbc00b800705da19549e3838b14ee4b2c20c819702c2379423d92a48833005c1f782e3278e0e2c68c8a77083236ec07f441987de4f1c00b82e30716022c53b8d190caa0bb40bd803101ea106420d852f08da1c4a297d39f0516021c32a808b05da05ec07a92cb02fa346453b806501761a5c34d87970f121a3434186af1b4614bc3368db7012a364403c829f271d19b6043806501761a6c3c486cf0d2e1e5c370828b000e02bc12282eb0b8a087a297c065026a376a20dc65501160bb40bd80f50066009453b8e2d1c650e2e00382ed1c32291c6ff8e0d1c1237ec043846d07162b8c0b0438b848a038c0468007015e019405d869b0f121b3c9a682190b8a073c3c042e387de005c00380af05c64ec45238a771a3234549ea841b0caa0bb41c585408837291c32a808b05da05ec07a8a7707be4d5c00380af00ca106c04380bb0d361e24357852f0cda16bc9ed81368cdb019497c8e7a8a5f33ec6fb441b80ca39c46f48edd010a133c33644139d12398c2d78e9885c7001c17181611b2a0e2e1ff841285c7005c1f793c70716195404582ed02f603d40188a771a3210642a083ef278e005c1c5808b14ee346432a82ed02f600c407a841907be4d5c03289bd01761a6c3c486af05c60fbc00b93c7071629dc4de865501160bb40bd80f51a320f7c9ab852f083526f630883df0c32165c0438ee31bd23b742b684cf11a114be12280651b6215bc9a6441b9d12376c9ac80870ce1106606b82891b550e2e1ef86110c32165c9ab80070cae38647068dfb0ade10642fc838b188510662b78087000e37fc12280e300ca4d321f7c017137a4f644de8d95137a0bb432a8541002e26f420d852f01160bb432a817b004a00cc20c8e4d25060fba20cc017137a106c297808b14ee0bb468c865502f600946e482d500664de420c8245149637c41f78de10ffa37a26f8c7fd1bc937860ea808500ca15aca1992ef08d61b4c6f887412665106600b8e891d0e021c20c83f49b934de432b85e30bbe17f42bf93fb1c9a365452fd3b91bc9292e3fe8dd88833398c20c81d5286514be9bc800705da19547068dfb0a82001c70493551bfa021c6ff80e302c23854994852e883726f400b93d9137a292c53b8d95002e346430e861126f20d5452f82d508363a246ddce51277237a26cac00705da19542a081609a330bb49738d9488370eb4234808726f2195404582ed02f603d453b806501761a5c34c869b0f2e1e643c486830cde1abc3678c8908360b8e6eb82e3026d106e32a808b05da05ec08180f500ca075400c803d083636ea644c65501160bb40bd81031cc636e46888e4094bf195404582ed02f600940188a7707be178c9cb80d9051215ac06d854126f2001c0b08a5f1d1239446f48edd048a133c4f44a5f80ca021c23483ff1cea39549768e8c9497001c9bf49bd802e001c17680650caa032c06b845f08fe11f45008161137a29dc0bd803101ea0a246178a4b1d863794043931e9497035c065865505da26f40bd803114ee034452f8a4b0b024a82617d3dd2802398a52fc0d7019619541768017137a05ec0188289020603d453b800708fe0584500845f00ca4de468c808501761a5c3cb868307fe280472a8dc91a223a324dec007085f11f490a4017800e02bc32a8017085e3aac4de85af1d424924a138e9e937b10bc43a82c91cc910be00b82ed0cb2195432b89bd185e4ec41658a5f148e023c21784331c7e50f2617cc2f002e4f1c4de82ed0caa378452f8541191138ce0328df71cfe398476a819703aa368c358876f0da23972644c2c9000e058464483931c5b195404582ed02f603d453b8007015e0194043846d0b5e376409a86b10ede1a7405d80dd1beb)) (q (ReplayFast.packedGroup 6 0x5c04682c9051226ac32c861d0c22195c22c82e308fe11f405a8e151c1238347078d89071610e41aa8dd1099e2ea205ac01705c611f423f86570cb226ac22c808d05920a241378655016a3a8475194451d4a3a7c1c5843909ee37742678c9885c702341648289004e514c2ef40b5810602d400b808d05920a14145828913564ebc9a582e326f60fb41c584331ca237a47618ed91b3e3b7416180fb0ba3133c070867088670b8c308861d06aa4f34062934b010626ac04682c90512073c0138021050a0a2c9d7843301f6174427b928d082d17467758ecd1c6e369c297c3ad008a10e40708099003219cc34844338cae196422c8655283a37b46c3841988722eaa1f6c00705da35b21c5c031004e1874308944285db001c6ab8d711aa6350c1618045087203840e0d3b70131005e30c8611002e02d40b8819328123a847238e651d562b8c2d785971d3e1c942b78167188102d60e08e01016a05820e0d409016b2b8c17140178c3a184400b8355016a05c40e082ed07163a8475585af07be19545ed867d1d350e2e32a838b1dc6198c33e8edc827b1d04359813c87171874308835507be0dbc32a8b85171a13dc2d794371e050bb60e080b50c3a184400b83550c32165c1768ea11c8e3a7c755856f0b5e2fc2176c611016a18642cb81c102e2187400b835506de0bb4771856d17150bb60e080b502e21874308801706aa05b4566836f05da19545c280c501a2196432b8b8d0b5e10545bf84591e0e01341b8c26300fd0bb6003943f1b0105b61b7861d0c220d5417684f702da3c0a0e0c0b502e21874308801706aa19547328e7f038219f4a07436980fe098c2c741c18c321844736859718e603fe1b58b8a816b1874308801706aa001c32c8657059e02d45ad8e011c1a353c6fe8e0f00da03c407f847d01b202240e08ae481ff37441718e091c2a133c1b48b82816b005c07f80b500e60f7c23e8ae3059e187430883550cb2195432b816f01e20364044845906e23a8474d8ea31156365a1b8c36f108102d630e861106aa1954171816f06e23a8474f8ea5016a37721b8c2e306de0bb4a0e83711d863b742678b8286e3507427b8ecd170613240ac8ef685db19545c2416f8c3a18441aa80070caa358c3e2816e81ff0b3c30e861106aa001c32c86550cae356c738806d01e203fc23e80d90112217c42881c188b2105442440ff9bb219541718e6d1cf602d626784f7178d005e05a801702e2053407f4171a82e2d6a0b6c5af1d7503fe00386550c3218446ab8d631ada36041b785af18621f145718597152235a200bc0b500de001c16780f3002e4f3406c8ae3029a353c00386550f8a0fb46b14017800e005c0a68d4e802f11fc00380ff002e05346bc40ff800e1db200bc47d2696117c05a80af260a005c3cc86990176053427b847f000e196432a8d631ae20dbc2488c2b029e154200bc47f029a1b6435c84f7000e358c1b78017070a05b205ac00726c102be05782bf057a391a057ca491cc9005e13c801303aa05c472884f71cb1001e00b92cf015e001c1c58016815f005c00382ed276202bc2e892e7255e02d40e58ad50ffe4c8a05ac007002e174437482ed015e022c16b807125960e541cc81c101b211fc1a280ff1bb6066474840af802e001c17682d707320d149d880ff261a291c967841a800f005c1768655015e023c0038a7702f600cc21980d711b9001e0038655015e492490a40af802e0bb432a8419011605ec01892fd0caa106404582ed02f6007c01885d1002e001c057852f016a002420992e7255e072c991820b06560dc42d782911b3d0dc632a808b05da05ec07a92cb02fa005c9c585d101fe02ac6dc8c89007a0dc2217c76f0d5110662e880ff015602dc00b800705da01946fd8dff048a1064046923705a60a241458395039e4b8220cc00701fe02ac05b801705da291c6fe82db072a0e6c2b285e5085e177a171c47f279903fe00b80ff14020b8c2e8838b8cda1ba2171c0ff011e0bb432a82e302f600cc21980d708310b8e07f82e30caa492400b800700ca18643088dfb1c1237fc12282b7071602d4004859708e215bc9fe87e327050b8e32a9249002e001c176861d0c220b341cc835114ee485207fc01701fe0b8c9678d1881ff005c07f82ed05ae0e549d88713264a005c0038dfd056a4ada389c01701fe0bb416b839500e2019432a871301164b2c0bd80f50ba2070406c845f0f0202ec042808711ed1e0603286970d361e5c3c486830d5e04d400b82ed05ae0e641a2800700ca01d44408ddb26224b8a389c01701fe0bb416b8399068a4ec40038e0d148e4c146e885d11bfe4cdc22f846925be38222e8d2cf002d03fe00b861d0c2203fc1718a771a320d449d042e381c6005c00392b681ff005c176861d0c2203fc159839905c629dc1a842e3802e02cc0038e0d1bf60adc15e8dff1bfa4ebc4d592371bf236241458e0f007e4f9c21c89ac81ff03fc00b8007015e0b8c2e880b485c70b8c297c01714ee0b6c46e40ff85c6005c20c82d301fe02140438e7081ff001c05780ff002e0b8c20c82d305b6104c05a806501761a5c3cb8683191216bca148e50883329dc46e801685c703fc0038dff1c1a37ec17184611c1d0b8e12280071c1a021c00b806501764e0c34d936f1bf903fe00b800705da019430e8611059a0e641a88a771c1a) (q (ReplayFast.packedGroup 6 0x3fc70c85f9069a0e9c0b740ff9bfe383c0038d4f1bf601a40438e0126f20e9c07f838b032e05346e840ff8d361e243678dfb00d2380430e8611069a1f241d0884718764ab416a8dfc816b005c0038657010602d46b18ea11c8e3a0403482b701fe08540d18ea30bf2059c13c838a82cf3aac72386190c222b8c2cb8e9f1da215bc0b38c42842b001c6b180ef0c12195430e86111d4a13dc753834d265e054c71283391b7a0ccc57a40ff9c8e3a0415b8069000e358c0418285048603fc0c882e281ff195423f81a30a7a150c75180e708c2001c6b180ef07161a5c3cb872301fe4a7424981bf051610e410a42859d020a1472342e3829a3772142cea52812001c6b182b700d2020c751841904f31a6c3c486af029a4eac6ee4215a6b6365a07fc47f0caa17942ef80d30a8102d60418017000e064c9bc80b501fe35b47288e891dc63b64034846701ce02ec34d87890d5e05349d58de881ff02d400b80ff042905be1d08ba30b8e4a4207fc3a70cae17e430e8611069a03fc942838902dd05b61c4816c842b4de40c980831d323984779806908c2039c05d86990d361e643c486b90db21b3c13c808d0742090c387821484f3001c6c080ef0326020c73f93bd03aa09e414582911b5e4d6c4e0817d06e2373a140c0071ab635c41b785af256506e600382e282df171c5c7413d88264ecc9e040ff86d62df207ec37712d102d600b93790326020c32b80b5011a0b5414282890516009c0ec82b101d603fc14080d901fa11f47288e891c5e3b649a5823d027903fe32b8017016a023416a82850512076415880eb039e009c9bc861d0c2203540cf85e30bbe0d542b580ff02de10cc2fe416f8346067c0038d570f8a35e49a88d4b00d24f3c10d80fb037103f632b8017016a023416a82850512076415880eb004e0a2c9bc819301060a0406c847f08fa4d2c1b480fd09ee502c296813d81ce0e8494f40ff804e008400386571abe0e4c2fe40b58326187430880b501a603542f1856b01fe3944738819f03460d546f4813d1db903fe05a80d501a6177c2f1861d0c22067c0d1835501fe14bc1b7816f02b2192c0da841709ee3bdc5c884e3170514be06080cd000e356c2198e7c81ff005c07f4433809a0e4e2cd807e816b005c30e8611016a3a241c98e708833039c23280ba87db1a7405d436986d23a4205ac0170c3a184405a8e411c8a0e4e1b7834d074e06ce1d08b7c816b005c05a92c703650e2e230928a836701a49bc819301fe06cc1b781d506d23bac23080ef01063a4407380bb0d321e6435c86d904f20a2c9ad89c102fa37341b8c0f902d106ce1b48e7a81ff196432a8657055a116407f836f06e206cc7468eeb052213dc54f43719b4e0da627b80fc8367195421c8a99181e0a4427b8e9081ff195430e86111b2639ec73a84f708720d345d540b5a6f2064c04180071aae35c46ad8d5f00d2039c230836f03aa02ec34c87990d721b6413c828b05220a346a18d530112015c4e080eb1a8e028c07c817d02d1005e00b80b51c024fc470c866327d502d600b80d3018e001c05a8d6301fe39941b4828881ff02d40d98eab002e3a8407f83df0c3a18442d7819f06aa068c32a8e9b17b506ce05a93c9002d02d600b81b3016a3b8c33181a31db902d600b81a301690bb603493c4816b187430880b506aa06cc07f83df002e063c06980c7071609bc9d789ab050a0a2414583df0106186430882ed06e2163c336438ba8460dbc32a8b8d170a16bca0841b3802e4af40d98ee0827b03ec16180690caa0dbc0ea8b85044214ac09e86d28367005c06a80d30bbe031c30e8611016a0d540d98285060e105c0d184f727fd06ce00b81a30c3a184405a835501fe0f7c00b80d5019a196432b838b0366105c714836f02da4f8422941b381aa034c2ef81b3060e50aa1c5c6590cae11641c5836f02d90e2e32a8e751b2638a420c416d8caa2e345c2841516fd03fe041801701aa4d2c9e6935701fe3a847238eab1d3e4bd41d6856f033e377407d816d0b5e3994a2293af1c4a011400c866f0f321bf4984929482db067c30e861106aa391c06a93cd1d563a7c2b786190b2e2fc207fc611002e03549e686190b2e034c063861d01fe3b8c2b6816d06aa2e2c5f8836f0712171c7388b9f27de2fca0b6c1ad284103fe00b81a30c3a184405a8355002e03549e686190b2e4d2c06980c70cb2195c0b6942513560a1414484590516073c1f640b5833e005e05a80ff1c023864616801701fe02d470c8dfb1c1a26ac32c861d0c32184432b85971c1215bc1c5835508b210ca07fc017011a0b24144800701fe358c1b4c3711d4d03fe04180b5002e02341648289004e0084142828b13564ebc137861d0c22064c07f83df15c614bc0a6835506d20dc433683931dc519b632b85f50cb2116433684330b9e4d021b8c0f1004e00841b8436981e2186430883688cdb1954779943928221062297c0071ada0bb60038d8108da355c03482ec81ff02d400b861d0c3218442cb838b06aa14bc771856d01fd14be32b86591356116404682c9050a0a2c14486110c32165c9a581cf04de0fb61f689ab04de10cc33694470a5e3952219c65508662f62336c56f1d8e3674297c4390b9e2ec2219cbf1082a2eba1f6c0831bee3bcca1c93df1daa03ec297438b802e0234164838b05110b8e3318d78816b) (ReplayFast.packedGroup 6 0x1a40748243255a1b4c36787410f121acc36d813504f603dc145929720850fbe0ea808505720dbc13f86db0f121b3c03482b90727090c956438d832601a49d54281a17a41f4033819322460dbc07482b9071a05f416f82810db50e3683e838b81f6019c9e142818f121abc9d5413d827a0a04868416d80d205b41fa86830ad61e5c9a7436b806a084a0b6c07900824f848d6413d827a44ac8918f65217a05b483e42df810a022413f827d03a60a2c57090ec82db064c071806506de021415c93ab0d561ac435787970ede1e24341816d0dba1bdc13e82df27c905b6032808526661d0436f8d8d04fd04f6161816d1e86432c83880e3048a04f20b6c2c300d2020c0c9836b06de075413f86db0db21e243cc86cf0dea4ab40b693e486d70dac8ad437180e60fd21b5c2c30326420c7bb8369848a4fd21aac27f067336cc35e4171858601a40c993e502e24ab20b0c24302c10a0689b918b1f26424415b80e3048a05ee0c887fc82ef0e848ad41718d9e1e2437b416d874205861238f82827b065c3fe40b58df61c5a057c68d00ff1e5c35b4017800e18743088657002e057453b807f074e0d3c0bb80af1ada3a84744806d07422df405a93b11ce209cc0b682ad0556013407492da816b1874308801714ee0d3c03f83a7015e37a47448ea10742065c0038d6d0116195472889b5027a0674965817b030203d46e293031c5e098477040af802e057430e861114ee0d3c0bb807f0116001c32a8087033a4b9c965817b02fa0604018802502c24b946b18e811b2e36f403380ef01be010c05793b11cca16bc1488eab012a0b6405a83ef0d22036411c8e9f0f1211fc2b586ff26123a92057c017033a4b9c0b08d97259606046de804302ba4b94033807f1d02001c6b18655011605ec018817d010e391c12180af02e239949cf936704c23a9a0b8c2b701be4ab4148930e815f058403f8e810486005c0ae8655033a4b9c30e861114ee0d3c0bb80af13d610544f2416d950e0e245424161802e057430e861114ee0d3c0bb807f074e067497386590cae11640b8413d8486278a057c6590cae116203fc01702ba01fc09e823b15a6095c057413d80fe01c400b8a770116195430e8611033a05ec0188d16815f01fc9d880071ada356c1b585af1b0101fe00b8a770116001c30486550c3a18441aa819d25ce4b2c0bd818100624c4c057807f027a358c6cb8dbd1cca097498b833b1c4a4d9c0b6413d811619540ce817b00624c4c07a80f325ce05740bb8a770502058409e42e38066007c1ed4281833a4c920b6c33314d501fe00b819d259603cc0ae8a770c3a18441aa817700fe3a8473285af037a3aac1678e3b063101fe32a808b033a05ec00f8025259603cc973815d02ee01fc0b6413d827a196432b845902e239c47718de91db2367c0428197026a119c070932082c31954045817b01ea00940ae817714ee196432b82cf01b2116422f847f08fa05840b88e711bd23b646cf8edd1d8602142e8416d837a105c00386590cae35b420a845902d9085607881b380da01fa0b8c417082a05b60b68b9282df0144912413d80ce01a46eb4017800e182430e8657002e4ec409e8e011a9e37f40b882d902de37fc0d98253074e37e4155833907420a3453781b986ea2a5a0d9cdff000e353c70080710c3a18441d3814d07420d3c11889e303ae09246fc416f827a005c9d8817106d2385a09ec017027a0b8c09e801702de3a049d88e651d42001c6b1861d0c22195c0a6834f03663aac2d781b91c4a0aac1468249138506e60038d6301de01c497f41b39d024ec473280710cae0b64118823703ae160471282ab26020a34124928f1d4905be0038d630716095c03880ef0cae4ec40dc92cd055d04f600b861d0c2205bc10a836f027a0a0412d83a71d2a05341a781b2827b08541b7816f002e4ec430e861105020dc40a6834f071a06cc09e438d85b201c430e8611069e105c11b858126020e340d98e88871b13dc780437182de0e9a140c21506de05bc00b93b1000e19546af8281074e0dc41d08c0286e3001c20d87c48503001c6af8d6d0cae36042fc8280842b005c9d880071ab6085400380172762356c0b78e630c12187430883a7074205341a7815902a6193c19d8ba513c60d6c576416f802e01c420993b11baa064c296816f04ae0e2c32b81b9055e01349cc41b984ae03cc16580710c3a184418a8311072600841b8879c82df0dbc0c993b1260a001c30c86110cae35b46c081b90b5e068ca028ae30f3235a434c86f5075a05bc1c682590bea1634622438d800e35c46c085af08da03cc165838d06220a2c13e86df0e821c54245841c8a5b005c9d880070c12195430e86111ab60e2c70f814d1bb2054c03380fb27560ce41a78db90d560124199879715d62bd4351816302290e4e12b80f3059601c430e8611029a0d3c0da879d046e00b41c992c52879104e00b836b0a5a0134209452d84ae0da407982cb276201c430e86110cae0e2c15783150826008400e879d04660d3c9628419833e0362209c25701e64c6a1c5c25700e218743088ab306e305341a7436b800e35f41b4c2cb0b02388a171c0071ac6096c75342858282043a13cc1d7041d085612d8e7c82df4d5c05d806b10fa16bc76a4167800e35f207fc67704fd02d623e92de802f18743088657002e02d47008e0d1bfe)))) (q (q (ReplayFast.packedGroup 6 0x9843c442e185c21e1c85547898cda114c2dd8a648f0f098450e47858d324aa434b47838cea1d323c0c14d207d19d615a80850ce91dfe36c86048ef74bdc34b477181d206ca3b7c40907fe45248a0876d896e1dae1d783da8ea7074c01f87528ec301140e9809526ca09ea3aec28b02fa4e323a6c74d20020a4406f875d0ec2054c823817f00861daa3aed00101be0a443ae904702fe010c04a8691260e1db403c8f648edb4004823804301be05fc3b5c0950d224c740a6869720f91d7680080df05220ad40a98f65007601e4341938506da09f23a6c0bb056a021404480eb0eba093c7b2874d0ebd1d861278f648ebb02ec3ae90470e9643b43a6805701f203ac04481a1056a02143af8f65007a01e434186850d164bdc0f6867b0d2e41f40a791490ec21dac0c580a50a3207323b5c0eb1ca2393c3b5817d022e12b489d82a70cc111461da83b30c490a9e02b82a708a2029a3b5c05701d6394472780a30ecf0a9c330476181d60e6c0de82e70516028a3afc1a100da053483e806703221a5c91e83ed08be036416d914d08ce451a3aec2b51382054c1458f65028e038c83e819126661a5c9df923d04f61a2400280788eb301e413b86968eab0cc408a475384f61b6c98380788e9b039c8a3474b856a0a3402486c583a60ccc13d81f90d8a1b6a3a0c17f0e451cde36e85468e6b4ae434580788e5f4dc434c47258516082a391c0f905010d4e0a6834b8696185c1a9400b810e002a1b5c02306d5070604081c08e4301a495a471f80e648ea38dc05d2459159615b85648e2f049c9104281857e0a0229cc2c30a711c4e2359308886701b4219470f81024aea386c2bd1cf11c2e00387c48e1310249204707800e487a03cc06500f105a60418168843301a410c40998102026213dc08504f505ae041816a812b020404a441d810e10721f4c06b07d10876034821c844301a4110421b80d2086a10fc069043d04de03381368273019c09c413b80ce04ea20fc087083d025e040809684ff021413f4421810e108213ec08504f91bfe3c887828dfb1e443ae46fb8f221cd237cc7910e0d1bde3c887528deb1e6c38d46ef8f121bba362c7890d891a9e3c486a68de71e5ca01466b8f2e19aa378c7970ed51b7e3cb870c8dbb1d343a546d98e9a1cda36bc74d0e5d1b4e3a687208d9f1d3438546cb8ef61d9a364c77b0ebd1b0e3bd871e8d7b1dec38446b98ef61d5233cc79f0cf11ade3cf87608d631e7c3ac46af8e821dc2355c7410de51aa63a086c88d3f1dbc378466f8f3219ba34ec7990d8518163c386048d371e1430246798efe181200cc679003119be33780188cd719ac00c469980d21be234bc0fb00ce4baa347c0710f391a1e046925c8cfb023492546778a9e48c2339c627245d19b602f9222814f0224053433d8c560cf2328c071242d08c60388230885b023c2164431811e10c211cc071047108d60388234846701c4119423780e208da144c08d05110a0e0468282850f023414344bd8c5212f2283c6550a0d142632a85088a17195428545058caa14120a2c06f0289029604480a48147022405140a9811202a2261c629098512fe31484be897718a425d44c18c52130219dc62b06750cfe315833e8c9b189c326464f8c4e1942325c08b242105d6045817482e7022c0b94179811605e2286c6550a190fc603983f087e701cc1f94609876e48e22e8c0712415172e0038d788adb001c6ba452f800e35b2245c0071ad1105e0038d5e87df001c6ad4339800e352a0bbc0071a8d04f60038d42817704f405d913721a2051c82c916303aa020c8c582b7029a3e4c0718d110d061e5c36b828f04f502ee09e8417091614bc19c90c12016051c827817f22463ddc12280e300d2064c041803d0572344434186850d0e1e5c3cc87890d2e1a3c37280bb012e0fbc0bb82ee8673051c15c80850672410c85e8f431fea0754148827b0db61e24343852c867302140a382b903260dbc19c81d504fe1b6c3c4856c8a7b3c8c0bf8f16867302148009047052203e40bf827d067205a2245c417091614be865912b22b6020c1b782c303aa14ba245c417027a122c8608f772246091407180690326020c15c814702ee413c68886830d0e1e5c3c486970d961b9405d821f05de117c2b585cb0bca17648be452f84fe1b6c3c4853c8917021415c8417027a122c0ea81470ada1e2436d827f06de3d0c821852d04ea14ba2b6c2b90a7b1b3c297c06902c24ab2296c0e31a21122e07580850572105c09e8f65217a0194071819306de051c823824f007a03e403c86830f2e1adc36b816902fa0b7a20bc14d0279104e87a826122f50d562df82aa850302140c9836f06aa05a209ec13d050244dc8c59163212243441c9c0fb03220adc034824325d10a0614090cb2256456c844808306de0b0c0ea827f0db61e24357838c85030a0420b83932182420c07784128907037c03481d1047a0a5c02282190da61b2c3a087970d3e1a4c37080bb01320bac1f7c48322e90e4e0ea808500d20ae41f78ff5052209ec1c986da882f0ae489190bd20fa4004042819306de03ec148827d0dbe1d0435f816902fe0fd60a9904685030a041fa90c1082e420a20dc5bf08a5105e0748413871a1ac43b786d100d20ae4121821903a243d4997917a87eb0ae41f79071032e04d21c9c7890d9e0e4a09ac1d5010a) (q (ReplayFast.packedGroup 6 0x1e400180050501004e1b782bf00fe4e1413e801304fd046600c80ed01763d947289123217a393c0fd82df226e0f9c876803f0e4a04621f3c3a5059a03b49a48057054211ca08cc0790d0a07b408c8189208e03e41f342df9eca0b7c0c4904701f200f4140827d039e074c35d90ed0d4e015c15081150656082c3afc25f22950f1e02b82a1041509f61b7819302d107ee00c80ed01763d9489190bd02fa4d248768725023300fc0e9806500f2046482381470eb241f208cc6850d3a07b4341808301f20ccc33581f903f6046414583c704f90b7e7b2934921da00fc07682bf06de0b7c36d930700f21c9607291468d7f0a94330427d8146016489d40bb803202ec3af90bd200208ec8918153208e09f4967913685e30e94178427d82fe010c07c82bf06de064c3a08169039e074c35d86bf21da1a9c9df8051022a09f41958724900f16f4157475f817608ec00c875d81e201340d9474d809a0b34078825d26920a8418a80a70b7648721fac1af108d02ee00c9123217a02ec1d283f5200205340a9907d208e1d7c056875d00861d323afc17f01f60b34078875f0582453440390ed04ba21d618c85f12295201e0218293100d1d7e3b0875d82de43b21fac3a5059a03c47288e4f02a6411c1fa80ad0eba43b412e8e128ebb01341d282cd01e20124386c6c505164e34239c0a7062e062c2dd866087eb05648a4806d0342022406c83f50582453423e914707fa45021fad0bd0112020c3af40bba24642f400c913706de02ec80083f521da09740a6834b13c10fd60e9874107e902ee85e91370326448c1b78019029a054c83e904701f607dc05d86ad21da4b449a4817d02d102ee0e982bf01f20124140875d0d89006600c90cb225602ec43a8f8302c2456c3c2908908e603948cc447383aa020c15e806908e6405c01d80790d061a149c2938103da09ec149814721f6414c07c817f0cd6045c04b83a9095210d41e2918d0d27017c1eb4473835601bc0ea82bd00d20224075870d0ad611cc8cd88470fc646742b7919288e703ac0448083032a22ac22f84730d2522ae9da86f31a721a0c13d8079051600f44e090528e1b0af4386890305164ae44e0868b20a6220601e807890eb006489580ef10ea08ec11f90fb10fb01440d948758032456c89590cb0f0a0534844474d85261b12209c04907cf0ccc08a434988a20f6a00cc0190692039c8ba43498e9a006412190c1056e104c7bb817b21060d24805803b00f21a140f683e7032a45e40a7814722ee413c07c817f022e12b48b38f7710a210048b7485188f61e5a1f3c2431eee00ec03c868503da1a0c03f82b702f6420c0a3904f01f205fc0b4837502290d2600c874d056e430412184131eee05ec841806f017606847388e6f011203ac1f3819522f2211c8be8147209e14b434192d7043e15ac2b7916f08f60dc401983bb077205141a483430c49211e16d92348fc711ec1f947c9810601a401c805500ae016403c904f21ea459c34280f903a20ccc0f6869d0cde04641e381fa87cf03ac04482b7048605ec841808300d2051c827852d0d060f9c3794413803243043e4900b108e1f8c20948478072013c028904f21ea03e40bf8297100f0ccc241c095022a1a9c348441380321f24805874d0486430404182b7029a054c841904f01f61a5c0bf80430826120c35686b321ea4e040f692b9012a045410c828b0656073c10547ff8d2e4aa410f441381060adc24184128f9302ec3a6801921820adc3e487e3832204d23e4c153209e03e404480ef010601a41f39353263a1f221f3c3e722e91f260fb8135829a420a00cc74d03aa0adc00c829104f61b6c9b882430d3100663a6801904863fd40ea82b7026a27041458782826b00647fa874d048602ec09a8f430f92410a09ac1350f8a090c02680eb03aa0adc0cc869921c21b3469c827b0516028c0df81bd24e504d612182b7026a054c7a1814701c61ff48384135a086090c09a8f430f931e7c2964135826a1f160a69070826b0adc09a476da12e427c3b690a88f3f1a0c3ced2d70d311e263c486988ec30a4c3b0479b887a025a3ccc51b09791d3685e874d22450f9e1f3846300e645ba3cbc3af247d1e4601a83d88e5f189c330469381b20b6c8ce43e788ca0f9c0d7917887cf117c23380d905b645f200cc74d04860062147c1d525ae086200cc0190e9a0a3c0a381550f0a42a420483e6851f075415a87850d261a0c9c2828f04f51a4e2968693029e40fa349c52d20ca102483142a78e5e1b6a00cc74d0032037c1538f170ceb05343a5452f828e3f7a1f3c785214d00663a682a703aa01a415a80850cea3c5c148870d04f615ac36d93bf263a1a4c29781471e66064407d813726760f9c22f8fa906e20ea41d78019008e3e72297cf170a7a14bc791467582a619d23c4c6d10f0f1a7c1af4675829a1d2c14886748e971e147f6467583aa0ad413d93bf0d261e1481f8fed008605fc04a452f80860252153c74d054e054c0a382e18f0a3cca153c74d017603ac170852f1ad63c8c3c2874b1e663d4c02b86750516028c053818b0f0e053c3308fb71e460a9c2dd8f9d098612b466d478781d61e14799806f034202240a78fb71f6a179c7dc82db01b211f41fe8fa88f0709ec36d937104310b86075874d009a1e0c145828d271a029c0c5814d037a1e1483c82e12156) (ReplayFast.packedGroup 6 0x28c05290f505160a940e8803f27ce1a0c34292f70d3a1a5c0fc90830656040413e813082db091c86080f9007a01e434281ed0eaa091c01e80790d0a1a740be817f201603b43e49349014643d414581d12725057e0e893e704ea086204bc0070032025c1668f7701e205b40af83a50622054c860900b051e0a2c8278043012a1a440a6931d078b1a5c841428f82fe054c82741fb88fa0dc20b6c16d0eba3dda0bdc321248d05b67bb815f84c645ea04bc019000e3ddc0098097047e057a04bc0070032025c009416584ba05341a589f2812f458c8608f77012e057e0b790f4812f3ddc16181d104321b4491e838d026901fe07c8412800f004c00c807f012e057c0038ff5048e00ec15e81d500f21a0c9c2827f06ee09ea003c24702be382c003879d0d064f9c1f390b682bf091c0b6815f032206541668007057a0224076817b074a0a3c34180790072010401e83e102ca0f9423d81fb07fe0f14709910c87cb444c76d83e687c314f46f383e6878b03b404482cd000e0ffc20483c502ca0f841f3825f1dbd0f86889847b22190f163b6903e83f7443c76b83e682f71e7c9f3415f848e057c0b6c2bd051e1a0c03c803b007a14bc3a5416580de06ac06c415f859a0af41d281650d060a3c120815e82cb06841d280ed01120b3400393e702be01e408a803d08be0364037853d07ce4d240c48dc282bf03b415e81d5010a01a411d8e1306220c6488a828b0be209ec887866f222d025e03f80970026057c12383e11fe9057e15e81d5048e1a6436692b91a721a2c13d8079051600f44e09042812f01fc0098247012d045e7f68741207d025e03f8013057a07540428069003205ec0b6819303f6408401d80790d061a149c2938103da09fc13d815f02ca0a4c0a380970cd6441482c84350752045c25483c50d2646b20fdc193057a075435689c120b200f403c8683270a0db413f416d802601fc15e81d502da07ec13f836f20420f8601d879f00f107ee15e808500d21b6c69c930726e24ed403c890308be010401d83e10ad6408c29d902a82db0064009807f02f60af40fd86ad00de0af40ea808500d2270482c80f9007a01e434192d70de619ac481845f07520f940b691b483f70af40ea808500d20dbc0fd827f02fa1b6c69c9349260e4dc49da93e700f2240c22f804107c215ac884853b221905ee15e81d502f642441b781fb04fe05f436d930727ce01e483c803b0d7505ee15e817a8d774d247f646ad85160a843a9910480ff0064967807e8cdf34e423393b48a7b1e1483c42df847e41e208ac2bd03aa021496e407f803203cc009801900fe43447a182df022a11ce3e2804d0312410c0c5817d057a07540cb80f703ee1ab435981ed1a724ae4209827b0d3242dc145823b014e438c1f6c1bd0cda0c6c2dd845285bf02ec08acff50f8a065c08a81532085045615e81d5010a01a402180f703ee1ab4359923d0cde4ae41f683a90442117c1f2856b06e2437205dc2bd03aa4d249c690b7051608fc3c1407f802601fc0ea828101763e4c3a082ed022902ee15e87610176441402882de88330b3c2f88314817707543a082ed01750a0604882bd03aa05fc08c8f930a7a0dbc13f86db263a0e340a38f32823304640a9905882330af40ea836f04fe1b6c98e838d017705340a9903e80ff02ec00981d500fe3e4c14082ed01f2045679981471e4501fe05d801300fe4084176811880ff02ec00982bd03aa006403f81150312082c13886db04f60a2c1e3808900da0af4042806903221e149a9823b08be0c440da80d880ff013405d801300fe062410582df85be0f1e0a6909085bf1e1411d81b284e34c740a680fe8417075414082ed01f21e0205dc0bb02fa004c15e81d5010a01a408a8f931e2e0dbc0c9808904fe1b6c69c931d276a0e3422f8f3302d301bc20c411580260af40ea8019022a40841b7827f0db64c741c68119829a3fb208ac2bd03aa4d249c6828b04f61b6c98e9371029a03fc1c69079047e1a6207fc697212102ee0be801300ff0af40ea806900320b3c04280ff017604547c9807f1f7104569c6804d05e606ca07fd1b91f6a0dbc0a6834b171902ee0429021206601fe1b7819308ce03fa009c019217a448c05d8f65023240040098473059a037401d80f3074a082c08a80b70582453416f86830d0a01fc9c0809504e205a407d83c6822b006489180bb0232400408a8012878f051c83e420b874a03cc85e8f6508e60b3406e803b208e03e408a80b70582453410582df80f208ec43a4115a17a3d941d280f308e60b3406e803b0ec243b408a847301ba0e9407982cd007601e411d831105160254348931d0d2e41f41e3814f2291082e341868500fe4e040b48271012904563429381012a0a2c16f401381763d948919137057e046480080dd0d761d84876803b217a004c0fd823b0d1a025c04a828b022a411c8a3805b080a1dbc89d411580261a8c07c8741022a045c0e7832b0792082c02f913a8d7742f405d8f6502324004239c17f208e05548a483c78812451a16fc75f0621046616f81190476006407680bb1eca394489190bd1c9e11cc0c4818b208e00f41e39137059a0e9435f8310878f03e400982810d46073c0e9811521da0cac1e342df8232006405d8f6502fa0b7a239c0bb1eca046400c82dfa6920934876427d8a3619820fdc0130d06))) (q (ReplayFast.packedGroup 6 0x125c26c85290f3b49bc25843678c2e04ac337863d06ce25623c1c7a10aaa1c763a8856286cf185c923866f0c7a18b44ad849703d6257c3c0896106ce155494c46b78c7a18ec30b86b706f21c7433789628f0313643b7c5290e9b4e943a5c5490e7f1b743d3471d86ea0de41b98b23037a2532361c4d9274a12c439587a28d6f18ec33ac63d171519be091833a8cd7147433a44ed82560cea254c61706750f8608181728387171c333412f87c2070c09788db0e96240425484f311cd12a626b874b1202020c04385270d8a1cf439d872b0df61d142a384f11182234424c92530c6e0fdc268412f8e96240431386550a2a198409788fd010e02143a685bf11f222c42db84438ed21b4c33743e5893a12ea097c3e50a2a195409743e58a2a19543a589010c4e0f9447e86610b7a1d321f2c5150caa1d2c48086270cc2110c1f288e709521e0445843e588861d2c4808087010213b4460878107ca22c2276c4ed0ec1110e04380850e321adc2db88f8825f1d2c4808627010e0204097866088830edc1b841c38106021c04081c311ce110433588c10a361444458844311b511063b7874b12021e0c0e188e70e3a20143b7874b1202189c36184e511b6195433085bf0b7a22c447788fd079612248e741c3838623bc3ce874b1202189c04380810e7e19842df85bd116223f447c83cb08811cfe3b7861b0e7e12ec1e688c08f3b145c33588c08f07230425d861524c91dbe47783c30e7f23e42ab83c70ac21bdc3b246c38106021c36183c48e3b1c741c088308e3b1c741c281230f7d112e0f592468883122422043dd80ba0f621eac3d500460f72220c4410e1a0f1a1ebc44b07620f5a38ec76f118219ac3a589010c4e020c043873f078a236c32a86610ede230404380810f0222c41e4871d08891e062df874d8e9a201239fc76f11821b0e3c087830e7919ae36188e70cd6146439e88b10e560f2439f46c38106021c04086c3078a236c28988b1090e0f24220871d8e3a1e0e395873fa4a62342361c08701021cfc361878311b6144c4588487079211023c1c73d0e56139424c84af0f030f34477476f8106021c040876111b61dbc28d85171162239c221c4870d8a1cfc36184428edf12f430a874b24ca24023a5c74b09c623423b6c5270a911d86288849d09791d2e3a5875f8f1a49b23a5c8ef0ec61d2a3aec7290ea2158430184ae8a0314ac2804755892e1ca42574753893a13023a6c37710f51d2e1e388f887c31efc1bc887a825f0f842dd85bd11de1da445888050da604ba3a0c62b0cc104be222838507020f3c3df8831025e23020e1c805070a0df43df81c311411c9625887238dae1c4e3ca86468b6f171c2db470d8d6e1c62380c7290a521b6e3a285468d8b149c27e46bf85a60e5235dc78d0c8d1ab6101817a825b04b426046a989ce12bc1e1845c8d47127428243e587ca1112349c2f728911a2e30386608ceb049425e466f810e020424484428cd7020c043850f0a2e236c1e288c08a7b0c1c2fc452f83b20a0a254c08701020fb21e3c087010a0f1a239c2ff074d0fb6246844287cf1d142a443e5879e23ba1f0c087010a23bc47c83c78aae16e21e2c49909fd0eee044941a871b144c28542e180b2029216fc3b12455064e0c9819105bd064e0c9906f033243520c9c1970326066c83942df832a064c84942a781ca03740719018826f019c26787130e0204da147c62b04210a0602680a484ff16fc22d427186220c5c2f882688417042c0b940ff81e2014c07f418b832e07da0b2c103033a06040b94135841a083c191833a8177146c93e40978a3a1982024c51f014d004e1dd83b90c49001e003809700263ddc072917480330e3495482188027001c04b8013201603848ba401382a60064009800701b6025c0c590c11ce239bc056904f02ca1d3487a8049066602ec0be807f0d464bdc34b8134817707440a6938d21060a2c05d86968317013411d823f21ea45ec9a482a10cda062c0de831b014e17cc2294165a2c6413c105817d02ca43d40e8807f04324b5c351420b829a4d249c6908321ea0a2c1c681d100920ccc05dc1f90d521aca04bc007012e039405d90de83db03dc34c816da55207da08bc2470d3102ee00c92cf012e004c1238007012e0394056801303aa05b48dc4097800e004c00c80971e86045c0a980bb21a202b406d90431c1a382c3a690b70092013416683a5047e1c3208cc5bb0be902ee05d81179fea038486f40bb81b611cc05d409780324b3c04b40ff84c606ca04bc0970026001c0568153028e07b204bc01303aa006400380db015a025c08c820b029a03fc08b80e12371082e0ea804d041609c436d827b05164e34053818b04fe1e141e3427f847608fc8dd83ed220904667c987231e45045e0ea82ed022d03fe81082ed1fd9025e04b817d050203fc08c814d1e2d04669a4814d047e3d4a07fc1d503da04640ea9349271a0a2c13d86db263a03fc1c682de8233408408c8fec83db07547c98f3302330dbc1c687e704fd025e0be81ed0502025c9a48674812f07b40be8281012e053408c41ed83aa3e4c0b6c36f054e09fa08cc53d05c21d2c024938d05161b1204bc1191e45001e0098019000e430404b824702da413c147816d209e06240f6428fa01600ec03c868325ee051c1e241ed82da413c12390c11ce239bc07687c92692) (q (ReplayFast.packedGroup 6 0x15543ab83330acd1f4e6208c33188a30bc03980290036009c27887d30fda225c421888d1122123c61d88a50b320f6c44d8211102e227c1e683e3220d1fb662084f1186630bc039807100da00a400d83570fc2214c425884d091e21842cc885910aa0f6c1f183cd1a2a3e6a3f0cc4109e230cc32484d7185e01c40378c3b06a2209c40f8821063a123c24b88350b3220a441787dd8aaa1dfa3e9cc331882135c61787db0fa61fb43ee87d70fc2303e1e68497181e49da644c6dd0a91311662084f1191130ce6178c33188932266448155188133ee2aa8560991333ec617802900360f6c6444d1791d223ec469849724ee497c4024cfb873630bc67d8d17185e01cc0388d1987fe101463891389a2f00f40728643048e01e4344869f06c53456123913899f733ec06880cd00da00a400d853f07b63e8a688c5130e8133ee61780d1019a01cc03683f70a7e3eba644c07319120ffc202905a991301cc0368f2107ee3c7a3f6c59d0b321fb2639c48f10c131c6014801b07b53116039806d23ca310e1ff8fc898833104617807300da30cc7e183ff23c11fb624787ec988330bc61992650c7a21342048c30987718f46024817902e07cc44d4c3180e601bc0368fc31e6e13247d74c2f985e01cc037806d186630c47e18f371f5e1324938884c986330bc9328c2f186618ec31e865318761f342cf8c3110b130ee038824722a130ce06880cd0a7d30c62b580d1019e01cc03885e122a247742b791f2985f0344066807300da00a400d84f10a7e3ef48ee83db07f6474235bc6b70e8530b63348c2b8e6e1e9a612c63d0c99308611e8f8a982b14543304c0fa4be12ba602c07100de0c841a84c0380e2300c127824d21d5300e038806d1ebe09247a546db90c61b6a3bfc6390efe49da5fec28f055d2fc60108230975f0e8412182ee83d30adc390416b8c3e188c0f440af81c206540bf84f70f3602bc0b54bab83a20b1410d4b8f8b0a26aa38ac0c50186178a0b5c0f902fe05aa0f1c1e304611abe20e85d30d5e1c525c6c06703324cea1dfc3bf0c492e2e15e8220970b04240a24ae58c56489a571c3cd15c3155c2b04ad587961582569c1a11161218e272885f879a1d72255c6030956159a42dc6d30ead215e2df80a1055921263d6885b10ae217c2aa8089011a21d42b081eb055e16fc1e5884890bf1eb4431885b10be1d443ba80c9018e0e641d382dd0bd5218e5238862959b1bdc3bb485f8b8a217a559c089011a0bfc3dbc20305511eb63d687f7037a0e143db4a9f82a60cfa54ec73109a52a6624485e88f5b06f43d64a918c7619323d6c3770f5929de243854694d713cc93246058c0a299636b84ae94bf147c22c4a4b86160e641d34a49879a12ba3d6c3790f59291e044808d060e27ca27cc41509f1288624c84b0940300ec03c45798af218924f9c5bd0559279635c85609387155c2b147a38056031c0a246ff8dfe1e8a4dec2d103be08ca4dac2cb03ae094411949ad945e0f2c51041e783ca079c31249ab83ae0954119446988d20eb41f493190841258e2a7853e88d7021c23586f2920309040e881f891fb049c19f46678c6a199a47cc0f325a923de07981a301b123be23e83f291cf239c7c582472265239e121824f1ed91a96352878a91b7155c2b348d1a0a6415c2d7904c918303ac7f04095a75a0252458c08d05a60362455c10b100520c602f80368ee7156c31f86248ceb0ad40e9828d04f512e606b80c5046600840d944418bce0bba18dc47508810c4e18d80c306250d9e31e83670c2e0cec25c837306ea2bb41bc8375037a24ea25cc77306ce12e40e4861706762c3433a8773870612e431e81bd12a919d625c863b06ce19d430b833b0c5a2c2429481bd127a0e14536887b074e0c1c4188b150ee6172435b487b8a520e1c9d287a70dba137c2a4483185ba0c1c4188b1489730d9c30b833b0c7a12e41bd8aea8973185c1b3833b160621ec25c8c0490f70e0454b838312d2300431d86750c5a181c3088529116219943d087a70e521cec36e887b0cc216f42df8c0b11562ff2458c5cf181121ee28e851f0a2a2ffc5fe8c03092e13642579209086e151a25cc61706ce0cec25c8b028d6f484c33244b9870606fc4b4436786ce21ec31e8aeb10f612e431e837b16f912e60de887b0c7a12e41c18954897321ec1b38111161224f41c28a6d09722c1c3cf81c9161912e61b3887b16121adc31686070c2213c40e48b0d0a5212e433085bd0b7e2c544558b0489732c2458685290a22146c25c8537160a2c3c26f83cb23a922ae2e4848d24b521ee1b3837506f218f443d893a9143013c0d9487b86ce06f41ba83730c7a2bb21b3c63d0c2e19bc1b38847908e0dcc1bc8956908f25541bf8b7c8fcf14a493b47c992da0dfc5ff43678c2e491c09586b7022218b41b3838506f21f243f388470f3e2a72423c62d0d6e04ac30b924706ce0e141bc87c90fce07ac088863d108e0e9c1c386c30c5a308443a874f2426199c2e78c24908f0b741838111108e2e2443ac5550ac5211e3ab87510dae1dd44028c27106317242f54805892e136425847e783d6305454d8529183215542b1874f24264e9433283870b920e9c1838c1a8f9318f41b3837903922e1a3e2c5550b92158c2b987bf8d621d3a361c4970d850d9e09586170cde1adc08881c906ce25bc4b689730f3f) (ReplayFast.packedGroup 6 0x1932736c5990c9939a61bd8381155139961c089329cc711e406c4e6180ae0292706cbc51c1a2bc272ec35b142d38fe1ac8e3e9beb39746fa89529cbb0dfc1c18b289cb3486c9364e558dae12d24b4c35912d139461ab8a28941f0d6c5074e4f86ba273a726c359189d391e18185fc9c8b0f3c9284d8d8f1a3632720c3b708ea10b271fc35714ad38ee26e899c9c6f0b6c2fc48139fe63fe43318ff68f631ec41c183750f691ec63d88379102538ce27186469c5f18ec2cb4e2d8bf20c0c2d34dd59baa322a714c54924aa191a671c52919c504b628d83d302591d963b286f715c1389627884ba9c4713ac2718cf097ff20345ff884298170dd46054e1f806200cc14480d726e937e606980d51bf138660d383949c2b0dec70a4b0d961a0dcc58f4e1786ba274270ac3751819383e01182109c1b0d645ca4e0b86f63172704c359173938160d880d89c0314ac5a54a1d8bfe191a354c51f0f1a1ca4354494786f2251a40eca1d103937fe11f85729bfb1b5c3ab4dfb88f20b546fcc289006a4dd26fbc5c915b137d61bd898c873f0e7c2f54df1893236be6d784b0929f11e42ef48a5914a253a6f6c7750bd137a624785e89bcf18d42e486649bcb055493249f597460d5c4fa4de18a4e14a465d4ddd895e13441fb85469bb714ac6774dd980be0f6a6ebc38312ad37561ab835914cd374639c87429b9f11e42fc4dcd98fe0d5c52d4bff86b22192583cb0706ea0dec5ff4b07960e0dcc58d4dc989c62b626e2c3e30ae1370e2e38ad09b7b14a42a44dbb871230fa6dcc6fb09a136de08988049b670f349294db189ca2d2a6d7c6d70f2a49b26d5d23f0b2d134e09984d29b4f135c9324da380420a226cec5c715b1365e2ab93f69b2b0d645d04d9186b23192634c35918d1363626e86469b130d6469b4d799362044c66f4d4b8b92199a5fec19d01b12ebe696835918f12c3e1ac8c74943b0dd41c1897892a325441bc8b1492d30d6c50e48a587060dec4c44833906622924a1c94307060dec4bf494392860dfc58d4963891e17ba4a7c94f06fe2c9249fc4df197d241626f8cc292030c1c1d348f391e623e61c1837512e523ce586837912911ef641383830f7923c61ba838312d9230e4a18379160d22ce1ba838306f625a2457c19d02e5229649f8379160520de5878379129520ce1bf8373127920ae1d381cc903b2c4c1bc894e8d5f254c1bc8b1688db11b435748098cb62ff2338c6350ce11f7619c87dc90030ae45d747f1848e1ff2220c0e7088107b60cb81ec80330b0c00c4369856e0da22b2c0e30ac91fb602288f08f3722944614771807e24023b4c0e10f351c3e16688f88da7068c4b145018936140230cc05f1a95150628f87ec886703a4219448b81ba1c3a097c0830caa021c70692491c1202146fe93b11bf64f4c70c86190c2204ba19cc0cd00da01cc245865501a20ce42a085ca895701343b84443a2e245a41fd8f78878f3abc216849d0762130214ac443078e0a52222c47f05aa0362097c56f0b2e04ba1e3c38109560f1c04380810da6111440046d3878e021c04085bd088a23ca255c9050b7a2022221c29508860dd443f4335896a12bc19a84aa88871b4c22183c7878e22bc2df838110011b4e04380850b6d0f1e1c086d30b7e0f1c40446d391660f1e1e385570eca1bdc1978562852b1da436987f1105620cc1e38557052a1d92369c087010216fc36942958dee0a542b14769810e02046bc88370b761b4e419881d105611161e387690da60f2c2224d79906635e441987630eea171c2f54d878aaa2b526c0c59d152135f62ab8ad49af30f1c4154d75859608da6b8c031003e084211ac1d7046935b61a588649ad318842c94d63848e03dc01e8d6303ee02dc05587358e6a087a6b1c03d048e1acc91e92b90d12087c05680789abf188c1a8425184a24ea25c5c1d517151f263e4837306f225fa6adc37306f22602446c517097920be1ff828e8e1320bc7df87091f8920be446882e812b00ec04a4d578ad2354e56685ea9a9f07441618218850303a41404d4b84be0a646a3c1d9041d350e24e85069a2f157401b4ad18c5e2b4433241fb8afe07ea343c1df0d0d025606e809500f1345618885bd0631322601e80e300f1176e0eb82388bb3176406b85da98e701640514c45988a22fc27088ba988b139c26e88ca809302fc00d80490145310628d84c0986712642574c2f8e8a15320f4c1d103d11126014801b08920f62610c78d12071ca4929428fa38e10148ef40af80e6006c013828f1c55012e02580ae91f716fc051470b80e601b47d88fa507ee3efa19cc52301a20334037806d0052009432a833927122b1c267870b119123c614b80988ce317242b8400381c6091415b86f30ce21a0c00180789187471c20391e2914b0fec20091d6913f3b1444dc4051d59223620083ff23dd1c860ea872090b30af4481415f8482057a371c69d0dc5215600a83e883d308f40f448359f6a10ec78c482fa3be10248f1482998423db240fc5f30b55165616187fc8b2316543098590902f18bc33247ed8b7e028422e47dd819a009490e81748fa730cc61787d30b3e1f743f0cc7310a51f7662084f118661f4c2ce864909ae01c403783510fc20c743f688bf1196238447284970fb91fb662084f1185e30cc3e9859f0b3a135c24788c311e223ec6448d17079a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd406c52178406491a90ac145064a0cea908c4ef111923de16788f68d4b1a94936445b8112023c22d479b8f363f12905c14106a103a631f822b1e01029e07480a697ff46645ff4b399672317a781cf0315ed47c63108613069d47960d78394a2bb127425088029f0714740928f82a1fb175c1444ed5833a200a6f0ced51bc2343a728c2af05620bdc1444b3989b631b258cce511671283e5078b18a1330c843b9441786e629b20e5c4e9213104f620b81cb027943de04791e48ed31da48ae901b052643f23b4c769051a0a5c80747699ff60a4487b4311817a032418843ef8a7e14220e5d23703960a441f74047808e1da26cac1d9050d33ae6758d951a0547961d88036a3bb0c1c15851d585a60a2213dc5af04f54746311833aa3970b5c1194faf9f5e142a8cac2db0bc515967e19181234615948aa518f9f0a463c1fd9194a09f413c2854c158caa30528e3ca3509ca295a8ddc63f231a18928b7d16f174911b62d7846ca3730ebc8cd49e3a7e6278a8b4c49d22d146d6521835718d946b67688b1d1f730d6c5094e179f72385c58d519d818603041ca4c43a3ca310c8f8519b86460c9401b518d864e46328ccc071019e458a8c9d1f92382198c8fb518d865200da8c5c2d9046545f68c191c106de43a2001c06900053b461ac8ed09c7f121c2a64de18a5233aa664cde119912c7e71f8b1ea2f7125c6705179893614ac93b41218a3a483401b8121097945c681f835922e145de0c681b11005297e0508a5e8247048c19f51758c460d328b8d04318be139463d504389d2410a664ccbd0a5633228b7c3891721444e31791129c0b06ec702427f8a3e09fa8b4c5150a09397624790649c7f38fc72e8c7a963f2d9c4ea835d163d411e2439046a2cf149c82d516380de03348adc395069527de7fb89f6a08f0f2427291ce93ef27dc5804ff79fee411a8a6c4a308592b0e27484e3158539f62748e7ca133138c6294cbb89d2138c65d4f2fa1323cbc1ff90948b7309bc20885b89bab37545bc514b83ea07cc4e351498b5616328a3c61724c945061d783f08b67155c2d94d95882a3282674c499092e33a257ecd9506b22bf26cacd95164944ee31f858ea26f43b49234ae995d207d45bd4ded8ea237b2868d0d11865448e2ea85f8a22f493c885511587962caa889c63717a538267048af89a2f156c68b510f8aba08942c9510d9db200da884c4e31695441e1e884c0a20b00d410750fb83e2435287ac13306952a7654e878aa1db07fc1038036961f2c3c5af50e386b22cfa870cb9906b22bd286ec20706791d963b285b4a1ab191c90d89c2a1a337f446d4e9986ae293a556caad1d31328e1e58ca290bb023c42e46db89ca1b6a367c6cf0ead432e3a58668a1834db44e14edd8a3e3b726f4c67f1bd12ad655a8b268d6f1adc2a450bd8a4e14a46744aaf955e2c841be8a7aa16f049427884bc956b0e0455a4f338a4e3cca2dac5570b692abe1bd8381155d42a60a78350a14f2b342f746db891e1b6a84fc48f10c637b284bc4e5079a1264738509389ca3a9a848c01306e1420e6fe8568a0fb044426b84b0a0f30f248e791cb0872409a83bc2d903c541ce82b8546a0e3415c2a6506f88220f0c229506589ca1c063809252a0b70f2424384e524d230ca82cc5291bcd415e36e877ca0a7004c2c9504f88ee10b2826c6330e46494a74dc3c924a52ade55b8e9b1651411e4e4835d15d9410e2758c54a07f405c80ccb6709ca2d1a80bc4eb09d22cf27fcc9f71fef0d641ad89e29fe710942294fb986b20d6c5084faf88ee14fa7d4c089011e116266accd509ca13ac7d44cd599aa13a47d74cd5997a138c66a4fb780de01b40ad4faf89b633d27d4c4df198d3b8e28e812509e23b8c25e4dd194ea0df458e44fd8a8e374427e4db99b721d1a7c9c4151e6d2d26294852716913e2e4e6837d13653e0e045808903193dde3198b9693ef27dc1ab8ba49ea718cc5e44aad86f62ab276fc51d1dbd1cde26f87369e8718ec93f4f37890e479a799c52918c13c8e31f93729e3f14ac40b4f078b9217a2781cbe906b22e6a780c5930b1e13fe23e923e82bb057427f4edf89e23b7a77bc59d0ce53bce39587769ddf441c26790769dd70f8c3384ee78aaa21d43a786b924261ac43c98de70ce2131493d4ee38c2a49fa770c4d10df61cf276fc12509853b762dd872e9d470f2c7514edb87022ac2671c52719c526fe0fa81f3137d3b6631f855d0c493b56295852719e93b461ae89d29d9b2c8c1be8a7c9ccb0e0c7324ec786b627ba761c51d024a1302760d21b0c8d3aee2958cec9d730e0449a43dd8a22127425d876107620f7229ec5bd0a793ad692b926c9d5f0c0c1584eab892e3a9e1e68e7094cb29943ab4ea583ea07cc4db4ea3890e4742452c1bf114929262728a48956f0dec55b4e999d322c7a750c5cf0c6a199274fc3cf0eb939c6738872d095d2ade1c08ab6955b0e045564e9b86fa2a0a74cc37d14f13a561bd8c7a9d230dec6404e8d86b22862744c6070c161632743c5190aa1395672a87569d0300843474e7f870a252a6e2c5290cc915662ac85cf1b8939f62718cc29cf70c2c1d34ddd8dba1b6436b8637092e14a46ee4e798c7e0d4272cce5915c539d618585f89cdf18f473742fb861a0bec06c4e6d8c7e39b2738c6b915c10efe1ac8984877b0ef41df4e6f8b3e) (ReplayFast.packedGroup 6 0x2242465c2db0bbd232601783d8917f0a4415a82e6912f4f8c1734891849601e2429c01f10a521be0d4817290c302140418ff090a700cc1ec48398ad6074410d42d183be0b44118482381e20b2c18c4821841a09e4408c32100b60cea406c5bd05551f8629a85508fb72e4c1ac8aee8faf0b642ed47d3a33600dc08e833a8f9b125c26e8dae8dff1bfc33447bd8caa145439747bb8c5642623d9c5c71bda270a3d7c48907961ea62f48acd0ac11e960ac826c8f0704ac19f474b8c9a194c365c61709951ace48d86b311f2252410186ca8e873b042b4470b8b92354c43a46cb92620ddc4b946b392be25cc1ba817b12911a6e36487a48ccb0e1c91246418f06352a137c5570d721b2c13785628c5b1954688453b80be43da299c5850a751336864906d099e433a224c303042509f62888d4283031ca438240d18b7609f2056c0d1030202b4319802909ae01c4037844906960e1c01484d70edd11262998e28851f14a435240d1830202b414788210c86135c06880cd0a7e01c403784f506b22244426834b06a2225c1c386230d4a214c3de4181889206044104449815a135c014807100de0a0c3ed85490e86484c9d283871ad90a0e2248028815b01bc03680ad02b506061bd8383112206f43dd40ad81a2033429f8029004a006c0568131050614a461887d3244201bc858807122aa091c0c0818921ce40dc06e803b0eb10a0e012801b015a04c4014828f10421334141862c899b1f4c46a828386b206f444840ad815a049443783790f7502b632087bd0fa60344066853f0cca1ea43328c3100520334039807100de009427091e122aa42c4266828302fa05d487386970d664ae41ad87ff043a02b40028758850700a4270807122aa01bc858807323c213343328c31019e03340128027024a1ecc0ba90e703221a5c35992b9171646041ad83690506458c3d582ff234519963e980291072138433281250f5d199641180cd004a05f40ba90e702c62042320c0d1019a14fc24e85110a0e19ac06680bf112e0732316d2650fb50a3e14787d30c8200a2147c28f245218b4332861509ae19ac6224665851e48a4316861511aa135c33592208c5b18b414787d317fd18b631680290fae2354320c63d0a6518b614786410c5a00a429488908c830d6431680290a522082316c28f00e201bc31683590cc918b6038806f101a210a147c8610d361c2c147835b01a2033429f86430c5a1d2c32087cd0fc21a923a5c74b10ed218601484eb051d1f8603980710fc216442e18ad08fc301c4037806d0b36191c43087e10f2642b48a88fbd0cfe065c1b485ee912f033401281bd02e521de038806f069513ee0b184fa8d371a6c3ebc52900511a6e3de85230e160a3c30a806f00da009400d884d06b61f5c34d815b037a059409888538a22141a34dc07100de0d2c1c3863f119e0a3c321860700da006c01384d71bee234c185826509ea084c28885bd0d35209e24b84d0901b0d2c3a5c3870d491c2e01488210a520a3c270807100de1996352838706962032266c56f15a10a3e014828f10722084224c5290fa50a3e0148449051e1f6c06880cd0a7e2354910807300e213348aa91e10e9618b4332856f10ca18fc47f44cd889213d4147c4cd0c9201cc638870b051e20bc1fd91d28f7b00a4294852711911336037806d004a006c2664553874a09aa224c61500520344066853f0aa6197c3de87db0a52149c4648505089238923edc52911a91ef63e987a88aa7154c3d4c37511091a6e19c86608c271444330455380521f4c19c85290a4e2324288872e8a6714a44264531822612d2014c029119513360ad81bd0261132e0aa833a80c7170c56c402980c6239401488eb00e601c403788530c7e0d2c26583870b2e170c6e444cb80e201bc310861306a1018e265882700c621da265c853005223ac0bd81eb11c215542b186b90f26138c93d406390a601c4037834b070e018c01488eb0c660c7c47084e30aaa49ec352878d099a4fda031c07100de018c298882710a60d2c1c38877063e1ef426b869b005223ac319807300e2191c3528ad90f16132c2e1856f0cf223942a992228a631ef40aa8adb10a5018e039806f00da3cc434d802911d61ea406880cd00e2018c429834b0fb640f456d882706b2225c1d2853f210e429407182b70a5a14c4299929a8fb705543dec02911d618cc037806d02b604443de922d117d1ef6037806d02b604ac09287bc8d3701bc039807120f601b479483ff20fd00a63e98c050fb601c4037802910a618f47378c2506a223a42ce831d11ca23842aa88cb0c720f8c266869b0d9219c2014c029184a214a014c07300de01b4014801b1dde428479884050812425485184f107b53bbe60287db0b3a23941f188ca980b214c60288eb0fa608ec039806f0052006c0138c3b24e2209c10888e103e613c446588bf07b60f347774c05980a2394318835b104e214c19084ed067622fc08888cb245b311424b87248b6b1d443b1887504df16d40f5826f055548ae2de83070bed489e05282b0980b0d6c41388530c7e3012912c2dd074d488e31f8596a443311446284d911d5462e2c4918a8f8b18d43e244418576110213fc0a104fd42de28e90b68fdb037c3f643e58a220f9222bc63d14d509c6167827088ab115c32f8454a43f01e4002821a83b701440ed521b860a)) (q (ReplayFast.packedGroup 6 0x18ac6b88d6d0066007c03a8e310c520f6c2028e2680eb0c0c07a862b1ae235b403a80ab0066007c314911507b646d431385a71c261a0c9f3889a9c27189c2d3856b206e226e44d85851c25226e1ff889aa06f4b5c81b51159ada0c0c07a862b1ae201d4012802b0d2602ac019801f1bd6445434180650c4e18a41ed8eb31dda17c42d38ef107f63b1423a847b0b0a3b5c7748e5303320b1423551159ada00cc00f86270c520c0c9f391b51ca60f6c2d385851d663cc61fd8ec481570a2c05580e501ba371c6d0814f053637ac73981f725ee38c412692c080eb35b403a8303060e18ac31391e102b535b6181801f061206cc88a4a578c4e18a43158a571ada13642708b469adb295c313862b23923cc252bc6271ada3cc426e8d2303e6295a6b6c6270c5213642708d6ca43b181c3078350a3c305044fb51159ade0c1c181801f137e050401986070c1e189c314911507b6169c6b283f71ace16141a851c989ba2d9a8dad1151dd9460602981b2a2ab18a415791551bb145d64de89b5055d458e0988d44a2ab00d40118808a22b0c0c18485bd0bea44541fb84051d9e35ec0d9802309fd44561819115095628ac75e913380b2344288ac5bd0cba18a417b8ebd07aa439c22c82af0762368c1ed50e78cba18a41ea805f08b20ec41ed4f6d88ba36647568e41091610e47584a19a1e609347b649cd939a3a9450c4fa587fe0fdc7d250cf89e614da864c021006a0f6a40ac3590f951fde185826c8fe71fdc40a83770fe527ce403844913e54306246854ca163125c26e84b08fef0dd41c087f6900f0224046880688930074016844904210fbe06580c7011e022c1f750ad8b7e4872559cab30f59429e30b86210b193d76115826a93e7022404689f29ad3185c6b444a98ca6055c254864c826f3d742d78f6e81f7064407d8136a14b08ac2c986210699048e1018122a14316f4397486f8c663b021c6c03309460e3443785049d833b045704fb981da029272bc5510cbe17d2515cd7b01ef03dc776415fa75a122a04ac0950c4e18ac1988b54812b18ac0af8331163a0cc404a89a30c5642842f28a2b1cae2bca768c48f185f218c6174e578c4e16ac2d08fb9029e3b9474780e71cad28ae04a862b1da2268c51550a186ba0cc404a89a30cb618ac85085fd13ba28ae77c8159145607ac13650a1866202544d1865b0c563b445798b4d16a617e42cd85c3169e155485050a387fe38aa7dcc6070c1e3ee41a850a18c62181c307926d15b21e4c1c386c9069a085c2b94fb98c4e16ac11585a09c2710147244c458b2e16820afc095074e0e1c4d1865b1c263b94747815f188a018c2fc4eef948e1eb2622c6270b5616840738e13134618a431581c9037a311472b90a1091e2d4a72bc56b0476181c307822b1cae0d4415b821f029a4b5c6b986831101057e0af8e138c4e18a46f9c1c909e928ae7768e391af609c61ff84051dde3b3a07bc3ff1d9d025604a89a30c0e183c313862b06622d5407b8ed1163a3be457983a5029e0d3a07bc23b012a057c0a781591dda37cc6bd80f7007a039403c868325ee04e20afc9a31df1025631390a5074a02540af82710ee346d41ac8fb884e3181c30786270c5209641a890a282bf181c30786270c562d5458e8ed104b20d445794095a14a0e9407989a30c4e18ac0a7814d1dca35cc072803d012a2d5458e8ed106ba097c12c80791c6a395c342815f0d3a0b143b88efd051609c204ac2cd1346189c31583331c6a097c7098a2b041a27dc6d2811305160d1404a82471cad42964d186070c1e18ac852814f029a067c7728d73214e0ccc71a825f1ae205141a682cb171e4252853c6070c1e18ac579834d04b20b2c4e9824d1c6a2e3c0eb82111d92017c1fd8eb6a14b181c307862b069e2bcc3078607069e189c31490a397a642861ac8bb7172e044c0de895aa13317c42d5509587fe3b22843c5970b4d41fe1ad8af69b6318a43158db1167541ee07280e31d1541b62758a2ca07b03dc09c503783a2090410e4d6d99b207cc51a4cc7895a35b24dfc6270c5627da42dc9d516be07c453c41ef937e2b5c0f78a4e888f111c42d85689457189c314862b1456331c1ad8b3a9fe318ac028821103b2083432d84ab02de0ab2798c6290c56333451681f316793bbe75e805f1a213a5e71583ff1c61389631386291bef072466a4ded880e10247594dc9858a0adc74b4daf9ace0ff46b749a39aa607246a986270c56268c31481cb0c560d642748b3a9adb18a43159115167d268e0df8b550c4e18a466381131345354e313862919a9350e029876a9a2318a43b548f791ee17d2622c6290c5626745a58113197930c686081c286030c04158426f85ba09ba04bc629012d30762cb8c0506821892602c2d703c52ffe3ae86ba9717105421891c88f2300843c848f788fe23da577c24d049e429c2b4482995de20a47ad4aef95de0914120910095df43cc1259132959b0194033806b1e611b8e07182b503a600fc146824b05ce1b8c0fc48979122092c44b46138c52195430949df8c66149492c40a78cbe0ab2026c04d014d25ce57184e91d8124c692888ff892e498227cc49b09f123e628e84c08f8f17243e348eb8c2a45d216ac2d5051123a61b78c1c91cb08ac13348e18b3e194a46acfdb07f23f720faca5d13be07d44e348d383de07c45b74891807e) (q (ReplayFast.packedGroup 6 0x467f385811fd216147ee84711e1200440d18fe480233f742678fe90ad6063c09d86b50e060fa403b8011002a4cf416381a11fb11fee06989f70465062e34192f703150a6614c83148fe311fc36947e183560512373c24d1fa11b461ff8fdc8ceb3f9c12c8fd68bc3096c4df45cd8dca1bbc197835e89931a7c37342198cc63fa207fcfe701fe04e62bc8fdc81ff03bc07f8fd304b626fc01181b281ff03bc9978fd1027208ec07f8fd91a9e1b4434f923d04c63f5c1d0814d1f9a08647f18fd9032e0d8c271813a827303bc0ac91811fc63f6c2018fe081ff03fc09c4219832e0ae41d081591e12038c3f8824f1fa64ccc33d82e705de0a2c2f286871faa021499b845f0b9a3fa416c85890bc104e6077932f1fa201b40d08ad31faa23541318fd705520a3410c8fdd02723fa416d80d909921fea10cc06d01de2b4c7ea932f1fa223541318fd7057a074411d81a104321b3469c86751b163fa42d787e091ab03bc0ac918103663f8c011923f11a903fe07f8fd304b6161425c40ff88ea3f8423d845f00da03bc0d08d8b1fd236b407f8fd69b5b0b14077932f1fbe021c7f28fe10486039c7e881d1029a3f3410c92b91719362e16d81fb08fa00bc06c4d6d88123c226a6cfcd068a3f62663c3fd1fc530660e982bd0482086a5f8c341068e4242581c3ff1fc12a761ff8f0894af1dc446049f78b023f9a4ebc7f11fa503fe07f81591fb6100c7f149bf8b0a12e41b849a380da03c406c42bf810a0afc9a948a1829a3c2422f8fe108c63f7444dc79710ab10147ed4831829e10047f147e18c123f7a3acc45110611b560a88fe28af31dc47f0423d84b63f9a09cc4c9029a3f342bc8fd702723f4c12d81591fc603bc8c083f91fb504e615d8471047a15bc10f86d10daa48f43818855027115e607f8fdb02b20fe47f144c98af213243ac477187fe0ff4784875982b23f8a390cbf103651c3e12b8e81036511b62368fd88d8f1a5c7e7460d810a1c8211ec23d1fa23f847f383ff1e1215f6077932e8af305347e6454b86d23f32236c6631fc910ee2be857885e312f433583e0837306e47d083ff239d06e61fb83fb1f75067e055837706fa2c0a0c4cdbb1901060e62b8389183105d65ce8389171105a62aa8574820338c4713843d1b1502ae1bd8381037101fe03f906308763f8203fc43d086e3f7a03ac307060601fc05589bf0c0e183c0c18d7300ea0d44037819f020246d42f8865d0c16181c31386290b4e33542a5859680eb060c03f80ab060e0c0c4df807506120bdc2de8169045a226c17841699ae626fc32e86290c5645d44de89b5011206246ac8d5102b635143068333033e05a41a28551037e1f846b0847f08ee05d46bf8d6b1a9a16bc1b78b1285e302ac03f81831b5e35ca0c1c0ab00fe0c1c18189bf0c0e183c31385bd02aa053c6a28351012a060c1788d6683071b1c0c184498b4e17d2178cd490c4e18a426784f50a9e35da055c6270c560c0c18389f7029a056405583030e1e1974303860f061216f41a882f10956460422e846d08920ccc3ac8ddf198e37ba224cdc7089237023acc09506661d6475b8ec907ee3b923acc4c9198e3ab2236ce351ba638ac2368db48157053418183090366008425586070c1e16f41a8918b015645d2387c30306122282363c22d113511261fb8dbe85e30144178442f953a49b20c1c47d03050bc631581d70421060e8c58589006a0dc2057c02306e101fe315862900ea11240c4829b011202bc181830905ee0c1c145824d05e2053c0b4819f0e1e05f40c181bf0c1a39dc6e58e1103a64afc03f842f0d8d1c3e32e81cd0aa211ec346869388121004762468da12a3b92178c62b0c4e27dc303860f05e20d3a0c4c18900a918363138a570ee236c2245ce8d13ad11b626489a2889302bc01f86270c520c0c14591b50be2169c2b5846d1b423bc406e84491ca6161476283fb1d660f5421a848b0d224c1c346444981ba1122236c627060646d42d385f1015e03941ff846d0c1a00fc346c24d00f118361ff84050c520a2c3429381091610d421c83d51d621824756446d8ad636b46cd85851b1e1126120811ba7ce09d45d540af8c4e0c0c2de846d015e046c8da84050be211242d3411b860611b405782990b7a4554057829908da197431383030b7a17948da85a70be215ac2248da11ce6117477883fb0582046c76240af88da362c06e80810b7a0abc032865d0c4e18a41818309051646d42d385f11c6238f420283ff08ce389c71580af07aa161421a84591c36122c23a82c50d1a3bfc0c786f288db0a84236860d080a44cc713460d88da0a84851405580aa04c21ebc0590c520f5a236c2a11c61112632e828b0532439c759845d1cce3afc1ff82c11d5a3db42c28e410d1a3924758938503aa09ea09fc05d0261046e7208ed7075610ec23641018c560c242de86931dfe022422482ae80eb046c17b80310606181c307807502020c1c315862713ee0d4411981031ada35c4019801f0c5216f444d8e97007e09341ed813f080a3cc209fce030eb2377a08dc3030c0e183c03a8101060e18ac31389f7069e046c6b68033003e009401583090b7a039406e865d0c521c3c0d08155039a15446d083db08ee114c052401983a2006203ac60f0c1a01d409f819d021d226e8c580ab8b0a17d203ac62b0606189c18391e10606) (ReplayFast.packedGroup 6 0x3fe2aa87a881b70af430640bf87863b0205cc5c50bd102d693c839480ef13747224069835e14fa032c037241a0f4447c40118b7e297a002c2db25a9000e001915f05264402001c297052243e2000c011118203fc78480f31fae1b4400082b91fb20ad47ea82bb1fd20adc7e98011018a36146c1858917e21942000c0771f9a004406d80ff1e12000405c88c113ae0b047ee846508ce3f947f485890fc5000600880bf017a03fc78480691b0a360c00080031fa6001411d806506820d1c127824d1fae3f440eb81ab060a3f6a032c23b0022030c07f8f09046e3f9c2c2823c800b00140018fd3021a01dc7e6801101b603fc78480652669000e05a81150006001600880771f9a23040cc8fe501fe3c242028fdb0ee221447ee4003833a3f5c05a80771f9a004406d80c501fe3c24032935325f6000c9b8800504360f8c2b58218822b01dc7e6801101b603fc78480b10ff90006008800101e63f5a000c13901fe3c24000824b048a07dc7e881d71fa5000600880db01fe3c2403b8fcd1fb2065c00085951fa5000609c80ff1e12000401f8fd103ae00440618114800301dc7e68fd9032e03fc78480650022036c97d81391fb201dc7e68085000200347ea81d51fa207640fb818b03bd07de00880c301fe3c2411d824504623f4a0efc01101b603fc03c8f0883ab3f6407f8f09001a01dc7e681970022036c0fb41399fb204e47e981d504f63f6c03480851faa077c0438fdf002202fc29d8fd1001a01dc7e6819701b603fc784819d1fae07de0fb8277112109ee00888c101fe101478441d580ee3f340cb80ff1e12067499b8fd68357075c3ac419d81e6004209cc077042e0d2a08ac1ab046101de0a7801111823f8c07f8d6c802303fc78485791fba3f84008807708f63f940cc836e80ef3f842bc8fdd01fe226c78440119fc203fc78488550af23f741d785791fba48fc07f8f0900ca01dc1f481391fa60adc2bc8fdd08ea3f7c122847b1fca11ac3708fe108fa3fa42f382ef073604547ea8011033a1afc7ec419d80ee04e47e982b707d203fc78480650af23f7423a8fdf08f63f9423586e11fc211f47f485e7100104560ce807702723f4c07f8f09048a0fa408a419d8172228403b81391fa603fc1d5413981fe3c247f086d11fc204e406b80ff1e123f9c299885482733f847f381390bb9066e15a82ea827301dc1f480ff1e1201942c28b8f0fc63f447f2803f0496119409c8fe90cea0aec11c819b06363f7c04392fa82731614008847d06e101de7eb8fe7027206747e982cb0b0a01da0cec0ff1e12091c7f08fd7027201cc20f80ff1e1200440ce8fd109723f5442c86cd1a72075413d8fdf011e036416782cd1fd23f6423382be84f706747e884b91faa3f5c20f88590d9a34e40ea846f1fc204e40398fe701fe3c240088461057e3f6416680d90fca15fc7f485af0fd107560ea846f1fc23f5c09c80ff1e12035c22f847508fa0afc7ef8fe91fb209ec1d293ca89733f847eb8fe701fe3c2430c8854833b3f847eb813900e6107c07f8f0900220672237cfe11fae04e4039841f1fce03fc78480110476097c12c8fd11fa606760ce868325ae30645d58fd51fd211f477f419d81fe3c240ce93e685330b2414c40b581fe02d2210c82104a1107e07f8f09047a3f8407f8f090ad610148a08fda86e301cc06c802f06e10bae14682ea815f06cc25c80ae833706640cd8d4c80ef3f9c12c867500ed07ee1d781fa8757152c7844305860a0fec7ee4305859601dc7f342c188c63f8211ecb031fb90436042867c821311bc340406980d204e2082c10b021a0c32034c30508f63f940348fcd08be06647f0819d01ea0b0423a8fdf010e4cf2034c06901ae0424083803301fe3c2408288311fb904166c28d830e3e3f9a034c03300d2041491f8fdc820b00ac012801100d2295c06c40b5848e3c22034c23d1fa6161c34c8fd508be01a40828fcf01060b0420f8fdd08f611d423e8fe51fbe3fa40ca84f70b5e1a8405a83aa883f3f841ff83fd0daa3c221d5c45f0066007c210841f075610d41ec8fda8d3300c4144442da6ea10b428985068b0f06747f0423d8282042408380311b0a360c11c823d1fba0c362c3858b0c4908f60188231047a2c0c7844305806648fa160c305061a3fa4160867da7623f52186c699061917763b88fdc861b0c141598025005600c400880d905123f5415a8fd713ee17741868232860b3f4c15b8fd7002200ac15986b505863f6401280d9057a3f54018867d060a1afa35acfd3058a3fa434cc47d027119d601a83f08a73119c1639352857f01a40ce82470d324dc415f819706df3f340a784091fc509ee160827a80230dbc7f080111fba035444d419d81ca0dba008cfe1153a00447e68151198e3f82008cfe108c600447e980ff033a068c0d08f091f9e3f947ec80e5099e14e2236c1e705110fa6071836f81fe3c2200ac0e31121004600a8011035709547f34011802a3f4433a80ff1e1200fc00880e300f21a0c97b81ab06de3f620d5c1ab034e1b1c7e6436f81c60e8415c889705160a343438fd484330fcc7ee40778b0a08ca00ac1a11fb2068c7f280150ff6086200ac1a11fb206747e7801101aa034c06680c703be3f541b78e05036a243c1bf89f8802303fc0698f091fce00444d586e680233f9c2c08fe900223f340d581ad08d9)))) (q (q (ReplayFast.packedGroup 6 0x796584837912890346304923f08f602fc19183270d46008426884f10b5a03441ec81e5176a121c7c98b8b0a4a0f2c67c41e59a0632dc69a85251d450346304923f018a11ec05f832303ca0c9c26883df09ae13bc27885ad0c46146c25b84c10bd213e40688d3e89f313fc304923f08f60c741ef80730b62444c27c45b1819616c22f4c3c3091e102c38286bd0ea21d242a385250bd2340a2d6c4f10d4630d41ba8b5c89a313c42778be8897314ac26840bf8e0613bc2788073247e032c46a84b90cd202fc26b8713063a0f7c24d86330a56134439986d90e764fdc3d388170b5a481a05fc4d70e26188c05f862f19da3b041e183cb1882326a05fc62f247e11ec06b83f109fe182426b85270c464a047c980bf0a7a034464e8abb21f62b4445f859b1445034630e862901a102fe64f8c41017e33da389c71319e2149c38f471387be18cc37fc49b0a561c4a334c4d707be19a46818d2d0936149431b84d10df61d1c3b646698c1248fc23d86a30196135c18e83df00e616c424d86691bc218dc26887331b2e348a334c0730c1248fc065847b0b62035c27f84d70c6e0c741ef828909f116c6351862319ea19a410c919b18520dd45aa44b98c1248fc23d86a301ae032c27f831d0c460f7c03984b9188208641e1918d23360a242d88bf90dfe31b41bd8b548dff135c24d911309f230e46f08c7b1a460e242ab86fe8b632bf426b85b11796444c76045b189ae18cc78184f98936149426887330e764fdc90485ad0b62461a25cc609247e11ec35184d707be12e427c84d70c5e149c71448c18c66126c292871389a21b6438944f98cd2126c29284f9196e29dc31b8db88cd333ac6508de11e6d13e6292849b0c6e13e42688c510db21e9c3348389182512e6304923f08f61a8c26b83df097234b467a8de1195618dc27c44b98c1248fc23d86a309ae0f7c4608cf118f214ac317849b09a21ccc39d920706b212e41908be491832304631835916960c845e448c189ae0c741ef86330936230429584d10e664fdc2ab8ca8918318cc26b83df118113e624d84f89183126c29584f99dc213e2381c073247e032c46a860908f61a8c27884ef09ae1c0c6708d0f0d46188c6858d0710de0f0c62088f6917f47ac2d7828923091c0e304923f08f601cc27884ff0196235445f88c109ae1c0a460c6a301ae188c68d88fb11820864653848723ce16bc144917e9183032c46048fb8196188c8f98487194e0864460d18d17bd22fe039923f0196182423d86a3018a13c427783df1182378426b88fb125223dc45f49298a52121c64c48fb89ae49b43c986bd081623dc67185290796326247bcca31a0d235608f8129006d230635184f109de135c31184b7188208641e1918d117e14a45e348bf9a0e3784670886f1a1512de28d84b70252049422a88fb08a522c626d8ddc914b18dc6e2438d884e0e32450c0df117d05a631881688c5b16fc31642eb85960baa387c0f10e1d1b4e23d86d2833f0a2c0cf489b8a36441a09ed2af0279208e12b8822901b0c1c4064891847e353a430c5bd23b91a8e28886a290ab020443041a5834a4ac20edc06d03b521462de8e50906318ec6d548118a263fca405c3271db120062dd8dce8ffb0ebc1dc84c085c3182422c40eb81d60b82203d0e117bd065e033819726750fe60d388b0837318546af410d821a06e420083fd07f23e7a086c10d0ffa101c2018faa8ffb470c2048f9a821b04348e247fb879e139c5ff478f89d629dc3a287470ea21e3c50e8ad48d53125c35446cf8d9e481235ac6b527362c9239bc52918591b562de80968d6b1ad45bb873716f21b545b18b510a5218dc940473796a21b545b185290d6a1cda3f2c3cd12611ea61f1852912611ad635a890116a21ea436a8b63070e1dba0ecc1d905a9134e24a84d302711cde39b8b768f531b5426f8b628e6f1b545b1848f0e6e1e9c82c8b710d9a13c45b586db16851cde36a873716c51dc62dd86128e3f13ac381c80b24d91b463688db28dcf182420d46b787ee1ada370c6371c651b560e488a48da337f42b046cd8c764992363c63f21491ade2aa8570821b04348ed46b594fe0ddc58946a187aa0f6c02c92328d3337544b489db06ba2c92340caff17460d645fd467d8cfa34f42e78d3e8cfb171c2e48d3a8277037401d80790d064bdc0cc84cf027519d608588ae8ca3172407f461991ee17f2306c51b097517a61e18ae119f11776132859585ae08e22c3d147248d15e656d817b024e09e22a5c4e121a914fe1e1886e8a670e249d244b996ae2cc420a8b6288df0f341e58c9488d7125c319872481fb03f44948373124d03f61be80fc88cb0e141bc8aa6883f01cc8dc41a982e605e40d4850487573e7c21c8f9c86df0dbc1d58a2487d3004c91f43ab879226b21b8c05d06910dbe1e689ac860b167461242eb84ae08ca0e6c0bd018e0732160c3210f76443215fc5bd0c250ae629386b68527123c2438ca4851b2864123823f1eb509ee01a828684ef00c400f820e849712342f442458b76486211ec5bd040a3aba11bc49f01d1086e2de83070bf908661e98c4083ef20440bd41df8642049c19e405180b601440ad41d58b7e0ac20d5c08f00e20b647314003800640747fe828d2025067667285291a11062e85e8d0c82731854311834e822b3f0c7e386631f2d04360dc84051f59) (q (ReplayFast.packedGroup 6 0x13c56d884109da185c93f81eb064a188c0268067154e221401b889b037a304c4be84870126111a033c12b067e2b6c42084ed064a188c0268066815f1754002406780be0f0c0f5883f0a7600dc44d8b7f090e1e3c03384470a4614748b4809122ed019e542838512a9013e0958adb170d013619184ec803f1474261400b81de05648c084c28007000c2c480af247e11ec00581591cad002e001923f01ae031406a847b015e002c2c485fb04ae06cc02792630bea197c00f404783de216a00fc2570e1e182428481070956094c0bd80af02b2130c66a801f20d20ccc0e091f6803f44447fd910b2232411411790b88017162405785fb04ae06cc00f81730bf617d40de8d148007041c129800304ae011c304800b0cb61974229808b0099002e91f847b08be162400182570c12043c036807b044a011c04480370b16041c0578105061a04840be800b00ce193427a400b806e03d4339829119aa475c8d290e923de47e48fb91e901ce0aec27b8195086e002a186c1bf05024e3428c841a8243094c140938d0b7e022e9d882aa808f011c91f407f81162ff2023c003044a08a4115825700f6162408380af04a601b4065847508f60774087845501ea054c0ac86730522011c082862b0cb60f941588cd50d0e372c71a83330241011e0ac815308f611d403f8046852348344fc407f82b219cc0a9847508aa035466a81c9037e0a441cb833f061a3834256807f0b590c3686d9061061a407c3898406861b05fc37f91b2808f011c86c91172322417c813910b0666010a023d03921d247bc834817f008e1a44353822f08264442117c04b23ed019e31480d1241a0c32001c4ab092608bc00180f110460c540d9804f02b2019a0e0cb491c022d5a033c28b247e02bc2c58589020e11d423d8c25029a0e940e481bd069e04e433a84bf0326260c66a80670381000e249822f095616241298107015e01b4390834506821ba4077815302b206840d9833d0ce6007400f80d908ea11ec00183e5061a15442878517094d0f9632e8550800716243cb830d000641548469101234a46848d383330a8a131c5a5400388aa20ac1f284c30a3a192c32f898305621a1c00185e1111a092488d8695223d22364e384e3137517868f791f9223a40e42f382490bc120ae66a911d23ae09241b747978c52335477c4721820e02bc0ac867302a6124c0a68139097e162c1a7860f140216241d38609247e11ec0f0869912a2464c2018a1d23420e848de41c1838247ba249d23f01ae031439041218ed229cc83c8a70821f1ba400b4107875e014c036810f2282041c115822d036602f40a08036820f014c1d7810f22820f6c688923f0292054406a8145020e2e1425e86590619043e8a084930e1e014c68883af00da0f6c3cb80cb01ae031406a84750366089401b88d5241a0484186810f2746005a090d20d11aa0344090888d073220aa249c053092606cc115914089270ebc062923e813302642494a1d83962ce2129c253117d0e5604080871fe9031e06383948d2b131c2a28b4b19ea0d6c51c40998d2a02620e0d03923f2470483491e901c20b1c0e04a19a41a1302084c0830211283e4f48bd306ba2e5a500c63f13dd27e646a84be93df0c841a7454b8c66152a4edd081211e16bc84444a58caa1894251c4a5094600da4c5c37f06f22df24c3cbef13de0d745ce40f9921a255c1ae89668087037c02180f8930742748578fef20ea410485a804b2155070602181c093032c6462848f789ba139c51c41a383461542206c63d1b4e115c4c1898113ee25fc206898724c6262c24789f920c910364c089f712fe18e41f188f7131639bc488898513b60f34120c5550e5a1ae435e86c90ace1034120857491ef115c4c1898113ee25fc1f1848f11ee27e61e6898493ef18f493f49db92fe36cc4c0495386f20dd44a949d7a41e34bc68284d919bd2716690852919ed26fe101833e8bc327145138093124102be12d85e10b0a00d405780c3046511160468444935b069c10549ab99260f34656498f97c60f8c5e4497b874e071400249698aaa07cc2b34951a3b245b42d791cc87270e4c87449278366030c118453586ea249a1c9d0b3234a460c1c9915689070e1454d42918a1e14d428441bb8086037c14880f981f205fc241410b8416042c0668513071a466a060c33f0676080c43e80c10376082a494c0850102402247dc45918e6114a2fbc59b0bed23de26d92530302102a464c3e90b2d1dfe26f849b0a4a1dfa142c329050923063f6932b26b922fe077887c902f007446447db9c7e263a166c395059a38da3a4c2db072904c6019802302611c7e02f876a8e2745bc37f81630e262df237fc6ff12a91c4e1ac8aea8e0707f410280368dff0e244ab40dd81ba28020e0c43908c20702351ce4d166519a652e8c8106ae2dba2f4ca0f06b2393a2d8cd291d4234b22d6c7db176913fe2a692670a6113e663f8d8916d9134630b860f0c3a188c23644b792a20dd41c1897a864f0e0c1bc8b0883cf041c3f041e18c42185c30e862303ce4ec416a858e835306a4285410b821605e2068c3df09ae13bc304923f08f61a8c05f832303c20c9c06884b71ea62f2437f8bd48973126c25c44b78c42185c1f88f0109ae182491f847b0d460fc41ef84b711822f6c57a835b0a5227ac6e1859b17b912de5c1837515e5) (ReplayFast.packedGroup 6 0x1b411f801b09ea3d5a00dc0cf02c60c1c11d801b004e083a0cac0cf02c60c1c11d807100da006c01381951ece08fc1078f54832b08ec038801b004e0934123820f21dd058e1438029004a08ec0388907091e058c12385ab22a5058e0128907050e00a4247823b00da16ac7df412182c601c4036912d048e3e12066c23b00e201b406688e702420d142d540cd84760ce4038806d0036009c0668741103e0cf414640cd804a08ec19c807100da0a841468865103e0a4a012c0cf03920094066922109ea18cc0148fb7022206543918804832b212c43b8387051d033601280cf00e213d40ca830d109a093c1238877074a44ba012c025050e02b40958adb10990096143802909c218cc06780cd004a02b40de812b02e62b6c71485230a4a078a1a2c3390036009c15080eb041d0d0685d91271ffe44b4895804b22610cf6151820e861b01b40388f69019e090c7c3884d074a21da149c2930cc10a8600d802704210a4e038806f2439048609082471805058e038806d049e058a139c2730ec90a461e685550da10a1e0e480ce845f14443a942258b4620a20f7c0a103a9078e13e884e83b715544f240cfa33220fc1b980ce832b13a427188ba82c7090c7b3412180da300c11f810f84863d3207ac6cd0b4903ae2de8740819f033c066807100de456c42140d19cca39fc53d40918086072405640438c5213b419f804f0086024456d89bf0c46187430b8621064a135c27784f101d643b40ed80d1037a00a407780cf019a03d4525810e81eb058c32380710bca03d470e812082c718cc42641219bd21e4a07ac0710b4209ac16e80f5021f0de43e040f581ea49ec3238633119d03d63c9867f12c503ae4df81bd008613c402780ef137e06f456d80eb0c662a2c1c2895a81d70cfc4df84ed0c46226c0de804309ae013c0f580eb06ee0de449583cb126503ae1bb83790e8624ca026c04d09da188c095833f01d602fc26040eb809a04ac0278adb0a3a0ddc1bc8924817f017c09a40af8a5238a2026c09109da185c93f83250c460134095833f041226fc01b889b015e1ff428e80eb120216ac05f40eb867e4b3c0e28e610182029a05fc12b09da0c94048804d067e082401b80af0ffa14742888179076e107c31189bf008648440278adb06560e6c48083a70a6e4ebc34782a102de06d40a78983243611f41f580bf06da44948c490511ef603d46b185c9288102fe7a390bf218e091c3c440af89da188c095832501220cfc4df804f0c2e49fc310861d15b618a405780bf046a04849d7816f037a03ac45780f506da3d1c12390be81eb44941238f7a81d704ac19f862909da188c30e86170c4249fc0218091137e02bc075922b064a01341048037113604841518adb017e48440f584d70c2603d408741218c5213b4311861d0c2e188493f8043012204ac19f89bf015e03ac56d80bf046a0c94026820909ae484402781c5037a22fc47383a70c4600dc44d8e61117e48ac31480bf0c4600dc44d81eb0182029c50c83c30a7606a429b8195021f19f408740eb81d604ac56d89bf0c5213b4311861d0c2e188493f8091015e04840b14195832a293c5128a451476121c4ef41958ad21d5c1bc8c430dba246c3ed8525122d058e31480bf12021762087ca6914c6297451485550f5d03d6936862f0f2a1b7407a8a3914aa293c7738a5081eb38a42a68527052503ae17a82db074d02fe31086170c3a188c2c99077214d02be2d585a7120207140578c1c8123010c276861724fe188430e862302562b6c0268629005e032455987ad017e078c4248a470b56164a021c12b15b60cfc7db8043017a2acc3d1887d02b5010e095833f09da188c25f805f083e12f428d865f0cd60c943b081792422013c30b927f15b60134021809101ea043c4df80ea821f017c09a828702c6017c09a81e702b6094c0b7826107260ddc2718aca81eb0cfc56d8617064a197c02f841f0122188407589bf050e03d40b1810f02fb0954622410f8b1a16542a9816f029a043a0b1c3a704be097438440f58c42185c07a825f04a2164c2ec40f581ea4aac1d34121836a0e62087c4eb072503d606b82cf12f503ae32f805f041e16ac07583a702de1c22075c0c1074a03ac15640c185a61342048c05f0182024410740c1861639ec0e285fd0cda1f840ad4043867e0c9429d81790656030407a8042820f035c1cc410585b60e6207ac9bf01df0de41bb89388087017c0f5820f0086329c4c98163012216ac65c848f21c9024607581048087121c02189a91a26058c86f84151a69010e24383c30ad2111c3a8877506f2024414581050b5626c48729067008617ba060c3791349013e0e4804e80cf0f2c3a1404f89da188c095806711f20c94260851102f23104027861724fe0cfc0f580f5025631040958adb018203ba07acc3f182625f424383cb088e435c0bf905c818b03144178fa51f6103167df91d307f6477a060cb7f07962e22033c04f02562b6c42084ed0c2e49fc19f81eb064a188c026832b0786017c033828b137e031444d80f5187e28346098487088e15a404887510eea041462485ab15de419c2f78fbf0486010c49380c1217d041618385bd043614f415690fd0b4d03d6027812b067e2b6c1e181eb01df13ac5c487430c662e0a062c83f006d019e03381bd01272a841c2897480cf04ac19f805f0786))) (q (ReplayFast.packedGroup 6 0x1274827827c819b195428780ea80df07bc03780cc861315041878010818716f4061830909a20aaa0f8cea5139a07c4537483386fe0dec49d46b7891e32a2336c37f06fa24b22aec37f06fa249205cc5c50d6e02e20f1c4e703c512e631b84b883c3183c0f04421860e10821cac3770cd901b62ae806c871b144c1c6434381060e520f3c34303cd1f7624f889a858318ac160442184be1082178d15d05e11ede271886e8d77038c44b45b98d762fd213fc0cd0b7209fa284c50909ce13844ca472f8e5e185402187dc8e5f18540de861500861cbc3a084831cb2024a397c6150086190c10189bf05fe07241aa872f09ea0f54417883289071edc1bc84828f6f25b41bb892c8e831d041c2837712f11d065528379126d1cbe17f9217040618ac39787b68c2b185426b874101fa19bc311866b03960df456147418406048c3c184e90f91129e6ad84a7107d185630a80fd24ea067a30ac20302461e0c30a87c91cb21d02420c957070a2a1a41fcd5b180120d6554838512fd185641a8c0906f226221fac61507e920d61bf837312f10d564df820305fe0d549d8883382a60992114c22905e60992180c5bf01360c02417c58504b60432415c6210c2e188c1e0894f0b2d20a617982668b230b542c847b784da078414087b69047187490b44378b3610da40fc3cd174d0dc6315837121ba0d2229fc4e30a7d1fee0f590d48fbb190c6fb40c78192031a3edc12b23a248423e9d1830f12455a018c30d00611f0e5a2837518351f067c5838106f626da261c4c31db63b323d7ce6914e60df458d47ab96a60dec63547a3973a1d961bd8af88eb32d341bd8c6482bb0f0c0ae47559c162d12049c09306ee0de449947418e8225d41bf8c068ea71d4c6058b268ea70dcc1bd8b148e9331d41bd8b5e8e5f16fc397474186e60de44c2409187be209a018c33900620242397c62b04060bfc90b81e105551c8610388fc8d4f1a9c491837712791c5e08990b0897b29542708a40847b338c25e409d813a08f2389c8b310651c0e01081fd244d131e2de84c710191bfe1bb8ad6833b06742938dda8da31b4449a837915451b461c2837712ed19d633a891106fa242235dcb9f06b22bea2edc5db07060e0448445db92160e144d942d7861609b413585db05ae0e9a20bc9ad034e0f861f0833a833f067c1be83731509067e5be8377150d02ae055819f082e29ba353c38506f229b234ac4c70555040e0818760817716fc05d4691956a0df41bd8a808ceb0e141bf89b68ce72e5c1ac8af28cdb0e141c0893c8c9728241bc891e886f10dc73d4625879232ba21bc391036a0e642eb84368c3f2b741bb8c3c8c330db42c74613874e06d41474601877614122f0c9d906ea281a2c5c35b16e5154e47b906c8a8b285c1bd89d48a77044c5a545099c76265a276c1a70e91131e73082ac82d705ac00d44c386f63b3223ac359169d03f607e847506f20e1454b44bf806a008c10744bd9d76341a081c49d0a2206a4081850a895b47c42c644a786fe25ba252c6290caa127431244a38eaa1e82250c65b0bf90f4628d84a1097a12ec1e883aa8943146c24f80ed07560f4c26144938aba187c2ad83ab09790136155804d055911d61bf80fc80cb049403241df8c7e08ac194862b03be0b02194c3292415111e6c88b4c877f0efc4a5444586fe0e0c59041df840e077a146c32115b60a34923443d98fa0d645b4424b8b8e092a21bc30b0bf5104e2dd85fc86330c640508412815b171c056415d8a3e0572212c51915c9013602b8210808704ac021804c883f04ac56d441b843200da209c51d0ec212f4250917687f30b3c18a404f809e20d421b843d1e2d0c6628e8761097a130c250849f07f104b618c82a880cb04b403244118ffa35a21fcc3d900b245da11bc61f046d0fd630f86231191006e00d8a1887cb006c22243cf803612921ddc01b0945013600d804c876f006c38143ab803623521cbc01b07f10e4e00d861885f7006c17d436d8036345a160c01b05810d3e00d8758868b006c29d400580360012032c01b00c90cf600d91ba8673006c3e9430f803643da186c01b23350bde00d918c8593006c56942a180360eea149c01b07e90a3e00d830e851b006c38b40d98036036201bc01b006d03b600d920c815302a407685f8850f093c7b042838b7e1cba137c62b06420fa20f1c3cf0ff617fc3008a650ac1065674f86ba82bb028413f818d082205720b1c155137d0486938907d15b5033e1c38472819b16fc05082ae815b19fc13785ea8123006c89b407fa0ae092a039c3d10c1901c600d80a103de0bdc184851f031a01fc008842510a200c476a406f81e60b2418c406d845a44ea027c3ab1e2501262c3802782aa0cfa00dc287015a006c61d8027109900a61fd913c804f0a1c141801a804b1394617401b850e009c012801b019e06f4056804f00520de43d540298122033a013c025025602b2012c07300da00940aa806d00de0a1c27a815a804b31c4086401b80e601b401282870052033400d8121090e22e428d8c7109ea043200dc0cd050e00a4012807300e2065424388b90a36006c1238d1880370a1c0148025019a065424388b90a362314272851f0f86197c289865d0fba033c0b18307009201c4036801b1ed23cec787817f02aa3c7200dc287005200940668195090e22e428d88c509ca) (q (ReplayFast.packedGroup 6 0x43aa0c9cf511eaa0fdc7a7408f811e3d9a079c1af1195012e02481930c7649940f580310c56072402581b502aa03cc19d8adb07c2188c30e8621064a0c8c12881610afe106410482cf05ba18ec93284d70bbe170c311847908fe0774286882b0786110c1a0848f108d110e42086ff09f62fb21a0c5ed20e2211a0b0d3490c76165c304871f0da6115428685210cc20a8c2e0408f9ec20fdc7b1404b832618ec9328031074e055419d80c10c7649940aa833b0c3a18ac1d381c515b618841768427035e08241459289082e07240da84d70ad60e6c195804b011202941508767000a0acc226808f014f029c12782470da244b2053c3650dd61bbc34f92d70dca1a2410f80a7080a03941739126814f44b46449048811f140c09b8481011e090c0b08f8d0b5e3dc2047c833091e293c1e68a2c809718ec93281550676187421383a7038a2b6c3118621035e07241cd832b014e0a0c025857f000a2174047887d009e03fc456848f116d012e315832b183a1824285867700960c34127824706822342025c503026e12041b785dd048605844688f3f00963e22213c3d515ca113c05342eda51204d43d68023035e00144184193806216920bfcf991e4e3c6c7be8f391ede3d240bf82ec8003064c000838b884e00f61238029805210141ff9138805300a48a14001807a00ec000419383262b3442a887d071603841b086eb0d561bcc32c84671f650e2e2218f351e8a3e54792817f071521f67898f1907ee3c5242ec30d049e091c8c786d1880a449a365d271064218f485445ef9e523cec7b181091ed5177678782431e2104de09b8f648a1f09ac2ca83a68063072401845039ee63e9c2d78f9c884f0d9434f868900f20374072902d07f64092211c5dd074d0c3643e86890d3e0d920ddc05d00be0cfa07fcf851e8a3de40dd8f24806303fc11d839b06560d9437586ef0d3e1aac97b86e50d121d2c6c08273006249c42c3825f074e06d4086810707e50b2622082a701ba01e402090268063058c01885c10da21c840e281630146360411d839b0c560cac1d381b502aa053c09e8661067621f429087ad246e105c3118621061a187c42a82c90c12140c21485ef01b2038415986ca8593143c28640318e4207140b180a30476115404786090062109c211853705921b4612f802685930e6c19583a7036a05540a782c907c2217443e8855056617bc30f80e10d9719647c08f411eea06ec790465987ee118c7978b8d1f45187e78586971e1917be221918f11423c6207fcd8122820f5411d839b06561c840e2835506ca028c1ed86eb0dde1a7c1d892d70dca1a243a580ff09ae161c12f82610bb20e9c92685ef0802102406e902c8bdf12041fe8f151f0222847ba44819f823ed42d78f7888a31b2c32640ff81fe09ce130811782b2161a07fc72107b60ec40e283d506aa028c6c0914104760e6c13986590a2603fc2c3853704be09542ec8481074e110416480dd2006045c80740ff8e420f6c315864901fe1142139c1c507aa0d5439080a31b02450411d839b04e6161c12f85d90b8b110406e903507fe40ba220cfbb1f0e11047e342738e420f6c1d881c507aa0d5405184590cae0ecc019862b0c9211440d480ff81fe009a085c48f0bdd03fe39083db005e0f5408583b106aa36048a083c303d60cdc29b80ff10821bfc27d861e81ff1b442e282730da2123c07f809290fb0a9c43bc0dd11020002437d1fb230a16bc8f54865a3f2216e8d285e723dd062e85e818a90a30f3472a8ae2909f121c65c48478bd6355c3ba8ccd120633b237fccd3108e34820c5ccf30a56062a0d7c0d725e501a60d7810700d117be83985ee84e70cec19f86230c4207ac28683c1078609cc42386ff186d211e75390d122f509ce5628ccd04e6305a27dcae10e9e1ce427d8ce9212513ee6628c1b09f6332a420c9a713423aac4cd48339466296c7558a408fb7136c68147a3808607243b9c77309ca136c6784773920a33423afcd2b1a021b0c66d4615891e33c46688d1f0b670f348418db28a1f1f8c1e044dd98ae137463244e78ea21d8c570906f0b650bde1c682f689a31dcc1b6833c889718c43198c66863b0c745d0844b06fe2592225c1bf063a2f3c5f280af89c218cc05740c381860294428431d8a1e190c30a850f09ce112c26881bf0aba21044238b97063a363229fc37f12b5143e27386431c1a3824317897289cf13443ed8e0909a220cc27781250ce614fc00f44d1833e143c268875f108e2e6c27387a2908f0dcc1ae8847024627823d1ce5917391d7e5ca837f06ba256409189e68a1f134422592010a1e067a268c6431e0613ac268875f0ec61d443d180ab0aae2b844e183c303d609fc4194841972a0dfc4ac444b8c66190c22548339066375c57644d189a2211a2aec55d10811346268884f06e6067c091835d13c1213e268862f06f62bcc57b884d89c202ba268cb93173a2e6c5cb8f7709c21342425c6a918b505765108c3302220572157c08d01120aba1f0c20b07c1208e1e1854081f3262c07c47fb90461fea424c4e909c62cea421c4e3132920fe27584e319dd185630a89868ff718ac2de89bf04060c0c90b8245024e0ac406180a488971854507431d863a125c253431d8aae1d449fb89c3063a112a287c12b0c8626fc3c187fb130d13461e58ec084fb313474f8c5281d7) (ReplayFast.packedGroup 6 0x294a018c0270b3200c407140018076009c2cc839b06560c1c2f985f1269226d417e82770a5e03fc19d8adb026a4b3c7778617017e008c01c861324ca0fc40a788af0c8600a40288001219e11dc408838b009e2ec207fc027060e166402d820f02f200d41f880f382aa043201dc0270076499430b833b00b6038c1078179006a03ca07ac0f50486091c7c340f59ed2093c89740f38b320fc408640e3a4e224040da81c5020e015a06fcf872116465c8d1901b048e04ea047cf69228a0ffc8a74057948e001429e403b804e16640e486430bca0e6c1958649006209dc079819102aa0cec09a8d950c4602fc011805707e200ec1d381b5029e22bc0348399035e10b415982db011e03d412183650dd61bbc97b86e505de038c06f861e81eb23444ed83610dd64bdc34b84cd2079023e09b808f01c6093c17784c906c9023e89383fb225100ee01385990062055409a802307e2015c05f8d950c9203cc777819104ee0e6c19585f30be24b3c309814f115e190c01480510002433c23b88110076140c027817f0b9e26aa028c2bd058a0b0c8b2403b871600ec02081f68063009c1838a47040208242de8901038a055419c833b0c46187431080c12142131c21382ad089a14f447783c0804f009c54f8031004e01440478093040605c40b24093917e2a7a047c027011e098454f408f804e2a7c45f802680a3045c13984a8804f01440138031011e024c0bd924704da09a419182f904721cbc07a40938062009c1018740811f01443a540298052023a028c051067e00c40aa8587012603d64d78379188d014604981eb00620584028802704760e6c195803101260d9434f86890dde1b9412f81c90ee6080c10381eb24ca1b340e283a70c2e176405183870676110408880dd0ebe185481a4051804e08ec1cd832b01260d9437592f704be07241018255040e13d46c081c5074e028c0da86cb02aa053c926830d082e187c07f80e1035e0e6403483f3056608c42f74033a42a056a013c027065600cc028817b248e0cfc19185ab0031029e73e87db19b9014601380330b560142019c0f50ca5009e01380a7037600cc0bcd10507b505964d7838515cd00ce01980a707aa059427a8167084905962288033814e06ec018839b0c560cac3b580930b4a16ac1ea83db0ab610d401a803307520ec4107862d02f2059430e8321032238bc16a8427000e0bd42ef845f083a1c44377836082cb0f6c1d884f30c760d245ad90cf0e0e339c2e540a7814e190c6f940a783d600c405381619a0633742d98d34814f114404980a70b56169431d80f3032213cc13b862b038a0554457833b0c46187431082ed074e0fe40b040f395b60c84410814b06a1029e053861d0995029e2d585a502ca064401884f30ad60824100828b06560e6c0f580f30c1215ec2bf82510676188c13783a70182105c03481b5000e14341cc82b3014e0a6430a8bf685333ef47a284f719cd09be19d83250c4613cc31588af02c109463158337023a09ba079c63b02aa0cec31083250b2e03cc1d382f50bbe20ac0ee419184a24a241d3416582aa2b6a018c03102ca0a6454f81718c860e6c195816f04a6072466a84f522ae469412188bf040636543e94165806205c4923817b06460a640b2872f04da09a417c823882cb0cac018864302e205ec19f924706460a6400cc39b039205540b2814719aa43a48598fc5223a06441268019234a1b8c1b4918305a2455a00cc3a50d1e470400c91568533024c018423186be1e243758f2b0ef63cf20fbd007204616bc81441718062190c1cd832b012607140e48cd509ea014411d82070406028c1f487870d1101460e484f519aa3f140da839b065605c48d2824f046209dc0fb814500a209e414c41f787360cac0fb88210533351c3e94231a34a038c12781b507360cac1458201053208c48ab82b705ce1b94377835e84634a24168823107c20b648be886514150b2607182b705ce1b949839371243d0a66071824f07360cac56d835f028e1bbc35590b30dca4ccc05b82e682e3072427a8cd51f8a07140da839b074a0a648e0918307c243a416483150596455c1238170859313d410482c907b60ebc38440938c86168439785aa80630ecc19f8153076605ec018833f024e04449238323012606d40e281c902aa33541aa826d04d22acc17c943d067208e41f5870886ab44747e2824d06a90ece0e4839b06560ecc11d83650d3e1a2437786e50062080c103809319aa13d40e280a3087605bc6ca8418887713d466a823b07d1106681c9183114246921f4cfc501ba40e21d9c093006206d40e288bf0392335427a8fc5076646941278a3514863aac52e43b3874a0a648e0918307c243a48be88e918523aac61f4355946a214452e42c999aa13d40efd1d71f8a10148f7409387d2077c19f81110062168404981c919aa13d40a9826527620b2420c89c10ed10b261aa83d5105d024e0ef803107d20cfc08882ff03923354049848283bf00c41f485a104060984103825f04760e6c315832b03920d9466a84f50dde1a7c2b686e50d1206d40e280a305921dac1ed802f00660ecc0ef814502b60cdc21d85c485930b242bf810c8127214404944199592214456f43e9806216aa137c583002607741f4404b864218ac137801303b900c6018811700961d2a08bc8bf022d0d06127824d048e))))) (q (q (q (ReplayFast.packedGroup 6 0xb540b04163a4da1e5436e87930d7a1e3437a8751045200c40e48e7b070e1a940b182bf0381058e018823b0416058a16acb31057e1db4597422985aa0b6c11442e7879626aa16dc1c905aa08ec1ba83830d6623c40f1896a85ab07240188643207e0b545af8b3324da121c3ca86dd0a990b560e4803104e50b16018862f058909ce13988c285a300c425b42cb86b60942162c6470f1a230c74f826e84070f3410142c39bce131433842c18aaa3baa15ec30b0b362392159c38312190aa67638af8854f29d41c28944853308a441b40b9817235f459a40eb8a2203aa039c49f00e505f60be85aa851f0c1c26342818c4e1e5a13cc5e91301002e0a9800a84ef18dc39b416382c61aca0b5c4c100c205aa139c26f03c623ca107c20f166d09be4a08379160909461c18375121d08c61e1801a84530e0c1ba8974844b26f4112420f96ca078c5a2420b9b0e081a104c5c91531081e2758a77090e0f2c6be85270a5210fc234840a840713a482641ff861e18020fcd20306b203820fbc1f706ba20520fbc81b06b61f420f3cc690d69077e6de8cd083a718cc3188475089506ee3219170835f052c8f841a9a0860d742a94193a0d60ccc8904069893a1444034415f893a14440af84a483231a9c1ca83830a6905fe1a9826480d30bc40344179968a2cec82c8b3c80130bfc004417187060dd44aa4169a0fe27b20b2c163129105860b0894082c70e141c18a7882c30e141c18a7082bf082c03440e189d6442204cc0e1013103760af80dc82b7072c1ac8848827b13a4619413b86a2052c56d41378c6610ba09ac3bb058104b60468089017a0324096412389ea16a48d24117823a049c01b411593fa281450181e313f5041648e891b122a078c489407f80fe4302071c105131a0de4606403181c649d4018410989121ada022c3e30089041e2998d0281c700c435680e2820b0dfc1b9897c81ff007407f410387c605a207fc02f07b6116a07ece1923ca141a07dc5550ae5018e031859681e70f7408140c39d42173c2da87a0811f4ec42c8405d91de17d2024c4f111c101162aa85710f7e158a018c031024600040cf4039859e0c5a018c0e3040600c42c3816301c500c60718031242e1874212803101c61fec07189bf0222080c3c1800107220f54061831d01de00e42d0867d0bb2476201cd2170646185c30e8623137e080c390862b065615ac01c8045220500e6024803900b901260a98228808b0a2c11d82f31f720a2480f9161008a074c0fc86c10d3a4b5c342885901ba44d43878f8e80730a0402480388063038c90b803100021c84191808f04061e0c4df81110722030c18e84f519aa14dc6f091be818705d48b780fb01fa0f3425a872d0dae1ae43ca86470bfe1582018c0e304061e0c90b8323137e00041c88721063a030c8b783d5006203be07780f319b100c68d78155006103f68b784e901f72e541c48b80811f023c1c6802b067103d643a88db1a7503ce1e483cd196103be1e583cd192d038e00080fc81bf1f7428881a908520f1a060c66d106902fe694852919fd028e1e58018811f0e3428983ef006d005e00b85d90012097c12e816680d33ebc283405d88da0aa202bc62519ad01461e583cd1921013e2d58166809703bc232897c809309b42c28264807b18bc3a14039807a00e41fd8405236d00f68d78f8f07fe46aa01dc3cd20c900060de800080733e441fb8f948003010c0004033807a064a018d1ff1972337c8238d2e804f3f2412391588033207c5d6400780ba0f6a000c0270002001c54f816f02a60e9c56d81b5020a17ea003c001004e001c3fb9247064600c40bd86170c9a0cac00c4007804e0004018811d00b60cdc0039217039239ec18581ff13820554135813d0ca63354019850f068e012c1b8879a80670c2c7ae843680630cec30b864d0071001e000802700b607240aa865319aa086c0bc81de800300042be8a9e8003009c00081c90616166c2cf84f5036a00cc003817b248e0c8c2114007804e000473d8417004e00040a38721038a080c0518e7b249a09542cf81c909ea33540da859b061608ec2f2839b0656001c477808f021a0f6c1ea838d2662159411882a701be1e2415b908522e60424862400784760e6c73a85bb07aa00ec01882308003009c3158001000e05ec923833f0c46187430b8111024e01240e483a719aa13d40e28c05018203d440680a30ed2271c4dd846b13710126003802702f63bbc19f8127248e0c8c19c86210c2e00042f8868f036a0a3c84383eb0b4d001e00081c909ea06d4003803395b600ca003c007074e105c02d80270002001c0e484f519aa0e9c024804f02f249344e0814701ea0434304845506de43648b5909b0f0a44fa027c1c5074e015c2d385d50a7901260eb91cb0b0214f410740078002001c01ccadb039213d40da8032800f000401385f108420c1c02d8179000e3bbc9a482fd0a5e0e6c19581b503920e940aa828f19aa11ec08a8031007100ee7b48039a27e10148a74031848e1e241af869f0d12037480384052019001e013830700b605e407940018092009c2cc8031039200ec3d18001074e0e1c01c813500460fc456d81910676079c05f8623082e3bbc92681c5005201a40d7842d000a001c325824704863cb47c08f8d1f123cfc2b780fa8073044402d815504f203d45188a3f0d86) (ReplayFast.packedGroup 6 0x29e32181cb1976029c4e1875706fe1b5c09e884284030a7462d835d1461002e02d81c9007a190c8d686330016068e70b89730d31002e01e91ad0c6607dc02d862909de145c1398493040e16f40df84e324da1e2c39881df014a01cc74381a30a46002c16680610ada134c19e41df8c8607ac86a869883531de41a8405b851e2b6c09592750222084402d8a4702d5016e1478adb023a04ac1909247040207ac02d81110c5600f4139863f06da00041e7862f0352191c86a878d0f2a1ca436e829d03be330a14eca21216228dc1ae8c60851f00f4108828f0b7a0a7413982df060e24040da838f038a448c06c42dfa35a080e1018e16853b00f4108864304e6059414e91ad163e07e431986470a521e2c3528731070e134c34c87b7078631040aa860c853b0c1c480838f068e02ec2c086e8849707ac32191ad163e152c34c4165849602940de864304f246b40b28b1e849716f40f5824b060e24040e292a3037a1a52125c64304f2092c58f428f948e07da139c643007a169a130c1c5051d084601e82078c8616aa0f1c2f90c8646b458f8e170c661aa43234105820a0d6c1394195805a0074108416b8f921f34253415b8c8609e458f81e31c2d01c60e281bd0b7a0bfc031c70305bd00f603181bd0c8600f403180710062056c0df814180e20504050843504760a2c27a856d215a369406e8d728283098c13081ee80e316fc28f8629024a3e0c3ee81b102d60c0c038885704aa0edc0a086bf069505ae2d081b90cc100f603181bd00c606fc01e41638912081a01ec03103f200f4936878d0e521d440fc816306b205ac570833882d70f341e58c4a812f0f2c103403d832a00c40fc822b00c6049428e8f83007a06840dc82a904ca49b404b878d053a0a943a8816b078615a4570832f0d690aa60928159063106e630e80b51e4500f60f581fd040a006c1e1803c832b06e401881d302b6081c0ca8b068373018c32185a1060616f40df801f04aa089c11182890555007e01881f9024a074c0e190d51d8207ac1e182651d86007c0a881b8838707e493683370f1505fe25b8d9d1039018e17781c900c60d54154817f0c8633540e1417f85de018c1aa822b0c7e0ca4154817f06aa0aa40e1c5bf006202b20bfc1c90b7e146c7d482ff0062135c3228e2300e60edc0bf8387038612da1aac5bf0392190c2d08e7b070e0e3c73a85c3058a0d1c1a6ccd515b10d1e2df851b01760bf40be42c584aa4ec4406417d8c3a186c46e90a9028e1e62031c2ef03920b1405282550c8607f416f85a10c7e0ca417f81b5039218a41a686570cbe0e9c0e28387071e018c01780cb102e48fc2ef817d07ea188485484ba80c70294102803106da0edc06c83eb068e018a1a6c1c900620d261a380ad815a20721a3c4eb11e50b7e17f85bd1cf607148ea869481a70c0c2de80d3068e184430382cd069605049a3851905be0eda1a3c3030b7a0d1c166817e81a7034c06a85e2868f0ca428c85bd076e06dc166834d0c3a183c16fc76705be48ca19bc3370d6906860a181a106950ce635a81e706b236cc62d409f8caa18a424e838d10160eac20d4061813e04a41e98060866f1cc4909835903f2074c3218baf03ce320c9d2852907c60e1c87a84d4841f1e343a8820f18b10b0e3ad87a105850c365a0820f904633ea03bc1d30376191c3ca86dd0f16484c3c68729041e01dc1868195165a416459a430d841e4304595427d8062074c0dd86470f1a1ca41ac827d061a0cc4858430d98b20c3462e4327865e0c5a192cb611b7a2d3a191c6470f1a1d4443a894d06f22c4218bc7290ea221d42b1860307060cc42588998858b00c419182c5062e23c2191c8f30a12138419342c7858e174a18bc3310c5e49b4392878d065e180c38e41c38b8e070c27387a0862b06f407c430da4da1e4c33f86c90f1a1d44317855519f63c1c2e483f70ae100464a7801085fb184434542f98aa60d6c80b42f5806a383a03bcb4b167a01dc59841638ea21ad46be885f165503e632182f501f2058a17ac00102c50bce12187c4815b49b43c980ad096d0bc6018819085df00c438942ed9c5a04620b8ce750891058e0b88162827b0f3409e42db93220de460842a98b36086a137c5291d69092e31783cb09d61d0a08ac7cd145d0296052817b0229081e10383591896080c62642079656080c59641619afa1a62052c0a50c86045407cc03101f1045638980a5814a04540bd8298822b05840528001055102960b0811502f60294103835b04dd081e4e7838312250596294878e814b04540bd81650392029416d84b7091a0bb412587750eee1df43a886f50df21b74103424b896e092c40e42ed8c5e3c1c2e482ec85b705ec4794165822a0584128817b05b5029608a817b02c2072405285db06b618bc153884d02c90b564ea82b38706246a08ac00105650416082837902290ace16a82b285db0b443bb42b382c20acc16dc90b06f2272a16ac35b02c502964068861120207141c78da301490b462aa86f70dfa37fc43a416395d60de449d416182c200c414c416182c213ac0b181c9045308ec105c3830d65058e0b081c9006203820b0c16107060dd44b581c9047605841c186b324da1e5436e87930d7a1e3437a875104150586018826f02c249b43ca86dd0062072416890c111e5058693687950dba08a401881c902c6)) (q (ReplayFast.packedGroup 6 0x2b205fccb5017e29da07dc0b904d103865948373162d03066458107188d02e60a8834a815b00c40058ab709e23b7c77b88e107862ab434884c3014f123c328401f845639e2005c01f0002002c0538190815705540a787dd069604e4113822304320a140ee80d8814f06f400f40978c7e08ac2cd861880e700c42bc406f8ea21ca419a401f803e01bc3179275012e072c03940978016007c018927506ba19d2039c6470f1a002c42f80c080df107c00fc0ab0017002c000801e80db195409a401f80162b6c0959275022205aa005c01f0392007c0de800a80d312ac0d9805308b9019e12680dc8017019c03482f9020a16fc00f800b043602b2034c06f00ce007c005821b0c8601a405285bf055e01b428d86290cc20564027406d80e6146c31f80a680d3007c005821b00d20a8c1a440698016007c03484d704360e9c1c3817e80d3007c0da806700160e9c034853700da47dc16581c080db07ac005801f043603841c3806c80ef0f34519406f803e06f403b864319aa002c27a806f223a019c00f821b073602942df862f0c8e1e343c987290d92048c16e809701f602e41ad823f02062d4a091ccd509ea4474145812305620aac25589bd1f8a455c15b86ba817324844ee8a410e2e28ca04bc62f05f2191c3c9867f0bd6172431782f90c8e1e5436e80b90f1901de00f81bd00de019c00f800b04360294317807705ba025c07086470f261e2c36492130e6203ec2aa813306b62d4c2ac86b48267290452a83e3274a14a42ba838709aa085c87a40fb8b162982070c0e106b612f204bc62f012e191c3c9867f0bd61724099835b147a03ec5284133969e2d8407dc5290215025e31784d701c220fc2e4870b0aaa17ac196877527ee1d4424a8cfb0786183203bc01f00de029431780670016086c2df864305620aac255822500ee191c3c59213012e290452a94411149025e145800b003e0e6c0378067014a16fc15884ab055626f4321821b044a18bc03b86470f1a1d4404b801f014a18bc323878b2426190c005821b0b7e0ac425582ab044a178419782d520b2079204bd1011eb643cc43a82c880ef0944070406f803e06f403381eb0c5e002c00f821b00de0b2c191406f81c220fc037835b07063b9c48b4067803e0bfc00580671eba08ac1a9838711ca07ac10d81bd096e05fc036c6451862388a033c00b003e01b4321821b05fe08ec1cd828b0c5e335427a8647234a1e4c3ca86c90dba019c04b8267223a085c03b80fb05761734174409780ce002c00f806d043607ac321862f19aa191c3ca86dd0f1a1d4443a807680cf002c00f806700da190c3178cd50c8e1e5436e87930d921e3427a82ff012e07ac13381ef042e02e442d80fa81730c9c19240978016007c321862f00da33540de86470f1a0c5c191406d80ce16fc28d8fa90c5e0bfc03283d109ae191c3c6875100d901de6938dbd19f901b617f806507a21e9417f806507a207ac102856901da0f0c0aa8c4080cf06f4317821b014a07ac036806f0c8e1e343a8887500ce32ca037c0e10706138c4d0406d814a07ac31782ff00da191c3c6875110ea019c16d406d907e1f143208217070e0d4c1354065844607f4133401f80ca002c32191ad0c6601bc00f84e3034607dc2de84ef037e077c03b401f80ca190c0fb806f003e002c8d686330c7e2c7c27085290c8e2b44352878d0f16170c1c387510e6201b426980971c2e18a40b2851b07a21a6457083c31d8613040948157023e06bc0b384d10b1a078417b86090a6e21ba04bc6330c8e1e2c398863f092e209c09b83df026612b2037c065235a07dc00f800b00de025c10185190c7e13bc03980a789263c0411683d0812f138c319864304f2019c0f581bf014901be03291ad0c66190c58f84e1012e029c0378712814f019412540978c8e1e5436e86431c7e09e2032c0650b7a0c0c00585fc80cb01940df82ee80cb007c31f822b0652002c32182ef03f2025c2df851f01423ea403284f505023bec85640658a3e18fc11b806505c2443a04bc64305de07e400f800b012e13d41ea91ef23ae058c23740978c7e08ac19482371f06049428e81a11d8606e43c88097055209a204bc629076e10441a74077814a0e4c743401f803e06fc389403d840a00f202dc61d0c1e42b2015c2271051007e00f802d003a00ac0fb87131f0627cc184805a803f007c03b85bd0e26025c0ad80a103c5025e3898643003e2c7c8d684e103a6191c3c5873124264e94294838709a63b0c1e18ec10d3101de321801f163e46b427081d300ee16fc389851f0142078c3148125031a01bc0d88d71158e198203bc6430c8e1e343a8816104f101861978b72803f074c321801f03761c4c03085bd060601dc05081ef03d649b486a81e70d6a0d644258bae80ef007c0dd800b0c8613d41ea809723ad0186389801f0376074c323878d00b60184411875c80c31e343a8820f06b20c3202dc27d00ed007e0e98713024a14740308303013a07e4323878d0ea2016c00f8ae1044608c2030c12503a607e4323878d0f261e2c3a887630d9219fc02d855713862b840f583c304fe0f0c1e5855f11f2125433c832d0d6a02e459b405b83f249b43c986c90386079c35a821706b2040c641403d80f60182005c00b0002084402d800b019a05ec0f58adb0256044493a803d014e18bc86a87230401) (q (ReplayFast.packedGroup 6 0xdd44ea403ba4e2135c00580b7027204ec1cd814316a60d841e6803d007622c437580bf090a1e9c37882c72749050e09e8375184d04f629483cd00de0f9a09dd27109ae046209cd27109ae1f0c09d8139167504ee1c18139037a265209cc48f026f14a413b8665021502de1cd801700160d8c37586ef0de204dc4ee8a3300ee1fbc3f58a4100de419405f803d0f42124424285d3274a02dc29c4137802e00944e88383037a245209acb3d06ae3152099c6c318d5048e31a85c905a21ddc2f5824905e504661e68863091e1c14577840e8207040c31e811924c9047e1208db282330c8431e80730275040e081811913ee005c3e08123023e1ebc2d983811639029e00b80a7024b04940998357169616cc59e413398aa04a62d98c62824b28b42d98a38814f1f04053812386ae0df453a85b314e5029e0538c5d0b6631aa053c11f014e1ebc1c08e5d1ba1047e55485b31555046608189f7008f005c02381f106f61ebc1ce87811ba1040e0de8102821f18d431b8cc0820f0f346d984b50a762672082ca2d14a600f451c41038002064207dd0ff049e3d62014c23f005103d607a8341021e3d2a07ac249047e09347af40ed984a005c2d240eb86e60dd459440458b9e0112074c3bd086102ee24c860518660cb439686b90acd01861e680c2806f0f2c3678d86802f00c40058017006e07240de80610c7a49fc05d406192a6222201bc031002e1fcc4f9802f003a002c38981bf1f062c1c01b83db0a820f34030403791520dec41e4017802e07240058031002e115c01b40df8b36046420985d5036e0bea01ec49709b63a9a00bc017007a02ee05d927109ae39bc01881bd096e23cc76880d991e2230a05dc00b006206f405ac953162e0e0c4be4097812e2a0c1bb8b16812f0e041ba8aa680a3123c13b404b87aa012a01ec00b0062005c01e8e6f00a22adc18184f519aa02ec04b872d03b602d205fc4a3114902b60609250812f08ec2b5863f0456166c7ae832900f601f404b836d0baa175c2c980d90ed6050c89f919121360d2c15b87ff1c324362055c51f0142050417091e2814f0f343d74051879a02b201ec01700a20f0c01e83cd00621ebc2a08942813b0edc05f4051802e014401880df060a0274055855519f61d5c3a886d7014e03a4161925081d3318c1bd8b4a81bf00c43a940c389ca18d43d440c18e521d146de40bf84d201ec1b68f010b260ebc373406399f61d3c3a892130eea172403140b9a0b24db467d4051802e00c40058051015a009405c40bb817202b405d901924a22d5205dc33106f6201463640b99d2a2d9a05acc8706f62dd2056cc5f06f62d1a028cc8d06f62dea01ec01700a202b42378305007902b6028801700c301841828031013a02ac67d82910ea21dd40538209193502ae018802518ee0dec5b04025891e009204ec09d19f61d3c90986b102f20b041bd8c52813b31641bd8b4080c30c14018875500c21eaa045c48720c9018626d92510e5a1ae42d98cfb00c1019627284970fcd018e1cf8d4a80a3005c1ea800b009703bc04e84f519aa473a01ec2e7079a0f2c0288c8f091e14a43e34017802e0724005801708ae00c401bc1bf1be9005e0058017011627dc01b803d06160bc42de82bf038a054c6f085370b9602ec031403d806e022c4fb800b04760e6c1b186eb25ae005c02582ff007a02ac2d0806502aa0f42055c2ff02a608ac0188265103a12dc47981eb013f123c3d9403d93ee02b417f81b5023e04a44fb823b0ad618fc115836d02be027405c40378116005c01b809f0a3616ec01e8901043602ec17e838f058a05f201ec51b061606d44fb803d0ee24b2405a838f044e02aa05ac5bb016a1c540b840ab836a23ac3cc81c5015502d62dd80d9100223ea04fc30b05e216f44808261038a1c0c8ea403d861600c431f822b057a166c194826b00f6084c1b6803501d100de04589f7001608ec1cd83630d3e1a2437592d70dda1a7400b804b05fe02d401b85a10bb219f4032906b23520f4464481591f9500de01e87dd051608ec2b5863f04560ca404f83b7006e14dc6f081cf043a412c95f90f0816b06d44fb823b013a02b42b5863f04560ca40b980b5017314dc6f09151233e0adc10f40b5893a037c075404b8016005c4fb804a815b17642d0867d23ea02768ff884f1a5d022e00b8031001627dc6fa405b89e23bda00bc1bd015a006c00b402b824a13c418c401b824a147431481b1014206342df866105fa016c05a932c802f02b401581fd040a03b433584d7024a147400d8853068a42dc0f586290016022c00b83030b7a147400d83c3001603d43a7875724261b7404e8de10a9216c204ec85303fe148c2d880bf0186030200bc5a1002e19f42ec876723ea47b481d91ff087232e2045c1250a3a08140fe801b07b21ff41da80ed0cd6214c314863f0456165c0d081b90ece45dc3f881fe80573b8c056800b005614dc6f0808b013a16f418182ab024a0c649d881a104ca1afc05c409d8b4219f42ec91fa8117378429b81250a3a18a431f822b05520ca42e582650cc20a948bb402b815a049428e803100161d8424e81b10206027401580fd01f6022c08280e0811716f4181808a820b176433e8192813b08bc3c888530a3a16842de8303013a0aac0ff926b0511040e09281b10ec208ac154826525a6053c1a540ad837a) (ReplayFast.packedGroup 6 0x2b404e8077062601b419085ab00e602ec73c40ad803602bc036863f064202f40568e78817b01cc00d406d803649d403640bb8292239a056c14b24c9029e06680ad06ba029c07d8c56816f002c05d80b719f233643cf8d22817728ec527879f145d02be56d801a80db006c03680770062002c56d81110256027405780b786ba31943e68c56815f002c056c9a906fe3202053c35d09b9027651d811514b901b600d809d00622b6c036817a813b006c31e803115b602b40bd40778002006e005807708ae006c04e80f50cd102760e480778176043c00d80d1001602bc07a80a700ee19a493189f7013a02dc05e808b8792022a05bc0a7016e123c4119064817b313c5128357166502ee00d800b015e03d405380770cd2137c4fb809d017602f41ab80c714b102be0de810e813b032451740918caa144c14140718eda499c510401b81a2006c03880911cde002c04e812d015e1a8c27185bd060649b43c6878b0e52484c3988e9b01b213bc0df80f302063c7c8bc85c30bee04e2057c0910016006c737809d025a034403884e30c6616f406f82ed0272170c1f1926d0f261b242bb821701a502760e480718122002c00d8e6f00e204b4057812880e3006c068807100360344480838704360244737853d0b860d341c782c5068d024600d8e6f00162dbc74881c9003639bc0058b6f01a233e4737800b1a463a4443d890080af14a426f90ca809703ac70a8b16805714a4071401b8036115c0e481bf001600aa00dc00b013a015c00d8d211a6e275c31789c51c51006e02b809d0036002c66a804b09ea02441ea8ced197e411c64e4091a4da1e34394809119523a6c6664091821209ba02bc01b0016027402b800b021e06f43ac800b021e06f43a4810f037a027400d81050b3a3bdc26b8090820b043c0de809d0265015e6908cf7195e015c0458cd6812318dc0058529021209dc2a383870e8e1b1c37d80910305027600589f7021e02740de84f8813b043c4fb800b037a04b40828128808f137c023401b813a06fc00d40ab9d222dba04ec00b0036072422b802b9bea11141df401b81a2002c08781bd0036348467b84f900560c1408c8cd68037002c068810f037a16fc28f80a105c204d4094812d09be050400d84f5015618fc11585930652156c04e40ab801604b409484df0b7e02ac1f18139887a34ca00dc01b01a104d6087800b037a1d64005813516be0dd461b413581a2043c0de802b060a04ce0058045091e09dc1ce80ba820b123c26f86370a5209dc9408104825b111c67c4129961e348a08cc0c71a61043e005829880df14a4247806e821703c48c041078fc60c6c1f883b90a0904160058188820731bc1ac8b5881f737c463740f589160d741ad8b2081a3002c557800b037a0342071c6371d421a6c2ac40e191621e9c2994047808e45e206cd0e318ad032659f835718ad031e2728064817b2cfc0328b68817731f462b80658a52019437d87470a9102de6e68b6c814f2d7c74c8c7480ef2d346328357147501be2a3873f1bcd011e37d87471b790116272893e806703ec12682491f1100a61878458802f090c8d3400b805249d400b80330016038a019c0010053002c00b80290066038201dc1bd0d5d00ce00b802900163852014c1bd002e002c05a40178c7a499400b8045000218f456d814b018e27ba00bc045019202f400e802d002e065401480330076498c0d9823301ea201c188403b802e00a40228195025a27dc22b8047014d00ce0228029002e1f441bd87ca805327dc00b8045032a032c06480bd005e007401681b3247e0f6c037803b24c608cc01480328077115c01d406f8faa1f6401e87e8808b115c02240518c4e42b2022c017008a2b6c0bd806d00a205ec00081eb083e49d403781290b660dfc4ce406f98aa0dfc4cb406d8c7a498c932814b00dd014631e9265020601140bd828d006a2b6c093811d022218f400b814b02ae27bc037838700da135c000841f24ea005c867805100ee42f42e587bb092a1e743a68cc480ef02dc08c8076816f33241bf891505ca042a028cf3300a204cc62e40518db6014462940ad80de052c2d2864e80df0c840d489ee808b18f400b89f7015a498c93284d700de011405b80bb079a03645a58b611b660f8c31c824081b30f341ab8c7718c625a46fe8db2817729441488a38816f04d451640458c7a499426b9263037a041402283cd020e1cb435c8ae31a4a25a435a4045967a333c65e8cd1021e07cc022406f81b201bc05b80ad0c7a499426b8103017603b458e8373161102ee1e6863d24ca135c2de926306ae04f463385550c6a25a405d875718c21b5c29887bd0819036603789f7160d01be31e80ad24ca135c081926313ee06f406c806f0d6a00f40f2406f92020e1c29e85c3079a01bc3d0813d0cce04961ba8c22816f040c4fb80ad24c618f493284d7024a02dc00b83cd0272274c06189d882730f34037873306f6286c0328a12824b18f493284d7002e24040de838704a21dbc4e940ad93ee005c01d80ad0a8a04940f98b0c815b02b458384e5017e03b4635835716a503b60608db2817f139408c40ad802e02dc03bc4e5004a01dc0568a40816f005c4e8837b142100ee076856b13ee005c01d80b7027202fa09dc1f30b6504e609c8b4b007a1ad209cc1f30b660dd460f40bf967a0dd460b40b79406)))) (q (q (ReplayFast.packedGroup 6 0x2c2798a91219e014400b4033810a13cc54890cf002e08f40c581230339005e11d800b002e08d46ba81590065021e2778bc50b660042042c23b015e002c0278083870606f44b34081801604d45f440518a4e14ac5e44017a2b208fc00b911e804f009c005805117be05ec5eb800115ea07cc2788bc70b662ee2028c00b004e0d6c0008af4804f002c5cc835d02ae01445ea802714d501460058b9906ba055c040926300a20d5c57a80830c2e2f1c19d811102561e7c5dc408380162f5c93f8bb9079a030c5e3408180162f5c5cc835d02ae2f740918bd90c7629ac93f8bd5017e2ee2013c61700162e641ab8af50cde0dfc4ae4017804e45640b7801680a3002c5ec404380162f72008c00b01a627a2007c0ab079a03aa006c00b001e00341ac835d101e00c43e7400f801e002c18a800c801f002c422400d8086003400787b906f221a2007c37f001a010c3da83730f7100360c98043037e003400787f906e61fd2007c37706fa21a2006c08301aa00441a18081010e0214805800d204246741cb400d810e004404080d5001a035c819400d81aa02040438011068613b48108051034a3fb40c3903101be133c81588ef0102021c007800d016202cc2b58589200205b411040d7830e03f2041c05101aa00440c38081010e035c1a181a51fda40c470c9021010611f4097902a8107021c04081208023061c02880d5010603a442a8081010a364c2769005028e3b740084147810a020442a81a51fd640442158929025f133c06f40e981aa215404080851b260144313812f274e0e440a388570c7a03a2097c0d5030e04ba041c0511bf606c435f8195030e035404180811025061e0288536825f020404290152022198c8024121a06603f6331903080a3195402881bb01c6195428a90a10345037e449838910e1035606a85bd0f7a037c09786d5014206e40d48727035e03f4434888f06ea126440c8121108903f61b9886b22ce21b206ac0a101aa06840dc8087010206a438c83ed030d035606f80a1037203540c888b481ab14540508083010e02140dd81c1091e437c86190d305a61afc07e80d52299070605081c1091a0e2443541c181060214861829b074243320ddc86906ea206493a884483732264071c37301c506a60d481af912a0dcc43941a98e72020c04386c4834f002c2e841a3830e06460c881a1914e0dcc4414191832221fc1b988a2830f222c1b9886a81bf06140c3862701be19843b3833f052906566fc8e1f1005037e0438081010a195409781951b26037c6cf4195a67204ba021c043032a03ee279817a81bf387c07d40438342068c0d388d7034606840d380df010e020c46f8043118e0f1439e86fb0e56136492884fd07ee12e206fc1a10346069c29388de808706840d181a70086037a0d3c001034e20941ba8872834f05ec27881a70e761d1426b876c834f020c04383c5241222f20d1c1a111da2364466817b0106021c280873d0e5613c40878db311c506860ca81a100021ec20d0c627182a000414a41958002037e06f883a8327002c4334191810e020404283ed0e1a16da06fc375110d029e00580a68157037c055418d81f237d20c4c0750941060e18a8ace82ff18e44f8417d87aa0f6c02c81d482f70d9c932417995f2044c4b04173854e0e041c1892e82d7002c4f6416982d23dfc123912682d3090c14341678b7a167c723416581ea002c18a807682c70e0c4af416186ea038a0afc315152905760058bd681a7002c0698bd282b7002c5ca40b782b6277405b8383124102de0ad89dd037a02da0adc001143e0dcc505415786ae013a07dc65501f505463198972816f002c4fa40af816e02ba0a5c00b1ff1052608e8b7a828f069c45541438016101a0a0c2350ba2203209ec00b15ed045e394873b022d04e60058f02826b002c0b441338a8a04b60058b9b06ae2bda094cef30bd5038e0058b8681b3171c06c4073863a101c2d6841517f101b60718b00809f002c027896700e6002c036404f80162e440de804e824f2bcc01889e8823f2e7c0618b96823b02dc321811980161a0208bc49902b9045626d811e821f002c5dd40bb9b0202ea084c47f232902de00583148013360405b84730bb20022008c109059e0042084c1ef03b2215a082c4db01a1040e6bc8b7a81f737e456340f580162fd2079c91d06f22812049c031012503ae0058e0c81c7259c0898bc481bf002c70440d98a5230ac45240d386b62bca068c00b0ce62f4a066c00b17d9032618a8bfa818b07d406288d322962a0a062ca5d11a62b7a05ec4f314d6194c31d85a4817723842cf815905ad02de2cf821a815f002c7fb40ad80160512053c31506390276005831c80ef002c2dc407386fe2e92036c0011601013e1b98ba4803718248a08452802715fc477400b8026006c018804f00e6115c005806c80e7013c009801b24ea0732036c7df113a0d7447a404f8002006e009800b105a0dd443c401380da006c19080af002608b40a38e788027002c00d803100ee01b40098e6d025649d4088809d016e045c0bd80a7097d004e00d80af023a01b4093836d0c7e0c84018862b00e60a3405680131cf205242d5804f20a5004e00d80af015a01b4039828d02f6094c0189275025618fc190862b0b56013c009871b018902b603680af0c7e3792039c00b003600c4057812b0222) (q (ReplayFast.packedGroup 6 0xfc00d825900a5006e001865b0036098c023805d00f20182023c01b04c6000c313862b1d9e3c1472d856f02c9006e03c8003007e1974313865b01ea013c00d80468007197430386270cb6000c033825904c6166c01b860900f201a40274079801600b4313831d00eb0bfc0af40678006019601f86270c5616ac03a820d012e18ac106862701e2042c255806500cd01ce005870e800700fc30586070b1e3a2403980031af5013e01f86270c52013a001c0f10366008c0014073807e014e12b8d7a809f0f540778d64807f00fc32d86090cba01a4029823b007e182432e86270c52196c31583d5009e097c12c801301023ac400580790ad61684083817100e5020631483d5009e37b4029825f0c4e101407780811dc901e67598e271c923afc072811a80db189c31580750616027455b4053807e182432e865b00a601a604f82e080a7014c027c62907aa013c7764053807e197431386290cb618ac2d58075041a014c17083d500cf019c028810080cf00b4313862915722b0455e8abf02a22aea01fc02d0c4e18a4315806d00ce3b1444f840907aa3b3c76484350b5613d42f280750be2150c1068ed31c5601a4233803f0131019e036802d0c4e18a431583ff07f63bb475985ab07aa01d421a820d00d2019c718406d847603dc12f806d1c56096472581d10c56002c01f802d0c4e18a432d8ec5113e102407283d505c63b2403c843509ea1a0c34280dd25ee4b5c34e8d9b11224afc1eb8e9d1b821a843f08131030a378c34b8e0680db189c314862b07fe1004772800b09ea05540df8dc701f201b204fd13308a501de1f18076812f01446a84069812e1974314865b00a636841ff84051b36366417083d480a7189c2d585f10c5601a4313862b07fe1014204805300a238aa029c65d0c4e18a432d86092266114c75b80530151025e7768da9095628ac6bd808da266013a040c0a500a706fc27a40298cba18a432d8eed1af60fdc75e83d505c643240298028805f0414075402d814e0a2c040401d803a18ac3f9401d819600bc91f801d0cb60abc12f825d1455007600e808d005a022440487ad062102460628e34810b18ac0574083a2de3aa2040c6270c56025a034c0af018a38c2032c65d0cb601a2030c6270bb219f47824051815e0312027c4051d79011e6aa8d670ade35fa022cdd902f900ee01d8125169d00ee0188017147900de3058c44801b00340cb4027801a07a200cc00d2539005e00b80fb009d005e027803b001600cc00b8be7021e498c5f1863517c20f345e4898f0229005e027803300c200ec005801717462e545ce9263079a047a00bc04f002e00cc01380610076002c00c8bc317da00ac5e840198066002c931801917d62f345df802b89be03b200cc033001600640228bbd00ca2f2a00cc033005615743168019006e14fa00ccba717520064061402b8caa1454850819e804f009c027803b001600cc0158be7021e498c0058be30c6a2f845e4898f00a20212015c04f0066009c01d800b0a4e00ac5e184e509322fb49378a488057009c02792630a4e00cc005802b17962edc27283cd093249bc257402b8016137c24d804717d62efc0608a48802f01840278643002e00ec005812d15fe002c9318afb15e600ac35a4061809e190c00b803b001600040bd813d15fe13c49318af315e22bec0308af8809f013c1ad8080807708ec0058083000202bc00b8b01006600ea041c23b0106021e0a5804f814e013a041c00b010e00cc041403b807604f2043c0330016021c2728b9501170dcc5c040878016021a041c083010f2e6c1b98b868107002c0418b9d17962ef40708b888107123c00580bf176e2e541ce82768077002c57880bf15f1005e04080830066022c931800b002e2f2c01d8bbc802f020c04380330656005c04592630016024404f8381151d027e00583811516031c54440918066498c0bd823b00160c1c0a0809102b20f5405181688117020c1958087002e00cc005809f17da2f2c5de848f0702022c8328a8d0122006204fc08701060cac00b8033001607cc05880bf013e2f02058cbd117860e040458a9301222eca043c08306ae002c5ce80871746048c05f8b9f1e86056a043c00b06ae020c9318b9f172e00ac5d0408381060d5c005837516f9021626d87e4810705ec279800b037a058a040c00b0476020c0a5403389e205ea00bc01702f608ec008801702f608ec00580af0066137c0e48be8806708ec00b817b015e013c0e4801702f608ec057802700162fa429280330a6e47da019c01702f608ec0404017804e135c00b84f109e600cc0b0813c8067002c019808517962f4405f8bb6810b14940428087177a2fb4247905b0702151c5d68a8d0e8a1ca408b81791441021e0438bc3091e03645e040878a4a1b6c84b8bf6810b2bc457f86db15f100ce0059263006614940428af115f6303c57c40858016498c0198085177e2ef42aa877f063e2e02042c00b24c600cc09d803b818e2faa019cbcb179a2bcc5db81f3079a155424c8a650acd005e11d80330076005c26b80818b56002c013823b01020044292838102be24041c39113219500ee11d803306b6002c2778bc5002204ec5f74033847602bc01d4017847602bc019821b002e03140058bef010e005c019800b047602bc5f4821b018a083401380110a4a14dc88f4017804e) (ReplayFast.packedGroup 6 0x2bc15891c70121003600386291a85001e009800d0d26003400380030cb612842fc8d6f07fa100c6b381fb1ac9003600880131ace00346b283f71add0036008800f0c520b8c0068d49035a02b2006c62907aa00440098d6700d6000c6ae80070cb600840118027002a01641eb85f91ade0f6c00e8029001a0adc15a8d55034e3562006cd511ad6118411d80031aba003c00385e5003209ec6ac819b021219ec0068d60803308ec00780070bca000c32d828b06020aac00c818f07c900a6314805907b6001c001865b07aa17e4011823b0cba03fc171800f0c560dac12a809b01420a7c6aa8293027e35646b081ed1a8900560088021004608ec6a0862907aa10d40018d5d000e179432e865b08b20ec46ec8045002a3542013c0111af5008e31385a71af500860088023002e0082011c56b0c52000c6ae800f000e196c315805907ae12842fc8d6f07b635ac2cd847f0bae160400e846105ea35546a88027031e0a82010c6290cb60f5421a80110026001c001862b004237641b582f5006a0ab42cd808e804335040018d5d000e179432d8d510562005646082b7056a35543438d5880230044009c0070006196c25080130bf100460088ec90c52189c27a854f001d004600783ff1dca153c31483ff1dca189c27a400f801e005400380030cb617e42508013002235240a78d7280231a340a78deb07fe378a007c003000e0044250865b0bf2004c0078021002a189c314862b004635dc6b980291acd008e00184a10cb617e4009859b0c4e18a4315802307fe3b94774802989ea133c0e480d08047002c00186270c52196c7658ec91d0a066427a8369036e071c72582d9047206ac01a86a080433ab475983ff1ac9003e00180070942196c2fc80130c4e18a431583c3021a13d40e4800e8023004400b86270c5600840578a5c8043189c3148085146a00f453340118c4e18ac008401d800641ec0738d5c802b197426b85511aa5001e00e80150006099431480210046359417183d5000e35bc07380151aaa007411d865d0c4e196c3158dd900be00d41d783b106d6359c22c8309053e118c1fe80551ab235cc6bd8d450b4215ac005809501b6063c27a81450a9e35242678d76804700846b780070c4e18a431583f71ace35ec2d0857f1afe179c0058119019a06f41e680f919bd0086003801d0476005431380231ca60adc0108eed0b4215ac7598041000641ec39a4021802a008c729800320f6007411d865d0c4e18a432d862b07aa0b8c77685a10ad600846ec805f006a0ec41b5845906120a7c09f8e731b8e216413a88808047001c00e823b002a18a420283ff0046396c7248e4b07aa44cc38f81fb086a363c70d8e5f0576179c460402387fe10242028007003a08ec31386290c56008413885a10ad6008c44f8eb7001615fc75f85e7023206f407c8155020636fa011c65d0c52196c31583d505c6376402f871f006a0ec41b5845906120a7c0988e6b1b82216413a852c8043007400a8028800f007411d80150006189c3148e8b1aba390c83d80070d064b5c20283ff1d063a14749871f03f616847108dc91071001e00184051d0618a41ff8e85075e44cc0038876803b189c00e8021004616ac77640238c4e16ac13840218c4e008200ec627003a00862d58d7a803b189c02685ab1dda023401640158006189c32d862b002a00742d189bd004238e415580508043000c32d862b03ae008200ec003003a0054011826c803b002c0eb8255002a000c31387d70b2a143c18e801d0105005600186270c52196c3158039008e00540278d7b1ade16142c082551ace35fc1588d5107ee179c6b2814902320b8c02c8333037a458a027c0150516011c01c804f0b0a160412a8e9700a63bc415d83a30d75014e313862b07fe3b4c15d85e70d760e6c08c404f808e00e4776804f1e0a1624515404f8476182c30385c3009e163200ac047047600e402980150b0a16247768f05009f013c1388e38809f179c15d8629080a3af41ea9133086a23046d4401580a6011c01c8a2b0b02095474b80151da60ffc77840158c52013c762847107f63acc00a83d50d061a1421a86df27021fb46d083d71dae1a1c1d6841d0b5e39ca027c6270c56013a029c0470072189c3158d7b1ade160412a8d7f1aa2013e2f380cd023a2ba2026c6270b5628aa023c04d007216142c48eed008e3c12026c04d0b0228aa026c60b0c0e189c8a440478bce00fe00b80b68073000c7498e8b1aba16141ff8e84805b38e400186270cb618ac15880508053000c13240238c4e1682010c04d04190076313867c8037189c314862b001d000e00186270036007412c9098803b006c01f80731af5006e001802d0c4e18ac00d801d11de0084767800b00460bfc0c183e302c9008e313862b00ee0342010c0030c4e17c42d0401d803600fc0168627003a097c131859b1aa2002c03a800b0006170c16e86270c5218ac08c80ab01d6034424b83cd09b630843708b01066604a4259401d8036000c167803f003a182c30386270c5218ac2c98f011af611f41d789a31d7a01b401082ff001d008601f8d7b01e2000c0da8038803700fc3058607003601947808d7b0046085200dc003007e189c47785a71d9e35ec2558028800700fc313862b0006006c2d38d7b1e0a03c40d9802100460bac1f88e5b1d9e15bc05780f48037))) (q (ReplayFast.packedGroup 5 0x5401282b900fe00240028c9c801f00440bd815502b2001c0de800309ae006c1e483cd004e33b464e800f005605dc0388004804f00440108007003a05ec26b80271a3a00ac067876e804f00440bd84d700de009a00ac011000605ec26b848f09fe0052015c1bd1cca000a014c0110046006c00e81bd02f6135c4cd899900de265200ac1bd0002123c0b98011003a06f4001817b09ae005475c4027800606f401080070451008e008800b01760082002c00505050086008801701f605ac008801f002e00740de800302f6135c00d800b13ce27c4486817f0a520f8c47f8db6803f005c00589e8803b00446c09263007e00446c081bd0006006c00b801d003e00941c18914803f004400b8d81037a000c07d82b2803b00446c081bd002e03ca009c6350c6e00ea001c1bd0006000441b400781f60042001c0110006001c73780ba800f000400580171391000e008800101f604f400180250022000400d8b3b091e05ec26b813680070044000801b02f6135c5a98b45092e0f3473886b4800300c40008017000600341b989fe8007001c0098031002e00040018a1701c6000e00380110126000453584f300160e4400b8611006600c405e800307aa0dbc8d88f8f081246ba003c001001600c4003401b8066004200cc17b0021004e31b80568023004c00080108027004c0188086802b49440c091fc802300440de8013814e012a008c0a70169003e4cf8113197d00360058b968007000c12240058a260012003c01713c5001600281bf0016001c5dc815d17aa00ac5e340078016005c4f5800702ba001476f81bf00b601245e383c317aa2f6405c8042800f001c0058315002e002c0a1803113d5001e0028007037a050a003c031002e2932002c007002e00140188a1506fe2462003c001000b00141ba8946800b25c41c18b0a8007000c31386290c5600bc712800380060534003400380223be4009801100063a3c0028efd0c1e189c2d5800f0b42007c0068eb7003603242f38ee480270014001865b0bf1003e002800e80230564003400f800e181c31385ab04b600da002c005037e18ac31380050392002c0c640058c52189c27a86270c5233540538007001e01f42e186270c560044044800500262ada002c00700060e9c1498153029a001477a8dcb1bde11f404a84cf1d91004e003800f00f6189c314862b003604e405580eb1d6e427c1ea83db226604640508ec9026206246e58433012a0f8c07a40118006001c007807d0cb6369400980110561004e0018e8f000e189c31580131c6a0a5c541833302a6372a009c00700234cbc77c400f802e001c00186270c52196c31584ab1fe2) (q (ReplayFast.packedGroup 4 0x4f2007c01909ae14a4007806f07c624c41e68bec801f2fac00c84d7079a1c042478bf2801b006426b800d001e008c01283cd0e01003e294806f07c61f94016400d80620a4401540038012001400c8013000e000c26b800f001a005c00a852900220f3401283e3104e1b643d3803527490046294893107020f8c008801c802f006426b8001027a00a4013852907c61f92007c0030012001400980070476000400783cd06f604f4093801909ae0004294893106fa0f8c0088a7c801f00043b240098036022c01740058066000c01080048007001c0008019003e003c0048003002e00dc3c040238046123c0184039801a00ec5e88063179500460b380108007000c09940378006278a01ac00302e900ce31d80108063000c63b400d80060032017c00302b500b60018c7e8057000c63a402980062c8a013c003164100960018c7c8047000c64240218b3a004200ec003156100560018b9a801f13c40084009802e002c4f340058c9a0042001c01b000e000c002810f070600a2002c023037a000c002800907062682004c011000a008c0de800302f6135c00485290a921d1439492511b6e0f344d340098016001c5f340058042001c11d81bd000600140138025041500160108007047606f4001820b0022007401d85c9001e004c010817b09ae) (ReplayFast.packedGroup 1 0xb000a0024001800117960f3401c4001800e000c004800500260004006800f06f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38289 : (runProg 6 (evenMask 217) (s38289,get4 s38289 0) p38289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s38289 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4231 u114 114),Z6965,(R u1 Z4 1)⟩,⟨Z895,(R Z5107 u93 93),Z895,Z895⟩,⟨(R u36 Z1827 36),(R (R Z5512 u93 93) u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2940 57),Z6260,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4408 u93 93) u117 117),Z7227,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1071 u93 93) u117 117),Z5205,(R (R Z1071 u93 93) u117 117),(R (R Z1071 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),(R Z5641 u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3341,Z6500,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),Z4703,(R Z7520 u52 52),(R u65 Z415 65)⟩,⟨Z1220,(R Z5325 u27 27),Z1220,Z1220⟩,⟨(R Z2321 u61 61),(R (R Z5811 u107 107) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3647,(R Z6704 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u80 Z679 80),(R Z4982 u107 107),Z7682,(R u80 Z679 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5421 u27 27) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2646,Z6028,Z2646,Z2646⟩,⟨Z3835,Z6832,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4278 u107 107),Z7003,(R u65 Z22 65)⟩,⟨(R Z943 u27 27),Z5138,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R (R (R Z5553 u93 93) u107 107) u114 114),Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6358,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,Z4451,(R Z7273 u104 104),Z293⟩,⟨Z1114,(R (R Z5229 u93 93) u114 114),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5723 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,Z6580,Z3390,Z3390⟩⟩,⟨⟨Z473,Z4918,(R Z7566 u52 52),Z473⟩,⟨(R u121 Z1265 121),(R Z5346 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2396,(R Z5840 u114 114),Z2396,Z2396⟩,⟨Z3677,Z6741,Z3677,Z3677⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5026 u107 107),(R (R Z7725 u52 52) u104 104),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u28 Z1611 28),(R (R Z5439 u27 27) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6082 u104 104),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3882,Z6859,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4316 u27 27) u93 93),(R Z7051 u52 52),(R u1 Z39 1)⟩,⟨Z973,(R Z5162 u107 107),Z973,Z973⟩,⟨(R Z1946 u46 46),(R (R Z5577 u93 93) u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6404,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4571,Z7337,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z5756 u107 107),Z2187,Z2187⟩,⟨Z3488,Z6628,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z522 76),Z4941,Z7612,(R u76 Z522 76)⟩,⟨Z1378,Z5377,Z1378,Z1378⟩,⟨(R (R Z2453 u107 107) u127 127),Z5954,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3756,Z6772,Z3756,Z3756⟩⟩,⟨⟨(R u80 Z798 80),Z5068,(R Z7792 u52 52),(R u80 Z798 80)⟩,⟨Z1706,(R (R Z5469 u27 27) u117 117),Z1706,Z1706⟩,⟨(R (R Z2821 u114 114) u117 117),Z6142,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z4110,(R Z6877 u104 104),Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z87,(R Z4358 u27 27),(R Z7150 u52 52),Z87⟩,⟨Z1012,Z5184,Z1012,Z1012⟩,⟨(R u7 Z1981 7),(R Z5617 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6448,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4650 u114 114),Z7385,(R u7 Z338 7)⟩,⟨Z1197,(R Z5303 u117 117),Z1197,Z1197⟩,⟨Z2248,(R Z5789 u107 107),Z2248,Z2248⟩,⟨Z3545,(R Z6668 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z606,(R (R Z4960 u27 27) u114 114),Z7652,Z606⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z5398,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5994,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z6810,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5088 u27 27) u93 93),Z7827,(R u65 Z851 65)⟩,⟨(R u36 Z1771 36),(R (R Z5488 u27 27) u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2876 u127 127),Z6204,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4170,(R Z6896 u104 104),Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4239 u117 117),Z6975,(R u1 Z10 1)⟩,⟨Z907,(R (R Z5111 u93 93) u117 117),Z907,Z907⟩,⟨(R u36 Z1836 36),(R (R Z5517 u93 93) u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2950 121),Z6268,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),Z7242,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5212 u27 27),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2042 36),(R Z5647 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3355,Z6512,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),Z4904,Z7540,(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5331 u93 93) u107 107),Z1224,Z1224⟩,⟨Z2345,Z5818,Z2345,Z2345⟩,⟨Z3656,Z6713,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z689 80),(R Z4987 u117 117),(R Z7687 u52 52),(R u80 Z689 80)⟩,⟨(R u63 Z1557 63),(R (R (R Z5425 u27 27) u93 93) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2658,Z6040,Z2658,Z2658⟩,⟨Z3854,Z6836,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4290 u114 114),Z7015,(R u65 Z27 65)⟩,⟨Z950,Z5146,Z950,Z950⟩,⟨Z1908,(R (R Z5557 u93 93) u107 107),Z1908,Z1908⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6372,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z297,Z4464,Z7279,Z297⟩,⟨(R Z1123 u94 94),Z5237,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,(R Z5732 u114 114),Z2136,Z2136⟩,⟨Z3417,Z6598,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z481 76),Z4924,Z7581,(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),Z5350,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2407 63),Z5845,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3708,Z6751,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),(R Z5045 u114 114),(R Z7732 u52 52),(R u71 Z746 71)⟩,⟨Z1659,(R (R Z5455 u27 27) u107 107),Z1659,Z1659⟩,⟨(R Z2717 u100 100),(R Z6094 u52 52),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3947,Z6863,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4328 u27 27),(R Z7102 u104 104),(R u1 Z43 1)⟩,⟨(R u28 Z981 28),(R Z5168 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1956,(R Z5584 u93 93),Z1956,Z1956⟩,⟨Z3105,Z6418,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z325 71),(R Z4590 u107 107),Z7346,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5761,Z2198,Z2198⟩,⟨Z3495,Z6638,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z574 76),Z4945,Z7619,(R u76 Z574 76)⟩,⟨Z1386,(R Z5382 u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5962,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3761,Z6778,Z3761,Z3761⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5073 u27 27),(R Z7803 u104 104),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1723 36),(R (R Z5474 u27 27) u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2830 63),(R Z6152 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4124,(R Z6881 u52 52),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4371 u93 93),(R Z7168 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),Z5190,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6464,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4662,(R Z7393 u52 52),(R u71 Z361 71)⟩,⟨Z1204,Z5310,Z1204,Z1204⟩,⟨(R u36 Z2256 36),(R Z5793 u107 107),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3550,(R Z6678 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z620,(R Z4966 u93 93),(R Z7662 u104 104),Z620⟩,⟨(R u30 Z1449 30),(R Z5403 u114 114),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6004,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3808,Z6814,Z3808,Z3808⟩⟩,⟨⟨Z859,(R (R Z5093 u27 27) u107 107),(R Z7838 u52 52),Z859⟩,⟨Z1791,(R Z5492 u27 27),Z1791,Z1791⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6212,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4176 u117 117),Z6900,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4258 u93 93),Z6979,(R u1 Z14 1)⟩,⟨(R Z914 u114 114),Z5117,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,(R Z5537 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6278,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,(R Z4434 u107 107),Z7259,Z247⟩,⟨Z1079,(R (R Z5218 u27 27) u117 117),Z1079,Z1079⟩,⟨(R u36 Z2048 36),Z5710,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3375,Z6524,Z3375,Z3375⟩⟩,⟨⟨Z440,Z4908,Z7553,Z440⟩,⟨Z1229,(R Z5335 u93 93),Z1229,Z1229⟩,⟨(R u126 Z2380 126),(R (R Z5824 u114 114) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3665,Z6720,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),Z5007,Z7708,(R u7 Z716 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5429 u27 27) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2662,Z6052,Z2662,Z2662⟩,⟨Z3861,Z6849,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4295,Z7024,(R u65 Z31 65)⟩,⟨Z964,(R Z5153 u117 117),Z964,Z964⟩,⟨(R Z1922 u117 117),(R (R Z5562 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3020 57),(R Z6382 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4535,Z7287,(R u7 Z308 7)⟩,⟨(R Z1128 u94 94),Z5242,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5741 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,Z6606,Z3427,Z3427⟩⟩,⟨⟨Z491,Z4930,Z7585,Z491⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5366,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u63 Z2418 63),(R Z5854 u114 114),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3716,Z6757,Z3716,Z3716⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5054,Z7772,(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5460 u27 27) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z6104,Z2738,Z2738⟩,⟨Z4059,(R Z6867 u52 52),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4340 u27 27),(R Z7116 u52 52),(R u65 Z64 65)⟩,⟨Z997,Z5173,Z997,Z997⟩,⟨Z1969,Z5606,Z1969,Z1969⟩,⟨(R Z3121 u92 92),Z6428,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),Z7364,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5286 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z5770 u117 117),Z2210,Z2210⟩,⟨Z3503,(R Z6648 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z581 76),Z4949,(R Z7624 u104 104),(R u76 Z581 76)⟩,⟨(R Z1391 u92 92),(R (R Z5386 u107 107) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5974,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3776,Z6799,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z814 1),Z5078,(R Z7809 u104 104),(R u1 Z814 1)⟩,⟨Z1743,(R (R Z5478 u27 27) u107 107),Z1743,Z1743⟩,⟨(R u63 Z2839 63),Z6172,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4140,Z6887,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4387 u93 93) u107 107),Z7182,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨(R u7 Z1996 7),Z5627,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z4682 u114 114),Z7498,(R u71 Z366 71)⟩,⟨Z1208,(R Z5317 u27 27),Z1208,Z1208⟩,⟨(R u76 Z2284 76),(R (R Z5798 u107 107) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3585,(R Z6686 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z625,(R Z4971 u93 93),(R Z7668 u104 104),Z625⟩,⟨Z1464,(R Z5408 u117 117),Z1464,Z1464⟩,⟨(R Z2634 u52 52),(R Z6012 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3824,Z6818,Z3824,Z3824⟩⟩,⟨⟨Z877,(R Z5097 u27 27),(R (R Z7846 u52 52) u104 104),Z877⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5499 u27 27) u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2911,Z6224,Z2911,Z2911⟩,⟨Z4191,Z6920,Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4263,(R Z6987 u104 104),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),(R Z5121 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1888,(R (R Z5545 u93 93) u114 114),Z1888,Z1888⟩,⟨(R u121 Z2958 121),Z6292,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,Z4443,(R Z7267 u104 104),Z270⟩,⟨Z1103,(R Z5224 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5717 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z6532,Z3384,Z3384⟩⟩,⟨⟨(R Z464 u12 12),Z4913,(R Z7557 u104 104),(R Z464 u12 12)⟩,⟨Z1233,Z5341,Z1233,Z1233⟩,⟨(R u126 Z2388 126),(R Z5832 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3671,(R Z6726 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z723 7),Z5016,(R Z7718 u104 104),(R u7 Z723 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5435 u27 27),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2697,Z6070,Z2697,Z2697⟩,⟨Z3868,Z6855,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z35,Z4306,(R Z7032 u52 52),Z35⟩,⟨Z969,(R Z5158 u107 107),Z969,Z969⟩,⟨Z1928,(R Z5570 u93 93),Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R Z6394 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4546,Z7316,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z5750,Z2180,Z2180⟩,⟨Z3443,Z6616,Z3443,Z3443⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4935,Z7605,(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5371,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2449 u107 107),(R Z5863 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3733,Z6763,Z3733,Z3733⟩⟩,⟨⟨(R u80 Z794 80),Z5063,(R Z7782 u104 104),(R u80 Z794 80)⟩,⟨(R u65 Z1700 65),(R Z5465 u27 27),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6124,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4071,Z6873,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4350 u27 27),Z7139,(R u65 Z68 65)⟩,⟨Z1003,(R Z5178 u114 114),Z1003,Z1003⟩,⟨(R Z1974 u104 104),Z5612,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3198 126),Z6440,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4623,Z7373,(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5298 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,(R Z5777 u114 114),Z2243,Z2243⟩,⟨Z3519,(R Z6656 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4956 u27 27),(R Z7630 u52 52),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 Z1407 28),(R Z5391 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2518 57),Z5982,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,Z6803,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z843 65),Z5083,(R Z7817 u52 52),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5483 u27 27),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6188,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4156 u107 107),Z6892,(R Z4156 u107 107),(R Z4156 u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4400 u93 93) u114 114),Z7209,(R Z162 u12 12)⟩,⟨Z1044,Z5201,Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5634 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z6480,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R Z4695 u117 117),(R Z7510 u52 52),(R u1 Z392 1)⟩,⟨Z1213,(R (R Z5321 u27 27) u114 114),Z1213,Z1213⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5805 u107 107) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,(R Z6694 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4975 u93 93) u117 117),Z7675,(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5413 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2640,Z6020,Z2640,Z2640⟩,⟨Z3829,(R Z6824 u104 104),Z3829,Z3829⟩⟩,⟨⟨Z885,(R Z5102 u93 93),(R Z7851 u52 52),Z885⟩,⟨(R u36 Z1820 36),(R (R Z5504 u27 27) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6240,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4203,Z6931,Z4203,Z4203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4232 u114 114),Z6967,(R u1 Z5 1)⟩,⟨Z901,(R Z5108 u93 93),Z901,Z901⟩,⟨(R u36 Z1829 36),(R Z5513 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u57 Z2945 57),Z6262,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4411 u93 93),Z7232,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),Z5206,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2033,(R Z5643 u117 117),Z2033,Z2033⟩,⟨Z3351,Z6502,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4709 u117 117),Z7531,(R u65 Z418 65)⟩,⟨Z1221,(R Z5327 u93 93),Z1221,Z1221⟩,⟨Z2323,(R (R Z5812 u107 107) u117 117),Z2323,Z2323⟩,⟨Z3651,Z6708,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z680 80),Z4984,(R Z7683 u52 52),(R u80 Z680 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5422 u27 27) u93 93) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2647,Z6030,Z2647,Z2647⟩,⟨Z3837,Z6833,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4282,Z7010,(R u65 Z23 65)⟩,⟨Z945,(R Z5139 u107 107),Z945,Z945⟩,⟨Z1898,(R (R Z5554 u93 93) u107 107),Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z6360,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4455 u117 117),Z7274,Z294⟩,⟨Z1115,(R Z5230 u93 93),Z1115,Z1115⟩,⟨(R u121 Z2126 121),Z5725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R Z6584 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z478 76),Z4921,Z7572,(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),Z5347,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,(R Z5841 u114 114),Z2401,Z2401⟩,⟨Z3689,Z6742,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5027 u107 107),Z7727,(R u80 (R u71 Z740 71) 80)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R Z5440 u27 27),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R Z2714 u114 114),(R Z6084 u104 104),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3883,Z6860,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4318 u27 27),Z7062,(R u1 Z40 1)⟩,⟨(R u28 Z975 28),(R Z5163 u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5578 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3071,Z6406,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),Z4578,(R Z7338 u104 104),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5268 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R (R Z5757 u107 107) u117 117),Z2188,Z2188⟩,⟨Z3489,Z6632,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z525 76),Z4942,(R Z7613 u104 104),(R u76 Z525 76)⟩,⟨Z1379,(R Z5378 u117 117),Z1379,Z1379⟩,⟨Z2454,Z5956,Z2454,Z2454⟩,⟨Z3758,Z6773,Z3758,Z3758⟩⟩,⟨⟨(R u80 Z800 80),(R Z5069 u117 117),(R Z7798 u104 104),(R u80 Z800 80)⟩,⟨Z1712,(R Z5470 u27 27),Z1712,Z1712⟩,⟨Z2825,Z6146,Z2825,Z2825⟩,⟨Z4114,Z6878,Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z88,(R Z4360 u27 27),(R Z7158 u104 104),Z88⟩,⟨Z1015,Z5185,Z1015,Z1015⟩,⟨(R u7 Z1984 7),(R Z5618 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z3231 63),Z6452,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4651 u114 114),(R Z7386 u52 52),(R u7 Z340 7)⟩,⟨Z1198,Z5304,Z1198,Z1198⟩,⟨(R u36 Z2250 36),(R (R Z5790 u107 107) u114 114),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3546,Z6672,Z3546,Z3546⟩⟩,⟨⟨Z609,(R Z4961 u27 27),Z7654,Z609⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5399 u117 117),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5996,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3803,Z6811,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z853 65),(R Z5089 u27 27),(R Z7828 u52 52),(R u65 Z853 65)⟩,⟨(R u36 Z1773 36),(R Z5489 u27 27),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6206,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4171,Z6897,Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4240 u117 117),Z6976,(R u1 Z11 1)⟩,⟨Z911,(R Z5112 u93 93),Z911,Z911⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5518 u93 93),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2951 121),Z6270,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4427,Z7244,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5213 u27 27) u107 107),Z1076,Z1076⟩,⟨(R u36 Z2043 36),(R Z5648 u117 117),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3357,(R Z6514 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),Z4905,Z7542,(R u65 Z430 65)⟩,⟨Z1226,(R Z5332 u93 93),Z1226,Z1226⟩,⟨Z2346,(R Z5819 u117 117),Z2346,Z2346⟩,⟨Z3658,Z6714,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z693 80),Z4988,Z7699,(R u80 Z693 80)⟩,⟨(R u63 Z1569 63),(R (R Z5426 u27 27) u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2659,Z6046,Z2659,Z2659⟩,⟨Z3858,(R Z6837 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4291 u114 114),Z7016,(R u65 Z28 65)⟩,⟨Z952,(R Z5148 u107 107),Z952,Z952⟩,⟨Z1919,(R Z5559 u93 93),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6374,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4524,(R Z7281 u52 52),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z5238 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨Z3422,Z6600,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z482 76),Z4926,Z7582,(R u76 Z482 76)⟩,⟨Z1288,Z5363,Z1288,Z1288⟩,⟨(R u63 Z2413 63),(R Z5847 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3710,Z6752,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z748 71),(R Z5047 u117 117),Z7769,(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5456 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6096 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4050,(R Z6864 u104 104),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4330 u27 27),Z7104,(R u1 Z44 1)⟩,⟨Z982,Z5169,Z982,Z982⟩,⟨Z1957,Z5598,Z1957,Z1957⟩,⟨(R Z3118 u128 128),Z6422,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4594 u107 107),Z7347,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5278 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,Z5765,Z2200,Z2200⟩,⟨Z3498,Z6642,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z576 76),(R Z4946 u114 114),(R Z7621 u52 52),(R u76 Z576 76)⟩,⟨(R Z1388 u92 92),(R Z5383 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5964,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3762,Z6793,Z3762,Z3762⟩⟩,⟨⟨(R u80 Z804 80),(R Z5074 u93 93),Z7804,(R u80 Z804 80)⟩,⟨(R u36 Z1724 36),(R (R (R Z5475 u27 27) u107 107) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2831,Z6154,Z2831,Z2831⟩,⟨Z4128,(R Z6883 u52 52),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4379 u93 93),(R Z7172 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5193 u27 27),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),(R Z5622 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z6466,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4666,Z7490,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1205,(R (R Z5313 u27 27) u93 93),Z1205,Z1205⟩,⟨(R u36 Z2259 36),(R Z5794 u107 107),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3581,(R Z6680 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z621,(R Z4968 u93 93),Z7663,Z621⟩,⟨(R u30 Z1450 30),(R (R Z5404 u114 114) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2613,Z6006,Z2613,Z2613⟩,⟨Z3818,Z6815,Z3818,Z3818⟩⟩,⟨⟨Z864,(R Z5094 u27 27),(R Z7840 u52 52),Z864⟩,⟨Z1803,(R (R Z5494 u27 27) u114 114),Z1803,Z1803⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6214 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4177,Z6905,Z4177,Z4177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4259 u93 93),(R Z6980 u52 52),(R u1 Z15 1)⟩,⟨(R Z915 u114 114),(R Z5118 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1876,(R Z5540 u93 93),Z1876,Z1876⟩,⟨(R u121 Z2955 121),Z6280,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R Z4435 u107 107),Z7262,Z267⟩,⟨Z1082,(R Z5219 u27 27),Z1082,Z1082⟩,⟨Z2054,Z5712,Z2054,Z2054⟩,⟨Z3378,(R Z6526 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z459,Z4910,Z7554,Z459⟩,⟨Z1230,(R (R Z5336 u93 93) u117 117),Z1230,Z1230⟩,⟨(R u126 Z2382 126),(R Z5826 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3666,Z6723,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),Z5010,Z7712,(R u7 Z719 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5432 u27 27),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2663,Z6056,Z2663,Z2663⟩,⟨Z3862,Z6850,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4299 u117 117),Z7026,(R u65 Z32 65)⟩,⟨Z966,Z5154,Z966,Z966⟩,⟨(R Z1923 u117 117),(R Z5563 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3021 57),(R Z6384 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4539 u117 117),(R Z7288 u52 52),(R u7 Z309 7)⟩,⟨Z1129,(R Z5243 u117 117),Z1129,Z1129⟩,⟨(R Z2160 u58 58),Z5744,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,(R Z6610 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z4931 u114 114),(R Z7586 u52 52),Z493⟩,⟨(R u28 Z1302 28),(R Z5367 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2420 63),(R Z5855 u114 114),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3718,Z6758,Z3718,Z3718⟩⟩,⟨⟨(R u80 Z787 80),Z5057,(R Z7774 u52 52),(R u80 Z787 80)⟩,⟨(R u65 Z1694 65),(R Z5461 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6108,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4062 u27 27),Z6868,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4342 u27 27),Z7122,(R u65 Z65 65)⟩,⟨Z999,(R Z5174 u117 117),Z999,Z999⟩,⟨(R Z1971 u104 104),(R Z5608 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z6430 u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4610 u107 107),(R Z7365 u104 104),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5288 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z5771,Z2212,Z2212⟩,⟨Z3505,Z6650,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4950,(R (R Z7625 u52 52) u104 104),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1392 u92 92),(R Z5387 u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2507,Z5976,Z2507,Z2507⟩,⟨Z3778,Z6800,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R Z5079 u107 107),(R (R Z7810 u52 52) u104 104),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5479 u27 27) u107 107),Z1756,Z1756⟩,⟨Z2848,Z6178,Z2848,Z2848⟩,⟨Z4150,Z6888,Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4391 u93 93),Z7185,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5198,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5628 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R Z6474 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4683 u114 114),(R Z7499 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1209,(R (R Z5318 u27 27) u107 107),Z1209,Z1209⟩,⟨(R u76 Z2287 76),(R Z5799 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3586,(R Z6688 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R Z646 u93 93),(R Z4972 u93 93),Z7669,(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5409,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2635 u52 52),Z6014,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3826,Z6821,Z3826,Z3826⟩⟩,⟨⟨Z879,(R (R Z5098 u27 27) u117 117),(R Z7847 u104 104),Z879⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5500 u27 27),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2917,(R Z6226 u52 52),Z2917,Z2917⟩,⟨Z4192,Z6923,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4264,Z6988,(R u65 Z19 65)⟩,⟨Z940,Z5122,Z940,Z940⟩,⟨Z1893,(R Z5548 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6350,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R Z4446 u114 114),Z7268,Z289⟩,⟨Z1105,(R Z5225 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5718 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,Z6572,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z467 76),Z4914,(R (R Z7559 u52 52) u104 104),(R u76 Z467 76)⟩,⟨Z1234,Z5342,Z1234,Z1234⟩,⟨(R u126 Z2391 126),(R Z5833 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3672,Z6730,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z725 7),Z5018,Z7720,(R u7 Z725 7)⟩,⟨Z1606,(R Z5436 u27 27),Z1606,Z1606⟩,⟨Z2699,Z6074,Z2699,Z2699⟩,⟨Z3875,Z6856,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4307,(R Z7036 u52 52),(R u1 Z36 1)⟩,⟨Z970,(R (R Z5159 u107 107) u114 114),Z970,Z970⟩,⟨Z1931,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R Z6396 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4554 u107 107),Z7321,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5259 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R Z5753 u107 107),Z2183,Z2183⟩,⟨Z3445,Z6620,Z3445,Z3445⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4937 u27 27),Z7606,(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5373 u107 107),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5864 u117 117),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3735,Z6766,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5064 u107 107),(R Z7785 u52 52),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1701 65),(R Z5466 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),Z6128,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4086 u107 107),(R Z6874 u104 104),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4352 u27 27),Z7145,(R u65 Z69 65)⟩,⟨Z1006,(R Z5180 u114 114),Z1006,Z1006⟩,⟨Z1975,(R Z5613 u117 117),Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R Z6442 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,Z4631,(R Z7375 u52 52),Z334⟩,⟨(R u71 Z1175 71),(R (R Z5299 u114 114) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2244 36),(R Z5783 u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3521,Z6662,Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4957 u27 27) u107 107),Z7637,(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1409 28),(R Z5393 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2547 121),Z5984,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3786,(R Z6804 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z845 65),(R Z5084 u117 117),(R Z7823 u104 104),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5484 u27 27) u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6192,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4162,Z6893,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4403 u93 93),Z7220,(R u76 Z181 76)⟩,⟨Z1046,(R Z5202 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z5636,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z6484,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),Z4698,Z7516,(R u1 Z398 1)⟩,⟨Z1215,(R Z5322 u27 27),Z1215,Z1215⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5807 u107 107) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,(R Z6696 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z651 u93 93),(R Z4976 u93 93),(R Z7676 u52 52),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5415,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2642,(R Z6022 u52 52),Z2642,Z2642⟩,⟨Z3830,(R Z6827 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z888,(R Z5104 u93 93),(R Z7852 u52 52),Z888⟩,⟨(R u36 Z1822 36),(R Z5506 u27 27),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6244,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,⟨(R Z4220 u107 107),Z6955,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4235,Z6973,(R u1 Z6 1)⟩,⟨Z902,(R (R Z5109 u93 93) u114 114),Z902,Z902⟩,⟨(R u36 Z1831 36),(R Z5514 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6264,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u93 93),Z7234,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5208 u27 27) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2035 36),Z5644,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3352,Z6506,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R Z4711 u117 117),Z7533,(R u65 Z424 65)⟩,⟨Z1222,(R Z5329 u93 93),Z1222,Z1222⟩,⟨Z2342,(R Z5814 u107 107),Z2342,Z2342⟩,⟨Z3653,(R Z6710 u52 52),Z3653,Z3653⟩⟩,⟨⟨Z683,(R Z4985 u114 114),(R Z7685 u52 52),Z683⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5423 u27 27) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2649,Z6032,Z2649,Z2649⟩,⟨Z3839,(R Z6834 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4283,(R Z7011 u104 104),(R u65 Z25 65)⟩,⟨Z947,(R Z5142 u114 114),Z947,Z947⟩,⟨Z1899,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6368,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,Z4458,Z7275,Z295⟩,⟨Z1118,(R (R Z5231 u93 93) u117 117),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z5729,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z6592,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z479 76),(R Z4922 u27 27),(R Z7576 u52 52),(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),(R Z5348 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2402,(R Z5843 u117 117),Z2402,Z2402⟩,⟨Z3696,(R Z6743 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),Z5040,(R Z7728 u52 52),(R u71 Z742 71)⟩,⟨(R u80 Z1640 80),(R Z5441 u27 27),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6086,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3884,(R Z6861 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4319 u27 27),Z7091,(R u1 Z41 1)⟩,⟨Z976,(R Z5166 u114 114),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5581 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u28 Z3081 28),Z6408,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,Z7339,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z5758 u107 107),Z2194,Z2194⟩,⟨Z3491,(R Z6634 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z545 u107 107),(R Z4943 u107 107),Z7614,(R Z545 u107 107)⟩,⟨Z1384,Z5379,Z1384,Z1384⟩,⟨Z2459,Z5958,Z2459,Z2459⟩,⟨Z3759,(R Z6774 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5070,Z7799,(R u80 (R u76 Z801 76) 80)⟩,⟨Z1717,(R Z5471 u27 27),Z1717,Z1717⟩,⟨Z2826,Z6148,Z2826,Z2826⟩,⟨Z4121,(R Z6879 u52 52),Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4362 u27 27),Z7159,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5187 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5619 u107 107) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6460,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4654,(R (R Z7390 u52 52) u104 104),(R u7 Z341 7)⟩,⟨Z1200,(R Z5307 u117 117),Z1200,Z1200⟩,⟨(R u36 Z2253 36),(R Z5791 u107 107),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3547,(R Z6674 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z611,(R (R Z4962 u27 27) u117 117),Z7659,Z611⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5400,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2583 u52 52) u54 54),Z5998,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3805,Z6812,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z854 65),(R Z5091 u27 27),(R Z7830 u52 52),(R u65 Z854 65)⟩,⟨Z1777,(R (R Z5490 u27 27) u117 117),Z1777,Z1777⟩,⟨Z2878,Z6208,Z2878,Z2878⟩,⟨Z4172,Z6898,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4254 u27 27),(R Z6977 u104 104),(R u1 Z12 1)⟩,⟨(R Z912 u114 114),(R Z5113 u93 93),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5519 u93 93),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2952 121),Z6272,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4430,(R Z7246 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5216 u27 27) u114 114),Z1077,Z1077⟩,⟨Z2044,Z5650,Z2044,Z2044⟩,⟨Z3372,(R Z6516 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4906 u27 27),Z7546,(R u65 Z431 65)⟩,⟨Z1227,(R Z5333 u93 93),Z1227,Z1227⟩,⟨Z2347,Z5820,Z2347,Z2347⟩,⟨Z3661,Z6715,Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),Z4989,Z7706,(R Z703 u94 94)⟩,⟨(R Z1574 u27 27),(R (R (R Z5427 u27 27) u93 93) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2660,Z6048,Z2660,Z2660⟩,⟨Z3859,Z6838,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4292 u114 114),(R Z7017 u104 104),(R u65 Z29 65)⟩,⟨Z958,Z5150,Z958,Z958⟩,⟨(R Z1920 u117 117),(R (R Z5560 u93 93) u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3018,Z6376,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4528,(R Z7284 u104 104),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),Z5240,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,(R Z5738 u114 114),Z2151,Z2151⟩,⟨Z3424,Z6602,Z3424,Z3424⟩⟩,⟨⟨Z484,Z4927,(R Z7583 u104 104),Z484⟩,⟨(R u28 Z1290 28),(R Z5364 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2415 63),(R Z5848 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3712,Z6753,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z749 71),Z5048,Z7770,(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z5458 u27 27) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2731,Z6098,Z2731,Z2731⟩,⟨Z4056,Z6865,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4334 u27 27) u107 107),Z7107,(R u65 Z62 65)⟩,⟨(R u28 Z984 28),Z5170,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1959,(R Z5599 u107 107),Z1959,Z1959⟩,⟨(R (R Z3119 u92 92) u128 128),Z6424,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4595 u107 107),(R Z7348 u104 104),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z5279 u107 107) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R Z5768 u114 114),Z2202,Z2202⟩,⟨Z3500,Z6644,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4947,Z7622,(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1389 u92 92),(R (R Z5384 u107 107) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5966,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3763,Z6795,Z3763,Z3763⟩⟩,⟨⟨(R u80 Z808 80),Z5075,(R Z7806 u52 52),(R u80 Z808 80)⟩,⟨(R u36 Z1726 36),(R (R Z5476 u27 27) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2833 63),Z6160,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4130 u27 27),Z6884,(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4383 u93 93),Z7177,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5194 u93 93),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),(R Z5623 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z6468,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),Z4667,Z7495,(R u71 Z363 71)⟩,⟨Z1206,(R Z5314 u27 27),Z1206,Z1206⟩,⟨Z2280,(R (R Z5796 u107 107) u114 114),Z2280,Z2280⟩,⟨Z3582,(R (R Z6682 u52 52) u104 104),Z3582,Z3582⟩⟩,⟨⟨Z623,(R Z4969 u93 93),(R Z7665 u52 52),Z623⟩,⟨(R u30 Z1455 30),(R Z5405 u114 114),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2625,Z6008,Z2625,Z2625⟩,⟨Z3821,(R Z6816 u52 52),Z3821,Z3821⟩⟩,⟨⟨Z873,(R Z5095 u27 27),(R Z7842 u52 52),Z873⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5496 u27 27) u114 114),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6216 u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z4178,Z6911,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4260 u93 93),Z6981,(R u1 Z16 1)⟩,⟨(R Z916 u114 114),Z5119,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1879,(R (R Z5542 u93 93) u107 107),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,Z4439,Z7265,Z268⟩,⟨(R u30 Z1087 30),(R Z5220 u27 27),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2083,Z5714,Z2083,Z2083⟩,⟨Z3380,(R Z6528 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R Z461 u12 12),Z4911,(R Z7555 u52 52),(R Z461 u12 12)⟩,⟨Z1231,(R Z5337 u93 93),Z1231,Z1231⟩,⟨(R u126 Z2384 126),(R Z5828 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3668,Z6724,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R Z5012 u107 107),(R Z7713 u104 104),(R u7 Z720 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5433 u27 27),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2664,Z6060,Z2664,Z2664⟩,⟨Z3863,(R Z6851 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4302,(R Z7027 u104 104),(R u65 Z33 65)⟩,⟨Z967,Z5155,Z967,Z967⟩,⟨Z1924,(R Z5564 u93 93),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6386,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z311 7),Z4543,(R Z7290 u52 52),(R u7 Z311 7)⟩,⟨(R u7 Z1132 7),Z5244,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5745,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3430,(R Z6612 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4932,Z7597,(R (R Z514 u12 12) u27 27)⟩,⟨(R u30 Z1305 30),Z5368,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2429,(R (R Z5858 u114 114) u117 117),Z2429,Z2429⟩,⟨Z3719,(R Z6759 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5059 u93 93),Z7776,(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5462 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6114,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4067 u93 93),(R Z6869 u104 104),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4346 u27 27) u114 114),(R Z7126 u52 52),(R u65 Z66 65)⟩,⟨Z1000,Z5175,Z1000,Z1000⟩,⟨(R Z1972 u104 104),Z5610,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6432 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4614 u107 107),Z7367,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2214,Z5772,Z2214,Z2214⟩,⟨Z3506,Z6652,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4952 u27 27) u93 93),Z7627,(R u80 (R u76 Z585 76) 80)⟩,⟨Z1393,(R Z5388 u107 107),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z5978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R Z6801 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),Z5081,Z7812,(R u1 Z823 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5481 u27 27),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2857,Z6180,Z2857,Z2857⟩,⟨Z4152,Z6889,Z4152,Z4152⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u93 93),(R Z7186 u52 52),Z141⟩,⟨Z1038,(R Z5199 u107 107),Z1038,Z1038⟩,⟨(R u71 Z2016 71),(R Z5632 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,(R Z6476 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z387,(R Z4688 u114 114),Z7506,Z387⟩,⟨Z1210,(R Z5319 u27 27),Z1210,Z1210⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5800 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3608,Z6690,Z3608,Z3608⟩⟩,⟨⟨Z647,(R (R Z4973 u93 93) u114 114),(R Z7673 u104 104),Z647⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5410,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2637 u52 52),Z6016,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3827,Z6822,Z3827,Z3827⟩⟩,⟨⟨Z882,(R Z5099 u27 27),(R (R Z7848 u52 52) u104 104),Z882⟩,⟨(R Z1817 u107 107),(R Z5501 u27 27),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z6228 u52 52),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,⟨(R Z4199 u93 93),Z6926,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4271,(R Z6990 u52 52),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z5123 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1894,(R Z5549 u93 93),Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z6352,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R Z4448 u114 114),(R Z7270 u52 52),Z290⟩,⟨Z1106,(R (R Z5226 u93 93) u107 107),Z1106,Z1106⟩,⟨(R u121 Z2115 121),(R (R Z5719 u107 107) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,Z6574,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z469 76),(R Z4915 u114 114),(R Z7562 u52 52),(R u76 Z469 76)⟩,⟨Z1235,(R Z5343 u107 107),Z1235,Z1235⟩,⟨(R u126 Z2393 126),(R Z5838 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3674,Z6735,Z3674,Z3674⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5022 u107 107),Z7722,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u30 (R u28 Z1607 28) 30),(R (R Z5437 u27 27) u114 114),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2701,Z6076,Z2701,Z2701⟩,⟨Z3880,Z6857,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,Z7046,(R u1 Z37 1)⟩,⟨Z971,(R Z5160 u107 107),Z971,Z971⟩,⟨Z1937,(R (R Z5574 u93 93) u114 114),Z1937,Z1937⟩,⟨(R u121 Z3048 121),Z6398,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4555 u107 107),Z7326,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5262 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R Z5754 u107 107),Z2185,Z2185⟩,⟨Z3446,(R Z6622 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R Z519 u27 27),(R Z4938 u93 93),(R Z7607 u104 104),(R Z519 u27 27)⟩,⟨(R Z1339 u94 94),Z5375,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2451 u127 127),Z5866,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3737,Z6767,Z3737,Z3737⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5065,(R (R Z7789 u52 52) u104 104),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5467 u27 27) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),Z6136,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4094,(R Z6875 u104 104),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4354 u27 27) u117 117),(R Z7147 u104 104),(R u65 Z70 65)⟩,⟨Z1008,(R Z5181 u114 114),Z1008,Z1008⟩,⟨(R Z1976 u104 104),Z5614,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3205 126),(R Z6444 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4633 u117 117),Z7377,(R u7 Z335 7)⟩,⟨Z1182,(R Z5300 u114 114),Z1182,Z1182⟩,⟨Z2245,(R Z5784 u117 117),Z2245,Z2245⟩,⟨Z3522,Z6664,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4958 u27 27),Z7639,Z599⟩,⟨(R u28 Z1412 28),Z5395,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u121 Z2548 121),Z5986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,Z6806,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z847 65),Z5085,(R Z7824 u104 104),(R u65 Z847 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5485 u27 27),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2874 u117 117),Z6200,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4166 u114 114),Z6894,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4405 u93 93) u117 117),Z7221,(R u76 Z184 76)⟩,⟨Z1047,Z5203,Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R Z5638 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R Z6488 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z404 1),Z4699,Z7518,(R u1 Z404 1)⟩,⟨Z1217,(R (R Z5323 u27 27) u117 117),Z1217,Z1217⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5808 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3644,Z6698,Z3644,Z3644⟩⟩,⟨⟨Z652,(R Z4977 u93 93),Z7677,Z652⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5418 u27 27) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2644,(R Z6024 u52 52),Z2644,Z2644⟩,⟨Z3831,Z6828,Z3831,Z3831⟩⟩,⟨⟨Z891,(R Z5105 u93 93),Z891,Z891⟩,⟨(R u36 Z1823 36),(R Z5510 u93 93),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6248,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,⟨Z4221,(R Z6957 u52 52),Z4221,Z4221⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4236,Z6974,(R u1 Z7 1)⟩,⟨Z904,(R Z5110 u93 93),Z904,Z904⟩,⟨(R u36 Z1833 36),(R (R Z5515 u93 93) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2949 121),Z6266,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),Z7241,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5209 u27 27),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2041 36),Z5645,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3353,Z6508,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),Z4722,Z7539,(R u65 Z427 65)⟩,⟨Z1223,(R Z5330 u93 93),Z1223,Z1223⟩,⟨Z2344,(R Z5817 u114 114),Z2344,Z2344⟩,⟨Z3654,(R Z6712 u52 52),Z3654,Z3654⟩⟩,⟨⟨Z687,Z4986,Z7686,Z687⟩,⟨Z1553,(R (R Z5424 u27 27) u93 93),Z1553,Z1553⟩,⟨Z2655,Z6036,Z2655,Z2655⟩,⟨Z3840,Z6835,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4286,Z7012,(R u65 Z26 65)⟩,⟨Z948,Z5145,Z948,Z948⟩,⟨Z1902,(R (R Z5556 u93 93) u107 107),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6370,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4459,(R Z7278 u104 104),Z296⟩,⟨Z1121,(R Z5233 u93 93),Z1121,Z1121⟩,⟨(R Z2131 u107 107),Z5730,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3415,(R Z6596 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z480 76),(R Z4923 u93 93),Z7580,(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),Z5349,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2404 63),Z5844,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3707,Z6747,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),(R Z5044 u114 114),(R Z7730 u52 52),(R u71 Z745 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5454 u27 27),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6092,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3885,Z6862,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4320 u27 27),Z7101,(R u1 Z42 1)⟩,⟨(R u28 Z978 28),Z5167,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5582 u93 93) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6416,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4583,(R Z7341 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5271 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R Z5759 u107 107),Z2196,Z2196⟩,⟨Z3493,(R Z6636 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4944,(R Z7618 u104 104),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨(R (R Z2475 u46 46) u64 64),Z5960,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3760,(R Z6777 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5071,(R Z7801 u52 52),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1720,(R (R Z5473 u27 27) u107 107),Z1720,Z1720⟩,⟨(R u63 Z2827 63),(R Z6150 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4123,Z6880,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4363 u27 27),(R (R Z7165 u52 52) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5188 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),(R Z5620 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6462,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4655,Z7392,(R u7 Z344 7)⟩,⟨Z1203,(R Z5308 u117 117),Z1203,Z1203⟩,⟨Z2254,(R (R Z5792 u107 107) u117 117),Z2254,Z2254⟩,⟨Z3548,(R Z6676 u104 104),Z3548,Z3548⟩⟩,⟨⟨Z615,(R Z4964 u27 27),Z7661,Z615⟩,⟨(R u30 Z1448 30),Z5401,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6002,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3806,(R Z6813 u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z856 65),(R Z5092 u27 27),(R Z7834 u104 104),(R u65 Z856 65)⟩,⟨Z1782,(R Z5491 u27 27),Z1782,Z1782⟩,⟨Z2888,Z6210,Z2888,Z2888⟩,⟨(R Z4174 u117 117),(R Z6899 u52 52),(R Z4174 u117 117),(R Z4174 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4255 u27 27),Z6978,(R u1 Z13 1)⟩,⟨(R Z913 u114 114),Z5116,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5534 u93 93),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2953 121),(R Z6276 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4431,Z7247,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5217 u27 27),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2047 36),(R Z5708 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3373,Z6518,Z3373,Z3373⟩⟩,⟨⟨Z436,(R Z4907 u93 93),(R Z7552 u104 104),Z436⟩,⟨Z1228,(R (R Z5334 u93 93) u114 114),Z1228,Z1228⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3663,Z6718,Z3663,Z3663⟩⟩,⟨⟨Z705,Z5004,(R Z7707 u104 104),Z705⟩,⟨Z1584,(R (R Z5428 u27 27) u93 93),Z1584,Z1584⟩,⟨Z2661,Z6050,Z2661,Z2661⟩,⟨Z3860,Z6848,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4294,Z7018,(R u65 Z30 65)⟩,⟨Z961,(R Z5151 u114 114),Z961,Z961⟩,⟨(R Z1921 u117 117),(R Z5561 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6380,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4531 u114 114),(R (R Z7285 u52 52) u104 104),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z5241 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5740 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z6604,Z3425,Z3425⟩⟩,⟨⟨Z485,(R Z4928 u107 107),Z7584,Z485⟩,⟨(R u30 (R u28 Z1299 28) 30),Z5365,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u63 Z2417 63),Z5850,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3713,Z6756,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z751 71),(R Z5052 u117 117),(R Z7771 u104 104),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5459 u27 27),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z6100,Z2735,Z2735⟩,⟨Z4058,Z6866,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4338 u27 27),Z7112,(R u65 Z63 65)⟩,⟨(R u28 Z987 28),(R Z5172 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1968,(R Z5602 u114 114),Z1968,Z1968⟩,⟨(R (R Z3120 u92 92) u128 128),Z6426,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),Z7350,(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5283 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5769,Z2207,Z2207⟩,⟨Z3501,(R Z6646 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4948 u117 117),(R Z7623 u104 104),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1390 u92 92),(R Z5385 u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u80 Z2487 80),Z5968,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3775,Z6798,Z3775,Z3775⟩⟩,⟨⟨Z811,Z5077,(R Z7808 u104 104),Z811⟩,⟨Z1729,(R (R (R Z5477 u27 27) u107 107) u117 117),Z1729,Z1729⟩,⟨(R u63 Z2836 63),Z6168,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4131 u27 27),Z6885,(R Z4131 u27 27),(R Z4131 u27 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4386 u93 93) u107 107),Z7179,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5195,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5626 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z6470,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4675 u114 114),(R Z7496 u104 104),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1207,(R Z5316 u27 27),Z1207,Z1207⟩,⟨(R u76 Z2281 76),(R Z5797 u107 107),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3583,(R (R Z6684 u52 52) u104 104),Z3583,Z3583⟩⟩,⟨⟨Z624,(R (R Z4970 u93 93) u107 107),Z7667,Z624⟩,⟨Z1461,(R Z5406 u114 114),Z1461,Z1461⟩,⟨Z2632,(R Z6010 u104 104),Z2632,Z2632⟩,⟨Z3823,Z6817,Z3823,Z3823⟩⟩,⟨⟨Z875,(R (R Z5096 u27 27) u114 114),(R (R Z7844 u52 52) u104 104),Z875⟩,⟨(R Z1814 u100 100),(R (R Z5497 u27 27) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6218,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4179,(R Z6915 u52 52),Z4179,Z4179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4262,Z6986,(R u1 Z17 1)⟩,⟨Z917,Z5120,Z917,Z917⟩,⟨Z1885,(R Z5544 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z6288 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,Z4442,Z7266,Z269⟩,⟨Z1088,(R Z5222 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,Z6530,Z3382,Z3382⟩⟩,⟨⟨(R Z462 u12 12),(R Z4912 u107 107),Z7556,(R Z462 u12 12)⟩,⟨Z1232,(R Z5338 u93 93),Z1232,Z1232⟩,⟨(R u126 Z2386 126),Z5829,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3670,Z6725,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),Z5014,Z7714,(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),(R (R Z5434 u27 27) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2665,Z6068,Z2665,Z2665⟩,⟨Z3866,Z6852,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4303,Z7031,(R u65 Z34 65)⟩,⟨Z968,(R Z5157 u107 107),Z968,Z968⟩,⟨Z1925,(R (R Z5566 u93 93) u114 114),Z1925,Z1925⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6392,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4544,Z7314,(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z5748 u117 117),Z2177,Z2177⟩,⟨Z3441,Z6614,Z3441,Z3441⟩⟩,⟨⟨(R Z515 u12 12),(R Z4933 u117 117),Z7599,(R Z515 u12 12)⟩,⟨Z1322,Z5370,Z1322,Z1322⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5860 u114 114),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3722,Z6761,Z3722,Z3722⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5060,(R Z7777 u104 104),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5464 u27 27) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6120,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4068 u93 93),Z6870,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4348 u27 27) u114 114),Z7127,(R u65 Z67 65)⟩,⟨Z1002,Z5176,Z1002,Z1002⟩,⟨(R Z1973 u104 104),(R Z5611 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3197 126),Z6434,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4615 u107 107),(R Z7372 u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5292 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z5776 u114 114),Z2242,Z2242⟩,⟨Z3517,(R Z6654 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z587 76),(R Z4953 u27 27),(R Z7628 u52 52),(R u76 Z587 76)⟩,⟨(R u28 Z1405 28),Z5390,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2512 57),Z5980,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,Z6802,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),(R Z5082 u114 114),(R Z7813 u52 52),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),(R (R Z5482 u27 27) u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2858,Z6184,Z2858,Z2858⟩,⟨(R Z4154 u107 107),Z6890,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4394 u93 93),Z7207,(R u36 Z160 36)⟩,⟨Z1041,Z5200,Z1041,Z1041⟩,⟨(R u71 Z2018 71),Z5633,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3324,Z6478,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R Z4693 u117 117),Z7508,(R u1 Z389 1)⟩,⟨Z1212,(R Z5320 u27 27),Z1212,Z1212⟩,⟨Z2310,(R (R Z5804 u107 107) u114 114),Z2310,Z2310⟩,⟨Z3609,Z6692,Z3609,Z3609⟩⟩,⟨⟨(R Z649 u93 93),(R Z4974 u93 93),Z7674,(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5412 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2638 u52 52),Z6018,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3828,Z6823,Z3828,Z3828⟩⟩,⟨⟨Z884,(R Z5100 u27 27),(R Z7849 u52 52),Z884⟩,⟨(R u36 Z1819 36),(R (R Z5503 u27 27) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2926 u128 128),Z6232,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R Z4200 u93 93),Z6929,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,Z7001,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),Z5124,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1895,(R (R Z5552 u93 93) u107 107),Z1895,Z1895⟩,⟨(R u121 Z2961 121),Z6356,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4450,Z7272,Z292⟩,⟨Z1108,(R Z5227 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5722 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,Z6576,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z470 76),(R Z4917 u117 117),(R Z7564 u52 52),(R u76 Z470 76)⟩,⟨(R u57 Z1242 57),Z5345,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2394 126),(R (R Z5839 u114 114) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,Z6740,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5023 u107 107) u114 114),(R Z7724 u104 104),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u30 Z1608 30),(R Z5438 u27 27),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2710,Z6080,Z2710,Z2710⟩,⟨Z3881,(R Z6858 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4314 u27 27) u93 93),Z7047,(R u1 Z38 1)⟩,⟨(R u28 Z972 28),(R (R Z5161 u107 107) u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5575 u93 93) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z6400,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R Z7330 u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5264 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R (R Z5755 u107 107) u114 114),Z2186,Z2186⟩,⟨Z3447,Z6626,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z520 76),Z4939,Z7608,(R u76 Z520 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5376 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5869 u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3738,Z6768,Z3738,Z3738⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5066,Z7791,(R u80 (R u76 Z797 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5468 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),Z6138,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4103,(R (R Z6876 u52 52) u104 104),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4356 u27 27) u117 117),Z7148,(R u65 Z71 65)⟩,⟨Z1009,(R Z5183 u117 117),Z1009,Z1009⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R u126 Z3207 126),Z6446,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4643,(R Z7383 u104 104),(R u7 Z337 7)⟩,⟨Z1193,(R Z5301 u114 114),Z1193,Z1193⟩,⟨(R u36 Z2247 36),Z5786,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3524,(R Z6666 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z602,(R Z4959 u27 27),(R Z7641 u52 52),Z602⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5397 u114 114),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2570,Z5988,Z2570,Z2570⟩,⟨Z3789,Z6807,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z849 65),Z5086,(R (R Z7825 u52 52) u104 104),(R u65 Z849 65)⟩,⟨Z1765,(R Z5486 u27 27),Z1765,Z1765⟩,⟨(R (R Z2875 u117 117) u127 127),Z6202,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4168 u114 114),Z6895,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4407 u93 93) u117 117),(R Z7222 u104 104),(R Z190 u100 100)⟩,⟨Z1049,(R Z5204 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5640 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z6492,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z405 1),Z4702,Z7519,(R u1 Z405 1)⟩,⟨Z1219,(R Z5324 u27 27),Z1219,Z1219⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5809 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3645,Z6700,Z3645,Z3645⟩⟩,⟨⟨Z657,Z4981,(R Z7679 u104 104),Z657⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5420 u27 27) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2645,Z6026,Z2645,Z2645⟩,⟨Z3833,Z6831,Z3833,Z3833⟩⟩,⟨⟨Z892,(R (R Z5106 u93 93) u107 107),Z892,Z892⟩,⟨(R u36 Z1825 36),(R Z5511 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2939 57),Z6252,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4224,Z6960,Z4224,Z4224⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38289 ok38289)
