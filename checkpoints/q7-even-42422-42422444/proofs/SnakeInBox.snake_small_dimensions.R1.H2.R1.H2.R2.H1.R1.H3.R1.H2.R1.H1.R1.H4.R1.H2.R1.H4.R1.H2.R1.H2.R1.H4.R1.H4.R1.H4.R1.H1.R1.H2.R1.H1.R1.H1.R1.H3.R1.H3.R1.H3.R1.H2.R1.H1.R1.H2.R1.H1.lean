import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 7969687071156861091852) (lf 90117)) (node (lf 11476967587) (lf 1117009263874179083) (lf 11476967587) (lf 11476967587)) (node (lf 5436399625) (lf 963864884297777196) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642343) (lf 9150666047623862812768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269899) (lf 83568923705355) (lf 747680008495218710) (lf 1269899)) (node (lf 95668988559498) (lf 8855139800492854706200) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 8486466143189543338036) (lf 5302214727) (lf 5302214727)) (node (lf 132506990543024) (lf 1130512368188047382) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12013723795) (lf 100067638829108) (lf 8781559997477323096102) (lf 12013723795)) (node (lf 132504104607917) (lf 83569997987864) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 123157516992608) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 1130517868430622782) (lf 3252619) (lf 3252619))) (node (node (lf 14563877015) (lf 116553870163979) (lf 999907975907491910) (lf 14563877015)) (node (lf 4094074909) (lf 8855401011470265925660) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1116998268758081600) (lf 6510338135) (lf 6510338135)) (node (lf 3178809) (lf 7305604282303086018568) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1138823) (lf 3375481) (lf 8781505939988143390732) (lf 1138823)) (node (lf 12148121765) (lf 123151745499147) (lf 12148121765) (lf 12148121765)) (node (lf 12101532535098593280008) (lf 9150620983040286703660) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1941613) (lf 1130488177992351752) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 810733698323546123) (lf 8191291199919214952470) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 7822230218754297856024) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1116991671688314932) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 1130522264061280282) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 98962086723595) (lf 8191246174918057443370) (lf 99516339626131)) (node (lf 819754100241744018) (lf 7822194192156302082076) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526963769431) (lf 1008922871206674490) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 1130525565549002822) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957988797898440714) (lf 136348502523962) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592317) (lf 7822230229749414133804) (lf 4362592317) (lf 4362592317)) (node (lf 193520556818520) (lf 1117004865827848268) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522881) (lf 8191210127429340741640) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7674521155976508391444) (lf 1409392645)) (node (lf 12282290339) (lf 1035951066443415563) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 918833285130829876) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1130493675819008012) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 7969876230037792391194) (lf 1433745)) (node (lf 4228243495) (lf 1080963976328511512) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1008911881861857344) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 1130511269750145062) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 12214288395) (lf 8191246185913173721150) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 8486313007608072929308) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 1117024657037197370) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375389) (lf 1130534362313244752) (lf 3375389) (lf 3375389))) (node (node (lf 14832345229) (lf 1035933474257109003) (lf 14832345229) (lf 14832345229)) (node (lf 14161600707) (lf 100067101720620) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 9150621005030519259220) (lf 1859747) (lf 1859747)) (node (lf 3375445) (lf 8191291192222633558024) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 810731505138958360) (lf 8191246162823429537812) (lf 581639)) (node (lf 11812520072) (lf 1117019160754192486) (lf 11812520072) (lf 11812520072)) (node (lf 130305886871693) (lf 7822338320538517733428) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 1130494775867523092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879456905) (lf 864785690750451719) (lf 8781505953182282924068) (lf 11879456905)) (node (lf 62125695688749) (lf 8265060162915189489688) (lf 62125695688749) (lf 62125695688749)) (node (lf 972894631594852500) (lf 1035944474742407252) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056413) (lf 1130525563669954602) (lf 2056413) (lf 2056413))) (node (node (lf 963870386017198214) (lf 126456052113510) (lf 7969885260326791331908) (lf 963870386017198214)) (node (lf 33539064422427) (lf 1008892084880883740) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 8265105220901695832128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 7674476113383164837896) (lf 3244331) (lf 3244331))) (node (node (lf 15101075609) (lf 112159515033676) (lf 15101075609) (lf 15101075609)) (node (lf 954875284410613892) (lf 8486367059599694495788) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 65428391780391) (lf 9150666042126304673878) (lf 65428391780391) (lf 65428391780391)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3309935) (lf 7453232280287582666764) (lf 548871)) (node (lf 12013887651) (lf 117657073041494) (lf 12013887651) (lf 12013887651)) (node (lf 5973352517) (lf 8855401020266358947884) (lf 5973352517) (lf 5973352517)) (node (lf 1621361844068098150) (lf 1117024657037197418) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 24740152582149) (lf 1008889888743620632) (lf 7969759134248457289750) (lf 24740152582149)) (node (lf 26941055131661) (lf 7084324427007554584600) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1035926877187555380) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1130525562327777302) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 98965375107124) (lf 7010555475006696325162) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 8855446045267516456984) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 1080990366620844134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 1071961172771455038) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 6040272907) (lf 936859780147445834) (lf 119307280490633)) (node (lf 4362592315) (lf 8486511165991677591580) (lf 4362592315) (lf 4362592315)) (node (lf 6376087583) (lf 9150539935839179931724) (lf 6376087583) (lf 6376087583)) (node (lf 3309881) (lf 6272640657369000624136) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3473785) (lf 8191246158425383026700) (lf 1204363)) (node (lf 1482917) (lf 126453166162010) (lf 1482917) (lf 1482917)) (node (lf 50032947060803) (lf 100067638198324) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 1130500272620437512) (lf 7584194637) (lf 7584194637))) (node (node (lf 139275) (lf 100066028249116) (lf 6494019610548032061466) (lf 139275)) (node (lf 1062946280693907620) (lf 810731502924365848) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131955422757008) (lf 116560447045690) (lf 131955422757008) (lf 131955422757008)) (node (lf 991349) (lf 1130534358689366042) (lf 991349) (lf 991349))) (node (node (lf 117108525703317) (lf 1035926879402246196) (lf 7969903260431649685546) (lf 117108525703317)) (node (lf 3557187605) (lf 8486276978811053899804) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882073) (lf 1117010363385823290) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260687) (lf 936859781019861066) (lf 3260687) (lf 3260687))) (node (node (lf 10403070090) (lf 918839886428602432) (lf 10403070090) (lf 10403070090)) (node (lf 12953575601) (lf 8486313016404165951532) (lf 12953575601) (lf 12953575601)) (node (lf 15101321437) (lf 963886875604074580) (lf 15101321437) (lf 15101321437)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 7969687075554907602964) (lf 11074084997)) (node (lf 15503646887) (lf 1080987063388209163) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 98963160514612) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 1130507969470382092) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 85769020735499) (lf 936833391868379162) (lf 1187857)) (node (lf 11879702695) (lf 83569997725720) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 1116998272918945856) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1117028512710705334) (lf 1130522264866586662) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256524826167014998022) (lf 105565330604043) (lf 909831585313407038) (lf 10256524826167014998022)) (node (lf 1107989974220161190) (lf 100066027585564) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043033) (lf 8265060184905422045248) (lf 136903762043033) (lf 136903762043033)) (node (lf 3490077) (lf 138003608305758) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 1080969471201902603) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 918828887084318764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15235326117) (lf 1035945568885227606) (lf 15235326117) (lf 15235326117)) (node (lf 3490133) (lf 8781623031379431981064) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 83566776221707) (lf 8191291198819703324692) (lf 1630343)) (node (lf 58827026571307) (lf 136347495776267) (lf 58827026571307) (lf 58827026571307)) (node (lf 121509793800333) (lf 918833287144243252) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1130512368053829652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 918828887084204043) (lf 8191327236412815376420) (lf 14027202705)) (node (lf 11216124835161333678124) (lf 8265096191712208519192) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232775720983) (lf 117659958722646) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986864191) (lf 1130511270421233712) (lf 7986864191) (lf 7986864191))) (node (node (lf 1677910037) (lf 12214952042) (lf 8191291225207982391364) (lf 1677910037)) (node (lf 11584834534455804051498) (lf 8265006121918684200988) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558295504352788506) (lf 9150548936441364922432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391789) (lf 7010429355525432049672) (lf 3391789) (lf 3391789))) (node (node (lf 123158188490904) (lf 963886877550231636) (lf 123158188490904) (lf 123158188490904)) (node (lf 98531217821735768159698950) (lf 7822338316140471222316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118569510) (lf 1117015860944044122) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490145) (lf 666609717644263436) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 7453250294686092181516) (lf 548883)) (node (lf 10773132750418740527108) (lf 1035945568885194759) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973254153) (lf 1080958476085837868) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801099) (lf 138000521404464) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 1080947482513244184) (lf 8781505945485701529622) (lf 42334217805837)) (node (lf 33538393350157) (lf 774702704831594520) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223437) (lf 8486511179185817124916) (lf 6510223437) (lf 6510223437)) (node (lf 13651122103079349665842) (lf 765696606900404250) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46731190542357) (lf 918833289358835764) (lf 8781442906086034505770) (lf 46731190542357)) (node (lf 3959857203) (lf 1080947480969691160) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1117024661198012528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 1130517868833275972) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 126450682773515) (lf 8191327260602071187536) (lf 32437673631771)) (node (lf 11732417495893935505438) (lf 8855473069064303984668) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15034212566) (lf 1008918473160212556) (lf 15034212566) (lf 15034212566)) (node (lf 3506491) (lf 6494019600652427411464) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8781559983183671934988) (lf 1597587)) (node (lf 11611185285) (lf 9329000538) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 963870387895713844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130517864806744072) (lf 16175177933) (lf 16175177933))) (node (node (lf 647185) (lf 918820090991050763) (lf 7969759136447480545306) (lf 647185)) (node (lf 1433647) (lf 864791194214334488) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 126456051843130) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 1130507971080994852) (lf 991351) (lf 991351))) (node (node (lf 99516339626117) (lf 98963160465419) (lf 8781623050071129653290) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 819754098697338908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120901717) (lf 136347495645242) (lf 8120901717) (lf 8120901717)) (node (lf 3211543) (lf 138002266128458) (lf 3211543) (lf 3211543))) (node (node (lf 1279055281468424204) (lf 963875879145439243) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5033746499) (lf 100067101327404) (lf 5033746499) (lf 5033746499)) (node (lf 15101305049) (lf 1080980466318393428) (lf 15101305049) (lf 15101305049)) (node (lf 3195211) (lf 7453376393276635529224) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 7969759133148945661972) (lf 13221601413)) (node (lf 11879637157) (lf 1117015862219309152) (lf 11879637157) (lf 11879637157)) (node (lf 12248998395249496195084) (lf 7822284277342989189172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131957436235950) (lf 936825696159399948) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 7010528450110397169700) (lf 3288473609)) (node (lf 12819226795) (lf 7896071238244798824472) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 1008918478931624012) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164312) (lf 1130500274902138922) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256777031044682629126) (lf 116560447045643) (lf 8781587032269226901566) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 963870386285101084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930329) (lf 9150503900445091135552) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407))) (node (node (lf 10537345169) (lf 1116998270033264704) (lf 10537345169) (lf 10537345169)) (node (lf 5704818693) (lf 1035922479140782124) (lf 5704818693) (lf 5704818693)) (node (lf 15168209060) (lf 8486511197877514797142) (lf 15168209060) (lf 15168209060)) (node (lf 3490135) (lf 5682263784414951669772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10268844169) (lf 918817891967762443) (lf 8781623037976501747732) (lf 10268844169)) (node (lf 58827831861283) (lf 1117024658312331376) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707800064226900869260) (lf 954862083089530932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 1130525562193559572) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 8781415882289246978086) (lf 1812127763)) (node (lf 11879702701) (lf 963853889181499416) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1080981570527821910) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 1130522265537675312) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1677893641) (lf 136351656763512) (lf 909835983359918150) (lf 1677893641)) (node (lf 4362575931) (lf 9150449837458353291292) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 8486511185782886891584) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 7969660047360073564168) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 1008922873824018516) (lf 2617548835) (lf 2617548835)) (node (lf 126458200121478) (lf 8855355984270085161004) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407143297191) (lf 131948912394330) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424615) (lf 6493929530858903093260) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 792710507210866700) (lf 1138821)) (node (lf 11611185315) (lf 1117010364392734806) (lf 11611185315) (lf 11611185315)) (node (lf 7047094281) (lf 8855446056262632734764) (lf 7047094281) (lf 7047094281)) (node (lf 13355938164705535475754) (lf 138004682154094) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293049477) (lf 1116976279800709144) (lf 8191246163922941165590) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 9150359763266782461976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965201) (lf 1035926877456089140) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 1130511268944838682) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 963869285364187188) (lf 855777394668585002) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 819749700650762268) (lf 12148170915) (lf 12148170915)) (node (lf 5973401685) (lf 1080969471201902650) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 1130534361507938372) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 7114014731) (lf 999917871512141912) (lf 50031738707987)) (node (lf 12886466734) (lf 819754099771080748) (lf 12886466734) (lf 12886466734)) (node (lf 1827030) (lf 9150593979034708475980) (lf 1827030) (lf 1827030)) (node (lf 3309887) (lf 8781442887394336833544) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 3473789) (lf 972854492306014220) (lf 872488965)) (node (lf 10847144907794593103878) (lf 136347495645195) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163810721930) (lf 100067638591540) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 1130534357481406472) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 963856091224653852) (lf 7453340374375221149722) (lf 647215)) (node (lf 7449485359) (lf 100065759412248) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 918839889314283584) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 1130534359360454692) (lf 974935) (lf 974935))) (node (node (lf 6641530511650192507012) (lf 1116991672695062580) (lf 8781623053369664536624) (lf 6641530511650192507012)) (node (lf 99517749035156) (lf 7822230220953321111580) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288921) (lf 1080990361923141690) (lf 6510288921) (lf 6510288921)) (node (lf 3195163) (lf 1130525566220091472) (lf 3195163) (lf 3195163))) (node (node (lf 10537361549) (lf 1008911876090232839) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 963870387358842924) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8855446078252865290324) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 891787499989942280) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 774702707851493400) (lf 7453367392674450538516) (lf 1105927)) (node (lf 96768164659336) (lf 1080990363735162982) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 8486367063997741006900) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 137998105378828) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187981) (lf 100067101212683) (lf 792723701350400036) (lf 1187981)) (node (lf 16040583343) (lf 8855301930079440338968) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1117004869988712524) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040024) (lf 1130514568553513002) (lf 2040024) (lf 2040024))) (node (node (lf 118209782145171) (lf 12214550539) (lf 999903577860980798) (lf 118209782145171)) (node (lf 8120705049) (lf 100066027978780) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570648) (lf 954868681233039424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3309863) (lf 6493884492663606050824) (lf 3309863) (lf 3309863))) (node (node (lf 15100780689) (lf 1008918473160097803) (lf 15100780689) (lf 15100780689)) (node (lf 14295867589) (lf 7527136367765052981292) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 1035945569153761366) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 6493920523659648335884) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 963853892201398296) (lf 8191048005539336503318) (lf 221195)) (node (lf 90068884532267569981440010) (lf 7084252369413516525592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 8855392017465150701620) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990160) (lf 1130496975025029142) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10403094675) (lf 1080958476085461003) (lf 8781505954281794551846) (lf 10403094675)) (node (lf 132504104607919) (lf 8855401009271242670104) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881991) (lf 12214681690) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 1130511271360757822) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 105557411708939) (lf 936857581124190278) (lf 10268893333)) (node (lf 4362575925) (lf 8855392004271011168284) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 1035933474525855808) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375413) (lf 7674521149379438624776) (lf 3375413) (lf 3375413))) (node (node (lf 6644097059) (lf 116557561544788) (lf 6644097059) (lf 6644097059)) (node (lf 7047012421) (lf 8486457131592242069548) (lf 7047012421) (lf 7047012421)) (node (lf 1071983720075411622) (lf 8855473106447699329120) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359083) (lf 7969669056758351577100) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 8191048000041778364428) (lf 155653)) (node (lf 12013838499) (lf 1117009265149542484) (lf 12013838499) (lf 12013838499)) (node (lf 7047159879) (lf 8265105209906579554348) (lf 7047159879) (lf 7047159879)) (node (lf 7584161895) (lf 1080990361923174502) (lf 7584161895) (lf 7584161895))) (node (node (lf 1400971) (lf 83572212580376) (lf 6494019608349008805910) (lf 1400971)) (node (lf 1417261) (lf 9150287705672744402968) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 963869283418030132) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 1130514567211335702) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 100067638149131) (lf 936839988938145830) (lf 14161207443)) (node (lf 132503030833297) (lf 1080947480969560088) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 1080987068085960800) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 1130522266477199422) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 117656804573242) (lf 8781650087062056714310) (lf 119307280507017)) (node (lf 4094009373) (lf 9150548916650155622428) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 9150666030031676768320) (lf 6510338079) (lf 6510338079)) (node (lf 3211577) (lf 7969687068957837836296) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3408249) (lf 7969876222341210996748) (lf 1204359)) (node (lf 11611185285) (lf 123154631229530) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1080958476085968940) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 1130493675550572552) (lf 7584194667) (lf 7584194667))) (node (node (lf 7527046280383705464964) (lf 810733704162213916) (lf 936831192845123606) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 7896017195049270280216) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 9150666023434607001652) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 999883787524096026) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 98965375369268) (lf 891806191687614506) (lf 117108525670547)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1035944469373550650) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 138001997692998) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 136347495383051) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 7896017206044386557996) (lf 4362592305) (lf 4362592305)) (node (lf 193520556818512) (lf 9150666036628746534988) (lf 193520556818512) (lf 193520556818512)) (node (lf 3547567) (lf 855758702970912776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 7969669061156398088212) (lf 4630618117)) (node (lf 15503515811) (lf 1035951068926492768) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 98962086772788) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 1130494775330652172) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 7969903251635556663322) (lf 1433739)) (node (lf 7449468967) (lf 1116992773347541016) (lf 7449468967) (lf 7449468967)) (node (lf 963886882651390098) (lf 1035933479626129472) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781975) (lf 1130512369261789222) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 12214951994) (lf 891817186803892286) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 810733701947621404) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764505) (lf 7822338327135587500096) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391773) (lf 1130525566756962392) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 1035933476740448320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 1080963977670688812) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 1080980466318524500) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 936823496263729160) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 100065759780888) (lf 891794097059708948) (lf 1122439)) (node (lf 11812503688) (lf 131948912394247) (lf 11812503688) (lf 11812503688)) (node (lf 121510062301381) (lf 7896125296833490157620) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 1130496974890811412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940553) (lf 864785690750451723) (lf 8781541981979301953572) (lf 14026940553)) (node (lf 62126769446957) (lf 8855355973274968883224) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 116560447225940) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1941725) (lf 138000118644778) (lf 1941725) (lf 1941725))) (node (node (lf 963870385950048390) (lf 126456051843083) (lf 891820485338775620) (lf 963870385950048390)) (node (lf 34638576115739) (lf 85769020981276) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 8486466149786613104704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 7969624018563054534664) (lf 3260715) (lf 3260715))) (node (node (lf 15101075601) (lf 1080976068271767563) (lf 15101075601) (lf 15101075601)) (node (lf 1630279) (lf 864785693569187884) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1035951066443415642) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 7674512144379207122956) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 6494019602851450667020) (lf 155659)) (node (lf 15235113123) (lf 1008923973335646294) (lf 15235113123) (lf 15235113123)) (node (lf 7047094341) (lf 9150548925446248644652) (lf 7047094341) (lf 7047094341)) (node (lf 61030211084363) (lf 137998105485324) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 24740957921293) (lf 1035911486239457304) (lf 8781415873493153955862) (lf 24740957921293)) (node (lf 59926672416811) (lf 7527046284777389129752) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 98963160776756) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1130534358420930582) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 864790088797028363) (lf 7305703380186586021930) (lf 1220629)) (node (lf 132504104607889) (lf 9150593950447406153752) (lf 132504104607889) (lf 132504104607889)) (node (lf 8191327264458147414166) (lf 1117019163639873638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 1130534361105285182) (lf 3482023) (lf 3482023))) (node (node (lf 14563877001) (lf 9328869434) (lf 8191327257303536304202) (lf 14563877001)) (node (lf 4362592303) (lf 1008892085552283676) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 8265105227498765598796) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 7305658325498614562824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3506553) (lf 8781541968785162420236) (lf 1335435)) (node (lf 1351813) (lf 7114276871) (lf 1351813) (lf 1351813)) (node (lf 58829979623499) (lf 864791196093382708) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 1130507969201946632) (lf 7584194605) (lf 7584194605))) (node (node (lf 139271) (lf 85771235573788) (lf 7010528444612839030810) (lf 139271)) (node (lf 1062946280693907596) (lf 8855247886883911794712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898653840) (lf 117659958689850) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958549) (lf 1130494776941264932) (lf 958549) (lf 958549))) (node (node (lf 99516071190661) (lf 1035926877187244043) (lf 8191264189316566958122) (lf 99516071190661)) (node (lf 4094074917) (lf 774704904928591900) (lf 4094074917) (lf 4094074917)) (node (lf 6510288981) (lf 126450683035706) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 1130517869235929162) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 954868679756480523) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 810742498040643628) (lf 12953567408) (lf 12953567408)) (node (lf 123710025179345) (lf 8855401042256591503444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408201) (lf 7674728314962298044424) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 8781343814799604269076) (lf 13221568645)) (node (lf 127005875298467) (lf 1117015860944044039) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 1080962874132086836) (lf 59928551710733) (lf 59928551710733)) (node (lf 110620845065368920025317422) (lf 891789699885613068) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 1080949679992307723) (lf 8191327230915257237530) (lf 1140957193)) (node (lf 12819243183) (lf 1116976278525132824) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 954875283403079756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 105565331218496) (lf 8781560010671462629438) (lf 84023517438318590189256710)) (node (lf 1107989974220161174) (lf 864791194482769948) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930389) (lf 8486421113790339317824) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 1130534363252768862) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 1080969473014235200) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 963864884029112364) (lf 1613893) (lf 1613893)) (node (lf 15906414757) (lf 117654858448982) (lf 15906414757) (lf 15906414757)) (node (lf 3539285) (lf 999873891047030792) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 83572212318232) (lf 936830093333495828) (lf 1122313)) (node (lf 58827831877675) (lf 136348770959466) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 1130514567077117972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 918828891312324652) (lf 8781623046772594769956) (lf 1204243)) (node (lf 11216124826914795126800) (lf 954846691000483864) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 1008923976489762902) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986733119) (lf 1130512369932877872) (lf 7986733119) (lf 7986733119))) (node (node (lf 1677910025) (lf 131953610252400) (lf 936856481612562500) (lf 1677910025)) (node (lf 11584834534455804051482) (lf 8486367050803601473564) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287405265141786) (lf 105560230543424) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 7231790284410349322248) (lf 3457325) (lf 3457325))) (node (node (lf 123158188490896) (lf 963886874261880843) (lf 123158188490896) (lf 123158188490896)) (node (lf 127008023044291) (lf 8265060173910305767468) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 126450951569498) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 8191120057635816423436) (lf 548899)) (node (lf 1315079681447600162) (lf 1035945568885194763) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 7046995977) (lf 1116987273641672748) (lf 7046995977) (lf 7046995977)) (node (lf 61030076604459) (lf 138001460928574) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1080947482781679640) (lf 7453367393773962166294) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 8264916047727113371672) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583965261) (lf 1008905279691817012) (lf 7583965261) (lf 7583965261)) (node (lf 2056439) (lf 1130496975293464602) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 954862086109429812) (lf 7305766430581369323562) (lf 46732801155093)) (node (lf 3959840803) (lf 1116976278525526040) (lf 3959840803) (lf 3959840803)) (node (lf 9076798001593970114710) (lf 963875879145439290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 1130522266879852612) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 126453166161978) (lf 972891875701358672) (lf 50029725442067)) (node (lf 106115691372719) (lf 9150620974244193681436) (lf 106115691372719) (lf 106115691372719)) (node (lf 15034212566) (lf 1117004865827717196) (lf 15034212566) (lf 15034212566)) (node (lf 3522875) (lf 7305676339897124077576) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3391869) (lf 7969930265536739541004) (lf 1597603)) (node (lf 12148056197) (lf 131948912263179) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 100067638460468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1130522262853320712) (lf 16175177901) (lf 16175177901))) (node (node (lf 647179) (lf 954848891969896476) (lf 8191120065332397817882) (lf 647179)) (node (lf 3288719403) (lf 918834389742878744) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 12214681658) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1130514568150859812) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 98965375500340) (lf 8191246178216592326704) (lf 117108525670533)) (node (lf 99517816152213) (lf 810733698726395932) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 1080987063388209210) (lf 5973385241) (lf 5973385241)) (node (lf 3227927) (lf 1130534361910591562) (lf 3227927) (lf 3227927))) (node (node (lf 10478020865789331144716) (lf 963875882702389312) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5570650179) (lf 864791195556511788) (lf 5570650179) (lf 5570650179)) (node (lf 15101305041) (lf 1117009263874228308) (lf 15101305041) (lf 15101305041)) (node (lf 3260747) (lf 7674737322161552801800) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 702645113813434392) (lf 7305703368091958116372) (lf 11074183301)) (node (lf 11208532105) (lf 126450951569419) (lf 11208532105) (lf 11208532105)) (node (lf 12249124497688531386380) (lf 7896071253637961613364) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131957436235950) (lf 1130517865075179532) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 810742494416699399) (lf 7305676355290286866468) (lf 5435957257)) (node (lf 16040452267) (lf 8265006119719660945432) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 1035940076695896140) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040054) (lf 1130507971483648042) (lf 2040054) (lf 2040054))) (node (node (lf 100615582834835) (lf 116560447496276) (lf 8191327250706466537534) (lf 100615582834835)) (node (lf 4362510361) (lf 100066027847708) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454570708) (lf 7896161332227578953792) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 5534653800828964536328) (lf 3211559) (lf 3211559))) (node (node (lf 12953297049) (lf 963882476215304203) (lf 12953297049) (lf 12953297049)) (node (lf 117111747289283) (lf 94565114003500) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757540286628) (lf 1008923971389489238) (lf 129757540286628) (lf 129757540286628)) (node (lf 3359067) (lf 6051198665889813790732) (lf 3359067) (lf 3359067)))) (node (node (node (lf 684626317392527492) (lf 954846692946640920) (lf 1071938082557460500) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 6346382606463792283672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 8265096207105371308084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107185) (lf 1130534358286712852) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422773267) (lf 1035922481624170540) (lf 7305766428382346068006) (lf 3422773267)) (node (lf 132503030849709) (lf 8265105198911463276568) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 1117010367546851414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 1130525564072607792) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945329673) (lf 136351656640523) (lf 8781560015069509140550) (lf 48929945329673)) (node (lf 4094124085) (lf 8265060165114212745244) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 1008911876761583680) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 6124994647185017716744) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 1035944469373550603) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 9150503889449974857772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805189808295) (lf 136347495776346) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457383) (lf 7231799293808627335180) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 8781442889593360089100) (lf 1204357)) (node (lf 1351843) (lf 1117010363385823243) (lf 1351843) (lf 1351843)) (node (lf 7047159817) (lf 9150593961442522431532) (lf 7047159817) (lf 7047159817)) (node (lf 13355938164705535279146) (lf 1130480481410842632) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 774704900767711243) (lf 891795196571336726) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 819754098428903448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901350691461298487312) (lf 8855473082258443518004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056419) (lf 1130512368456482842) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657363) (lf 963869282075574283) (lf 8781505956480817807402) (lf 86321931657363)) (node (lf 12148170899) (lf 774704901707366428) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1116998268757737530) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 1130514570432561222) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 9329000506) (lf 8781650096957661364312) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 810742494819418156) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 8855473095452583051340) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 8781623033578455236620) (lf 1409359877)) (node (lf 1324114368157466630) (lf 136348770959450) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13691871370) (lf 1080963978207559732) (lf 13691871370) (lf 13691871370)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 963856087935844363) (lf 7969849208440028119066) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1008906382290452504) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 954868686333313088) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1130496976098770982) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822122132367603810436) (lf 1116991671687872523) (lf 8781532989073698357310) (lf 7822122132367603810436)) (node (lf 12148048020) (lf 7896017197248293535772) (lf 12148048020) (lf 12148048020)) (node (lf 66526963769369) (lf 1117019159478976570) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244315) (lf 114357061877840) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 1008911878707740736) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 100067101589548) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 9150593983432754987092) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 8781541966586139164680) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 7674728321559367811092) (lf 73735)) (node (lf 11812520100) (lf 1117019159478976519) (lf 11812520100) (lf 11812520100)) (node (lf 114912724082829) (lf 864790091615698996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1130534357749841932) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 100067101990956) (lf 8781442902787499622436) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 9150449835259330035736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 963886880704348244) (lf 121510330671253) (lf 121510330671253)) (node (lf 892989) (lf 1130517867088445482) (lf 892989) (lf 892989))) (node (node (lf 819738705199775878) (lf 12214952026) (lf 8781650082664010203198) (lf 819738705199775878)) (node (lf 171528109326360) (lf 1080963976596946972) (lf 171528109326360) (lf 171528109326360)) (node (lf 1117015867454554264) (lf 8855392024062220468288) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326247) (lf 7231754255613330292744) (lf 3326247) (lf 3326247))) (node (node (lf 15101075613) (lf 1035940071326973963) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289221) (lf 7896071249239915102252) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 8855473100950141190230) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 7010429357724455305228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 963853888912556043) (lf 6272631657866327261206) (lf 352267)) (node (lf 783720904639398026) (lf 7895909108658213191704) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 9150539922645040398388) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990128) (lf 1130500273559961622) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013707411) (lf 1080958477897957420) (lf 7453376409769309945894) (lf 12013707411)) (node (lf 12953460909) (lf 9150548914451132366872) (lf 12953460909) (lf 12953460909)) (node (lf 135804653084887) (lf 131953610063962) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 1130512370872401982) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 105562444922938) (lf 8191327255104513048646) (lf 84122774184073)) (node (lf 4362575917) (lf 9150539909450900865052) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 8855473088855513284672) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7969669054559328321544) (lf 3391797) (lf 3391797))) (node (node (lf 3422904355) (lf 1080980466318344203) (lf 3422904355) (lf 3422904355)) (node (lf 4765294601) (lf 954857686116761644) (lf 4765294601) (lf 4765294601)) (node (lf 1108012517094375590) (lf 9150621011627589025888) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391851) (lf 6272586616372495335436) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 8781343810401557757964) (lf 286725)) (node (lf 15235063971) (lf 117656804606038) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 8486466138791496826924) (lf 5973270537) (lf 5973270537)) (node (lf 8121032807) (lf 1117019159479009382) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 1008889888475185176) (lf 7010528442413815775254) (lf 1663115)) (node (lf 26941055131685) (lf 6641602569237720039448) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8855401024664405458996) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 1130517865746268182) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 100067638861876) (lf 8191327237512327004198) (lf 12013756563)) (node (lf 12953460881) (lf 1116976278525394968) (lf 12953460881) (lf 12953460881)) (node (lf 122609976533143) (lf 1117015865104990304) (lf 122609976533143) (lf 122609976533143)) (node (lf 3285391) (lf 1130525565012131902) (lf 3285391) (lf 3285391))) (node (node (lf 10268876937) (lf 117653516009483) (lf 1071965570348154950) (lf 10268876937)) (node (lf 1564735) (lf 1008892084881145884) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 954875278302806092) (lf 6376087639) (lf 6376087639)) (node (lf 3227961) (lf 6272631650169745866760) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335431) (lf 3424633) (lf 7453376395475658784780) (lf 1335431)) (node (lf 1417381) (lf 126452897726554) (lf 1417381) (lf 1417381)) (node (lf 50033081294923) (lf 1116987273641803820) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742797) (lf 1130494775062216712) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980976582794) (lf 100066028216348) (lf 8191327228716233981974) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430988) (lf 105565330604090) (lf 131956429430988) (lf 131956429430988)) (node (lf 1728691) (lf 1130525562596212762) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1008905281637974068) (lf 8781541985277836836906) (lf 117110136283283)) (node (lf 4094074931) (lf 774704903854850076) (lf 4094074931) (lf 4094074931)) (node (lf 8120901719) (lf 1080980466318344250) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 1071965570817966150) (lf 3211535) (lf 3211535))) (node (node (lf 10470252682) (lf 136348770959418) (lf 10470252682) (lf 10470252682)) (node (lf 4362575921) (lf 810742496966901804) (lf 4362575921) (lf 4362575921)) (node (lf 193520556769360) (lf 963886874530332756) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227975) (lf 8781505937789120135176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 8191029990041315360788) (lf 9463472261)) (node (lf 12282355879) (lf 123152416636939) (lf 12282355879) (lf 12282355879)) (node (lf 59928820162635) (lf 1008905279020417076) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960551) (lf 1130496974353940492) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 8191264180520473935898) (lf 1433735)) (node (lf 7449600047) (lf 864774695634288664) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 105565330948160) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1130514568285077542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 105565330604039) (lf 8781541996272953114686) (lf 1237015)) (node (lf 135801968320663) (lf 8855247889082935050268) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 7896125303430559924288) (lf 136904298930391) (lf 136904298930391)) (node (lf 3440925) (lf 138003205652568) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 105560230330379) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1116992774689718316) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1117009263874359380) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 8191327221019652587528) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 100065758871563) (lf 7674755343157132083220) (lf 1237127)) (node (lf 1400875) (lf 131948912394251) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 918833286070501428) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 1130500273425743892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1450129) (lf 864785695783780396) (lf 8191291207615796346916) (lf 1450129)) (node (lf 62125695672337) (lf 9150503878454858579992) (lf 62125695672337) (lf 62125695672337)) (node (lf 990910679573102740) (lf 1080980471016194132) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16779149532) (lf 1130534359763107882) (lf 16779149532) (lf 16779149532))) (node (node (lf 1253401) (lf 126456052146278) (lf 7969903274725300846660) (lf 1253401)) (node (lf 34638576050203) (lf 7527136358968959959068) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 963875880487796800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 630578721601978376) (lf 3309867) (lf 3309867))) (node (node (lf 105563586494608) (lf 1080976070084001868) (lf 105563586494608) (lf 105563586494608)) (node (lf 6912794691) (lf 8855301941074556616748) (lf 6912794691) (lf 6912794691)) (node (lf 108203214782563847118798918) (lf 123152416637018) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 7969660049559096819724) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 7010528436916257636364) (lf 286731)) (node (lf 8338730055520019054755) (lf 1008923970718318603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436383241) (lf 1035922479141044268) (lf 5436383241) (lf 5436383241)) (node (lf 61030211084331) (lf 137999045009434) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 42334217707533) (lf 1035911484024225803) (lf 7305703369191469744150) (lf 42334217707533)) (node (lf 24741897609229) (lf 7822194189957278826520) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1080962874132348980) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1130493676758532122) (lf 811091) (lf 811091))) (node (node (lf 46732801122323) (lf 864790093830291508) (lf 7453277332776530870314) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 8855473066865280729112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061571222) (lf 131953610063978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1130512371275055172) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 123154362794042) (lf 972888577166475338) (lf 972861642219094152)) (node (lf 4228341807) (lf 8855446047466539712540) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 8855401037858544992332) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 7453232278088559411208) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7674755338759085572108) (lf 1597579)) (node (lf 99517413499013) (lf 9060565082) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 918834391621926964) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 1130512367248523272) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 864776894657298443) (lf 7305676349792728727578) (lf 253969)) (node (lf 1062944631225090188) (lf 9150395792063801491480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131956429430928) (lf 12214550586) (lf 131956429430928) (lf 131956429430928)) (node (lf 958517) (lf 1130496975964553252) (lf 958517) (lf 958517))) (node (node (lf 117108257235077) (lf 1035926879670681652) (lf 8781587021274110623786) (lf 117108257235077)) (node (lf 4094074901) (lf 8855211860285916020764) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769429) (lf 7114276922) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 1130522267282505802) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8855247897879028072492) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 9150548947436481200212) (lf 15101321433) (lf 15101321433)) (node (lf 3457353) (lf 7969876220142187741192) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 12214951943) (lf 8781388850795878055956) (lf 10000375941)) (node (lf 127005875364007) (lf 1117015861950873696) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1116991671687921716) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 1130512367516958732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 1080949681804935196) (lf 8781623041275036631066) (lf 3288473613)) (node (lf 16040468655) (lf 7527136356769936703512) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 963882482657837132) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147481) (lf 137999850209318) (lf 8121147481) (lf 8121147481))) (node (node (lf 10256777027746147745798) (lf 112162400985164) (lf 7969930293024530235454) (lf 10256777027746147745798)) (node (lf 1107986125593821334) (lf 918834390011314204) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622493337) (lf 918839884214009920) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195173) (lf 130849736343656) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 1116998268757737479) (lf 6375596055) (lf 6375596055)) (node (lf 5704818755) (lf 94564040261676) (lf 5704818755) (lf 5704818755)) (node (lf 15839543492) (lf 1080981565830021206) (lf 15839543492) (lf 15839543492)) (node (lf 3359063) (lf 1071931485487693832) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 864774695634010123) (lf 8191327227616722354196) (lf 9739988966106397196292)) (node (lf 32438747488291) (lf 1117024658043895920) (lf 32438747488291) (lf 32438747488291)) (node (lf 8707854109071898132676) (lf 9150503893848021368884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 1130517865612050452) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 963864884028997643) (lf 1071946878650482724) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 8855392002071987912728) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 1035945574254035030) (lf 52232641470535) (lf 52232641470535)) (node (lf 7449862207) (lf 1130514568956166192) (lf 7449862207) (lf 7449862207))) (node (node (lf 48929945346057) (lf 131953610063883) (lf 8191327254005001420868) (lf 48929945346057)) (node (lf 11584834534455803985946) (lf 864776897476165660) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305045) (lf 1080969471202115648) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 7305577260705321746440) (lf 3506477) (lf 3506477))) (node (node (lf 123158188458128) (lf 116554273030155) (lf 123158188458128) (lf 123158188458128)) (node (lf 117661100425350) (lf 8486421102795223040044) (lf 117661100425350) (lf 117661100425350)) (node (lf 127008828350631) (lf 1080990361923141722) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 6051207673089068548108) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 765688909446594572) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 1035945571368353878) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7047159889) (lf 8486511174787770613804) (lf 7047159889) (lf 7047159889)) (node (lf 58830516477995) (lf 138001997799494) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 1116976279532273688) (lf 7674728322658879438870) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 774702705905336344) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 1130500273828397082) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509573) (lf 954862082686615563) (lf 7453340383171314171946) (lf 46731190509573)) (node (lf 3959840787) (lf 9150666008041444212760) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 105559156588602) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 1130525565414785092) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 7114014727) (lf 999913473465630800) (lf 50031738724379)) (node (lf 105565935550638) (lf 1116978477548781596) (lf 105565935550638) (lf 105565935550638)) (node (lf 1835231) (lf 1008918473831350348) (lf 1835231) (lf 1835231)) (node (lf 3211583) (lf 8781415865796572561416) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 936825695286984716) (lf 7158066364012550996100)) (node (lf 1368103) (lf 131950724382810) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1008906384169500724) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941709) (lf 1130525561388253192) (lf 1941709) (lf 1941709))) (node (node (lf 385055) (lf 954848888546885643) (lf 8781415875692177211418) (lf 385055)) (node (lf 3288719399) (lf 954863186761908248) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 131953610063930) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 1130517866685792292) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 1080962874132037643) (lf 8191327243009885143088) (lf 117110136348821)) (node (lf 12148162724) (lf 7084360458003596869660) (lf 12148162724) (lf 12148162724)) (node (lf 66526426865689) (lf 1117015860944044090) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 1130522267685158992) (lf 3277079) (lf 3277079))) (node (node (lf 1279055281468375052) (lf 105559156588555) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 6644392003) (lf 918834391085056044) (lf 6644392003) (lf 6644392003)) (node (lf 15101272273) (lf 8486511196778003169364) (lf 15101272273) (lf 15101272273)) (node (lf 3293515) (lf 7969885227341442498568) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 702645106632753163) (lf 7969786154746709934100) (lf 13221666949)) (node (lf 11879637129) (lf 126453166194790) (lf 11879637129) (lf 11879637129)) (node (lf 12249124496039062568972) (lf 864790090541957172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16108085422) (lf 1130522263121756172) (lf 16108085422) (lf 16108085422))) (node (node (lf 5436219409) (lf 810742494416699403) (lf 765702103586127908) (lf 5436219409)) (node (lf 12819226791) (lf 8486367048604578218008) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 112162400714828) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712122584) (lf 1130511270018580522) (lf 16712122584) (lf 16712122584))) (node (node (lf 118207768879251) (lf 117659959091286) (lf 972881980096708670) (lf 118207768879251)) (node (lf 8120705077) (lf 1008906382558887964) (lf 8120705077) (lf 8120705077)) (node (lf 1008925627905638552) (lf 8265096213702441074752) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227943) (lf 6051162634893771505672) (lf 3227943) (lf 3227943))) (node (node (lf 15100780697) (lf 112156226453515) (lf 15100780697) (lf 15100780697)) (node (lf 13758931139) (lf 1080958476085575724) (lf 13758931139) (lf 13758931139)) (node (lf 15839297700) (lf 8855446079352376918102) (lf 15839297700) (lf 15839297700)) (node (lf 3391835) (lf 6124985642184786214924) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 954846689523597323) (lf 6272586621870053474326) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 6641530511643681980440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 8486457135990288580660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507191877809) (lf 1130488178931875862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570256915) (lf 94565113888779) (lf 8191210143922015158310) (lf 5570256915)) (node (lf 12953460911) (lf 8486466127796380549144) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 123157516910682) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014103650366) (lf 138000521297968) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972893717) (lf 136351656796280) (lf 7969930297422576746566) (lf 5972893717)) (node (lf 4094124077) (lf 9150503880653881835548) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 8855446067257749012544) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 7010438362724686807048) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 1035944471856726100) (lf 2886000675) (lf 2886000675)) (node (lf 5436399685) (lf 7896161321232462676012) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720846534) (lf 1117024657037197402) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539303) (lf 7453160222693544607756) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 7453340366678639755276) (lf 1335429)) (node (lf 11611185315) (lf 1117010364661170262) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098593296452) (lf 1035922479409578028) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13355929156955920744490) (lf 1130484879457419272) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552966797) (lf 774704907143184412) (lf 7674755344256643710998) (lf 112711552966797)) (node (lf 97318390292645) (lf 810731499703140376) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 9150620987438333214772) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 1130514567479771162) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 963869285632622644) (lf 7674737340853250474026) (lf 99516071190675)) (node (lf 12282388643) (lf 7084324429206577840156) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 112156226453562) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 1130517868967493702) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 131948912001035) (lf 1071975465952804952) (lf 85232590831888008332066826)) (node (lf 12819284142) (lf 7084360466799689891884) (lf 12819284142) (lf 12819284142)) (node (lf 53332690018385) (lf 9150621000632472748108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375425) (lf 7674701293364533772296) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7010438369321756573716) (lf 2483101701)) (node (lf 1324114368627269638) (lf 1035951066443415559) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112163810721930) (lf 1116992775226589236) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929895) (lf 1130485979237498892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 85767946993675) (lf 8191210137324945391642) (lf 1187979)) (node (lf 4228243499) (lf 1035927980054724632) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 963875885588070464) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957885309074) (lf 1116991672963498036) (lf 7674737351848366751806) (lf 7822230220957885309074)) (node (lf 105015642841255) (lf 810733700873879580) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 131948912394298) (lf 8120901657) (lf 8120901657)) (node (lf 3277083) (lf 138002668781648) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 1008911876090232843) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1008906383632629804) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 1035944469642133588) (lf 1892579) (lf 1892579)) (node (lf 3490125) (lf 7674755336560062316552) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 774702708119928856) (lf 7674737328758622568468) (lf 188423)) (node (lf 96768164659336) (lf 1117019160485757030) (lf 96768164659336) (lf 96768164659336)) (node (lf 121509793849541) (lf 8855301945472603127860) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946281) (lf 1130485979774369812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940557) (lf 94561892663303) (lf 7674701308757696561188) (lf 14026940557)) (node (lf 1450033) (lf 7896125281440327368728) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 116560447094868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 208914994790460) (lf 1130522265135022122) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 963853893275631750) (lf 123157517230176) (lf 1071961172301643838) (lf 963853893275631750)) (node (lf 171531867521048) (lf 1116992773615976476) (lf 171531867521048) (lf 171531867521048)) (node (lf 52232909905995) (lf 9150539929242110165056) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 7305541231908302716936) (lf 3162411) (lf 3162411))) (node (node (lf 12953264273) (lf 1035940073810214988) (lf 12953264273) (lf 12953264273)) (node (lf 13758931077) (lf 864785692495446060) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 9150621006130030886998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 7231790286609372577804) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 963853892469833752) (lf 6493992586751244533782) (lf 614411)) (node (lf 95669055742090) (lf 702645110793535512) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 963869282344288308) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 1130507970141470742) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 8191246172719034187814) (lf 14161191059)) (node (lf 16174686381) (lf 1008889885857890328) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881943) (lf 136351656640602) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 909831586185822270) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507029) (lf 112155286781963) (lf 972886378143219782) (lf 119307280507029)) (node (lf 4362575901) (lf 8265105201110486532124) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 9150620994035402981440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 8191029983444245594120) (lf 3424565) (lf 3424565))) (node (node (lf 6644129827) (lf 1080980468130512980) (lf 6644129827) (lf 6644129827)) (node (lf 5973352519) (lf 8855392013067104190508) (lf 5973352519) (lf 5973352519)) (node (lf 1108016365720617126) (lf 1080987063388291168) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441003) (lf 7010456379322219577356) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 738667311682322444) (lf 286727)) (node (lf 11476983971) (lf 117653784674315) (lf 11476983971) (lf 11476983971)) (node (lf 7047012361) (lf 963864885371519020) (lf 7047012361) (lf 7047012361)) (node (lf 8121098345) (lf 9150666050922397696102) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 1008889885857349643) (lf 7305676347593705472022) (lf 1155085)) (node (lf 33538393350187) (lf 819749700382326808) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 9150548929844295155764) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 1130522263792844822) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 98965106671668) (lf 972868785957175334) (lf 14161240211)) (node (lf 16174817457) (lf 8486511163792654336024) (lf 16174817457) (lf 16174817457)) (node (lf 135804116066455) (lf 126456051875942) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 138001460822078) (lf 3293443) (lf 3293443))) (node (node (lf 14563877013) (lf 9060433978) (lf 7969930299621600002122) (lf 14563877013)) (node (lf 35738356244527) (lf 1116978477548650524) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087631) (lf 8855392030659290234956) (lf 6376087631) (lf 6376087631)) (node (lf 3277113) (lf 6493992579054663139336) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3449251) (lf 7969885229540465754124) (lf 1597575)) (node (lf 12148056197) (lf 126450683035659) (lf 12148056197) (lf 12148056197)) (node (lf 58829174317131) (lf 9150666019036560490540) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742765) (lf 1130496974085505032) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980775231620) (lf 100066027339787) (lf 7010510430214329516058) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8486313005409049673752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329734800) (lf 112162400469050) (lf 123159329734800) (lf 123159329734800)) (node (lf 1126035161941164210) (lf 137999044902938) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 99516339658901) (lf 1008905281906409524) (lf 7674755355251759988778) (lf 99516339658901)) (node (lf 3557187621) (lf 8264916049926136627228) (lf 3557187621) (lf 3557187621)) (node (lf 5973401625) (lf 1117009263874179130) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 1130534361642156102) (lf 3244303) (lf 3244303))) (node (node (lf 85772310036618) (lf 918839882200645643) (lf 85772310036618) (lf 85772310036618)) (node (lf 1441187619047702576) (lf 8264952087519248678956) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025212113) (lf 8265105231896812109908) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 6272586620770541846548) (lf 10000343173)) (node (lf 15503581351) (lf 1080987064931844192) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1035926877187293236) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 1130500272888872972) (lf 7449960527) (lf 7449960527))) (node (node (lf 95667176423558) (lf 1035913685531148316) (lf 8781559990880253329434) (lf 95667176423558)) (node (lf 11879702699) (lf 83568923983896) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 1080969475899916352) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577650871) (lf 1130517866820010022) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830433718291) (lf 105565331185728) (lf 7969903271426765963326) (lf 47830433718291)) (node (lf 855784546461073558) (lf 9150395794262824747036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509721) (lf 918839883140268096) (lf 123709622509721) (lf 123709622509721)) (node (lf 3473693) (lf 1130534362850115672) (lf 3473693) (lf 3473693))) (node (node (lf 4228112411) (lf 105562445267008) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 864785690750566444) (lf 15235375299) (lf 15235375299)) (node (lf 15906660517) (lf 9150666041026793046100) (lf 15906660517) (lf 15906660517)) (node (lf 3473749) (lf 972852293282758664) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 100065759813656) (lf 7969930269934786052116) (lf 1368199)) (node (lf 32438747504683) (lf 131950724382826) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 8486421107193269551156) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 1130507970007253012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1712273) (lf 918828891043889196) (lf 8781587017975575740452) (lf 1712273)) (node (lf 11215908654132681342992) (lf 7896161310237346398232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 1117009268035223636) (lf 1761367) (lf 1761367)) (node (lf 7986864223) (lf 1130507971886301232) (lf 7986864223) (lf 7986864223))) (node (node (lf 13745439023113) (lf 12214681611) (lf 7969930296323065118788) (lf 13745439023113)) (node (lf 32439015923739) (lf 7822284264148849655836) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224209946) (lf 8855401031261475225664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375405) (lf 5534689829625983565832) (lf 3375405) (lf 3375405))) (node (node (lf 123155772539024) (lf 1117004867103031372) (lf 123155772539024) (lf 123155772539024)) (node (lf 6912925767) (lf 9150449846254446313516) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563847118798886) (lf 1080987063388209242) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 8191020978444014092300) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 7305676342096147333132) (lf 286739)) (node (lf 1351717) (lf 1008923973604081750) (lf 1351717) (lf 1351717)) (node (lf 7047159877) (lf 94565114265644) (lf 7047159877) (lf 7047159877)) (node (lf 59930564976683) (lf 137999716098084) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 24740957888517) (lf 1035911486507892760) (lf 8191210135125922136086) (lf 24740957888517)) (node (lf 26941055082509) (lf 7895981166252251250712) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 1116991671688183860) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 1130494776270176282) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 918833285130780683) (lf 792726999885283370) (lf 29139004497941)) (node (lf 1466419) (lf 9150620972045170425880) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 136351656640618) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 1130514570298343492) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 123154631229498) (lf 8781623067663315697738) (lf 1269787)) (node (lf 4228341791) (lf 9150593952646429409308) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 9150548943038434689100) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 8781397851398063046664) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8191264172823892541452) (lf 1335443)) (node (lf 12148121765) (lf 7114276875) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 954863188640956468) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974509) (lf 1130514566271811592) (lf 1974509) (lf 1974509))) (node (node (lf 385041) (lf 864776899690758172) (lf 7453250302382673575962) (lf 385041)) (node (lf 1062946280693858444) (lf 100065759150104) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 123157516910650) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1130500274499485732) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 98965107064884) (lf 8191327239711350259754) (lf 117110136316053)) (node (lf 3557072917) (lf 9150359765465805717532) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332377) (lf 131948912263226) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 1130525565817438282) (lf 3162391) (lf 3162391))) (node (node (lf 1279055281468424212) (lf 963875882433953856) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 5033730115) (lf 9150395803058917769260) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 1035944469373599828) (lf 15101321425) (lf 15101321425)) (node (lf 3490121) (lf 882780300735184904) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 7305676346494193844244) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1117015860944044043) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386436) (lf 7527136372163099492404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16108085478) (lf 1130514566540247052) (lf 16108085478) (lf 16108085478))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 8781650062872800903194) (lf 5435957261)) (node (lf 11745452199) (lf 7822284261949826400280) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 112162400583756) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121032793) (lf 1130534359494672422) (lf 8121032793) (lf 8121032793))) (node (node (lf 10256777031044749778950) (lf 116560447463508) (lf 936853183077679166) (lf 10256777031044749778950)) (node (lf 1107989974220062870) (lf 954863187030343708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762026649) (lf 8855355995265201438784) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227941) (lf 138004682096744) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 1116998268757737483) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 1008900880973905964) (lf 5704884293) (lf 5704884293)) (node (lf 15839543460) (lf 1117010363385856086) (lf 15839543460) (lf 15839543460)) (node (lf 3424599) (lf 5534689831825006821388) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10268778629) (lf 864774700667502616) (lf 972858890352525332) (lf 10268778629)) (node (lf 58827831894059) (lf 1117024657037197323) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 7896161325630509187124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 1130522263658627092) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 94567328858156) (lf 7305676356389798494246) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 9150539907251877609496) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 47834326425623) (lf 117659958853718) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652382) (lf 1130517867491098672) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5972893719) (lf 131953610285168) (lf 972885278631592004) (lf 5972893719)) (node (lf 11584825526706189451290) (lf 8855301932278463594524) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 1116998268757950528) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 7674512142180183867400) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 116557561413716) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 918828889097732140) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805726941383) (lf 1117019159478976602) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359079) (lf 6272568601973985820684) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 8781415867995595816972) (lf 1106053)) (node (lf 1315079681447600132) (lf 117654858416139) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5973352457) (lf 1008900881645305900) (lf 5973352457) (lf 5973352457)) (node (lf 13355938164705535475786) (lf 138003608412254) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81000834017446539126980612) (lf 1116976278524854283) (lf 7969885235038023893014) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 8855211858086892765208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7584096337) (lf 9150593965840568942644) (lf 7584096337) (lf 7584096337)) (node (lf 2023635) (lf 1130507970409906202) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 954862086377865268) (lf 7674701312056231444522) (lf 46732801187861)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 105560230330426) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 138001863475268) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 9060565050) (lf 1071971067906293840) (lf 50031738740763)) (node (lf 12886466742) (lf 9150666010240467468316) (lf 12886466742) (lf 12886466742)) (node (lf 15034212566) (lf 8855446073854818779212) (lf 15034212566) (lf 15034212566)) (node (lf 3244351) (lf 7305703361494888349704) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3441021) (lf 8191327223218675843084) (lf 1089541)) (node (lf 1324083581831888902) (lf 136348502523994) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291233317385788735498) (lf 1035927981933772852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941677) (lf 137997836943368) (lf 1941677) (lf 1941677))) (node (node (lf 647199) (lf 954848892238331932) (lf 7305766421785276301338) (lf 647199)) (node (lf 4228259887) (lf 963870386016665624) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 136351656640570) (lf 6107619411) (lf 6107619411)) (node (lf 974951) (lf 1130525563267301412) (lf 974951) (lf 974951))) (node (node (lf 117110136283269) (lf 1080962875944468532) (lf 972874283515314224) (lf 117110136283269)) (node (lf 12148162708) (lf 7527082315773431414812) (lf 12148162708) (lf 12148162708)) (node (lf 8120967257) (lf 126450951569466) (lf 8120967257) (lf 8120967257)) (node (lf 3293463) (lf 999913474338046032) (lf 3293463) (lf 3293463))) (node (node (lf 10537361557) (lf 105562445135936) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 954863188104085548) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 1008922871877861460) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375437) (lf 8191246156226359771144) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221798021) (lf 702645114081869848) (lf 7305793440084505690132) (lf 13221798021)) (node (lf 11879620745) (lf 1080990361923141643) (lf 11879620745) (lf 11879620745)) (node (lf 12249124497688531337228) (lf 8265006135112823734324) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131957436235950) (lf 1130525561656688652) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731940489) (lf 810742500255236140) (lf 8781415881189735350308) (lf 9731940489)) (node (lf 16040452263) (lf 864774698452910104) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 1080976072969683020) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712122584) (lf 1130512369530224682) (lf 16712122584) (lf 16712122584))) (node (node (lf 118209782161559) (lf 117659959124054) (lf 8781623061066245931070) (lf 118209782161559)) (node (lf 8120606745) (lf 1035927980323160092) (lf 8120606745) (lf 8120606745)) (node (lf 1117012018962530456) (lf 8486457142587358347328) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3260711) (lf 6272523563778688778248) (lf 3260711) (lf 3260711))) (node (node (lf 12953297041) (lf 112159514902604) (lf 12953297041) (lf 12953297041)) (node (lf 14295802051) (lf 1116987273641410604) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 6272559594774731063308) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 954846693215076376) (lf 7010456384819777716246) (lf 106507)) (node (lf 90068884532267570048622602) (lf 819740904289173528) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 954862084163272756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 1130494776001740822) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 94567328989228) (lf 855775195645329446) (lf 10134659219)) (node (lf 16174686383) (lf 963853890255241240) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215052822) (lf 126456051843162) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 1130534360165761072) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 105557411708935) (lf 8191291226307494019142) (lf 5972893705)) (node (lf 4094124061) (lf 8265096193911231774748) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 9150593972437638709312) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 7305586267904576503816) (lf 3309873) (lf 3309873))) (node (node (lf 3422871587) (lf 116555346771979) (lf 3422871587) (lf 3422871587)) (node (lf 5973270597) (lf 8265096202707324796972) (lf 5973270597) (lf 5973270597)) (node (lf 1108016365720846502) (lf 1035951066711900256) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 7674521151578461880332) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 7674701295563557027852) (lf 1597573)) (node (lf 12148056227) (lf 123154362794074) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535097922191368) (lf 8855473077860397006892) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13355938164155175485482) (lf 1130485978969063432) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 810733703893778460) (lf 7969930271034297679894) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 7527082313574408159256) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1080962874132480052) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 1130517866014703642) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 98965106933812) (lf 7969885246033140170794) (lf 117108257235091)) (node (lf 12282388627) (lf 7527046286976412385308) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 112157300195386) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 1130522267014070342) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 131950724382778) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1080976068272013388) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 7969849198544423469064) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7305586274501646270484) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1035951068658057312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624688778) (lf 864790088797077556) (lf 13624688778) (lf 13624688778)) (node (lf 7584211051) (lf 1130488178260787212) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187975) (lf 85771235835932) (lf 8781505947684724785178) (lf 1187975)) (node (lf 7449468971) (lf 100065759543320) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 105565330817088) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 1130507971215212582) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230218758660702340) (lf 12214288391) (lf 7969885257028256448574) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 136347495776314) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293467) (lf 1071971068376105040) (lf 3293467) (lf 3293467))) (node (node (lf 10537312397) (lf 1035933476472012864) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 1035927981396901932) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 8855473099850629562452) (lf 1859779) (lf 1859779)) (node (lf 3178833) (lf 7969930263337716285448) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 810731504870522904) (lf 7969885233938512265236) (lf 319495)) (node (lf 11141415048) (lf 1117019159478976523) (lf 11141415048) (lf 11141415048)) (node (lf 112713566560397) (lf 9150449850652492824628) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 1130488178797658132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187977) (lf 94567328596012) (lf 7969849213937586257956) (lf 1187977)) (node (lf 35737416622125) (lf 918817892907712536) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217428) (lf 1008922876978135124) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056429) (lf 999892583617118250) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 123157517262944) (lf 7674737355146901635140) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 864776894657544220) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 963875879414054976) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7453115184498247565320) (lf 3195179) (lf 3195179))) (node (node (lf 15100747921) (lf 112157300195339) (lf 15100747921) (lf 15100747921)) (node (lf 14295801989) (lf 8265006130714777223212) (lf 14295801989) (lf 14295801989)) (node (lf 56631493189671) (lf 1117010363385987158) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 7305577262904345001996) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 83571944144920) (lf 7305658333195195957270) (lf 1155211)) (node (lf 94569476931722) (lf 8264843990133075312664) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 8265105214304626065460) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 1130511268676403222) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 891803992664358950) (lf 10403111059)) (node (lf 106114751766673) (lf 1035911484024766488) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 1035951071812173920) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 1130514569895690302) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 112159514787898) (lf 8781623065464292442182) (lf 10268893321)) (node (lf 4094074925) (lf 963856089278496796) (lf 4094074925) (lf 4094074925)) (node (lf 6510338139) (lf 1080969471202246720) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 675614717875765256) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 1117009264881107028) (lf 11208532131) (lf 11208532131)) (node (lf 7047094343) (lf 9150539918246993887276) (lf 7047094343) (lf 7047094343)) (node (lf 9076870067985174806694) (lf 1117015860944126048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 7453178237092054122508) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p39902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2417d80ab8dbe0aac157808305a202aa17fc0090dbe02f4060839905fe03641558dd3855e02ae100828080134a3c7729269257e3bdc1448e5b01b24a3c77292bf1dee49a41448e5b00fe0a1475c804f24e6027c0df8e7303723aa405581ab001102ae027816502e201cc71c4009a4d24a3c77292bf1dee0a2472d807f050a3ae4027809f037e39cc05182b300f603bc05580091d1601740e281490e661c0439380bb1ba649dc799928b9e96481e23c92a0801302ac934928f1dca4afc77b82891cb601fc1428eb9009e027c05180091ba63ccc2af8f4b23b63d042cc84fd1e8e0ff42828f2680133bdc1448e5b00123ccc6e9d20f08be116c7938f1907ea3d025bfc0bb0f671ce40d0c82f0e49002677b82891cb606fc73980ef08820acc03f807b0dbe2dfc7a0867d08f200249458f4b1ba61ecc382873d034209ac5808df103a60b8c6b54dd380f610d4218826b07622b1c79381d5240d00260ce87390e7a1bf438287250f6602ec004843096ff11048ed84671e963c6493b81c9257902ae95f8ef724d22dfc79980d51e82476c7a580ab0abe374c74552bf85960ea41cc4dd38dbe3bdc17280d11c7205fc33d8b0296ff49a49478ee5010a374c1cc82cb16fd374e6e98085254749cc1c980c69ba70214934928f1dca0e5c1d48b7f9dee10ec14480d5254502ae2bd80ad015649a49478ee500f61a74349814524ce052439886fd0e72066c0ce826b0abe3ccc9078f270a2613c45bf8af703aa15fc6e952bd875e0674218873d100e1eca94dc0bb25361caa95dc081034949ce34f869300ca019c1a69272a5731be4387806ca56f03dc0ad52b5829208dc959c735100e1d5a958c14900da4abe39792ad905a1c3a955c44108614a3e041928ea5530114953c17f00e54a9622d843aa5473d0422d8e5aa4cf03ac0789266a543476c7a0529f810a10fa94ec73703ea4a6e11b92998e121d6294bc399252b0b541a6529390861fee41a87faa5231d6405d87090e554a3e168827ca51b476c7a5528981024a2293dc1f5046d49b694585951e9549a69348397073e49c4939927b01860ac416a82cb05a23b3c77b8ee500be07d403d926d015a0b9c3b886f90eba09cc9458f4b0b2a4a3475481970322076c592528d83b60692945c1cd03923a2c754928981fe06a2936c39f24fa3d048ed8f4b24ee4a1406680d11cb638e4936809f250f074c039528585ce4a0e05d92818ee249fe4168722a4fb035417387710df21c8c05d847908f649d293dd269073949e6026809ea4ef121c24192759e4e483c7995273818a0e72938c0c1073949a6934926f8d261b4a409c66d0e171c2c409526d8dbe1a6c024804b0ba549ae35886f1236f46dc36852698dbe1a6c2e785cd24d63d3c30286070dbe49b471c825724d219ec60f526d9e9e101c793926923b949ae34d86df0b9e17349348c211e9e1b7c3018c270cf6477412b8f27080e38e2934c69b0d2609242fb5267a4c63aa2932c2290669498e04081a8a4c31a7c349834ca4bf0b641cc525d8dbe0e4c183925b8cb219ea912c537092e181c91252598ae6137292bc5410da91c36386882aa4ab055c1a652538d66181436841af832a06ba928c6b10de5493e31086e48ef720d43bd524d824e48f2925c0e703d5492635d83e709e548f618b83368b471b742d1923d1065491e36086d4a48b080c01a52438d7e152436a52418b3e48fe3e1923d906a1f9291dc4b90a861df62ba812909bd081636e82050ef948e625984c8a46f1d143e2c8270f891f4e3e988410e8148d635e86d2a4671f6c3f58790a4631f04917c8410fa548b627987c10f9b21043e6430b904e1df217cc30b05f2031a915c69b239948a62b9863507b211b2913c6ef0cd620fc420880ca44b1b44911c59f2443209441387e6a43f173490ec6e309b9486e35585190962131a90cc01b00620f8290bc2d104f5485628285010211484e2b681e6a4230efc21c520f810a0efc21f520d82f203dc09c520ba4163efc1ff8fb4a41748147e184031f6548263a8882d0ee1481e2828590a40b10541fe8fb8a40701a41f786c307d9480603180df030a01ca3d3c7a723ff201c39a4205904e20da101c203040a1a9a8fec06907d947ee35f8592a3f3018c07391eca3ef037c0bf81e4a3eb19e434082cd018d41862b78472a08b41b482284eb20c11b5e35e86d6a3e700c41dd83bd02820ccc35351f181be05fc0f351ef81be018c8f6c18b00e547ae8ed91e2a3d315bc23b51e7817e07aa288c5af095910e604284388a17144434b850aa3cb16cc37251e39c5e157c71a51e1845217528efc50d0a161b0c8ee51d5810a0ee48ea51dd80d20edc1f751db8b5e16528ecc06307dd475e03180e300e5475622c8438a3a712fc26086a523a30cd48e7c233043e00d28e6c5770dc9472e21586250ac6472636e87d3238f210441851c585a609f28e1c6dd0ed6205441c51c18c7246fe2b786e4a37b1a9434b8249069946ee2158568a37317c48d651b7904246d6420883ea36746cc6dc851b1ba946ce290852d1b5546c625d84bd006946be8d786270452327a8d7c22504522eb28adc62b05c619c287ad15b2282178c87a51ad840e0b3c12751ab8afa12dc2b151a98a4a14dc6b051a78a4a14dc67551a59ad2147c6bb51a385c618ac14a46d18d521b428d0c493092e36628cfc3e70839) (ReplayFast.packedGroup 6 0x7d498a8e29259a3a5411b80f10eae1c1439a816b02914c561768ebd0012476498b8ed103ea39ec96580c9015a0b0c02f8063008a4b3411b8e950eae03c4382873502924c4e0b28072a5b709ac69c52d1876213c41f452cba3b201fc1768ebd00124c5498b8ed12632031496592d125b54b2e0fa93090586017c9448e95259608e42eb85e31dd6483c9898eed0176184c39286fd0f624c44779855f086e0eb41f752cba5123a5498482c300be1d543808727259602ea98cd1d900fe49cc96c531780fe1a7c34982d104fa0a841ce8281003a009406c834d254e096298ac07900f63a54768926305a24c3e0178280a5b74c24161805f01761c9c380875525af017c11b927b03de3b441688280a5a34b3496b51d980124c241768ebd0586017c0558e47251e01dc76891d9072e4b6c98780bb25a24a2474a92cb83923bcc8ed92cb1ddd4c4e9448e9503923bcc988c5050b314c3e161805f261b1c9c985c7010eaa49ea96dd1d901564a3c7688e4705da3af400486df0d26033c0658eef1c524b6c98580490da619ec77a91f90bb63bc43678e050c7e381a985ce471d5e0a349858eeb0bc62efa985ce470dc21b7c90791dd1dda3ba423a861308922fba96dc69b0d2617da930c04b00e5476617680090d361a4c2fb92db1dde3af4055928f1da207d4161805f046e1d5438087270d3e1a4c93091d906994c26242848925ff3bb49078eeaa3b3019472380770d3a1a4c8ed80e71de6122c05d80cb1c5205fc97f8393018e0064014802d23f205748ec8508a5ff4a2437091f72402070a930d26125123a540e491db1de54b6e75e80ab251e3b440fa82c300be08dc3aa87010e4e391c03b80cf08fe02ec93092891d2a072477992cb8b2a16642d685051de20ff477542ed80120b5496d80ab25fe0bb41cc839d0682092496592d19cf64b5c0e692bb25fa3bca965c06725960a2496893070dbe19f498286670cca3cf2982cc1f0c8a308a965c6df1c7a07140e68e3f1cae4aec0db91db03a638ec33e8e5302d2199c586864516210bb600492ff057e01ec96d80ab251e0b540338399073a0e7c1a0824925964c1471e82ed050a39041298e1b25e611fc2458e5323b6395a176ce3d00ba0afc03d92d105da394c983c0e7018d4c161cf8289000e11fc24592d1018e039c0f185951e714b4647b864511e54b2e15f807b0dbe391c73d805d2596476c33e8eef019e11fc05d93050e4a38a437e82530ebe3abc77a828d03e6198c13a8645183d4b2e73d82bf00f63bcc24593051c52094c9688eaf24c64aec0db80eb25963992982c05d0072032c981c16b25854b4612992d12403011c900400780f60a240668006a603483c79052ffa5b602ac94780091da2391497f80cd00ee0ae416a92fb07320e741cf83411cf2001c979828f1c4e094c75652ffa5b602ac94782d507320e741a08e7925aa073495d8ee125fb076c2ca52fb88fe122c76d92f9a3b63b8297bce9b241e3a7297ac0f125c54bce02e80d102d602ec39187270df21c04387873325e301b4001814885db035423f82eca5df024c17392ed8e364bae4178772a5d3021406352e3a5c602ea973c81f0e654b96399881f0e4d4b8e39491ff02910bb605d86670e560bb4384c7090eed4b8696f8ea5039a39d296fc1c503923a223aec4071de9001e15c82e7250a1dc4003805d00c21be473c8e810eba483c13a86131d054b7603c807b1d254b6e16a807f00ce4b6606c80c6a5af3a540e28e7aa5ab3a4c0e28e78a5a33a547578e7b1cca03c4965527980fe06fc93c52cb80ba0cbc0b4835b02924b1c3c052c98f6210ca963c82d0e5d4b0e036927f817649fc38752b58c8e02ea39ec8070e7949a6103828085ff0e7c9604191a4120b9a004c00903223bdc16582fb073106460c8926900fe0bfc00486df05ba0aa41688281004a031a951c50902b949b615a926780be4a6a0c8d26900120a8c77b82a11dca0acc03d8283254606ac95d8ea903220b541ce839906820e7c745825300ba071471c80d124f90646934800905463bdc9338e3901a20a847728ecf03ea017c95182b300f601fc17f828303224ad41cb839f03c249b493e52b59d9e017c34f8693069a08dc96392ada55a1d420c8c0d103564aec75482b300f60794964839f0df21d74139819124fb49f49428f4124ee4a32933d26900120a847728ecf03ea4a8c0d592bb1d52013c17f82a31dee0acc031807300be05940bf8e8b24ce071495a52a3a546059493492cd1d524b2c9618e3900b600241518ef705423b9415992d10df21cbc3a8927b1d9e0d04745926725a707140a452d1a5464b2c934800905463bdc9618e3901a20a8477282b305061a7c349870f0ee24b1c173839f252d4a8e934800905463bdc9618e3900b60a8477282b305fe0a0c951839905aa3b3c93d87510df24b22951d269259601fc17f92a2a59f49cc06352cd83724aea964c0d100b61c3c3b882e7073e07940df92c8a59749a400482a31dee4b0c71c80d100b60a8477282b305060e5c1ce839f05aa3b3c0fa92c0a59339cc01d817100d94b1e02d816502f201b401d8e72a58749a402782ff0d3a1a4c9618397258a05fc0e9818b03c23a2c7a385951e9614342748b50a58b018c03952c3a4d2013c129806305fe1a7c34992a706994b061739209046d4af64168750a4d3002405582cb0732)) (q (ReplayFast.packedGroup 6 0x17fc99153278bc6341a991c6930d3e0d3436f867b25d9116e042920f0876393422d8f1ca64307c411c53158ebe4bac175530d82d22afa954c2ed0156060c16886930d3e0d349548009261a1c12720c2851c814c3636f869b0d2619ec2fb92ed0c263b8c97ec6650bb63422976cd0d0c82341a954c00901561c1417686df0d3e1a4c1728ebb0c260d3433d8ecd0cca3432941c03b00d917860e281cd1d1e3b2c97e92ba85cb0b440c1c69f0d260d341ce40ab85da02ac0c1428b9d8a178c78d418383060bb414582e50bc23b127a1d2ed012d385694182ea8bc30bb4004920f0bc1162606a80cd1d8e4a9472142e580120bb40c1828b0b121c1417280090bc6176c7914837a61a02ea145d28903060bb4004828b1d1e176c753428b80121624309818305da0a2c41b8ecb2622178676185d91d990a2e004858925124b740c18705070a17842f18f4325520a2c14393091c2a4c4470b51c78d221b748e38818a6134b6c37953058d52494496dc6dd238e20fa96bcf1d26223ce2964ce4d2622395a954c1f500be184c15c827525471d7c37e875324f53d0e0c180090b12184c41bc6df0abe190433d8df08e0320dc36e4589a5124b740c180090e0a0ae41768ebb1d26017c2f18ed7241e4c442c48ed91dc212140e4855f01761c9439386fd0e021ec43aa82370bc63b5c9078ed9090a004c32284369bcb0374138c04f013d060e94480090e0a0ae41768183241e4c4413880ab1d763b847498ed90916298e03e858900be4c449914a2b83920a8615080ba8b13019406480d1019a389c9548e4485431c9c3808755047902ae04182d104fa0a840558065008a4cc2138c18326224a24004870505720bb413882e50c26201474785891d95201603d805f03ea476413a87530c8720bc3af458980120bb4382818305ca184c34d86930abe160e2fb8dea85cb01ec988920f2512019474e8ec51e5e07240fa848b24da032406880cd1c5e4aa4727427180f64c44907928905720a0c142828904e2196c33382e305ca160c74e8ec51e5e072402f91d909164a422c1c4850c2620142c1805f0c8628aa2c1c4850c26201403d932100fe160c380875523b23b1c7478eab01ba157c02784ad14c635aa2c1c07f0e4e02ec0e485830b123a3474f8de51ad6013c06e8a6383b6027a402c07b1cae3adc7658f3900fe013c02f80dd0146476422084670ea63c5437e83af259109c69889289057209c424286130c962014380875514c63b2c602c05f23b1298e36f867b14c637c48ec86438abe3a3a138c289050a0a0c03d9311241e4a2415c8e4f1d3a3b147598f2f00be4764027848b03921d4c3aa86fd0e021ce439388050176192c06a826b1e5601fc90792891d3a037404f931103563cbc0e4819b01de49e47354183a512002438282ed0dbe1a6c34985ff0306301413886430cf63d0a321c285050601ec98482b90cce4cbc172826b1bd64a8c32180dd254a4b5c05d81970b12476c75252d780fe01ec98487250e4e1bf438087b10eaa47647618ec51d560ec4219804f26294a8e03d93091d8e3c7474f91d909124c9c3aa4f43a5b6380a138c6df0306099499a8c05030601ec17686930d3617fc944870500121b7c6068bd1183a3d0c13886130c8e19f406e92a51d8a3a740cb819524da2ca4068932b23d5301638280092546301423f848b09123c748ed8f20a5474a24032869d0d26032406a80d1019a394c70d91db02fe4cac03991f1003616d49514c058156060c03d82ed26121a4c34d85ff2512002438282b9180a03041cc92d703c60a242ca9320980b02ac0c182ed0d261a6c2ff92890e0a002436f8c050cfa3d0c1448e4d1c7e394c3338401265a4cac70d4f43983a18fc9824c0580f64c2494482b90d3a1a4c8ed93210512303496b933d0daa14246108c050b0a14947a1532180f6390c71f8e572642476296bc2b9181a2f4460e863f25ad060e17686930d3617fc944818305423a4c76b8e272672100420283fb1db63b7476a91d51db2039c8ed933d264a3b842af8a28a67b4a2403286e1030216d40f681e707264adc0e1533b8e4620b438c5339a672060c17682a11c4e3b5c03f840107f63b6c76a80dd08ce0144051533983060bb415093378dbe4cd611282a88543020c168827d054202aa0c1c0650306020c168827d050202ac00e933181ae4a9a0c1c2ed0d261a6c2ff928900121c1436f8e930306038c99593310cf64cb2999c07f008a027a998c6651dc54cbe31f8d36a65b37b469c819517214cae03292a724c31b8402280470385060e0048ed709124a2496e82ed26121a4c34d85ff00ca1c1415c86df0cfa3b6c06a86671bda34e496b83fd07ea030476e8ed503064982994c48509123c6a993c701032e4c72992c065018d4c8e11e8ee126431d540e4931f8e024c7639380ba854301fc168827d0542096298dc81f0f494b5e9448399073e0bbc3b886f90e461d4405d823d25ad4c6677186cf1db94c5e2ca8508a613017c0308ec2a5af065c74752cb83de0a028ecc1f504711c16176800923b24b2c064870500ca4aa475e93171da207d49448e95019202a403f82c31c52034c77791db04b23bcc02793090dfa1d4c96b530980fe4c243af87b1254a3bb4309855f04ea10d414193158882028a952c07f25491c1696580ad23b200241768ebd0586017c73d93171da2) (q (ReplayFast.packedGroup 6 0x4b340e9933905562a5473d81691cc9099e08c869f0d26099c9a9880525124d7c1cc834d05f60c1c1248c230ca24d4460e48058232099c9a9839d0232099c9a9869324720bec183928f18463a4c40282490da63a9c60e86011849201674782bb100a175c9ab52398232099c3c5d3530731099e133869f0d361a4c36f878b1d2e497417d92391329497634f869b0d261b7c5e09239a6c60d224cac38919891e2e944869f0d260d2c3c582fb17811e2e34f86930696331413383890d3e1a4c1a582671782089467c8e1306e21a7c34983351d6230e4197832706aa0d4c1b58d0f157e1e2c36a854f1082145467187c12471099e5e982fb05e2345c1cc925c82331a7c349811904ce4d3c9a9899525124d7c1cc834d060e092469e8d3726af19449a84995a69e0a0c9478267023226644ca8e9326ca3a3c15d81f51c814d3e13381190d3e1a4c659935704a20d2292ec69f0d2632cc1a48251066a1b4c62483551a7d099e08c826724ba4a2434f8693069632ca92ec11904ce3a5c74a83ab1cbf0e8c68b4e41a54609e2133c283251e099c7498e95050a0a247468e3f009e4d4c1cc899b01b2027c0e98e411591099e9a9899b25124cb49a781a5073239ec732816903a62b2208cc69f0d2604649a9826725124d7c1a6839904924d9492e80069c8349e472f817102ea38848f78ea090971ae42c086f284cf04649a9839907520a0c9478e9324e64d4c74a82891c7e01fc96c41199c823a5c9318e411d2e4a2473e805d05064c4c769826726ce3afc93d87590fc21cdc08c87930f46212c07580f91cce05a40a4814d039a1ae4379536785064c4c76993651dce0a249668e48a6cb1a6c36f936384a2173a9b0ceff090a3c2a989c08126254d7e9a9839ca62709fc986c02f24c53906720838505061a7c349838926260204944834b198a0eac17a81a9034a09f407c81d31cf24c34731531385063a4c989808326bb07bc13f411986ea04641c28e4106de0c4c18893132512020434f8693069630e419b80f903514c4e1418e93010609fc13e801d0066080410380c105620b1c169843f1d1a3a3c74a8ea91d3a0a3c02f823700fa121471f875901461f84220872b0f6a10cc1d78e9908ce3a7c06a838f017539061c2826726260e3c1c493570d3e1a4c9ae935f04ae094471083491d1e1b4c753805b24f6343c3ac83570d9e1f8455f8ea10e6e06040c38e411ce94d7e34f8693075633141a482491af21b4c75386051b014d769ae83ab0452316a9aec69f0d2609441a4822918714d5e34d93558dbe173a989c38507124a24040869f0d260d2c66286d30352069468780f903a60cdc55f8357187104661ba836b06da0c54188826702324d5c9aa8e2126ba4c4c71f828d05123a3412b8e94a6bb037c9a98283257e3a541448e3f26661a7c93c8399066e074c5545313808a035c0319312a6af0a0c74b8e2b0e5a392406b81b926651cb614682891d62095c7734119a6ae3a5c04092891cfa06a496680f91c92399c065816726b6016c036870f0e2220b441787510e5a49ec75f81191c920a341448eb104a23b9a08cc08126b2399c08c81ab03494d660409358a6b7020401c803b1c92399c9acc0f90376069a9abd35326aa0e641d482831d2a0a241428e3f1d1a013c03f869f01b249e404f8e5f066e074c0b88aa8a6ab4d4c34f8081265a4a240d2934f07320cdc95f81d31cca39ec0b48aa8a6a70b641658006a6a31904004534fa5121a7c34982dd000e0b641ce8399069a092492ed25d0ca149e606c9278906320c436e483f908220fc928534d9d26184c74e51e3a3c638829a5c6df23b64d263408654a68f03c4055534585ba001c16c839d26720b74939869f0d260d34130825b01be4d0e0bf804900e54d0634d8693267f17ec32c533d85660ad475d533985ba001c16c839d04921962998c48709060b92996c0f924c539060a480f101da397a389c7131c823912993ced9241e3b5a97dc08305a20a040f7926ca55310ec22d844100720252943c1f50bc608fa941c05f24f608f42f18ed6a4e3207c3aa51ed82ce052273fc0d1019a386a389c28f05123ab2382c81f0e251be602f92828bc3184c76242e59d8a483c76140ab80ba02ec9728150800f0bb4004870501564aa417280071d89162627384f10b323b2a003d20f1d86122473b805d0b120ae434f8693069a0e5c0c1839f05a2178475d800700f6390c05d92a50e463b1c37c86670ee20bba172c2e50156002438282ed0d3e1a6c3499273069a0e5c938818301860b44996920f087e17fc00f80310772498c9438e811cfe0fec1fb8e1f23da3a1a96ac0d501754a1e96e920f073e0ae49938ed725aa3a4c97d85e325e633dc6588e27032a4a1c5ab532780be0ae493d87510df21dc499380d5019a116c2f18cb10c7e09ac174532d85da02ac349869f069a4aa400492fd0e094c9e15c93238c7e0bba97ec6df0d361a4c33d85f725fa3cc237ec8410f150b9605582ed0d3e1a4c172834d072d0b9637e92a901560bb4004869b0d264c8c90785ff264e0b9475d5327a41e1a7c349834d073a0b449938ed6a6470b9476c46fda55202ac004870505720bb434f869300f60d34938818301864c8c7418ec500ba07d493d87530dfa1d7c13a8283050a0a247598e4f24f2013c04f8e6b03a64c32991c2ed01561a4c004869b241e) (ReplayFast.packedGroup 6 0x6641368f0505b20e741cc8341073e3b2c38e86550cb2196c33a85d70dfe3bca38ec2d90732016c37086df1e72034c936871d1e5d49b679c807908f249b4a068ee0a4db3ce423c8079010609f497d82fb1de509b603c86df06ca3b84041935105a609f4a0182811d963cbc0f78201058209b4a038f3884db016c069847927f90666032805b0abe4f9c0cc93d905b20e741cc8341073e09b4a0986550cb2483c32d86750bae3b1477686ff81a20ad49ce426d80ca4f9c0cc93d905b2157c0cb80790dc21b7c13686ff0e3b021421d843f018e0ee406c84768dff3cac23e940e84db066403293e70abe065c93693d708fa500c795419980ca4f9c2af8199032a065c03c805b07c6121ca059411091a504c9dd8eff019600e4042843b087e11041d680950e3a1c6c40f882f0dfe1c9400a826d0175504e34d869305b20e7432c83410bf550460cb855f00ca4f9c1f18487281601e437086df281e021421d843f077211dc043941105b210049dd54118dbe01e40cb855f090e503c042843b0dc210fc1dc847700ca4b62a07c05b1dfe3cac16c80d3073a0d04762940d857620daa05c06524da4fe476c8ed3010a10ec16c865528131284063526d80ca1b8436f926d010a10eca01843f1da60ee416c92d908ed49b603c8ed91dfe3cac04182d126a209f41cc80d305023b140f7926d05f63bb29f3c55f032e01e436f836527ce4f5c041935105a609f414081ef0402500c9ff94078caa031c33a940581ba0abaa01c08305a650061408033087d4ffe02d8f2b1d8a034c23e82c127fb19649fdc5d725214f9e1b2855f032a065c03c805b07c6121c9fb848d01ce4fe476c93e7010a10ec0658039018e110404a82b126754fde2af86e10dbe4fdc042843b087e0ee423b80d90802031c1698edaa7f31a6c349808326a20b4c99f53f788023caa9fad37727dd4fce32a938d1dd619d478e53f19e9613c474553ef9da64e8e9d18ee0a7db396c9528f40a7d73ccc9f4c6ed1e5d4eee7828f011c92157c9dd53e79dc2391476d855f254a3b629f2ced10cea3b6a9f1ce8b1e1603c41b281a2a7c339f474193c3086d4e2e376938aa79b0d94309855f0ac24f0c13b82790866385c374838327994f7e744855f1d054f6e9bb8ed7271a4f6a9eed3dd057a0afc77d938d1e154f769bb8ed31dae4e349c453dba64e121477253d5a7124f529eccefb1e0a483c2af8efea7af4c9c2af8ee0a7ab3b4c15f8f0aa7a71bb477053d1888210ea9e7c16702954f360fe81fb0c5a471a9e5c119269a3aa221bc613086d4e2615e9388a7930ee42e653c7887e3b629e2c383238d4f0e15e83650022004c0d1842f04f14f063768ef2a77f483c7975329a6523c9c2408f32a77b1c8c05d53bba54a3bfa9dcd38f056e3b4a940d28101754ede96e8e93276b07d494852f78906121c97b5281a5020bba9d9c483090e3bfc9d8d20f1df54ebe9d782c3058a3afa9d7cecf05823c2a980d3011e5d4eb614081ef04714eae3768ed2a74f184c6968275086a10dc1b083670dce4e9a9d4c6131a594a469488238a74f18b41d983b5238d4e963f0875904714e8e3768ee4a74305ac958539da73a08f29cfc6131da54e7690482ee903720d440d8690a737060c782472181261c843ac5399860e19529cac05b27294e5e1b28390a72b00f403653938bae19629c8cee5053a3ae295cc05b25714e3e15e82b31dcd4e362f88658a717184c7975359807200ec72193591cc14e261628ee4a563016c97887e10eb208dc007800525614bc602d87170e6e4bc293bc48b24ed4e1e1c48caca5734ae4391538585960e729c1c0f1038a01ec1b2819b26ea4b9c39d41a1802a02ec0d086faa7031cac13987658fc21d929bfc2cd0cb14df69be8ea8853b080414e537d86ca3b9214fc07f053e09f299dd33b01751ece1b280bb0f66066a9bdc2cd0cf14de676883651dcd4dde0419350853b020c14e827e8e0b1c1438e537581e205229b9c36504e54dc625b857d0ac94dbe1658398a6db01ec1394e5d86f20dc4624417382e605b472e536b8dbe0abc1569369858e0a029b3c8430f1b20d43c65297a52e0d2a9b1c69f0d260d229afc7650e431f8439042a38d6215fc912427180fe036c1518270a6af4afc74a5351840e0b3c14047078fc21c1a9a7c6dd104620d441953398cea1952386c70d0f914cde91085a0a473210c3eac8350fa9209641388249cbf1cac05d47c39d2e4a2473e4651906a1f0a0d2c127066d046608c82670ca2069472f4773887e3bfa0d2d239266e4a2473e805d1dce06a40d292cd005e00c407c81ab1c92399c03b80cd0082024c38d882f0e4a1dcc99c828105620b4c21f82eb1e163bfc33384851e0202ec8ed81cd1e094ce634f86930dbe0aac1a58bc0a66f4a2499c93370d3e1a4c1a553398d3e1a4c1a589949cbf194474b8e5f267226561cf899519654ce63288e971cbe099c99bc3ab24b9397e72f86510d3e1a4c1228348a597199c69e526997a60e245f14e5f8ca2099c08c92691cbe3a3a934ce97247249a499b8bd307120eac5f1525d932a345a72fc2670ca208d41d58e5ea4731b7c041807f055623da72fc2671d2a194474b8e5f0ca23a5c34f869306922652402c05f24f608dc9658e928ca3099c08c8651268a3a52328d3530d3e1a4c36f808125124d7c9969263034a0e64017834d0502)))) (q (q (ReplayFast.packedGroup 6 0x10a60cc8ecb00423d2c2428079038e016c16280bb08523bcc37f865b0cce3ce493680c10952110424280bb0e4a20bc3d8863f0c8210cc00992908dff020c16280bb0e4e207c3aa849f9c2a10f6141827f03de08da214c0830e4a20bc37d8723105a1c640cc807900b60b1c14f827d0502395c14181ef007239040498429032600520ccc02103321bfc21e849f2412032c06992df2775482637f8021033210f424f8f0b057e021493b81c900f2016c05d8723105a1c6490482ed1dce4f642008f0f2775482601086ff033210f424f82c9263e5014395d2bf1e01127e0e48079093e0b249da849f0592482224fc49f0e5648263769277057a016c05d8723105a1c649078f271dee100404293ed1e1f0a249e88e408e571bb49e3443d8332008421e92090e56034406580d327760b2c9cd472b8042066437f843d24123c2c042843f07720ac490781c900f21cac16594071e1e3b062f183fb1d811cae9f393d8893f032c06986ed27d910f60cc843d093e034406580d327764afc9cd449f8dfe008421e8f0b057e06649079277039201e402d80bb0e4e207c9ff94070eaa0afc042857f08024fdc8ea93df087610fc01380c70e56127c32286411bf9501e0038efaa7ff008493b807903921bfc21e8f0b057e016c05d8727103e1d540cc920f263e4ffca02d20f08024afc77d53ffa7ee3c7298fc085263d4fde15f805b250e3b1a21ec02103321bfc0e4807906ca1bb421e53d78772036c23b443d887a032c06993ec887b3b3c0fa82bd241e021493b805b01761c94417875f04e64f1c77b8f1505120ee472d845f08794f1e9078f27010a10047a0931f81d24f5c21f46ffa63e066404286ff278e0b4421f93d907724f9e1fd8ef8a78f1bfc0cc808528013c2e0048f0a8dff0664042843f07721bfa9dac0d101a64e6e76a92a51ddd4c7e01081992413483c042843f07721bb478acf2707f63c62720c039012d06662af8e412412157c01081989c8300842af8f331c823b6415f9277039201e402d931f0176034477692bf1e294c7e010855f1e66390476c82bf0e4e207c3aa81991dfe161c76292dfa57e0bb2720c0210abe3ccc93b81c900f2390406880cb1dda0a7c7275209a6a63bfa78ac6ed1dfd390602d808326a20a047628025006607bc16192910bae0fbc145458780b649ea0ccc6ed1e6500860cc802104db0214907843f1e420ee41fd8f1480d7021421f8027278e1952010c199004201e402d8f2f00d60ac416682d705b20b4c7798ecb1e0a3b8406881f5038e09b47908587085a39022c3c05b2522175c8ee8f1508263d22136c481252217747a4406b84da0664797802100f201ac32a86751de649b47a48ee10b0e071c96f8f05073a0d0413045878566034432c85d700b6101c790938d1d9607d48ec92910eaa10b440f876104f109b60cc8f2f00f2016c79c80d308f209b415882d705b20b4c7658f051dc2071c41b426d83323ce4069805b0caa196c1368ee10b0e02d40e392df1e0a0e741cc92bf06820e7c7798ecb1e2f0bbc904927a8b0f19642eb81991e5e11e4069807900b61004790938d1d960aec9da426d8caa1b7c041827d0502009406383030d01066613681990186157c0e480790b0e483c21d84591e2e3c342098f229e2f101c1fd8f169e1f016c243931f0e553b5606880cb1c8d1cae02d875507f6476476046ff8abe4c9c1fd8ed48b0f0b4c16b82cd0562016c76c8eed1d8a03442c3864d1e62101c78d91dd08263c3a2c3c1f50c9e175c2c3929084db066416b82b10186157c0e4807904da1bfc907843f07721cac2008777881a3c32395cf1d07f63c4237fc05b1e563b14069847d106d09b60cc82d3018a157c13641998abe072403c805b03321bfc32a86590cb619d42eb926d27be3bfc76c8eed07320344159839f05de1dd43bb881f0fc21d5439591d901763b14243938d1e351bfe37086df0caa4e6c042843b0dfe10fa9cdc6550332157c77f92bf0dbe1a02939d27305f106662af80210332195433a926d27364f7c9cec6550cea49b4073939d018e019c0349340a73b3bb436f93e6a737157c993933b880e3b8a936c083050200949cd41998dc21b7c0cc8085273a10ea37fc027077249b4063419983320af499d41998abe072403c81990dfe0214013843ea7cf01fc72782ab0512237a9e3c085281210ea9cdc6df010609f414080c704025012936d26d08ed4cee2af81c900f2016c79580d308fa02ec393881f0eaa19642eb84011e364e348ec8ec48dff157c0e480790332500c136d3f7264d066676c808326a20a040f793fe8043065c0cc86ff0042031416c826d1e09008674480211e0a0e641cf939b257e4ddc7798ee101a205ac15992f10fc21ddc38ec6550cb60bba010c36504da3b84012802105011bfe0ca819700f2016c37f871d091a4f1c15882cd05b20b4c9dd8ed327663b9c065803905124cec04953c78e3a19549e393df810a10ec21f84a127af009c06353c78dfe157c0cc8eff1e62060c9c684071e351c7637f86e10dbe1c74042843b087e0ee423b8087278e0b649dd840127b14f1e36f871d010a10ec370939d887e0ee423b80270caa031c936c0db0d011c7637f855f0332065c03c93df1dfe3cac16c847d03064afc9bb8eed1db20acc97946ff8abe0d949f380250042009c0628281278d06660cb805b00ca) (q (ReplayFast.packedGroup 6 0xfa420285e327fd07ee9978d38812f008404b80c901a2032c06993fb25be0d94a03807f03f64e6c22d91db08bd2b263098cb288bf0e142bd869f0d263c7479592d700d20d44a068cb30c263d020fdc021012e032c069940700fe03449fd92df06ca03242ca939b03f610ec22f8ac8a737019c9cd5407a3b6394a0fdc3e3084a476c7958f410c2607ea9fdd1db1ddd4b7e8ed92a99ca60a7c76d4f439dca0a7c72d44258d361a4c7a141fb87c61a6c34992df1d8d025e0fd809708493cb636f848d08fe49d4789c2d7269110960428021087e0ee49078f0d081a502a04bc097004207ec23d82e7810a10fc1dc84250b29064e2d5840507f63c4a04bc02103f61654042843f077210ec220920f05ce0af40e3807900b602ec3918727105a207c38c873315923c3401f81931d923c44775840d08b60a2404b4f11810a10fc1dc802708761b7c164931f018e036c8f4419383f60214010843f0772483c2ca83ad0b32139c17382bd00f2071c02d80bb0e4620b45648f0d007e1c9441786fb0e3207d470780151d02064c27e92a91a3f105c78f4ac98802109620283fb1e2616ac78841fb85ce071c01081fb0b324fec2128f1b262213e47418f2d02da2b2468b8f3308fe501a68bc2d727192b2674182bd25623b12212c02105ce07ec9fd859506ca121423c8425085a347c56492a105ae4fcc16e9412959316542cc83850af61a7c349940b262213e41a889951a2e07848ed8ac9268e05b479a54138dbe1954a07c49d0d01503616693eca7f71654240827683f70b9c15e81c7004201e402d80bb0e4a1c9c417881f0e721d7c3d887331e8a4fec0fd8f1b26223a0c2cc80f109ce13e40a5816d1e594fee7a282e7057a01e40e3805b01761c9c40f8733004248249fd93fd85ae3c8c9a552098b32139c02d8f27241213e4078814b02da3d1a791c2c905ba4fcc9c684191e454fee01082e7057a01e40e3805b01761c9c40f87550e6649ec7645347a5ae3a1299fc05b27f5482679393111d15383e0e38079268d382e02d93fc84ef10142008f2d0b563caa0fdc365057a071c03c85612786184c2198279133609dc220862d001e07cc0fe81fb05061ba40cd81ab070602448e38e0b1c1e013c0534f45804210042ca8407080a48242d58f44a41316b479a4f43859a4cfa761c5ab080a3d1a760c05b0b32165427383e9080a175c32c8f410b563d1a173c1c7004201e41738423010a483c21d843f088200cc1dc8ec1240e500c140827f058e0a0c76192751dd63c3423f803f08b63d0ca064ec3a41e122478a4ec18b32139c042843f07720eb4019920f070a016c903935128060a049d782c701761c9c40f87a51e2a3b04a078ec29d83016c76083e8a40f108c904932685cf008490382e708fe1214a03d1db1e550b9e90382c5038e008403c805b01761c9c40f873305ce4ddca028ed7262239e42cc80f109ce13e40a5816d1db950169bb92098b2a1014200920885cf481c01093e527ee501401081c7058a01e402d80bb0e4e207c39982e71d93016c76193111cee166407884e709f2052c0b68ec885cf020c162805b01761c9c40f87330e4620b43b883850d3e1a4ca0380c50b32139ca07931109f20d44a08941304fe0a0c17382eb0c7e2652a09c727103e1d5402d803303de08e611c85d707dd504602d8ef11cf605b40a7540f81061c9c40f87550e4620b43b882c500b63bac21e940d858a0bac333940ba3b63c72a03c0830dbe4b6613e8281004a080496c82aea80b0b1403c81c700b602ec393881f0eaa0f8ca028ec5051608f2a02c07927ce1654202840127ff3b242d58ec6a7cf0ec402d80bb0e4e207c3d293e6a7ef020c1638281004a4fb607280c6a7cb0b1403c81c700b602ec393881f0f4a3b6475d93ed1dae4c449f28e78a7db016c1d893e78bc64f7e1f484e70b31481e0108f491e66481c772808326a20e149d781c700f24f7c79393111d164f962cc80f109ce02aa9efc40508023d1c7a093d18b5616529c8c727103e1d54772808326a23b3c1c293af00b64e449e6c1f1046d3d267a493ada6ee0b5c9c6933b1dad3d262cc81c708524e4c7a493ad262213e49da8ebb1dba39e49e3c16d25614eb64cb93f91dad265e1f18481132d4e4e15b82c11d793d2621481c700f2016c05d8727103e1e943aa8f4927763b5c9d682d327254eee2cc84e7038e01e498893b5268e39e29dac6df05a619549368680a75b016c7618ed701060b4c9d64f498b32139c2ca805b1e920ec41f485d7080a100432c82d324133b6c2d58edc9e930f8c4cbd3f91db110a62cc84e7038e01e434d869305ba0b3432a86590bf601a498880e5018e020c76c8ebb27ca39e41608479268d06667a59209057e122403c805b03ea178c9484021833209b401081991e9601e47978429019203440658ef31cae4afc03f8f05053e3b843098365132e3d249cdc2c9018d3d260688ef30196395c14f8ee1015e3d2c76581f504f21d8440f87552736176c7a4539b815e016c8ec52df8bfe39062f18d36853f0b1c14f442983323cbc2148e411e09482696f8eca9c83008437fd2bf000d10a601081991e96121403c805b038e0b1405d8725105e1ce43af87b108524ddc770861306ca4f3413c800f033510a601081991e96121403c81c700b60b1405d8725105e1d7c76584291dc2184c1b281f504f1) (ReplayFast.packedGroup 6 0x19249ed93f324ee1cac7858485076a03a4063864714611cae0108e128c930a7c16483e30902121c1da931f01ea4ca21dacf391e563c442ca429f88f611fc23c8ecd24ea165468b8f111e35002614f8009038e4afc3958f1e80134afc004829f01e60b249bb806705ba008403c805b27e64f7405d8727103e1ccc3248f2124120ed2324cf011e1603a498f8f23018d0ed69d58ee483331bb42224009853e03cc1649377004201e41f183b5070a0e741a08ec30012347c0788649033216649ff84e7057e02aa324c3e30d261a742bd85130c91347e1da80f305920e741a0829f26ee008403c805b1d0a39e498f82bf1d0602ec1b38d1f0e49192603c80f109e2372c32480aa876b0a7c07982c926ee008403c805b265e4f5405d87250e4e20bc40f87b10f4a0ed4798826d0b2a3c44a02827707620d9c7604f3180f2016c079937705920a7c99793d50176019c0108f3124130d944c586ed018e03a47a043b59da63c04785931f06ce3bfa14fc29f038e071495f8f1f1cfa1664282941c853f4afc07982c900ce008403c805b08024f7405d8727103e1ccc14f83b51e423c2c77d920f27da3c8e2148efe9e430b249bb8067004211142cc86e71c270d944c593ec8dcf139c02d8ed70a0a13e473c8edd01e205b40a544459e423b847a5920f06ca4ea479743b59a2e4ff4790429f80f2016c07982c908024f7405d8725105e1ec49bb8021088a0ed47098ed31e163bec907829f1dfd111679180f284db008403c8f4b1dc209b41b38f2e876b03cc164937700ce00840c780e5018e262c376937c8767111c4eb4367876210da0ccc1991dc10a7e309829f1a5a10d41d983b506ce0d843738445238d3cc637693909e3f071c0e48f049d874e641cc40f3a57e03ca1d6c5e30541064e15d927a81e700841d680f31e0203a476180f526c2064c9d84ec3875a03cc7618f0da8163c12761c3ad01e63c040748e131d7e008403c805b039203d49d78f0b01761c94417875f0f62064c77d8069241e3bfc21480c7058e3b4c0fa93a68853020c9cf8a3083273c2c75f869b0d260f8c2f185ff144a28a46f58d2b018e18fc1638ded1da60bcc1358c0c81eb0b3499c40f3875a008434f869301e603d421481931c164c441a892a10c8e33e2705c59526523c748ea85ab1e1a104478f41938b2a0f8c24493291e8247540c940f581ea49dc7a58489090a4efc7a240f5884a0b3432a920f0cea3ce42418f2a81e703cc1d681c700f2016c0108429275e02ec393881f0f4a1ccc07a845f0b32139c2bd8e0f23b64d1a07ac5951e823b0c90440f3838e0eb403c8e0b280e071c03c805b075a382c9d780bb004203cc1f1920f01ea38641b2938b1a59386603485df8dda3ce477080e9282903d60e3807900b602ec392882f0f621d7c39c80211e824e4493a80e906ca07d49e184311316067c1398441012206ac14180a51cb503ce9d780210d361a4c2ff8f4501e6178c5128deb1a560d94376863f1dc23cc46f640f38e4a20bc3af8739038e008403c8f4b1c324e441b281f51a5a067c0d182731a561bac07a80f30706189c2ef91c69c171094166865500d219d4a108ec71db60b040fa8e0aa78b07d4696819f034609cc30786150dd603d407993c4875b0eb4a0b541d88023bea68fc82f0f610eb61d680211a3e11ec23f8479085249d268fc1c7075a008403c805b0b32139c21493af01761c94393882f103e1ce43af87b10e66100468f920900d2483c9888e0f27c24f94a0dc0e5282b020c16380c69a3f166427384011c1e3a0427e8d1ea7d3021421d4429884a0b34034920f27da10a49f1c36513150eb62008ecd075a5052766c47d08f24c021d6c4011d9a4ebc7a29407241e01e40e3805b01761c9441787b10042105c1d6941b27d2071c03c80210e4a20bc39c8365034603ac03493e31e8e060427f815c875b01a403c81c700b602ec393881f0eaa0eb40098238a8371c9441787b1004201e4a0d93909e630b1ca104ecd884a0b3432a865900d2483c2eb9421283a3b340e3802100f2016c16080bb0e4a20bc3d884191e623b8c218844706ca39644c580db018d5076a0e8ecd88323b32a10c08304fa507e18180c6a83b004c0e3807900b60b04948429f886e10c47698447053e39229f4c43727d1506e3768f2f1dc210c414f84471cad501e76586ed1d9d3d1679086ed1e4d1bfe75d829f1c85025e724829f1da5008601080970dfe032406880cb01a6502c9fd9407059601fc96746ff80423d1437f941b05aa4d2c1764f45a83e3d1437f863b000d1bfe37f8021012e1caa7a2d41f0c763d1404b8efb283a483c9b0541f8dfe008404b8f0b0e56506c8ed9348a837008404b940b0dff3d1404b86ff283e3c2c23f942105da3b9c15c941aa8431bfc16492bf012e3d1437f941f1e1611fc9ee941aa83f123436f82d71a2e195477d839928330c1c34046ff812e5064785847f0dfe50769d7941b9e8a00842cc84e7012e01e402d8efb262213e473e8f0301e207140b692e581764b940a55419812e505c246941926931b7c16c9348a8333d140108599012e3bec27c84171e05505e95f941588323c1aa09c4071e0d502e8ed8f00a7ff4ddc2ca85990d261a7476d8ed30b560e741a0850ea65f195433a84071e791cae8ed872a88bf165422f83ad07624a7c13b445f89121664273859500b6))) (q (ReplayFast.packedGroup 6 0xebc68b94131df50ebe16b80670012008403c83651316068c00782730512347c06380dd1cb2345c2038e4c83330b9469780f3004201e402d875d275e02ec3928727105e207c39c875f0f621d5422f819908623bec75f8f0b241e3bfc8ec84370bae0ebc8ee8ef88863008417293af1a5e01e41b28d2d0346003c139828908b6161c2f08ece8333117c1728d2f00f2016c3ae93af01761ca440387df0e4a20bc3d880f3001200840cc8f011df63afc7698069241e49b477f80c10dce477477c83af0862104422083f11e06129c27384f90b36163c78246e7810602ec392882f0f62175c94881ef002609fc21882830882385432d84a88333117c1728d2f00f2016c3ae93af01761c9c40f873303323b3c764932e8333117c1728d2f00f2016c3ae93af01761c8c416877101e600840cc86e7054203142eb8a2b0c8a19049c88d2c94573c9c8ee8f1908220fc499c8f468333117c3ae80211dca4c9c21193e503311b9e04186e688bf0b94697807900b61d749d780bb0e4e207c3aa8725105e1d7c39c80f3001200841f18de508be28ac1b28ebf250e3c2a515c6930d3617fc01080791a5a262c0d1819f1a56003c07781ab0c8a09cc7398f1505060a2402a8e5b0eef037404f445f8d261d7434d83e30bfe4ebc1728d2f01e6008403c805b08be3afc7698f0b0106178c6f5929103de18fc24fc27f0506385222fc2e50eba34bc03c805b275e02ec393881f0f4a127c767845f265d127e010800905ca1d746f28d2f00f2016c9d780bb0e4e207c3aa80f31d56020c93680c10eee196c24f47778d261a6c1f185ff004228ac010800905ca37941f1807900b602ec392882f0f623c548ea8f3307621dda755c3e325063b92373c6e705013796349869b07c617fc36f8ec70cfa3d04515c5e31d8237b23aec2e51a5e002403c8a2b0eba4e3c7558de51df63afc0fa933f23ba3be42098f069bcb01e402d80bb0e4a20bc3af873901e600841b2898b0346067c00781ab04e60a0c14482851bca3b0e02d88369d570b94697807900b600243ae938f01761c9c40f875524f63b1a3aec0090eba4ed4769475d8eba0b946978a2b01e60024010807900b61a7c34982b701761c8c4168771276a4c9c75d8eab0cb60bbc1a493869d5701e402d80bb0e4a20bc3d880210caa193c060933f0952004c9554d2f838e502c78f4a2b945634bc004938f01e6008403c805b01761c9441787390ebe3b0c75f83651316068c0cf800f035609cc1418289050a37967218de51d553b0e393881f0eaa161a697c00905ca008434f86931e020d941a483ab270e3452515c3e327f24cea3bbc431088212a23aec2e51d8e3b6c78082c101060b4c14081c70dcf07bc95040f3801203cc37380068e570b4493646e781e60b940048eef00f2016c16c926d0cb23b442eb875d27e63af48ed82bb14563bca079c00900f2016c77381c70dce3bdc16280bb0e4e207c39980f31dd63b9c77b81c71e4103ce0048ee7038e01e402d86e71dee0b1405d8727103e1e94392882f0f620b94777872b26ee03cc202826d27a23bc2395cef708be372a373c00905ca1b9c16b875d27e51b9e0048ee7038e3844010807900b64e4c75e80bb0e4a1c9c417881f0e721d7c39986e71dd64bfc9da8f131da24de49e28ef28dcf002477381c7004201e41f193f926f2068c0cf840507f603ac07780f103563bc47748e651cf605f402a84d902750b9600480210d3e1a4c24682e508f611fc23c8ecd24ea3cb49a4872b241e4c4477f86e71e911cae23d84791e36021421f83b90eed1b9e1a883ed86ca32b2172c00905ca001c24680090dbe0b9433e8401004201e402d8f2307da4ddc9ea872b038e02ec393881f0e663b0c33386ed1a5e11141b286e70b313b0e17283ed26ee4f5403c805b0042100424680090dbe19f4791872b038e02ec392882f0f621d7c39c818f24110fb6791848d00121b7c172867d0802008479883ed038e07147618f1e87db0b949d78f23091a002436f867d0802008403c805b07da3c2c75f872b0cce384c04185d71c2a4a44141935c87db0b949d7807900b602ec391882d0ee23c8c24680090dbe19f401083ed0cce34bc9c8c38905dd0fb617293af0042100424680090dbe19f47918f3100d2105c2068f471e320edc1f6933989ce13fc7078e8a8e573c2c77d8ed30cce483c395532f8dda3b2a950c07900b64a6a904d2751dca4df49e18d2f092610c2798c69b0d263c9c2ff8e129e470024172840100f2016c7738eeb1dee071c16280bb0e4e207c3998f21a7823c4e2cc850509ce13e4a0842e5891a0b94004934885cb12340048d1f08020b940e381c51e3e3bec761d3111cf90b96200848d1d860024010807900b60b9477d8ebf241e4ed415a8eff1da602ec0fa8725267e20bc32c864f0e721ec406180c10cb638541418289050a3924758804f0146027c22081ab086a09ac0cf42e5891a002436f868100f2016c24684011d860adc05d8725105e1ec439c80210c9e3c4c1b281a31a5e00440078493267e10c41724f138caa0b4c788c4191dc53b0e00480790dbe3b9c77581c7276a345c7688ebd272607d499f86810c9d3b0631f8dea9c27199c14f4dcb9dce4f0477b4d1f8dbe3c4a395ceff0c2637c2324c63f1a5d0a7e6f886451bd903ce77386ed1ded002601082dd01e6019c1648009053e) (q (ReplayFast.packedGroup 6 0x843098772804308e401082c71da508e604b86e10dbe08e49bb82c901e61924373848d010a10ec21f93d7273508e6004836704720214907843f1d3600c40d4423986ce025c9d780090232016c1da8081251206a40798023006203ac07c82c708b6166427385e10ea2184c7628f1b1d0639ac0fa8167047205323a8d2891db239e40e5872a8bc3016c7458ee51d9e3c9c0e581f50bbe08e639a88070eae08e222dc2c70012004422d85e10e5702040d480f901d64a24004811900b601f424286131cc639e40b381490e6a201c39480bb01964b34722445b8012004404081a901f203ac944805b1dca3d2c2ef807b24ee1cd4403872908b602ea1dac0091d361b9c034941a86cf00241b38085087e00c41dc926307f63a621b3c3670b32139c2ca83e3012e4ebc349869d076a4a2438ec5ad0a1d0ed61f193290012016c7548e8f1d3a1b9c2f183b1053a0fa474687a903e24e921b3c09700120ed4042843f0062498c1b343b5812e0f8c9d7800902324ca41da80f3058e4e8c03d938b0dff02040d480eb251200240088e8b27e202ac22dc0cb08b51b9e00493ca8c93002408c8e9f1d524c7c9a645e18dda4c022efc05b1d1647b4739458383963a2c741845f8c2639e222dd2cd1cb510de77285e31d750ed600483679d521bb4752409781ea0b3400483b5012e03d4004844506ce0b3421b8654888b1b8436f808100fe021471f847307663a7221bc309273510d627893ce88530b0475d4097859a002404b80f31d2d025e07a82cd0012025c1dace9f01e702040d4802327d9025e0048401012e345c0798e9a812f0b3407a82e70cb2175c04b82bd04ca002408c805b0dc21b7c212920f06ce020403f8e8f1d3a11cc23c842b12fe0e3c9db4367884a01a4a0642e78012032c0698e53259a3a7a172c03b0333059c036409781ea002404b93771d2603ce04080e5273500860048e971da602040104097859a109432a806928423c4476d4021a61e06a2008c1cb039e3a249448ea480130024064801100423b5403f800700d70b649674021a57e004600480d301a201ac0cc9365012e008400480d10196034c03580f301921a6c34980111c923c2c03f92a51dfe184c51680c705ee37c43208582833f3afc785869b0d2617fc77d85e31bd50046010809706ca004204bc00901a2034c035809703334fec6e540978012032c069806b25be025c9fa800901961bfc06992df00d63d0c01081991c323d120ccc69b0d260f8c2f185ff144a177a079c69b0d263bbc7808f4125520d943768d2d0c2619147958d2b241e0ed42ff406b80d603d400480d100423b9c214806b01ea002406980d101e63b9c1b2802101923b5403f8987018e0b5c9b1406b8012034c06580d100421a7c3498eef1e024aa41b2801104a23ad419a86d31e7a310c698832f06ae1b3c7368ac7030e3cd2008c69f0d260d2465640098012067c003819f00220b9400482d907320e7432c8655073e196c0cc82e700d6092405c91db06ce10d49988eca886b016c78b43679dda120c77942e780124d240cf419985b203cc9da819900d63b6424192f8833f0044010819f05ce49dc1b3843506ca34b4323928c886b0044173927705ca4d847858f05241e122470542e7833e0044173843500ce345c16b806b086e3bec2408efe886f1954035802106ca4e74696898b084e031c2508d1c886b0044172843527663c3221ac021001210c69b1842987560eba173c19f00220b9400480210d3e1a4c7808d1f06ca0b9c78e920f1e56120c96b835119590b9e00882e50902121c79582e71e710ebe9c38cbe833f00440cf927706ce4a34244848523b64c021b3c01124ee0b947a08f3909121214705920f1e55067e0088009276a3b4c0cf93270846120c7a48ee0833f121c4cb92071dc103ce7778ed105a649b2008c009002203cc00341999db60b440cc40f380220b641ce86590492004416c800905ca03cc0cf82b306ce0ebc32a865b07320e7c03c805b23b63b2c0e49280875f347c763436781e6067c159801104db0b641cc839f00b649ec3a8882d0ee21c720cfc01105b203cc172800903321cac771819f271a101c76b419f81e60024172801105b2066439586590bae01ac76c8079031e016c34d86931d76476c2fd933d0542298c970419987320e7c02d8edb01064d4494782811d8e0a0c0f782b52581004607982e50012008403c805b1a5e06649bb93b901761c9441787390ebe1ec41d7843104da067c7808f0b1df6483c77f84290c2610dc21a8011002611040ce827503560a0c1448e4901ba02920cfd3b91a5e01e41b28d2d1316068c0cf845f001e03bc07881ab04e60a0c144828508b617849f086ed0c2611149888f1a84db10c41d782e51a5e01e402d80f3001206649bb93b901761c9441787b10e4620b438c802104da3c0478583671dfe02149528f0f1c9109b621883af05ca34bc03c805b01e600240cc9377277202ec393881f0f4a1c9441787b10ebe1ce401083651a5a262c0d1819f0022003c07781ab04e60a0c144828508be1784376864527be09b22f0ce731cb63ae4029877688bf34b436f867d0c923d02218c3af05ca34bc03c805b01e600240cc9377277202ec391882d0ee200847728ed327720eac1d193231ad50ebe1728d2f00f2016c079800903324ddc9dc80bb0e4a20bc3af8739275a) (ReplayFast.packedGroup 6 0x5cc0048021012e020416a8067257608e41cc40978042002416a839d06824ddc07992e10dce4afc1754009829602140cc814b010a008400480971d260b44a004097812e002474a8e8f0042001c07980ad016a09b4010414b8296025c010800700424a2416c81828297025c07980ad016a0084004805b1d1e3a540a58083251e0b441408283073207bc17f414b801203cc05680b500421b9c1368e9281e705cc010814b05aa0e649bb816704de020495d80f305da075c03540f381e609be0108399001204643738e93056609bc1348e950caa49cc18088de82cf00840a582d50732019c0b38081257608e60eb80c682cf00840a582d5073a0d049bb80091d3a1b9c96e8e75012e3a5497984811a2e3a6a0a5c0210d3e1a4c0a581672512116c1a6938482cf0344010800926ad052e010869f0d26052c158839d02ce4a241a641678042002474782b526ad052e010814b26a64a240c180208297025c0048e951d3a3a3c0a5848308f23a948ed8e9e8297002474e807d0042016c05d92fb0e4e4c2c7494097a57e008600480971d2e02040d480310ee6002404b87c31d2e02040d480f91cce059c010845b26b6046403e814b1d7e4ddc76982e70c263c2c11c82e5039a3c14175d1db1a3d0b9602d92c28473120468b8efa829701f400480970f863a5c04081a901f2399c0b392bb0356008422d935b0df21c44417871b02960734782940b259a392422380948297008404b8ee700121f0c74b8081035203e4733816708b61be4387882d0e5e1c8c15a807d01d6016c05d814b0906139c2cc8f04812f05cc04b4199835200c421f4173a41e002494f80310772498c74c83fb1d35025e0048119012e05cc9bb86e72512160c04b817326ee1b9c04081a901f2008422d9289001204649c4823900b6066493a8e831cd63b6401d816700f64ae495a4199812e05cc9bb86e7010206a407c802108b64a249c4805b00fa066417580ba8333002408c9377075a016c391882d0e1e066430982e51cc50666391882d0e1e016c1728e7282e708e404b802100121b8436f93af06ce020494492bb035203e40cc81cb002239ec7458e811d0616642ca91db259a13e40ea867d1d0a11cc71e8e870cce111c0b98ae28333008404b8239275e0d9c04081a901f2116c944875d012e4ebc010823906ce0ed40cc82eb890612149454199a62601f404081a901f203ac22d928900b602ec3918727105a207c38787330bbe10d417593591cee066473042eb80fa016c05d8727103e1d54391882d0ee20a0c004811905d618f411e443580b639ec8f68e64876b02040d480f901d600c401192890e5617821b3c0091d521b9c74a8e9d1d363a3c03e848506ce072c00893111ce90d9e06880830012046402d80bb0e4e207c3aa82a1046e18f40f7849e8473025c0108009023208e49bb86e72512116c2c186e727120d9c94483e30d261a742c343678dce02040d480f901d64a241f193290012046402d836700fa02ec393881f0e660eb41da861327e24f3c73943b580b6398c21a8ee0875b117c745436780b63b647418e6b1e5e01ec0b384f125c909de7768ed10c263bda11cc3e3012e00849d78239251216240108097275e08e4349928908b60f8c994869d06ce16642ca850f0b56100413b8f411d8e01f49f34367812e4ebc010823901024a2422d81a901d603e41f1932900b60eb405d8727103e1ccc21d809700424ebc11c9289075a116c1f1932906cd0eb634e869307c6144c34d85ff00fa3ccc7418f2f051613c4509436780b60eb437f423987c61a4c34d85ff2652002436f8ea91d3a3a3c2f182390022476c33e838f03f508e62f1807d00123a54068805b0541025e0108009012e08e40338d1f05ae345c74d8081260d08e604b802100120d9c94482390396073c00885890b3213e48ed8e87082e4d1a11cc021012e0d9c040928908b606a401180f90eee0b4c075939300b61d442cc84e7076a3aec73b8e611d8a01ec0b3814b0e5e1cd441688070e1e1ca411c80ba876b008404b836701024a2422d81a9004603e40189393076a0fbc32443b58ea216642738021012e0d9c040928908b606a401180f90eee0b4c075939300b6175c1da91d900f607d43ac933f0fc21c5c39b823902a23a0a11cc47923b608e23a8c021012e0d9c040928908b606a401180f90eee0b4c9c9805b0ea23aec9ac8e771cc23b2c03d816726624b0a3a8c021012e0d9c040928908b606a401180f90eee0b4c0189393076a19241f7875103ea01ec02d85d7267e476424187591d1239c43f0816725e11dde36f8655018e039c34046499d02192473443b59cc6192473c4367a726002474a8e9d1d363a3c06883670b32141427c8e751d42072c9e3436780124ed4749807d1d2a03440088ea525ee3b0a04bc021076a02040d48023012e347c16b9306812f0f8c1da92890b12008422d8081035203e49c9836705a6025c3aecec50ea33a0c735864982ce4ac22c4c0090d261a7400885878b321c742ca445ba59a3b5204bc48100fa4e4c04081a901f203ac944805b01761c8c393882d103e1c3c3998755012e161c21dce771cc216249e74097810206a407c92891cc639e404b8eba876b00242038ea686cf0f8c9a042e7a71e4ee4768423985ce3b1c7428e6d012f059c37c40218012046404b82391d2e3c2c04081a90062))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca0cecee71d7e3c7c782855f075606741f68ed301060b4c140820104b50fb634f86930692157c75f80091c560fb40668e49008a47e478186d51e0e1b3c67e43ed89060ad402f8079106d06767828f1f001238ac06f82b500be01e478082ed0e4a1c9c417881f0e721ccc1f68e7d01e206740a481ab02ca07921f6c0df02950ece02591d6853f3c2c773869b0d261b7c33d85f71e0e199414f428b85a619620b9d3331c9103be3348f06804301e40448009038e4e4c010828b23b603bc7178ec51dda3ccc795805f08fe035405d8727103e1ccc1d5807302ca05fc9ba8e8280e7037c03181e524c201ca077c02101121b7c14591db0cfa1a7c34983ab01de05cc1a482738746331c31f925c82e70eac36f91db0cfa1a7c3498e11069205cc4ca838907d907be1c481ee81df4e4c0e380791dee3b3c7a0805f08f2035405d87250e4e20bc40f87390ebe1d540778083074610f493e40ef801238e406f81c700f23b949be81f504e60a0c1448e5b266649e40d580ef1ce5067e0cf8d0885ff00247138e3106ca184c965428b80424fac214802101121a7c34983b305160bfc70b8349074605ca04bc009012d10a604483aa87db18fc65a4173875e49742b086110c1605cc65243b385fe3d2a11fc05f047d0eb604186df1ba609f2010c0890dbe008404182d325b10086044869f0d2600847768ed906ca0d241d58363874632921afc0df25890bb606a847d017509be30192268043022413791db05da0eb41af83b308620eb41b280e723b64e4c0e3855f004220bc3ca83a3038e4e5a010c0790e721d7c1b180208767476c044800923c610c21afc36501124e4c0e380790dbe0aac1af8289019a2f3446e8bd30abe10b476580bb03ea4e021d6d1db05150bb68ed82ec86cf1ca405d428b85fe3bca137c0892726071c03c826f05163b1c75d8ebd08f203541b283670b2a0eb41f6828307560e8c4bb9284875b3af475d8ec70dc21b7c15584731c86111c1448bc886cf0bfc765428b811209bc14585950b5a0eb41b383b307d9109623c92d487db011406f80632666075403943b58d0217ec32743b383ea0d9402f939300f20a0c951827286cf4e4c7688edb1dba03541b343ad8b32139c2ca85ad0af64e4c37086df055611cc1d6836507663bbc729828917a62f342158bc8876711e41d98e471caa03547078e3d07fa4b221d9c47906ca037c03180cf088e383c5e48289051a39ec9a18eae875b4e4c7688e451db63b74066836788f24eec1fe8ed68517017c9c981c705160bb41b281f505fe3ce423c80df00f23bcc06a80bb0e4a20bc39c875f04e60d8e141933324f206ac73880ef81de066a176c2ff1dc10a2e37086df055611cc145836506be0bb47778f390512157c5e6435f9cae0bfe2af843085db111c5e48d1d0512157c779428b8d3e1a4c7228ee11db6157c2238349199d09be9c981c700f200247128e311c4e38a402f80d508f20d940fa80bb0e4a20bc39c875f04e60a0c14482851c36388c03f804f24f2036470e809f01de06ac0cd426d80be4e0a0f7ccb3195a10ac6534089a7ee02220cfc64525d905ce1b1835f0dd2471a0b3c17f02b503ce07480c6812f1bb471a40898d361a4c04480972796071c0e28f1f1dfe3afc7698f0b1cfa4c4430985ff1df6067c2f181971a6d025e0798e970396004404b8e7481e7071c0e28f1f1cfa025e98884248113025c96e869f0d2603cc1a88167279605cc13680891dfe3afc7858e7d0c2603c402f83e319f24f642cc84e7253a0542044c69f0d260d4404b836501123b147418f3300be07d40788cb30dda1914797823f0b321d6427387e10e6e0542044c69f0d260d4404b836503de03841b2893f128632b4659842d0abe0eb4309842f01e23b3c7a581f50b32139c70781510e6a1ccc403881f0e061d8c39d801504e6066c01b8089050606ac04f8e5a84db05cc0b3869f0d2603cc1a8869b0bfe09b477f8ebf1df63c2c2f186131a0d09b634981670d3617fc0b993cb0d3e03cc1a8836504da3ccc1458cb084db05cc0b393cb0d3e1a4c079835106ca1a4c34d85ff196632c43098ecf1e4e17747a741ef80122b2471c417382ce4f2c07980970012389c7698ebb1cf23b9402f80f127a6166427381510e6a201c3ab8257279a3ab20b3c69f0d2603cc1a880090dc21b7c16680f502e6046474e8e211d3e018c07080c700fe059c2224173859a1a7c34980f306a205cc212806907c607bc9f6859909f208e4a058f07082a3c0a0f7c0f5059a1a7c34983510dc21b7c0f780e1018e01fc23982391dfe4f6478083b31c9108e61b2894283df1a7c3498351001238ac8f183ec82e703d4166869f0d260d4400486e10dbe389c76c806301c2031c03f896912b6059e239842b129903ce0798167279605cc070814b02fe0384032869f0d260d240ad802905ea031a0ccc2f7018d05ce004869b0d2638947158e2f1c720d943098d2d23c64c442ff8e411c59059e079806500120b340728425018e4c4400c817302ce38820b9c0e500ca4a9a0b3c00923c64f8c715414ba65647da079c0970012389c76c8ebb00be03cc772848527de4c442cc8ed709ce0ec421b83e90f521f8412b875926423ab2079c0091c4e038403282cd02fe031c00c8072812f025c15e82bb1d7d025e2148ed2804309cc00781f503463b142af8eca8013) (q (ReplayFast.packedGroup 6 0x20bc00a4583905e1d322b0c83d0db9157641d86dc8a2320cc36e449f90721b7224dc81d0d21117e40c8690802b1bec00a445b8dee00520c9c05f03251116078805d25a510fe35f9256887b020c90b443b81c612b221bc0e70a21029e03f80a6814701fc051443580ce46e2127c067049d0a06041828084f7020c13d427d810609f213fc08304fd0fbe03483ee82b701940ad416180ca05820b1c06502c5028603f80a0813f01fc04f40a580fe02920afc06502bd0576032815c834f02040d343f180d20fc2218c423004110a61df91fc884b012c8f743f380ce46b21f6c0091c690ed60048e32875f002471843ad801238ba1b1c0091c590d460048e2885ff002470f42ed80123872175c0091c6d0b9e02280d725890a7e16c80c684ef18d4372427380ca05e495b4267902a1daa0fdc0d10df1059e032816683df4bac3af41a9804600c41f7419f8b6a12b20cbc5ad03cd064603483f281eb1f843cc40bb81a24e8204bc755103e1e5a010d2bf0023002434f86930dbe00840c79289012e0eac1a58119002238bc77f8eed0746329405d93771db209ac0cb819c81771a7c349802125120d2c04b83ab00223a0c7768eff0746329402e82b7031e046476292cd1c9e033405d8ed9075a0b4c97e8f32817749ec1358190802300840c78119010200240d48023002238ac06f80bb26ee3b4c30980891e1502ee01092cd0022392495d81b71cce01040c787c300ba025c7738081035200bc0d5807d0d3e1a4c944834b0d361b7c75f80bb1da60a041698f0b0cf617dc7838665033d02ee15a80cd24f60a24390401180424b3434f869325120d2c04b83ab0dbe03d40089377055602ec1298713033b2ecc1c48bb08177008404b818f023200449bb80f501be02040d4802304ee022616b80c6802300840c7869f0d264a241a58119012e0eac1d7842d01ea02040d480eb00364aec966807d0dc21b7c34e808927260674239847523b647e41d980110daa14340b281d503f6052439a88070e5202ec13380cd03de3952133cef31de213a48d38cf283f71a4c36a8e7b1d0e07be1d191a72349052e00a87070eb103d603e92bb036e06ac9669289001238a470f8e7f1c36387415b805d0396010407a80930e3620bc3928425017638c424191db1c6903d6004828305124c4c71340978042063c04b826704aa025c9bb80091c5e389c07a86131c7103d668b80f50295025e01092890102002434f869306a24b3495d81a9036e00bc9b480971c5639247338ed304ae1cb419b8eb126d607ba04bc081035200bc9b492bb036e4b340c7811925121a6c36f809704ae173a0f7c32f1731025e00486e10dbe38bc70f8e1d1c4e025c30981d302d238e455c80f5085611cc5594097875e002437086df1c5e389c2158613012e38e407a8472833b0ebc215809783de32e2044c05d00be39da010c0090d3e1a4c36f802126ee022408c8e0d1d2e3a747108e932796183c30a82d7012e3a54129934b0da60eac74682a9066a3a941d1828501de2e74375855d178e0c441b991c6812f0224010800904aa3882044c02126ee002434f86930dbe02247158eff1da6025c77382530da60eac75882a9066a0a14077855f1e0a0bac0ce40ef974a304c1aa8bdc812f0024077408980424ddc34f86930dbe02240fd8365012e094c36983ab05520cd414f827323b61a0417582e705da0d2c1b142ed8d261b4c0bf83a31a3630fc1ab8ac485cf3bd413b8ef727f6198c69e429f9dda0b9c75942738d3e0cd41b2829f04e63adc173c3a3050a2f1a14fcef304e7157c14f409783f60d94044802126ee00247148097075609cc1d18d1484e700248f58d1e812f00247148e2f0dbe38e404b91db0cfa0bfa0fdc02126ee022417381c725ba002434f86930dbe389c7688ed904a61b4c1d582a91d5a0cd41d181fb008a49e4731832f18be47bc98c41fb9c8a1c4c066926917ba238421692848113008404481fb04aa0d941648067001238bc71c861313364fb2044c0210012022401081fb04aa0d94072827300fe4e6a14fcd151a620d546214273801203d471880e50dc21b7c70d8473088e25fc9cd41fb804200249bb82551c4d067678586131e164ddc7698ee7001238ac36f82530cf63c1c75882a90cca0a14611419784a60aa20b9c1530211052e0048e311c5a0ffc71b40ef84aa38aa044c2551c5d008634f86930dbe02240108e971d3a3a540a591db01de3aa433e8349075609ca077ce9523b63a7c747805f00fa3a5c9c985950b5a3a841d580ef084a072c73a931107fa3a6a077c727103e1d54077414b80423a7403e80891d2e3a940a586ed1d51052e75280091c42037c74a8e970d3e1a4c34e817307560d2421883a30b0a15fc65e8cc10b6a052c28641739d4a3a5c0088e8f00be4e4c74a8e9f05da1c9c40f8755075603be747805f1d2e1a7c34983490746252c402927b05a63a4a039c0832389008604480090dbe01e40108e2b1dfe3afc773805f056a03bc0b991db281619f40cb84250e4e0eac40f873300e605940bf93751cf9065e7858ebf0d361a4c0e28e7d262217fc77d8e130bc6065c0fd417381de3c142af829e81df3afc77382b500be01e434d86930dbe06748ed83ab01de071473e9311076903be2ca859b2816035423c80091c56037c2128723105a1efc07780731c2a126c0ea8283088e) (ReplayFast.packedGroup 6 0x276e37f855c92c71afc36a48dd8afe16822b5c5850ad521762588651098d21063118e0e88a32b1c22888230faa34bc52088dd12c6276c42087fb14a61b92420c07900fa217451383d9108134de1c4836c94af01dc03d893e92c7114441187fb12c6294e03e807b0c4238424b1c45110461f546978a4111ba1ccc563807d00ee258c22a83cb10ba1b924e0c22f0671217603c807d0d3a138c42e49638c4a294a478c22f067521461ec84e288a31ac44788a410a6e1b443038a570c5e385c4e083071c461a04715821b1a6e015c24683cb1c2a2234428807500fa01dc4b189f307b246c44ed8d6b08a21ccc3f249638d6223c452085370da2181c52b862f1c2e27041838681091a34dc1e58e2d0f821f8c90d84c70b3e284c257857b12c538b603c807d245e20b45134e2b84b60b5c32c4e17958e385a4b1c6b111e2290429b86d10c0e295c3178d371c2a22348ee89631c53055c713c6c70a253896363834a9c470c1c33d4d379a6e294a70ec4b909c1385656383571c293866114833a91e338644ed86b11c3a1b443038a570c5e23c42b688dd144e27cc3eb84b3079e1f1426348f193b623c4495ce1f0b9d23c6354807700f6083c1148225125623c41bf862d1c43470c14c4e1f8d361b921ddc6a10b9e173402b83bb07c1387656385150a6214944f98a130ada386e25c84de9c332b1c2b78e190a2a14c44f983d909c9386635886d10c6a2b1c3038a57093a1a0418389c11c2f0d5470ac92b247a258a706c317067134de2ea820f0b9a16e403e807700f64784112892b11e20dfc31382990c3a1a443b34d2b87b2174a563c10b00f201f403b8d2f1482289c69b86db158e06cc46289911c1a1e44383882d1a55384e363815706952b1e3a086fd1a6e1b6c03c807b144e01f49178ac70ad134de5168a2702161aa403c807d00ee20c42ae922f0dee20b40d98d3713e534ae69589f29c2318bc52b8a531c1f18fc30d4e0d80f201ec1b683891c17076c4e04deb8dee15726f2c5bf0b99374e34887b69b9719442c087e50b3d35ae2cf857b0b02258c5098d3d8d8e055c2a1850c9a5f14dc6974d379a562312697cd1f144d34b62e080349a5704d4094892b06ae223268fc07900fa34762bf85671a2f1f5468ac7e50b4103e607c81a6995b15fc2b34ca780f201f44168c4389662f763eb8bcd8f8a1322564c61d14a52b1e347836f13212b16168839894c70ddc4c84a2d93220dd41b988f11256258c515c2210fe5289624a89978c52114a4cac13309c5202e2e0880a930f1a44418497f85e6507a4bbc62f0dc924fe171829691c3045c0d948dd80f201f42b6885d944e210641689f2907b20c418886fd06dd20ee9a786d090730c441b7483580fa01dc41a47fd904a1ff241bc2fb075520d624a8452906701e403b837d036120be1e585cc905b12cc2b4482780a2028240fd3e9253e0ee48f447a7903e07143d3481f903e41dc0e690bc903f072c0e381cf20f11fa607387e88f4f07240e3908e8e9f0174278874f0f4e0542022c0450141207607f8166903318e423a481581821952405c5bf006909d614281f304e9202603c805f0582071c94d45ef8bd617bc35348078aea1b92402c3c307821a9a232c4650dc91ece03d82bd0f651ffe23583e08ff312e426e47f78d2a1b4a3f9c317066909de2bb82768fe3081419841c183821b923f7c355138d1fae15d81f500f6499a33bc6770dc91fa62d781ea8fc315cc37247df8c6247323edc13b028603ec19a421181c24b12020c04104211f4602b83e08f9f175c1f747c982ba00c48fe4211851a08423e1c7a906d11efe1db91fc8f7b0ad42ed86650c951eee22292b304791e563ca81928f730c441b447b1889a02523d7c63520c11eb628291fc8f531bf441847a5876e13e48fe47a3876e0f823d0c4f102a11e6e1db81908f3303dc0ad47978e4a15823cac7570b0e0d6a13ac2b3262a09d23c9c193256611123c4c17100d91e1e024835e8f0b0d5c42e446b877a0eec35342a5809e0a9423580a28ec30a94372472980da4abc222421183e60cbc13a82110e521d823bfd2db0ddd1dde2ae87738e22167a3b8c0e7094d1dbe37d855c8ed712cc1e784c6869f01249624347868e1a641a747698d9e0d723b1c07725dd1d7e02f92908543017c150475d80aa47ca3acc04725891d5603d93728ea30184943474f89064b423a6c57524251d2e8d491a48e9301a40794743882e4812036c05b00d9066e03c819a846f017c11b427580f609d20d1c0790345024e03b8092886701f421943e980c20fa211dc05f047508f602f823c82a301740a8414d80ba05320a7c05d029d052602e8148812b01dc04a43318d5a0cc2265c6ab0995133e35584ce899b1aac26644c98d56132213cc07b04f1131e35584c68e770dec8d14739904e1fc239ac8270f9d144641a85108e6720d43dc472f906a1da2396c8350e851cae40f87848e53207c3a74727905a4ef222dc82d08b51c963d187a08e471e8c3c947218f461dfa38dc7a30edd1c4e3d1874a8e231fac3f447078fd61f6a381c7eb0fa11bfe3f587c88df71fac3de46f98fd61eba37bc7eb0e911bae40a87fe8dd320543f946e7902a1eea36ec8150f59117e420845e8d2321043fc464990821fba30ac79b101518463cd87f68bc31f8440445df8fc21e222c4c8070fbd161e4038786802b))) (q (ReplayFast.packedGroup 6 0x15144b14313832a020c04089570b32161476790b2811f045446d8e871d76023c45441a18ade3af2047c95b032a3a5c42683750d52021403f8075010602042b087130e361c8c76989050bbe25a41358ffb06de42bc83a836d052a022c0478315062610b421782b7039606822efc19506ea083c19a833b061e042c2ef828d03653b4e74b837506223b3c2ef4ed1a36a1bc275dc1db12bd126e24d86ff098d3a1e46d81151d763a1a766c57708e5278631689e09d0f166c1ba86a91d2e22a47668e8712a6157437f87111da2074c4334ed1810a01fc2d28ed10aee25344ad84b31d12131c226844302d23fd2768c07f0102070c0858e8912b53b3603f80810aea070c0e9813510ce0d5c4824ebb91b60dd4354808301023aec74b8953106248bc4ad819526e2255c29b8ecd0a8642c4767c26b12d13b360d5859b1d9702f40f34ec98af64c12763c12f1c313b0e31d86f09d77236c26281ab00520064761832302823aea761c52d1d861bfc4828e190452042c19a84cf0d460f2c2e84ec58d460cd2761c3750d523a5c2ae4ebd8c623af247bc62511ed3b0611282a686b701fc041830106b53afe2b6853f1c353af6042807f093a11ca75dc083010222a44a9895b12d224140ca811704d6411a75cc0c3010a0e7400849e18c4e2782748c26b0c313a2629788b78966132243bc8b71d12218408b88769d1304440878916916f215c4518113116d3a0e258851d09911ea639087ca8f1f065451d4115822a3a0a38bc49f0e1619aa2efc08301020dbc74887a886b718cc15542a38dd61e3a0b3c813093d04567448943115204540b3835b11520ddc35482731d4a25a415185610e460dbc13588da82cf177c1c281670c1b0c1c1d54167928618342ef41158bbe04544a181670e2e18361c4894a82cf045404189431d12177c45483770d52030c04280810caa3ae44ad896902ce3aec75e90af0c1a157438386ed0acd3af630586130aba1584383872306de1a3c37685649d7701fc371808305560b741bb86a9010a020486390b50c1e127c38586cf0cda25ba0b3c02902b6058c0408ebb02ce06048664ebb810a02040c090c282cf020c04086132162151c0b34eb992863a241ad88a89d6f16f43534eb5930e18622efce890bbe22a2759c2fb05553ac696d86f08e2f1b8c03f808306020aaa105c3750415177e38b894301860e742ef4eaf893e1c2c3374ead8c4618a44f04eab91ae189c4994ea794aa189c4794ea59d4a299c31588f69d4b188c31388fa8bbf09cc2ef83ab05f63a5c46d45df86ee1aa415185610e46177a38bc1150dc601fc0418e850e2e3a5c46d8e9f84420ab238bc9431d1222a474283770d5215843918273066e0c3c2efc36b06b706544ad41158052056c0c0811485470c3c18883371209059e4af82a312dd04564ad802902c609cc70d8e891286030c0408115072a22a44a9894b032a0e2429890ba822b00a40ad81e1073e00a40b182731c363a244a1815b02ca01fc0408167115206544a98e87209240047c18117022a032c1ad806d0bbe1c5a74cd24f0ac13a5e31389689d2b12b42394e8b8afe1592744c9430052056c0b181811d063a2c744802902b6030c0e983949d1b27bc2968a229d1701fc04086e304e6070a744c085002248ec37281d50aee0214041808112a6257c4a6895b12d214b42159129228e0d948614e8792a614b44af4e8592960d544824e838052056c0c0816312c625d2740c70d09912f365e687009cff276c2634e7d82ae12e426e91dd0a1d1f0e31386450a22210c736420b8c4e09ac3e142098412082c3534d17a35614842be8d169cf701ec1598e5e9cf316b42cb4e7781e2390273ac2c1039e4c72738c12b067505b60b6814e9cdb1adc378483f907e2082735c605233a441c2f1917c9cb7019472d4e69888e110c7ee4e678cda399638588289cc73f940b68fce9cc348e42b24e5b80d2142a72cc0e701b23f8a72ac2891ca9395e029813e9cab024c9af936c9ca717c412747058e0a024a724c7110ab9391e04182d1018d390e08292629c8301749724e3f80ae00d271ec6c50d4d38e633382ee9c6f13e41f84e158e0e21243ec86eb0c7e185c34486ee9c1709ac31f911a9a3b29042c087c1159346d43774a638aa21b6252fc5711c6529062588517099128b628b8a138b02212c4f9c5a113231c4442448c58ada1b92446c56d09b9050e36086d2827b050c00d813c88a326444628a6308a11fb631f86f088a311443f6880088a328b422887ed8dee01dc4c888c500f206c2228cac913e61aac2288a2d0ab9114656489f31c2a1b6c4c888c508a2297c03c80770a2a1fb452085510a8a22345098111096206cc91b84c88fdb1b6c4c888c500f201dc0d887130fda14542288a5f0b4216047054ac9932223142288a5f00f201dc56486db1c2a14542a585411482284c2c085a103621cb43f24ac9945a157403e807b0d0a2b22513c22f0669264670a8a2700f201f428a89911a3a2902705ca131a3f1afc3694991944e382c2288a5f00f201f468f8a410a8a152c50989f30d721614416870710921bcc1c489909a3f145468f4d3786e234da71ac3bf07dd38ce31b86e49c63042c717c6ab1c5b276c2674e178c5e1a0270ac4510db2297a708c49f0e1619c2707c72f101d35ae06e80a29a5f0ee41f04ac78d2a173a529c6a30ba5) (q (ReplayFast.packedGroup 6 0x3bca71cc0d51c7139d602f8e749a3b1ae468e4e7d8a8639f23a7c1cd0e9d02ee15a80ba9d27038c3ac4e8f891a3d1a0d7c377035d394e2038f3c9c2b3d247a54a658c7e3b920d1c1c90345295e3118e148f63033c3d8456b896e15aa3aac2bd0ea901ae073806a8ea30afc3a849e39d7e411a23bc57708ed261e3118ed291f30b5c72948e980f201f474e920f1d3601ec74993771d1e500c754869b0d2623a20c1c0c500ca009c94f80670306004241ac373106923de2a08f1091eb18b447b483580f201ec41c41b1836220d43178a64906b243c0d8862f106923a62f185ff08a120d635688e9106a18dc31088f9093e01f403b807b04ce1b9c375829908aa187410783cb0b72174241ac37f0c6e18bc47c41b1921e261c8d1898700f223d447486ad0c4201dc41a8a4503b6278c46485610e2606c247ac637235a261c8d286ad0c4223d48e18a56a35b261c4e251a586f227128d1c6e70c4226648b4c6ad06e6127a4f1c3811191261e474862100fa01dc03d884110021bec249845291d31ab4310807d00f618dc317863513be278c474837f130e2102498c1131d05243e4988635121d24c603e80770c4218bc49a849308a61edc34889310c5e24d4894c07d00f62102883c34712e11e2635185fa807705ac076803b0f12052405a80ad219b08f4956806c8f1300ec39b91ff25321c5411e80af0f11431e352834ca187037405250bd80a6050254ec35906aa2a7285dcbfb0c56370a858c38107062eba7b3c56d09bd05d60ba8f669e8f10047fb41f983f2482a3a1c1f91f861d0c7e341f99e8e07e2382c0390e0942be959814e81af07c41608236808b035c02245c58d4e11ac2e28034a1431ac48db86eea12b0b04150470581961c14036508f820e498a83cc1ff049d0146028809ea0873dc40b5904293e341e44f8852113d141e6296851b141541de2b984e2a0eb12cc2635049895e144a724ce490b4916462d58590a08f019403485950a153fde7fb840d082645e27fbd15f0832458a2fec1cb0bf93fce2e68fcb8d42138a7dec55b0ab215cc25c84e29e7b0ffc79e4f839cca19aa7bec5bd0b993dae03480650d421a54289470d8e1a1b4237cc6f908393d8635286990a253d3e06882b50e4e3904387800300d93d2e7a591610836458a7a5c411082645f27a4c3fb080e10148b74f47880a100420391928ebf07d43af4c058576301273ec6c71cf910c621883ac9e8b3ef42248f609e87009c00b863507c107e60fc8417083245f20fcd175083645e20fbc1f903ee117a79ec3f91f553cd62de85ce9e671a8434a850e8df31be441545fd85824ac22fcc5fd0d2a17e2428c4b90ae62142798c6b10ddd11de31c809d08ed39de0e28e769e3f3c7c4ae44fb89f61b4c8fd8f1c9e5f18bc2e64f2d89624922795c1691eed3c8e0348f231e4f100420690569e4701a40318f219eda0fd47b54f1f892e25aa78ec06900c63c6c8c084191f6d3c6e20083ff1f953c66034806500c63edc0b590989e2f044c2674f15910a125c4484f138962131a788c6bf1e1f01a403284b90a1d1ed6034806500c63f147be84eb1f6d13ee36c84fb0f693c1e11f92b302a113ee2cb84fb0da51ed6787806307da1ed405f8f07094e1f8405f84ad0c62129a783c06500c63c1a787c7b502ca347c2aa4f07a14205ac7e047b58f6a3c1a786cac90fc51ed62a4854f0a2a050c91a87b512c13c2e45986f29e0f050c43148b38ee62122429c8b310a53c1692084c69e03222c1f388789dff18dc1178efb94a60cd277cc06700ca0c5c1a647b592ba25543da894e9def01a40338e558b7a17ea3dac4b12492167c3e687e28ecb0ad43af473f83e20b0c11f473d950629e41aa8a748e3f030432c4433877210e20cdc4330c9617843da409386ca0a24049819b0006003c72a40938e7e1cf43b2871f0eaa00140494ef387460bba0d1c55f034539561598e549de30f1c3534eef83960542776c3551909214e4298873022e217a459ceed113e044c4594eed8222043c4894eeb80ca057401480c69d7b02441c18ebc9dd31acc3684ee789721b1c3534ee58c4615fc772868d0d16185c94986ee9dcb15fc3118e151da93b8e35886d09dc30e0c7704d2f8b9e173402b8d2e9dc318b40488edd893e1b9c22b4edb8d8e142276bc31b024a0ce276ac57f0ac53b4e31e85bb0c2d3b3e31c809d05553af60da923709993aee02880a69d470b743364e9f811e01fc0418e9f05f60a9a74fc225011d3a5e0478e8780fe020c31b8e9e9483153c36a408f811e250a3d7c08500fe1eba4edc26b1461257e0888e829153124c335484d909a3fdc2218ff2909b111c2249094885f220c2be888886db16042c28a22862712442cf408f811e04544ba831312b6257c46d8e9706ea01fc040836d115210bc2ba843f0386255c0e981350afa219c48285230d5a177e72485a0885f0db4454895f11b63a5c1ba807f0102254c355842f12ae177c0e1810b13b629022efc95f12ae15f42c88953017a00b400c8577129a129c1f08491079e45a2217c95312be02f401680192486219c962842f0aee253425383e109220f3c84a816b1f5510be3558e9706ea01fc04081c30216276c744436d817a06ac0ca836d2486079a1b6c95f11b63a5c1ba80810b22255c9b8857d0e0e3a8c2ae4313811e25d44ad831503b622a418988da862b) (ReplayFast.packedGroup 6 0xf3c76a4d859b0a18b43128bc09b0b33543138bb497f73614316862517f536166c2862717d14bb697693af17554fe62598564a7ef070c06c80a2a7eb18fc33553f3803a00cc1f053f180960972918d07524623652745c68b1cfd38f62de8e3c9b2b12cc7454beb9b2a18943138bea9b2b36543168c16a7df08ac2ea53eb87aa174a9aed35d18be0dec5d753e78a664f3a85dd0bb0c46189c5fe53e58c5620ea9f1c6b319c14f862e0821b0ba54f7e2958d04a7bb0dfc3e153db84e6477a9ecc5371aa94f5e9eb8c970a5631ea9ebc5370a6231ca9eac53119bd4f3e585852b15dd4f369d38a9a9d2b01fc04280bd1d29369e6d3852b0a6e4f326d3cda70a624f3a6d3cda70a4a36ea9e9d1fd0bf14f46032806303194f3e28c8dd6a79b147c6d653cb80c6019c13053c98aea04a42a784df0d2e29029e2c42b27894f1e3548510a78b2e941bd8c54a7872e8c1bd8c52a78316ec31e8618a77f1ad4618535f89ba4d7c27153bd8c0e180c64e53bb8bf617d49dcc2470ca94ede65086b124494ed62c0857f18f93dae2ca8f6aa7672eac1bd8c5aa6fb10ac9be53b18c0e327a9d7c62d18d14eb605e81eca75714f42928af2a753020403f81c2a74f4e9c1cf935306a62b0a9d3d35319914e960e180d903d94e8e94f8474a73f2aec1a98cc0a6cb0de49b251bb906248bc8dd539d87b210ca9cbc63f1e614bd62158a6497df2fbc31286270c462fc27c1c05d25e937c62ae85810ee7147c3b94c119f063b8a607cc0f1be2189c6084c0f8c4618ac6074c239846189c3118c26a7274e4c312862717e54e4e612862d1b414e462c086b90efd4e3e313862317854e3636282490b7a17da9c5c5811abd4e262de83eea70f188c3138c18a7071904300866aa70334141aa8cc0a6ff47f42fd537d896e161452b8562a6f71614377537986ae2aea344c63f0c2e1a2437853758a6e181c7a34d9f89663b521e3c3c70b99308e704862b18492fbe5f78d9f0c5a308a564c6b70c8216045644bef8c5218ac5f753738d6620ea026c04d013d2b5e1ab8ad6a6db0de41bf8be2a6d70d5c54a536986fe2caa5f0c37f17c14d961bf8bdea6c735bc1a98b04a6c30dfc597535f825215629aec37906fe2f9a9adc5850afe375a553c359154d4d6662c837b17514d5e5d3837b18ad4d4e1aa835715614d460948ff290771aa441d534f882a103c201915ea69b170410d85cea69718bc7be53498d861a9a6accd5918ed4a2e317928aa68f189c5ff53438c5e4c8a911d2231dc54d0617e82aea67f12cc2588dcea5d74bac58b837b16694cf61bc838106fe2c7274ec1d51d3a316a99dc5b90b994bce37792f30b3d4ce61aa8d70a66715748e386ff06521322998c6450d6e1bba997c4b31cfd4cae19491c6a6530dec2ae5327812206d297cc56f25f14c8e9458438a6431604377531f86aa2d7298cc8290dd2179298ac5bb0c8a478a696c5d50b9e0f746965311a6f61a02987d37f0d01481638887030dfe1ae4258858124094c2e362834ca603095c0fc52d98b7a1b1496c4e7f8d5639fa97ec6ab25fa1572347c68f06614bfe36381570a194bf637f8930a5f70d545d952f9893a16da97bc49d0cf106661848198a5e7123431d8678a5e3013c0534ef18d321b4a1e2c3c51de14bbe24f86eb0b76191430b52ed8c4e18945cf445581221152761cec30cf14bae1c1837d17394b960488e20a5c302442ae92df8df6115296ec3e10ba54a9667392a5185d4b6612485faa5af0bf499a52d59c4e3b6c0ab855aa5a70e141d552d189223922967c5810bbd4b363228e6ca59715fc2ef5047a08e26ea964c117194d4b061ab8ad2a573048c01a529d8d72161498452218b4248843684f3da53a36025b6cb6d1e7926562b983db13294ade24b85a4a3d724048f58946a56b1aa43568938a55b48cc1b752ab80624a7a954c37906e6346a953c35506ae2b3a952c35519754a8e1ab835515b14a8617d82aea53b0d4c589529b8d222032949c8490ddd3a761ac8aa896c72d8c74e5291a46620b2947c6930dc94a3608c86e4a5170f1c9e4528780664a7a941cb4106fa3162940c6011dd149f61aa8d7aa4f71a8434a8508a4ef181c36852758b7a17d2939c6410c0249aa936c3551aad1a3e34784c8a4d3039c256526787020de45b85261968e0df462f52178b7a485a92ec4971c91495e3fd880f0cd5370e35b86410ddd36f66de8dc2a47348d464c52178d7a17d25b7c38106f22dba6dec6411b79484e31f86451bf1482e31f86451b7d48262bf8deca40f18fc3228c9aa40b131c27983f50b3d47ee26086a68e87144c28481550ab507e60fc8742a3f312cc8fc882c9dab3b548fcd231098d47de2c28dd094f3045c0898a78a3e737fc2bf8df29ab30d546ac51ed8a5a133a41cc373107147ae1aa89708f2f1e5c1d351e387ce179230fc5bb0c8a187a8ecc63f24d547161aa8cc4a3730d546b251b7968a0df462e51ad87ba08c611885d2a34b1aa43558c7aa3471904736504786aa29327a5c37307022d827a4c5dd21412d8e1b9838116c53d1e28888231dc52db61c0837916d93aa67548c3f06ee2cd279ecb4306fa316a788c30107553bce2c092249dcb045c4a7483d86e620f2769c37307020de45af4ea986fa0dc45994e9d98920ddc5a1419b890a066a049c2b701251ece0e387b28ec703343b14e9b856e)))) (q (q (ReplayFast.packedGroup 6 0x544c7b580410e0b3f2481d82c5851a1c12020c2c50dda184c81b804120d9544e7cf8407227d54461f781f8a9f3156ca7c8552aa1f18bc1ef93eea923076ca48550d8a6e14f4444550b8d461a541a555098b82086c120820c8e971d2c6bb5507884a097aa82d3b329b5514e3589452aa0712cc2664027802e009c1f055018ae218bc372869b1a5e5232a7fc389155d53f612286588f4718bc79a85bd049253dc11587a2a9f70e64a3d54f982ae0e6471254f78d8a17ea9efd3d527bd53d6183949183ae52e2874c3df2921437e86f90e921d553ce2ba93a902524eb29e7c5c1043a173a9dac355276937a69ad93cf1bd153c625386590cf153b66e086451b890a7614e828101820b4ca7654efa7d20042a76c4a70cfd4b762e092dca9d733dc9988cf8a8371b1ca0d54e9823605ca179c2ad055e0bcc140474ba6ba317c5f38d511ad21d2c35694e78c5a1244119c5810eed04861198120a9cb14646b44e918b763a4241ec26b1079538e1358294a9c30dc45cd4d538a62354a1a8d34506a1537e1eb84bb09c54f169b6942f06fe4f12a69c62d0c4e3532a4ccbff182612cca4c52dd8c5e4b72968c62d25a14b5604294d28e871a8434a85c125aa144c08a8742a5174a2c94f5147a28e462aa6ec38906d543a637690e8a31f0d449a28010a28f463c3769146a8bb049c0f653d3a8ba4f4aa6dd4b90e3e19ea3d8c71f2971010e02187b0a087080413f426da2a6429488290cb04da44ba7bdd04302e205a47bd54d981fe056aa6bc63b0cf553569178caca9a70ee401a4d218a6e14c469054d1887216fc1dc85d2a99f0dfc1b98bcea5bb007401992dca99b18bc372869f06691ee61b987b8a9970b4414054a1a9422ebaa64c3ef0a1d531e94f8010a98b1a9419b54c389c63afc27286970d4a12f48d8854d03fe05741a654c18d42174a9eac53727a950aea1586f2a34b1ab48d254538d72514a898c2d90cb12f2e2c08bca9ed744c4376912e8a1714542858da68e871a5435087431ed552fe65f857f198152f61f79316a9770fe47da4f6b9ed600d2a5cc4a70d0104868e7831b024152de36294970d4d52d66b78cc8a96734d42c08d288337184c0cd54b18d221862a57c3b7063552b6188820aa75714dc9d554ab8f8637faa54c34d294f040c35354a581820e62a51c6271cfd5286626826b194104860908336a32b460478d9194a3f71b1c8fd4ec59d8a173a18dc319063600d2a48c3d72921525e18e9496a93f019c0629466a93b306c2958bfea9371b1c0ab9164a93330946108bd7175e2ffc2dd86b706221ab424d5155a33a45543769198a92f0c7c01a4f7f9efe13c47dc5495a76619ec92f80109e9f017c7a7549385ae093aa48c1352915523e34d85cea7cf12442d253cf8b02373a6ddd3e7279e14e46dd548da6de0042a45ced706720c6401a4d3b9a7e191469d54898d8e130418f86a6a90f12dc2c29248a90b15d48d880350246137a9ecd3d706aa4f6207ec0fd1aed520e93181c2a903055c97f850b097e0fbaa3fc6f51cda37bc2bf8dfa9d9b0274766547d8a4a2adaa3dc157068d51e6093833aa8ef1ab441e4cab871232aaa37d3d727b20d549efd3df19cd4f669ec8d5d0a5635da9ecc53127b150ae35b8d0a81fb03f4a374af3a8562bf42c28af29adf0e2465b40fd9ade15fc6bb40fb81f603f43535475863e0d22a39c1d1018d395e0e18e57030e070a40cc577103151c665c8cbb248232faa37cd511ade49046ae546d8712468aa35cc5718aa313c62894698afe4902a33c06507320d1a4cbc493132d519662a858518a5518e314883aa8b71494642544fa89e356a5edcbdb17455166a2d853328b1418640f906095d714c429e8aea95cf14c429e8ae6a8c3149429e8a8ea89b00a4a264da98a6214946d44d538a4a354aa2fc5310a4a3692a2ec6c30bed516e6d6852715dd516628c8afaa8af056c287545586b2316a9a9d353279b1b2c9e6835918554ece2b886e4a6db4db49d954538d6e3772a28c261069e096a761c6b110863b0a8e2d1c506aa30e28e2d1c518b5513e1aa8c789ccf18fc7338ee2a89b006409f93a8a3c718f48f1544b86a631eaa09d4131061398635c8585096e398437754498aa21b52a23c57509bd51161a98b0aa887149463f544186b22a92a1fc3d309c550f636185c497b70d545ed543b86b22a120a2c145068d50e615b80d5250950de9d38c3ca86b0fe42795363a6c6323aa19c63b0bf150c636392549da332fc406c3551865163e31d86188b133b44406436786ce16242c753658d7212dc2c28e610de54d5e9b2935693e727cc379542f97b20dfc62745658d161592786cf0d0b4150b62bf85811b9950ae2bf858115e14e2e2bf938aa85301a406354278856113aa12c8050321508e0858515099145962ca850ca0470f3c8b39165088e408aa10c493089d4ca63139328902f205c2cf4eaf85c60dec75752f38fca210c979541f84521742a0ece651dc5506e25f86a6a82f0dec2ef53f985c6059a8e4d1c927f1504e91785649b9714ac6e5921aa8231b4c36c86bf0aa949061e784910a56490483a52f38d721604979540d8b02370a40bc711102d502e1e78e7ea80f0b8c33646498c922032a02c6b50e1a486aa00c3cf24354ffe9c18e6525013a260898e88a7fb16f42e853fb8c5e3cd29d7c62f0ba93b56259842b0a56) (q (ReplayFast.packedGroup 6 0x39de360944888e30174971446f88e21b8c2374e6b856e397c3848e9a9caf1d5c38a806d000a08fa70ac0791ced36de1128f349adf08bc1574af3a49e20ea4abc05507c120fe6628359157d203631785ce8f3b15347b3474386f60b8c1d346778c02518a1d8d30f0cf10b1638087c5099239fc19483cb2676471a14ec5310a6e36da136c26d1c1218a46d0426d8c4618946d14109907e3b8a020c62f008201ae1148ec4808318bc14e8041013a08949a04041853a01ac76f862f053a010424e81a1089d010614e84590aee18bc9a6806b00820f6438285cd0d42138c09180931dbe00d2049c07f010a11d2020c29d00d63b7c317829d0aee024c9a585cd0b7e0fbc020855b27460b9c0848da71c2a3eb4a5d8fc6821317342df86950d42156ca5e409380820a7403583d5012616f434a86a10ab652f46d38593032204248cc917b03720ffc1d9919081f74b1413140938c5e4d3414e845900d601041ea80930052156c81d949704da063c6d380fa84db1d2c0e8c6c50492041e0ac834c81f718bc9a6829d0082041c035845907aa024c2bb80fb01ee4e92084caf31bd20d5c1ac946481f70f542ad903b0052063c0c885930c5e173c1e58109294a0d3c1da81f9091a44c40dc83b115e60d0c07d8f7a837346648bd84071f89042681d8109068d063e260817b8d8e0564a64411ba92e47ea083c62f269a0a7422c806b00820f5404980ff0b9e00a42ad810720761d2c0c88109068e52941cc82f728a104261298245281207e2083c10701fe156c8b286c72075024e9d6803480830a742bb862f00820f649a84041853a01ac76f862f008217342df86a30d424d2c9a6829d00d611642bb93a300fe00d408d81d1012604240a981550322164c2a98397101a4e047b5916d23320fe48bd40938c5e17342df857703724e8a020c0930b9216f434a86a3053a0f54317934d04fe059403584590356063c0619389073219642ca87430aa6369c136834b0b2a021403f816503564554020817b058a544a020d0df02ca06ac0bf804084db1654061808104fe0454127826d06da255a0c7c0930b921a8c350829d07aa0f2c317806b08b234b408d81d1031e04240a981550aa639aa0c7c6950d4603fc94b818f072e19dc6648d6f0f3a37a42ca855322a51e762de83ef0b2a1d0a33bd2a5270248c476841d18d2a1a8428a8da702aa45920cdc1530699024e14e83cb0c5e4d3413f806b0aee173c0cd807f010a024c239417992ea0d544a54093810202142ca80c30732004403f80290356395ca41867702f2480413087a70126369ca3782492901024e2ca80c3073201fc040809306da07441249481136624741aa8a1c83a31e744ba419b853a1164317934d07aa00d408d85cf041e0f2c03585770336070c043846703a2154c6d38e6b292e054c8fa818d04a60d32735c593072e1e74406cde9199235bc8a941d1806a046c1e584c102aa47d40849165292e145421281d128e60bdc326867e8f3b46949529381101a52fc2d087e50ca241d465f41d183a24d74a4c8cc91ade1e7416e867f292609823cec3a70f3e1e7439791b5053650ac31391f283a34694952938103a220361aa880d173230e42bf8627282d0746a5f85a10fca1f8c32891b520ea53aa0cdc29d08b218bc9a683d5006a046c2e783cb04fe01ac2bb84410cb603fc9b685531b4e164c94581d1031a094c0dc8473091a47f406382b124560e5c16c874b03360ec66d385531bd239ac1aa9146833744bc8bd919b233244148c585dd0762066a735cf6b1cd548ae2bb922aa6db0a7422c862f269a0f5401a810501fe01ac945936d23f61e2c712536d8aee0e5c915c0110dc947d634b86990211116631783dd27dd01ae2bb862f060e388c91586e50d02173422c83d90022074ca26806a853b18bc14e822505fa3cd42e7869b2a09113e340830923e90a7614e9343089d35ae2de874a889f18bc0ed93b3286e523a14ec62f053a53d49a6950f0e0a4d0c6b5934b0b7a0f2c22751eb913227441a9893c9a5f0d641aa8860889f3b7c13f857529e646c401a9485024614549fb80ff020a113c81d855903da5294712444fa476113c3a5c6c504924dfa227c593072e004435386af089e4e4c9ae874b1bd235bc6979308889f4e047b591eb0db64db42d087e50fc61ccc8da9251074250bc248844f08564f1407751eb8d5236142ef4f6ba76a4e2a76fd49f23d535ae317829d0aea53d49a186e5291a536a697c6ad29423b7a382c5bf07ae173214ec62f269a0eec382934b1e6a16f43d1822b1a5e0a740ed839700224eca14ec3e1076e00b40139219053a53d41cb8321002250f481d81ab279a35ac32694729ad7164c2a9946f072e19fc6b5816324c61e9c0498f6b1bd14f362a9825704a217e433a81f8a74f53946ae47058c5e1c1483693a7279a4d0ca1bd4952766095c21853cd860e52429d3c62f274e536a049d037225e44d48659153019a024a9c0d38118694e9e317830905ee53c2735ce6b1921451e7358d571ae2372c6b1506d8baa173c2df83e0a07750dc9d393cc9ed74a947b58355186a30cca348c2c9ed751ac9c094bf28e11c16317822b27de012c13183072a0240ea162d0df1ed60b143768704858b40dc1628fc4a07718bc9f7804b0456173c351826304be0b249a6824f060e53e4184801f094e5442020d155228e) (ReplayFast.packedGroup 6 0x4e0a37cc6f90da11e8656386d28f2b18fc5c54737860e4fec715867a8d930d1c8f8826089f748d40a184ef87e6096a275d2570c2d10f602b92d484f746fc0f3423b80c6031a0fbc083059e031a0f8c1cd0f4106de07185ab094d031632887aa815f18c43f0403b90c60d4c4a34025815e00ec01286b500b214540338065018a0d1c1c280590a2a284a062c06900ce1e542d087e70fc620948da896128661bba057c03b004a019c0328955068e0e1435880590a2a165c4278f18807700ec50c81090da500ee012851500b2019c032803b124a16843f191b510960e14883403b93760162012c597021201640328063004a063401d80af018a22544ae84fa818b148c7bd40af8daa286201dc06500c6063401d88790a763dea01dc06500c6063403480670a423dec4ae87b522f644148529045141600ea012c59700b2008c00b8025028204fc05785810f6a13ec0f88065214a05940db81bf219640dc05dc0cb00721ca2057c023002e009409f814100b2042448c80bb015e10f205dc4fb143202be1aa81d3135d009642784fb004a246450c8a050216019c032835712aa21e41a38129070a260c45c9251035e1cb44214025909e13ec2cb8059017e019401187b50d92009451b80af112a04a446781a703d6244c05d84eb219606544d040bb80ca147c85240af8a4605ac85240258f6a0164034806700ca008c00b852122f644148528a0b004a06ac09c81a702ca432c222873725321eec11d80af000a1ca2012c0590a42019c8828065214a01a48bd8a0b0d921ed427d92b5018a008c00b802503ee04e445281a702ca432c0e284450e6e4a64602912f017609eca3382fb226907de09480590a42019c8828065214a01a48bd84ef0f6a06dc0df90cb206e032c0fb835710fd07de29086b91a2e168424087e3236a07dc40486f28d931ed427d805900ca24e429090a50d92227c0948a1e8d93247c01181ab034e432c0ca8906887b1b54492410982121afc27d80590d821e52084c43d23ce04243648697110a016429d85210a2a27c43be8878910b016408486c90a7614b4363894f2476218a364c43d23ce042434b86c90a2a01640f885230efa2252084c109087a13ec76f41098212016452386c90d821afc3ca46c994321b1c4b84109887a1b240848059110a16044d748858d8e251a364c3550212016448086c70b022462084c43d00ce0194364835512021b141a3810912511b260338065128e1b141a389bf02130e14302810888f311e47c1443d9df210f452688850b2e01643658e5b1dee1b2272dc6af1cb60e1478ccf1d1e153be602c853711093bde034806700c617e4130863b060e4284303896a9cb7019c032834694bb0d5c431436b86220dcc1b54961a4a62582526c43d109d291e2c08058947f12c42794a1f82d6217a505c5e31e91221621e8059110a24e448c89bb8b0213ea4c6c3fb22d5213e427805892bb160443c4885887a2212492c581143122162cb8059110a286448983e714ba1b144b849138b023c642c0839f00d2019c032909921fa25c41a3835d070a1e0442589a1258e4af4421844503261e3441c488580b213ec427c5810afe28123cac58112a910f635f86c712e210f436186c7120201641ab896110c6150c72d857b0a6e4cdc929443d8d7e016403280630046005c21e87951272244c296884f10be04fc7bd484f80ca018c22fc023002e117a3cac43d0f2a1b1c03280630046005c22f88628f2b0d5c36386bf12e110f636386bf087a25c22c5c117099d10f6363890100b2145436186c706ae25844319253104620ac328871103a6253c01180170282229408b91ed0b4a0f2c791405980b2282c21e86c712b910f621e86a500ce01941a6895c88bf06340e98140887b471c526845f148e10f451f8059141601a4032850f0a2614542bd9281104246d46e144ed8d324992274c6c71df1117e02c8a0b12ba1b1c77c806700c6117c183826088bf24948e3904680b3016451f843d80d2019c4ae820929ed01664ae805900ce018c12f91c70452411c492420980ce01943518695069901660338065068e0e14031826100b2139c8e38a4d060e165c52385d7018a01a432d864124e6195c27484eb230501668e38a4d00b222141ab895d124a07ee18b926480b33dcc033806500b207ec492895d068e0e144c683110412177451f86c51ded082621e85151ee6471c52686b50d5201a403386d1021249ac41084ed0c76178c22f8a3f0b7208220fdc43d030e386202cc06900ca018c7bb81651ee6139c8e38a4d109e019c02c895d068e1e5481f923d124a0d544dd83a90b2e423484c80d1056a07ec2c5858d24fd1e560c3843d89ce471c5268065087a22142948597214a161450f443d9ee6471c52684e700ca018c0b2818d20fe27c4840812723ce0e7c191806500ce00944ae8795062e0d1c8448a27087942068e38a4d0046005c492814106aa074c4dd507f80ca018c0c6812923ce2574033806500c60d1c1d482609ee70194034806720fe018c7b984072101471e0a1895c9d033a0436851ad8c660c0433d519b81420aba8c5c2dd075527fe31b8fcb0ba5082636285fe83e3139c4f889ff0a2e29320a5c2090501035e0f8814b01ad45b693392609c730ae471c4819813a20628aac62f27dd451e99e92eaa1bf18e48d64d2b8c6a34aa7b5c637279d))) (q (ReplayFast.packedGroup 6 0x19642cc89650e36258411c90f50abe256a74ac4071fed276e0618143073a3e0a16fc6351d290336066814305bd262e4ed898a8e373e142ed85d921dd0b7e16f8f8f1e9629ac53088ff0b76189c7b989d11f1626941358f870c5e19ec31d861910061c6c3918f8d127a1ee412d83a3041e2dca7c6c22904b53e2e7b989d105be3e3c47f8f4b14c229ac061807f01063e2c3298a710c7a0b8c888901b1f320a3412990da9f170b7c7a580c30c5e496a7b9c2df1f1e23fc7a58a6114d6030c04189a504d63dcc16f8f8f11fe29ac4d2826b1e962984061807f01063e2c12987370ca629c431e9111202e0a3c86b47378c5e1cda7c5c2df1f1e23fc53589a504d63d2c0618f871f1319644734f879e96298453580c30106194c538863d1f0b3e1489242df9e960334061808305be050c18382fb14d629844d2865314e223fc135863d1f2a449412a8f858bba43c216fcf4b019a050c5358a611eae18bc17e88ff05be173c35186950fe626941358f8504aa0d340bf91ea9f0b030c0418f739f26176432c8f9485bf03340a18f4b1eae0bf447f8a6114d6020c128825705be3d6613589a49eaf050c7aaca610c0629c27a5d2d9019b0334521d23512e90b7e7c985dd1f1103360668f550186196416f8a431e953d5603f80831eaa18dc11282ac9eab095c06180bd011e0c3431785cf0d2a1b4c4ba40cd819a3e3c7c64ec19eae3b047aa82851eb13b06144828d1f0d0b7e06186590056093c16f8f7294873e1452a82df8bba3e2a066cf91128604541c48fb11d82021403f8075010602044b4826b201a444c88a90ab2212421414780cd09020b7c0e280f121a211c41148165148624127d8cf8f11b53e464a58ec180fe020c760808e9f1f01fc0418ec09f1b030c04783948f131a643c44a4392960d4c43349dd94b2290c52a8a2925ea27727c5c0c30cb2030c015824f010a3e340418f8b1f1e176452a4f85818600ac12780830cb23e147c585dd12c93e2e7c486131f1d3e16061802b049e02144b089649f0720dc0474f7791f6299c135899e9eaf3d5c7c2828f1f213dce7dd85db1f153d2e0418f93010a3ec47dd861314d6485c52a4d2d8c6a34b27a4c6350b993c7611094789e33047c0aa854303193be62b983d91f9634aa77bc6250a2108c631b83df04613bc615680db01413b162e0821d1a55396e11082a89c571aa430081669b6f0e0c2884d3d8de24d9c1b54d1786b6023a233c467104d2fc663f83551ac12fb61aa891c97172dec0898b4697130bdc1228260970b193433d436f862209ac1b7472f8c7a1cbc4c34b7d892638425bbc4f908512dce1ba94e295a70d545694b69844a18dc1574b61844a18dc2e74b5581be079a563c57307b2137208dc11b00692a2e317867894ff180c8f14a4d80b601740308f76948f12e451bc6c702ae143a50fc57f1e610aae37182aa9433531c1dc8010942712e469e4a0b9d7e15b429f8a0580aa13724f8cf13096248b24dfc157031926ee31b8db6935f18d42ea49a18aea138a423c2c104791a2616982808c2f188c42386eb0c2e1a2434292da908f211c24f86830de1260e124825a8acb15fc8da922f0aca1bba4b8c6ab0a2125864b090fb0bb244024b0c5dd0bb645ca4aec2d90ca9251e203906e9273100481f492980f601e47fd4925806600c4190846a923f01ec15982852509246615982ee9227037c0f64907877e0642473c62f1c4522e6173825882bf03dc0af488599720d5461647e1825e0cea364c88517e61b244428bf30fc218145f6862f269616f45da874b0e0a1e8a3f0c7e10d8e2ed23f0c88517e61f845cf88e711d618143038bed17e24fec1158bb506ae0924545889f8b86525ca1848858da61b045da47e18fc22fcc43fc2291de20cd23f0c7e117da18045f8884f845218bc7624809863600d408e83368fc308a49fd86c98c0e2fc22e1c5c307d617ea1dec62f04524d348f085cf06720ef402a811d00690a5635286990a190a1e14387e1171d0a1e14a8b890d9218845b486a90c5e2e3432086370c6a2c9c5c58b730b76202416e83ab070a468c42187fb0c320a1c3e148098c021904336880f0ff6261c2158b84852b1b2414a8b6910120c1c306825b048e09241ce480996d216f42e38b548f431a6419a47958f6a1fb2397c4430cd5171e12486c50e5d0a565b4829516aa0924362862f0b8e1cbe2fb8655059a0e4c1d54295852a18bc5c64295971208a459f86ad052a0e1431b8b2727ba2e2a14ac64116d208a459f862107560b7417d8b270fc22e3c3008b61052a09ac5c546c98f421b241148b3e8d931e845b4872f171a2d5402c88c3060e1a043648393260d1b2698382450d911cbe7a588c300b21cbc5c786b106ae2d5453f8795044a086c1158b270c5620241c2884f048a0774063484f971e0d5c53f8b550d5a230c02c834728f6054c5be80350e0a2ddc6d382c589620b12404c6b10d5a3ac23f0c14316a91cbe36986930d7e1b945be86ad044a1b4c36c8b270d2a1454315837f0b9a1c041e584d50f8a3c4c5bb4295841e19b4407872f044a2c9c1bf82948f431e845b447bb88fa073ca1c47a18f422e3c35888c300b21cdc5c68795158e4d342e785d50b721a8c2de85bf24ca2e243278b3f0c0243b41978b5520e6015401a80f7069a0d2c11a83850bce39b437488468f6b0e148c547ab8926) (q (ReplayFast.packedGroup 6 0x1fc446680cb03a60db2047c72912120dd446b4075824e1e3c4f288fb011e272c1bd807513fa049c752808d019618142988a59265e16f41e58f48811f1e3c093808f0196030c3028a59054f19549c6429988ca23cc463892d132606541b7407580ea024c04681ed0196181c09389cb0fe2074c46641278196181430389bb14b101d606580750c0e0d5449b4075812607b40b280c3017a3a1c097888903f60c341ca8115024e22bc0e2829900ea236a14cc86f11c907162ba93a8824f032c3038a6680eb01d44b7408d854e3a1c04640f1824e4ea2046c1ed054e03c43cb808c81e349344ad408d91de22fc38d84ab01961aa4153855d0dee127c133871b13ae02440da810b13160a644ad820f1c1901d6042807f00ea020c04082e3129a09ac88690a92106402c8848427038a03c4046838708e11e5e3cb88ab06ea227238dc961054e18d4114871a92c318c415380cb0c0a28a41148f34921b0d54472471b819628d479a86011451119638d838108c91c6e451838311ad0db61aa89ca854f07b406586a91246243415381a1012627bc7468a310c0a28a42de934b16c20f2c477837f0c4e38b41aa8117136e074c45f42a7924607b406582a7117e074c4b042a792462434065897b12460e0438d81ed019612ac4b282a714461aa42ef895b0af6284c1b68a0892cb248c0f680cb03c2258238dc9d71246243406586a913de1c6c45f838112f623bc2558deb12c925ee1ad89608e37248c0f681d30e3626da4b2c37f0122045c0da496186aa26da4a5c0c30cb1250e1aa89ac924f12c428d84c8921b032c3038a34915f032c303899e8fe323ec7bb87f113c9024e31a8092911348f474b486f915e271c4db89a912f609ac3f848618c5e23123f8c08500fe020c040809120223fec215819513351e5e1c183771d0e237a364c88f0a6a27d2232c37f11390a9e36780ca812715cc1ec809283db032c15381ed0d9211943c7c60701951b260658607126d11961ab889283db0a9c06586a9017a1b240f6835b08ca1e3c49388611246235c484853b06ea4b2a3c7c78f08cb02f436481ed03ce0d6c042807f0c4212ac2bb93a908e6024c2328e93002200841a8478f817a1b240f6835b0e52032c35486cf06ae222496588828e530dcc1bf88de8e370d5406546c9854e00a400c86c906b6076c09c808f060e18bc0d080c3005a006433d86590b7a4d2c1f08ebf0e951b2615380cb0bd734bc4378357121912ae4f088f50d910aae3128e7e854f030c05e802d055607b40f282a70c5e0e64a6393b2854f02f415581e503da15c49d481351d0e3a9408582a701961aa4255886f136e26b4472853509660dd45e644ab81960d643038892854f0a9c065436186e21e5a153c97b06b221aa0d7cdeb035d032e38d8a3b019617ac15393ad05573a1c0fd808e854f1c6c2f580cb06c2269449e83730d5a23445288899017a021404181ed0e520a9c17d88ff0c4e09ac2ae86ff1d12280c2ba830705be29c44f384ab0856125489342a78e360d8446880bd019617ac0f689a5127a0dcc18886ad00fe020c3c78ecf06b60aac153826d2752083c08587f08f1f1ca438d893d0e3617ac06589a511fe189c1b986ad14a222642bf85390bbd1ca638d8a6a86c3032c2f580bd0356079a065c5eb0b2a0d84065802d240647f425c854314260454286460f805a47f21b0c71b0bd629ac5288a030d56030c0428081147616542bf84b30f1e195430789e7085643141b089a48c1f280c259857f0d56021404086310e5223444a189a5032a0ddc862860f2391250e4688083010242cc0ca89a48f1f280c51d84b314a215fc2ca86ab134a1e3c0ca88d106c2279c31a872886c3021404191cb08560d8489547298aee14ac394478f810a020c04090b3219e184c8624729810a01fc2398093091a0f2c782471b819600b491a83ee8bd7032c01685eb062a47f22f5c7290bd623fc38d81a113ce29ac4d2826b147610ac4d289d10186021404183990712445238dc8ff0342279c0418a6b00fe02040ed88d101222694135878f1ff517ae38d80cb0bd61ca43b3c63305fa19ea394c76711fe1ca4041807f0c6e3aca3b3c729134a29ac0ed88d114e2030c041808104d618fc32a878f21691ca606183990e5117ae2f58b608e5327444d2837114d629c44a580c3010a020432a863f07123c248a590bf25b618fc37a855f14751c6e06585f5805a0fba065c0cb03f6250a11cc6990d4617d2065c94325b208e406589d101863e2411c8f54852f0bec5b440cb92c2032c0bec2fd1f1d033612482608197250c96c80cd047223fc4b0808314c225940658a6b134a09ac38d8675080e106488e40cb8472298447f8a6b12ca0b741288f59019a08e449e8379073e020c0408297019600e420d840721a6447c85691eb06a60cbc394904f02fa421a14bc5bb0c4e01fc0418297201e1d9c2ec94b092cb033411c8a6114d616ec31389610c5e24f44d2826b0cf618ec30c88030e461ee41d18083080e442a4b0c39f128608e406180bd010629c44b088ff061a0b8c96c8a6114d6194c31e8f59222125864a18637044a3cd47ab494b8c4629aa4a1c23912e90e6e04884568473050c4ed894b246a276c0618143073608e40158081049e25944b083891285258685b85dd214d08e60a180c313b60e64042808300561b4c35e86bf049e) (ReplayFast.packedGroup 6 0x100e2f685f30d4d0cfe1408fd6857f008c01480c7057e3d4446f80e31fc50afe0148023018e100472c42bb85760cfc7f582bf26ee3f5a19fc2bb0562008c014802f018e0a047eb82b31fb2256c184865285773f5415d8fd7056200bc14042ef88323fa2174d0af108d0346068825581123d420f7c2b903dd08f6068939484770fc47ef41f78ada138a0f9c489091612147ef8fe716ee3f820f7c66505dd06de034806b018e391c15882d505963f5c7ea8fd903ea192c11f875b0c2a104c20c87bd1fba3f8c30991d51fc105b620c8fe2829f10047ef414d80ce0cfc353846b020646c42614089829a022412a8fd88113037c7f4806b029a02240a78feb118e3f6c33283a3029a094c7e988c71fb60adc7f4806b01be018c06381f7048a3f5c40e828503e63f4417481ef0ea9053e16b9324811305344638fdb1fd201ac06f8fcf01123f9c0db8fe527363f640a783a302d9053e0a6806301be3fa403580c705ae3fac9cd8fd9036e3f944638fdb0e561dd43c092c703960e8c0b78e39029e3f8c27382158b5e165a044c14d118e3f6c04486ed1fd505b60b78768811305347f4806b01be018c044414d81be3f540a6816d1fca062c11e8fdf047647bc1a78fd7003e00dc7e981f507de175c60287530b06085414286691fb108f60b68fe5084a3f741fc8fe882db3fa445f8fe902da10547f1416d9fd205b42018fde82db05341af817f1f9e059402585151faa3fa4035823b23ba1efc7eb85d709ce244460290af1fb205b43a4414d9faa3fa403580631c763fac2ed843b084a012c7f2835f02ca05fc7e7823d08061d5c7ef91ff23ba1efc1db86c327a6139c35086a3029a03ac2e2435f80960d7a21dcfe91fba10ec2078fe488773fac21d8fdd1fd23f542ed80df0316198c7e9873f08161d6c7f186110b6a182425386cb1f79198e0c5878688773f747f4865b0cc63f8c2078fe50b6a10ea488c1f5056a3fa403580df00c6059411b80c70eae0b642c38fdb07461da2479c8af0f91231e7f4806301be01ac16a80c68cd3109412b93fc8ccf104c1f783b71fb908ee169808301be08ea325c06b0bb60a7c7f545e19fd6199c23f80d50bae0ac427386691f9e01740e587651faa0b3c7eb8e7b0bc2192a3b2c1cb00ba003498e80ab24e22442006c00b001a3c1a334c3eb118d17fe03d81f50ec914067f58489090a23cc7ef416d8bae139c7ea81f51fca3f3c0b68fdb05b21b0c0e68fe70cd21a8428085fe8cd33f3c05b85d709ce07d47f2816d1fb60b2c7ec82d91fd61b0c2878fe90cd2106c7a8416d856203040e5823f0eae47fc0a7816d02ca4b147a84961882e3d424adc95b01be3d424adc5f1126d253608094a6840f0b541034943a58e250c1a08fcf02d6053a4a1c435126f3f7c48bc4071fd10b0e9d08fd4847b0b0c11e4911801e08fa103c20705010af603d82bd263902c60bf80b11fca3d44402c41b1fd102c60bf8f5102ae02c47f1847b1fbe16463df80b9881a3f72058c17f1ea202c405c815702ca20147ef84870b223f9a402ce3b0f7e0fc48fe8fdd0bae1b14402803f067e43347ea490d900a47f247dc1a71fa123962358e3e8b5b019c71d939500da3f4c01b81ff007e00d42358fdc836f10947ee818b0b5a23947ef8e3b01be065c0db83f51fc506de0db87df0959239671b84f9246a156246fc8df11c91d7e03d875e919b3fa41fc8403119919a633285db056a19a47eb8c050eb61854325c64b0c2623ce9078fe08cd3018c06f8e46886f01a47f4806b086e4c1c0638fe301be10647a844379fd217c47ea85d705b20b4c3268fdb1fae30149388775086e3f8c3348e9a91df3f3c73192b091cb10047a848df87ea0ff4466cfdd084a3f92463c8af23f922fe2078fdc915f14143768fe68e3b1c7428948ab91563eb4200916691570fd41fd8fbe913b36ec298853d0a6e2ba2255c4ab113a0d5c1a98d50913b313c1ac8c6c91131bc4358947e90df18cc17e8e5a8fe3158c1ba837b187d1fbe661838919611e5e3cb828d050a3fc23cbcfed051241f23c7d07904c51ca6a4b8e248e371c6c3948b2102262c5a394c10f02222e8238dca8d14e6045c542456386f20dfc1b98bc689572b9454f835515991196734905a88bb117483284491fc5117622684431fc1109e02a8140872b53fc558438789662f742b14299871232ba0e2c40107ea3eba0bec40b22e9032e22e8432811b3f04203917680eb18948dd406b80ea05f40e280cb00d6181475393fb04523aac48686270fdd01ae03a862f00d6023406581c51d0907b625c9348811b07140f680c3005a02342de824929f61d2a046c0cb038a01d4365804102fa451c04686a910621bf4302829914a90dbe488835513510db64a18916838b01d431781ed0186239c1838e17038a3ae40f086e50cb24d2c2318770838b01d41ad81fb011e0714473863b03da023406586a9018600b432c934b04921b141e58e5523fa055ca3d91bd070a0db42ca91651426145435886f11086194428890750c4e27e21b6c07501960d6c04781ed0342151c2558ec923bd071603a80cb03da023468b86cb0d620d6c46f81fb11ae239c31d80c3005a196412486c51caa47f4020947b113a0e140ca8d3c824f04d40e24075811a07b4093807508821e3c3f888cd06de0db449b436fa49a25ba1b6c1270f1e07b403a808d0882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c16985e080bb017405580f31faa03443f540b180ba05b47ef8069015603cc7ea82b501123d4406880b11fd201ac06382d31fae04143af85d70ccd0416058816d1fbe01a47f4806b018e0b6408240b19fd202c47f0807d1fd605b47ef805d015603cc7ea82b501123d4406885db036e0a84082cfdb0396073c7e78fe70a0a0852058c16d1fbe38d42eb8feb01623f6c0b68fdf0852017405580d101e63f5415a84e70eca22bc7e740b182da3f7c1df805d00d202247a880ab01e63f540688e471fae47f471a85d723aa17fc7ee84111fca13fc5bb8fcf039a3f9a02ec501015603cc7ea82b501a202247a880b1033e04147ed816d1fbe01a402e829e833f05b47ef806903e63fac0f78fe708fa120c7f18fe125d238d4326819e83df07cc7f5816d1fbe02ac06884f9086e0fc20b1c089081a3d42058c16d1fbe02247a8800d01620e740ae40b182da3f7c0448f51001a02c41ce816282a306040ae40f381e605447f140f383de0b3c7eb82d71fd602ac06880891ea23fa433280f31fa609d43098fe123aa104c7ee40f39fd207fc0448f5103de030c033800d08263f7402b8035076e03ca0f7c06700ba031a0b6c089122e3d420a8c08905de3d42055c0ab1fb103fe03485f5018d02ae7f480891ea201ac05581511fa902ae055806b0bb617747f58fdf059a50a2055c0ab01123d4403480f2815702ac7f5806b011207bc0b68fd50bf250540638fd701fe0b2c03d8c051fb649c40448f510826106c7ee8fe50f4a07cc73a8fe682db02247a880f301123d44164806b0e9205b20f7c0891ea203cc04486671ea102ae03580891ea202ac0b641c99c6e068a0a8d39b1fd203a40b641059f9e072c47740ff9ea203cc7a880d11fb20b347f582cb1fb603fc4798181068903fe7e780d11fb20b247ea82cd1fd6176c1658fdb015a05ac17484e708261efc7ee40f3880e3f7a055c2cd01e501760358fe8801b03fc7ef800d0027121c23d80131fcd00360448f51001a3f9c07f8fdf0802004e8ed8fe2801b00347ea805d05aa004c7e781cd01fe3f7c27882bb01d60fa4055810380f6081c7eb405d801a3f5402e80d11fb20b241f4405d9fb603fc7ef80eb00263f3c0f892e7001a3f540e684f100ba0aec05582bd1fae0b3c0a8400d820a3f6407f8fdf03923fac2f1810300263f3c0e684f1057603ac1f4800d0155040e07f8fdf00263f3c07582c71fae040c0f841c9820a3f640098fcf039a03fc7ef84f1057603ac16683e901560546017807b067d041612a80d100263f3c15d81cd274103fe12a80ff1fb200c48fe84c109ce0fbc0098fcf01d6072427c8fe7039a05448ff816b01a2175c0098fcf057638ec72b8fd5080617c40828feb1fa2122c70a41c9900a3f920e3cfe5011225820d4cfe709f2068e20b8fe481ff004c7e780eb006203fc16482cb058e3f547ed8fd723fa0fbc27385d71dde040e9598c0481ff008c01493ec80270aec075803101fe3f4403c8013038e06a47f582cd05b20b4c16b8fd91fb63f5c7ea80d106ca017c08181c91fbe11ac7f3929f1fc2068c2418b7e8393004c0d48feb05ae3f541698fd70326004c0d48feb05ae3f5402f80ff1fa20b347ec80d1038e01e415d803124e2120498e4103802606a47f582d71faa0b4c7eb82cd1fb2034416c8fdb01fe3f4408181011c76175c2f785f31fbd06a600981c91fb20b1c1648fd71faa07bc3a981a90bae30120d4c1ef0ea6004c0e48fd905923f541638fd703521d447ef41ef81fe3f4400981c91fb20b2c7ed82c71fae0d941648fd503ea0aec018864304f2184c2e241c983de3f7c0e48fd5002600c412383ee83df07247ea80891ea2016c07f8fd100260b547ed80d1038e01e415d84891cbe1c241d180d103de3fa20e4c0d1038e004c07f8fd100f20aec01881c91fce122c15f8f51119a3f7c3e780d10ebe3f5c16890951fb50afe0e380ff1fa201e415d82bf1fbe178c15042bf857e1f241cecfe909fe0d1620d8fe4857f00c40aa91fc839300c40e484890f5a3f7a0e4c05f01a2071c00980ff1fa201e415d8e5f253207247ed81c701fe3f4403c80310f5a17b20e4c2d103263f5a0e3c013018203fc7e88023005202dc0e481c71fce3f6c14f80891fd63d4415f8fdf080a3f9427e8598857f06dc7f4401380264aac7f0401380263f6c15f815907390afe15f8fdf08763fac24280290046031c06483451faa03fc7e882bb006206442eb84c30b323f9a21dc0131fb6040c0808e3b226217bc21d44c380f20724150401380260fa407f8fd1068a3f540818101005e38ec26185d70bde3f7c19f85f3838e0aec018875f090312042e2d29f1fc1130e32c801288d714140c843e9804600a42354013804600a42358feb01fe3f440e383451faa017c03c82bb0986171472f931d25324c6c2f984e7115e3f7c2f183e9002608fa2f9c0ff1fa201e415d81c7068a3f5402f85c51cbe4a6401885f30bc606447ef45f3868a3f540178281180a3f5a2f6cfdf0bc642522e2c10101fe122c24484851fce3f7c7f09215120d130e7f585d70b8a1b1407f8fd1068a3f5415d802f0502130c7eb45c58206040471d8eb68987071c02f807906ca301465992710c8e4c72235c0c9018d0d161a2843b857e3f7a1a2c43b0202040c71d83450d4e056401885ed032110ee0818101005e38ec12782bf1fbe) (ReplayFast.packedGroup 6 0x3e62e28ca101f214542c840f98b8a32842d38aa901f2075411f85250a62320c63b8a131d7e12e42f9d3db111917162d38a631551169e2d383011941169e365853d0b23010411f4301828630e211fc301047d112e3d1934a86032d0c2c8830118b603e46248389089631dc645819526ca320c29f8ebf0972282c26e920d23bd112e64583cf0602316c6248389168611045b6862f06b24cbc0ca907525762aa49b291f90ca2320c2258ec30a8e169c251882721811646180856d0ae215bc63b8b6d18d2322c29883cf265e41d497686ff1056494c2c843018be615b42b8856f18ee31a46458531079e12cc5b18e7f26864bb418085c48be717bc08c8976847f08fc63445ef8d9601022f6c1db1d3909d610d82748b8b18cc2e28ee3104619442f78c690ade127423683cb0bd917be1e785eda0ea322a2e2c92f12661a0433d84a30c0a031c3268c98847f08fc08ccb43023231240ca8c8a81f303e464545919376326207cc9330b8a24bc2f7897f093a31a407c8c77079e17b42c88ca10c5e15ec83a87c1236a535c79845ef8b8a127463480f918ee12342c88bab079e32843548ee100822d0a2d3cc8b1686312495d8195200103e62cc85ed0b8a16ac251862f1d7e12e450580f90efa4b141da88c481f3171464585ed0b56169c3178b4301f231240ca8ea10dc917b62e285a70b22328431785250a7a14c46418aa918ee48ec2f0cc8b168631240ca928c8b8b18bc4978933089d16b61ec934a8b2348d42c8459d8d7212c427987032525164636c85ab0c5e0ec2282c5251075058e0b191748a0318dc17d933489fb188c73344f99876331c1aa8d108987191468444c18982381c3228e08898318fc3208e0489171b0c28744898b7619142f34485870602448e1829a890718b46db44818b1219aa23fc52515cd11ee2da8770851f0a3c3cb8fee88d7143c07b9456888f015426c9219027d11161888373066110f616a824e8877152c36c44378b3a370a21ac03d0bed100e135883887d30e2442543bf8ce61b9213dc10f02262d9a072c0e504f50e761ce8b1d06e22c6a1cec37b06ea2d7a1b2c069295d0d167d584471f510cfe4269092851f021c3cb907b051e420a177c02f006634b49f942e981b2029216cc17f068d0b4e05e81ea85a309ac05c42cf848a0e4ca3d42c78a4a0f9c98c9252858715b409784df0d4a12ec25e91cf06710a8e30c82a306d10afe405822f016906be1bb81ae857b1b8ca0c4103845e1b8c08182bb94a60ce215ac6c304924954a3d81570d4a1a7c351850f294a0fac06394b7059601bc0248258856732ac65e42a18afe3c32142c57f0aca1f8c2d042798a5a20ea13ac80b0ba1095624a866a847f18c48df42238c66088c9a0423b897212ec3a542378c660c04340422d86360ce210ac5d10d460ce2103c3db20ed07fe3458bcc8093014c024818c82cf1aa40b341f58c720aba0f9c629281507c6249871683df04445e641cb8062007c09c41c9839204440898b4483932de40878c78801f003c80c9007050a40520e3cb97021e328a0dbc1b7208205c47bc41b782d205ac7b741a99b9216046f141a3a85a379a0cfc6970d4a0d2a0bac3e70bd105b6356883c82c722ac2068fb482a310ac52b85668163019c058414f89722b1a082c5431c35040e1eb83df09b6522a079c3830c5a4b82068c3830c5a4b9205cc623278102de31e86030cd502d631b85d2815715d49af408986ea3112036c22d026e0ce202ec0dd013d016e31c8ecc807f37a4377403d8d461a541a440379ef605bc0bb8174802711f40e78726801f003c887828d21b1003e147828921a9003616686750619002e00f84388003017472c80891ea203947ec814f00020adc7ed82b31fae0ae47f582b51faa02d40558fcf00ba032405e80891ea2003471d85f1086a0cf41a1942502d6139c2d689430e1d00060558fcf00ba03240448f51000202dc72c82c300263f7c0448f5108fa11fc7f38feb0be20722000c0ab1f9e02247a8816b0172002c0008fd50206017406480891ea2016c9618037007e00f40828fdc800302247a880ab1f9e05ac068800101e61c3a000c05d019202247a8806d0172000400740f3a58e02ac7e7805d001a075c22288fa81a3002ca52805c817301740558fcf1cb207347f380891ea210347ee88df082e3f7c3d28fe4801f003c7ec80ab1f9e017406480891ea2016c98e92c31e9e49c400284e7047e0f9c2eb823a801f039402e400b80ba03240448f5100b602ac7e78fdb0396002c98e927125ce03447ee80f31faa0a8411b80b90bae003c2008eef1fbe139c3cd40f381123d440688fdd01e600dc01e81059fa607fc02e80bf017a02247a8800d006a0edc49b40f381563f3c7ed81cb01123d4402d805d01924c0c005c05d017e003403d807d1fae3f840058fd3040210f40688fdc80173f6c0448f5101563f3c0b580891ea2002c0558fcf039601740648149255e4e52068c05d02c6396205cce5900b902c60ff88e4815702ac02e80891ea205b47ef84ff1fca105c72c40ab801a054402e81c71cb1017602e80b11fc605b47ef80890b223d4202ec05d01623f8c0b68fdf01123d440558fcf039a06a2055c0b11fc605b47ef80891ea213fc0d1405d81623f8c0448f51017205b47ef83b700ba3f5c04180b11fc605b47ef806901560fbc72380c723fa)) (q (ReplayFast.packedGroup 6 0x31420e48fb958e1a8469548f3863e05ca379c6b70afe1bca477d233195923963128e2e91c312e408285430ea61dcc1db84dc88cf089417e93af1c2e119c15748df8c46189463548cd8c460022463c63f0c461c5a409ca9d102522fe1f78f32870f045c1c348af833e0b54180483d8186525c41e48ab98522d2408b8ca890934c7c5984847a432109a41ec6c7252a1ca241cc0c30731209e25c888c903b20745c58111021e31ea40ecaef1506045c5564813989a0d4c5654807a88a325a300cd250c02348a0e3c1c7162920164b887e5092214ac2d2473d8e7a20145a383591669201639e835706a62dc23f8c9630fd7221466c47cf82123c3a3e4c6990a1d1ef61aa8d748f531ea419847ad98ba1e961ac8aaa86d70e241b547a38d321a7c352814a8f2f14dc61a44f3896e161427946f98c0e1be23bec497092636423b9c11f025a00d214fc62b280d039e073829e89131adc244476b8a3248123b4c6b9264107161ff81c48ebf189c5b9418983121d623adc2830fe10036074800c8eaf15cca1f475582fe244a3a9c543148d170e36185c28ea301dc49447498972282a2fdc6930d36193c2fd920f12ba004239fc0e703060a7c03592bf268a3bd2233c0dd08cd1c9e2b694c28cef1acc33b449b8d56126a387c31f29510bce31982f28e1318ac75746ef8d523d1a36dc38111c11a261b894dc8bd717ac8f5447f88fe5162321c63725ad0f061db83c109c517b635486ad191d16467688cfc880b014c92243018d2e431a0b1c163115610141fe83f71f55058e0b18301082210247d94301a2be105c7d3416382c6458207cc6950d461a6ca1240098012324c3218301194203e43678009192616841808ca10d6217b462d87e3236a164437940f9860232840048c9301f2320c29085810d1103e60048c9301f2190c344c3011942002464993371dc519d674582788ce718dc40346698b023c2a333c633100d199631a83d90e0a3cbc35085c11342265495c46618c6a49bc8e64653892e18262d28ac90fc517b63298c9f0bda32840048c930c12320c2c086b9244917b63048c830012324c2c086530bda327a304c0f919160024649857f0ca6327c0048c93276e194c64f86090ca619843328ca10cce1adc91c46678012324c1508c8a8ccb1f9c4128c9f0d6249da330c0091926194c95b8c9e8ca730e40a18ca11916002464988e70c76287c42487110afe14dc2cf848d0c970c1c70b4647832a3652321c57f1915080610086888c2b15fc78540f98012324c29b853901f23282308c641090117b60048c93092e17b4424940d247117b600487731925095631482548bc30b5c32a40f9a4862aa2004c009194203e418a8c8281f30024650923509ce03e464f864f19320fc4320860307ce461208cc6ab17990026004857b0d5217b408c86470c2a178430846158bda04643238b430d5200242bd8c8b0c2212cc63b8c491d7e042c0d746119686322c6248b6306c1178664184b7191517162a6877c86c30654a09423f8746204a004c0f9193e0d8411f85150b8a328435886110db618843158629175631a42b785e1190614fc9d88c7724ee208c41486dd0c8614548e6800908420f2c2da84768bc303e464f86110c5231a43158bab0bc20d8432586468c23171465080f9193e0d8411f851527fe32643088ee310521c2c329866a8c2303e430885c5847e152c2a28c770b8a185462d8c830d5639746248c8b0cbf0e2494e41ef8d5607ba30ac5c518b608fc2a28c830d72152c63b85e115520d8407c8c9f0db618843158629175631a462483890c9647345a181111d061f043e591b50e4a1852325c69b21be322c2c283ed23ae3ce22e2c23f0a8a320c2a58c770bc203e464f85c50c9618ac3148647175631a434d81e321be322c962858507d917164078651280231a42b781db0b8a190a325c0f9193e197c1b0864a8cbf180c91c464b8c1219aa323c0f9193e18a4927856f18d118263209238847f18241b0864718b6076c5a1864b0232178455480f9193e1ac432f823f249e326429e93fe847f191c62d81db16860d84325823e8cbf15b463b8c8b0a6a12cc0888e80847f197c1c1823e8cbf03e464f823f0c561aa438b86538c764e3461c464b81f21b6430846478bc22aa41ac86088bc3178464185470c8e520461c464798724bfc0ab91bc8c234ec465045e1987218442f046438232493c4b846118d7239dc6508611104246d42c880f9193e1bc48d18c990c3318ec9c646158de219841d346118d7203e464f852524ed182636c8ca08bff12e49ed45e183c2316a2d3c5310ed50d8607c8c9f0b4e12341b081d503c22db462d80f9193e16dc28a85510a9a32848d286071e8e197c9358591871231221b0c48d15520d8463b856d0b6e152c650859106c231dc2b680f9193e12342db849318d2171408c85150a963284303853f19061ae457945c582322d0c1c186e50c722eaa1b0c48d01f2327c1b085b70b4f15bc2498c6886c32aa407c8c9f0a2a171463483611906151465086b124ee208c32885a7022222dc64543618ade145435580f9193e12c41b08b43022213243e285f5175618e42f045f5870618ac3804361891a17d45d580f9193e076c62d82e30c561aac624838906c117d631c8477239a10941f685851915171607c8493193d169e5a1859183b6515211fc9bb1755) (q (ReplayFast.packedGroup 6 0xdf41ce494d8c624bda26fca0509bd245e035890d8c62127422749018dc619ea281c6a10a0653da202c40509c523de02b93f088db0924a18947b11ee11b4326839891ef0c1c066806b11ee01c41c980c691fb0df42ef48f784921b14035834908da1934063819900e20332470c35716191ef63de8c94919f1e2ca6348a59dda359a242c62d0909227e0928034886b12c40f742cb8d8a0b2c166843483370c7c0cd489583ba031a448c37d12e1222e31f825490f3125477042c38a9a0b0a2f9c57b0be521ce318940e8be712e42f948638796209e29f88268be73afc29f85f290bf0bec45c92a0889b09ac21584b7032a4ab42b44025804a0d1a221c0c105ae4b1412e4023867e05ac0118f45088611347af485989c627e425c855884b70b740fa421184be096c0258210909b04d4a62423b8d4208ea06dc0db0149005e00b884c90a7005c4d4411b802e046a270c01709c120f600b88e0880b005c2024773802e1dca405c0171079039e00b80e6889f005c2274665802e19920ccc01703310b0e00b82c28207005c081422d802e08b215fc017057d0bbe00b82ee856b005c15a4809802e227a394c0170e511c9e00b94b68dab005c40543bd802e0ef2276c017101113a600b92d488bf005c3934121802e048218dc01706350f4e00b90e8868b005ca454301802e525a17cc0171a590a9600b941484eb005c17c4209802e474a063c017018d00d600b8034832f005c8d84183862e2432028c051013e007c94f4109a48e508c91e40bf8c7202741564069870a51ea033c3550011019600b91d080c7005c13a403b87a64962013d2770c0e39944544025929a0572011c3451eb5005e5208109002e008c4aa8027062a23dca084023804e1b040cb4017804e1b6403180270a96005c0848183017e008c09a857514a60cdc37282a51c86070a011c0bf03cd005e03184e7021200ec0138023002e009451a86d50d2e076c09c8f6680c7291c273810900ce009c034806500c6008c00b8025027e082442981970d7a0c0401b8f0120bd0c060c185b10b6a278c7a186e4832f1b4c0134109804e21e49218a470049019e28a86d9004d01662dd8a7e804f00ec0cb81db00b2117c9e5803b05f60c1c08482dd004e224442c8f150c56181c29b941d0ce1009e9e5803b060e245c013845f032e019c032806306ae0ea41a389011e3e04d40db402782120c042ad93cb00760c1c48b8197030601a403181631e8647340134301832e08260ed803a832f0424104887309d2218c43981090046005c1048197027612e405f806900ca079c276871c832f02fc0328063066e00dc0cb89e88413117c439810900d2019c032889510be297418082090d8e222c28a850e912b0d5c9e5803b00ce01943e7890090e721cc032806700764f2c1d48347060e25aa439c45f00ca005c0118109148e04e44398063006e14549e582dd112a181c27e489586ae0022439c45f002e008c0848a47027200940338065112a0c04104888b0a2a3d9c439488b8076019c0328347070a4f2c183810900d253dc445489594ba217a3e7c3a9068d117e9e5803b00ce01941d49106828312c408c41098076019c0318023002e097c114810927a221e40e981410f9e2a02084c515021200ec033806304be08a495a81d3279600ec17d88fd119e0e0c1838a6d0c56078451841098212291c22f4109948e21e454f8553112a042402c894f114a1ac49e5803b060e29544b548a58076074c452445f90f200ec032806308be2a7e3e78024953b18d48df4a81817e009409a812f03cd1f2635287c894ab14dc03480650c0e4894740857b209122964808ee51149278e03480631e46417482d83fb1edd1f3e2a187cf13c522562ca8a54911722544489273111527a603480651ec121e60f0803a90e727a443c851b10e529663528f6694af18f414f45dda2ba43e42ee914483eb02740fa47cf825e1f3a52ac06900ce01941808e2693d314d429489e894a704d4a6289a0807700ec523c2291483019c031825e80773b7ca4f803a946b152c47b8024807721fc480803b0db2490c2a880249463497402c4a298ada16da509c6230c7a19aa505cb2d07022eb24c6c1c51f8626348bc48f1825e23c20e2ce8f038a3ee2504c63507b215cc7f949fd87e245e23d4c3810f5127e62ba84e4915318a445449f5a2ba4524309911893df38042988db893b70244000400f801e236a4ebc6351e6905f61fc817c87eb45bc8be83f523251ea62c581170f51272e8bd919107fe46624e3cd53274d05360ab814c936f01dc03e8ffe935b06549b246178c7e185a4d4c6c70a1e3ccc34e86a5023521368d884e28237506c08d44e18ee6138219fc84d067e3fd4226909c884f42f421385d2933f1b04520499b93360de41c08b649337313c1be8b36932b14f42928af8932725fc4c5c7a515b20d5c62e47a586aa1e9233ec4a30cf925fe58a8d8306a6328a4bdc3f304b125be1aa8c9092cb4ce4648496182d605a47b4495ba07a05c47ba4943a42637f23fed2810ffa02e249bc373163510f61a0843c92670004828828920a924be0e48a81022e2aaa494c929125e2b0c28d8ab6925f147429a8cf292532ad466d852919cd245e07484ac922701ec03b900e88e715bc24e868108e6036c0284911a556498a236c6990d4617da028c47300a211b2483c5192436) (ReplayFast.packedGroup 6 0xeec70f8b60905f12c428d88f71cfe16e441748e1804a00f4470894f8c0a36fa47bc6a9266523860128605007a05348d986b11bb637e42c089550c420eec11285d50796372c1ff89f0804b053401e806b0d8a16f4124938d0bf62054063895d059a0094467c249068e05fe0bf80cc829b181c0a648bf8c0a326a40fc1fb18f1053601e814d0886201630281fb19350536303803d029a110c30288e08fe7188c3158c1c8fa32c443138a968e4f2ea41ba8c468bef0dfc1b98bd0862f0dfc1b98bd4829b0534114803d08860c5c0f08726862f00f422185f70c6a0c5a2fbc03d029a08941148157088617dc1e587d10b9917de30386051bf2326c6df8ded1c06307c29b84b306fe528a0a6c157007a110c363806b029a1b7c31a87f3100a151c12585d127e617dc03787ff06020edc4294805829a18d401e8443062f181c3028317241237e218bc6051bf236fc6cd92411bd9053640283171c1a04740a648058b9e055c3e8d50b0d460e14a188607007a110c354840526ee14043028c9b1c0634e4a568c1e8e4f181c202c6050809110e03585bd04924e342e185fb29121c9c3ae84430ca91d76115821b0069110e16693fd11ee110a393c249271a2574a3d460d832e02c22fbc54702ae06340ea88468b5718dc6b744738ba21754350921c842b01ac2e88215086316fc2e0889e880b49f464d43bb9c06189c60f41dd8a6e27ba073d2a70bed02c63b9879c807b00f405883bb0c5e0ec4317856d01d601ac9a6819701ce1c140ee40eb80360f7c075846c877702c401e84a30c5e1c14073950f00d64d340cb81dd07761e74962806b08950eee24e843900d61dcc749825d226219ec21888c484bb531c46241dd80d616f4467872681d71c1403585cd0d421a6c34a8404807b1b2c020862f08ce18bc058803d26222a2c365804101d6196201ec0b10d960104075894d0c5e097411583bb0cf607748988659048a00f490c834702ba05fc130403d807a17320eec4a300d607740ab92c508972e24063425d81621b2c02080eb129a18bc2ea906d00960eec33d94fd04b90eee17b830900d6031a073c06b060e239c30680e71c2d03ae9a5844b07aa03aa0eec6c70c5e12741dd81dd0b56389c1f791dd1bc903ae9fd862f01d61a0413885bd0e9e207c23940eb8b7a03ac03584a3018d17de550835918a109361128262817740dc7e290a50176432a075c6c50c9a09342fb40b18c5e03ac0588317a69a01ac18b822923c2173c19c85bf113e255a0eec62f0776092c2878f2f076e1d3a058c1dd016203ac33f86051462181452a467f8c5e09d618387710d010776035862f03ba1c14a8783010d9601049a6827483bb02c407581dd0d96010433f806b062e0ef23a7c62f1e5e1f442e7467f8c0a19fc1aa894f18ea319c64888050c4a002233fcb6b1aae31646b88d4b070220143128d7883bb18bc18381dd2971134626886a68a0712e41f78a3689c31c1403585cd0d421704270446d80d617542e783df0da9066e79784d50dc903ae05886cb008203ac0cd81e883d71c7c33f419b88b20c1c4738e1709424b140c2cb890cb1053603585d507aa0be2075c6cb008218bc035814d06a2154c0cd83d507ba4d3401a815303d603ac038c071031903ae0c286cb008207ac07583ed1c2d03ae0358b8901d507ae4fc860c80e301c40f543ed861207aa1dac06b075b46b411b80e71e21066e317806b135e173434a91550daa066c122825101d61a021b1c0eb1c2d0d46035870507b228242e685c10ee50bfe2a1814e849716fc45f414d816201ac0a683d507ba0c04a1882451c2603ac8988a8a829b055c36380b10c5e01ac4d785cd0d4650c41a5824504a203ac898867e81d7128406340b18d960104317806b0d8a4d2c9fd85bd00ae02c4075814d0ab24eac17f870526fe092c12983b513510bfe075844a829b015c2de86c500d60534382937f0602092c13ac035032e05ce3b992bb02e5053602b85bd0d8a01ac9f983e10aa6369c1db8e5504a60ed43ae814d031903ae1a880b18d9603ac9a593fb00ae16f4317806b016211b44f48705097210e43938a19294a52e49628430816303ac9a593fb00ae01ac1ec83d5060211b42ad889d016228641da94a5069d02c62de86c500d602c2075d34b27f6015c2de86c50bae18bc035827506a2140c382937f0496094c4d480350b2610cc50c83ad01d60fb48fe834106c61d3c17f450388960d469a585bd07aa1d2a1a6c46312ed09d69a593fb00ae16f4317806b069a140c4f4870509721c9c50c827513c61a04071835093d31b141f083bb0ab60fac98b4503a6964fec02b86c50c5e01ac404824b04a6140c3828f190069140e9fd934b00ae18bc1f083bb07d61654714434da6964fec02b83d907aa27a42ad889d069a1e1c1da434d80d64d2c9fd805707aa0c042de86c5016338f4a4480b10a060d324f4c157101627a252acad506ae31624a7c37b06fa253a523c62508564bba4a6c94d0c6212749874a4186f24d6251ac381022e04624a7c94f168128c61aa8aa694570d54640494f94562ca21cec39d129e0ddc1c18bc6940b1ac475849f9872627a6035889493c701ac13a8b85018d26a60cb872690bb217442149558b021aa4418855d0f9a1bfc4aa496b87963c4a4aac4b1286a3c4a44fc137113d0f6e2b984bb032e1dcc1ed84e4929f)))) (q (q (ReplayFast.packedGroup 6 0x466a367c78f04c103ae35980ea8a6b2aec29a8cde835306a42bf91f68ac71aa427791c51da2291c44244ef99860d5461b42d5860e098c130907905aa0eaa098c13106ea0dcc5cc413197620dfc614412182420cd419d813106350d461a8837b06e22ec21a8cca506ea2eca1a2c5630eb653845ce432187060ddc5cd4215a5f62e62058c0b1042a181c30280251a1102c642780b0848721bc11082fd09dd03ae35a8cec8163085419086050c0e08540128d090bde0ed410a8243068a18bc2b680eb0e0a1814012806b269a065c0588357157909c6317849d07b221cc8f48271275d0d163028243042a0d143178605004a1aa45ab8cff1a0e2efc313855d06ae1bec55e835119a612440488453085633da346c1550495090e10a80250c0e18146848243042a00942c7c2fd044a119e2778642876b18cc23343218c0a0c82121c6cf0c0a08541da85f704850ed630282150643009461b42438642090a1a2c5f70e4d0c863028215004a0d5c55e81d306aa330a121c2150c0a181c01286a9196233846848b571a0e2efc135862f022e0d543139169179a330c375868d0b1e388a10ac9bb0429087e10f837b06f22eb210fcbe506fe317210ac3b5043e16f40358229042a0f7c1eb83450636227c106c243041a01cc9e9421f843e1d3c1da80250c0e087c402832100d60b0c36584f8900b087c1da832103c220143a744038b7a00f2190c9bb076a16f401e821f0c0e1aa4190840f0a4a14f420a85371baa100c5844321843e181c0128d0306420ed42de803d043e181c40f882e915708a4a3c482f8c0e00943548bc325a2335a190c3b50642201603582151c321fce93283d70632227a190c3210fe51d3e303874e8fe7181c10f874f804a1bc661d83571581100e60c8d9724763b845c64321876a3b1c10f83b50b7a00f4303802503a62fbc35482ab10621bf46868bc318762d6c65a8403032a33ea12ece951ca63e9c2058fb2843f0ed410f83210c5e1c14012839704b90c8610f862f060e385c25189e2843f0ed49a583df0c5e1c149fd806b043e1bc4190802526a50c869fd82290de20ed419080250d96010437883b50b7a00f49a583970c5e1c14219801127f647f44bb84d524964c0470b4321804a0e5c2de93fb0c5e1c1436184b90a86531c0f68203064204048b2421f843e0c6c44f83368de30ed42de803d0cfd171635886f0876b26ec2e283b50c0e009467245c58b8a08a43f983b50b8a0c8c30388050a624ff41e5874f103f207c1b8837b17a9207e5f283751a311fce3f981db0b8a08a43f985c5076a1b2c9fe8f350c6a12940359479066a0cec2ad813106ca48040fc47f3876a171419186070fe6201631091af1e691fce30385c5076a00943f98bc307062d6a3f9c53104524ff41e5874f9c620cea300c22913ad17e609e80008b8b1b3c2fc83b5004a181c2e245f9876a181c01285bd0bf234345e18627265e33ea2fcc3cb079e3d2466b45c58b8a110a2e4d075191917161bf8bc288872eb41ba8c4a8557282c155838316890ed64dd93fb076a110c01286cb04524a92221d3fb0452110a268c35525d9120e4248b4a88c732f41aa8c3088871b2c02083b5004a4fec107934b079618bc298844308c618ec26844638cf6094424144438d9601041cb93fb041e4d2c1e585bd0d521b0c50c8977124a1d3c2318a8b0c76110a241c7bf0bf10ed61da802527f6120c11486cb008205b666e8ca9185e2edc5a78ce3032a189c0b64483876a4d2c473863b27f608a4298820f07961b2c020802509a1110e22184828a070e0c1bf8b3289a3120c3548442890732cc00484d116b1110e24186270885120e2818bb08887110c241850397322c64268c3110f51120e1ba826b1cfe1a3475a444398522ec4455837f1c5d10a62e484d0880b0b3413043bb87aa3d22192c8df001105362de8e55076e4dfa055c7f3077500f61ec8f48804b02ac012803d03f6053430388be842b08a410a418380d611cc0c184dc8157181c05542ab86460dfc50540ab86ae02aa126c3811ded060e25d8173897a1d72055c183055600f41928605030600f40128ddb01561e6c29283230d5210140e983d902e60a5c17d8045049905ce5c88d9b07963aec60f8ee101220ffc24890270a9a37e2055c03d0306376c29280250d961aa403584290456086c0cb80ab02e649f2055c5c5015505ce2148225183e2e440b9863503c2366c6fc84830b021f9418941738852086c035822b032e1c1418081730eb910a603585d10baa1a842df85c10dc61dcc27142ab804a00f415583258c0a2c32155c5431cfa140c37187048307009401e814d80d616f49c68443047620543a580c70e0a0f5c16686e309c6487c0c480cc804b181c012803d103e07ec0a640fb861a03ea0a6c6cb007a053401282ab02ca14d445f86c50b7a09249c689bb1caa17ec40a874b0852155c00f83b703063d2463580a30952408a155c607007a0094402938d007a205403580c7059a2574303803d271a1b141248e55029a17ec0c18025119e2aaa012c60706ae00f401282ab06e60de441783250c0120be01e8605161a07846bd4325855600f4012814d23660c5c31b822516c217542dc83cb0c0a1ac46ed84b1064a126a155c03d004a0534470894f0c0a00f43588ddb0962146c01e8e03105e366c1e782aa905f00f42b78635105e) (q (ReplayFast.packedGroup 6 0x1b405886cb02524e0455492a5098e18e42778627042913be41d86750d660f2c27785bd1e9118e63658467137613e4277862326e5131e3659381068a119c4dd84f909de4a0424b8e65016d04a6036819d01621b2c17f81292702118c35a85211076189c31184f908ce0852094c3d90ae622e41a281291032537c94f406d8d9601b49ef863900da02c4354878f11ca25542ae883b0dfe1a2c4a78cdf19a22904263494f816201b431c878f11ca255441d86b3129e29040078cd2948302c441d83cf11092396058806d0c721e3c1178eff06760f2c0858a4119be23946684a419dfe0f2c743819d129e188c312810319ad253e058883b0cea221600793e28f1f1b2c9c08885254a18941e786748c73067431c835187a63c741a8463980da02c41a2894f0f1e22144dd863909de20444128ee88f1f253c3c7852d06f232ea4a7ccc106f230d2126ca41133630ac1268b4a80db0674058806d1d8e253a540c00f01d5253e3659381110a189429b86ee8c731b2c23389bb09f20954277406d833a02c436588b9247604a41a891a7008201b431b86391376089454048b98f4223c43d1ca4118560e045a543d3929e0f4a3d0c8b90f4118e63588379186230d429085812441081e049812f040d0ce629685a4855b020c03f82ac80a318c402842bf8a621ff2116c8ab03390476743822f045a04ac08e82bf07aa1e8a116c22f0c720ce411686a327d508b61178e87067208b435190de8b1f125c414870b142501462b7849d03be014483044679376163a17ec2fd08cd231646288268b4f356c6a785a71ad92ac64078a78918b0f5c21c88c515570e5c0084aa98d964e0429692a4954f0d1441d4aa19a8641d46a34a9f8a6214946374a978a6e14946e84a7b8c4e2eb2111c62f044641b253cc63f11510f6e31a809307b22b1c9f083da93c716ec16349c18452040c9d78019005a06841f043bd8c5e4d34a8787050c19040e1de82290d462032036c1031d0e08bc03689c129be0f7c18d470d8e1a500241fc63f004d067641f819d14f2278c2988ab493c729e4558819d0a2a1aa453d814f1566278c53b837d26a6003c55e8a47157129ee53c947d033929e629e819c93c714543f093528a7708bc743853a928b149456e48df8a4a29ea103c207066d1e8e18d83348c671244635427b94f209ec56741338266048c36a43038c66030418187a3055106760ce883e848726ec112863707e50676058819d048625149c79353001e237c3d09373198525160ce89e304862a2405886a926a6003c54b8945117225ac4114a978d521e8465c8cc31dee208c7744a898c5e12740d0887326220c2406348df91722a22121c24311bd2a066618cc72502188c31e87fd105209943858ea3055129061be83791661278e0ce81e8928b3ba4540419d81624d4c00785ef128a3b8c41091b513c629040ce82e309f906760ce91d894832a5c65a49e39766331c66189e3194925162f788dfa6a6003c05882830d623b8c41488210e1646d44a288df06e2290454bcd0907124b324a2c945129219ac6634a8990760d643598abc84874d4c007824295030d6455e47bb86f20dec5cc466b8c4618fc27e91d9272e1eec3354a7f8c4e188c5f24a6d845214ee03683df07ae3b5c29d492f8c4a2f620e4c92f03922bb252ec49308ad2906311883a941722dc60749f9892e284a4f7c6251a9d27a654483571739278e13587fc84ab18f412a49b78c4a335a4d4ccf119da295c5dc496b8a222556313862517690b26164824e929f0df41b88b4891730df41bd8b189013189c6db46658c7a22a21f9c2a9055e0fcc45c44319a56024c2188ef880db3b5c15f80b50d4601b2138c66504e1092e2de824a849b1ab412642cb85920b2a279c6b909e50bbe01582ee85f30eec17c450386ea140a1ddc5bf07751d5e03c89b68d0712ec3ab46758a5a19d206bc6c71011017e02f80d6858f181416341ff8d0607fa275c62309d51d963549374816f188c05b42c185821d92426c84d29391996049866482073a1c08142bf9d0e0afa02cc6bb00b124961bf8bb291ef124c8ad484d8a6214dc5fb40559c3201543ed41ed8b7a07b2093c135109a2684114812691c314c429e8ace91bf0d6455747e1826a2134a2347a196960e0c5d943d3994a0ddc5a54127824e0f4a1b2c53d11bd0bc631a85ce848f19444b542118a7a149457b400f9376003a106c2af055a03ee1788280801f16f4114941f1e6a18d400787e10f420cec4ab83b71caa091c93a93fb0ca9003e11481fb27f616f4a0f800f1c32499474b87a100aa0d9410893b924e9003e1148f350c6a4fec2de941f0f420cec02a8211001e091c4ab83b724ea205407d400f845207ec9fd85bd283e02c476b83d707be08340158083017a030c186800e841b0c6c1068034801f3b5c1eb83df006a01fc00748df8a4a2b42467c0b10ddd077636581dc917f14c429e8aec90df1b2c28a93ab1ece11fa3cec12f298a1e72103c6a50eae0c6444f820706351e5631f880f10861e54336480586362012032c4bb00c920be11282fb04c5110e5208be126b10c5e18b8442903f18fc3b4480589da00bc0324361896e16141b0453b86360192113c2271ce10c861908b1706ea2cca29ac5350a5a14ec55a478f986a14b4617475ba5060e041bc8b6a84470264111474f9da63aa210cc01d0432) (ReplayFast.packedGroup 6 0xc6c0bec00f296904ae00f81270ab5047691a864e811b023420c8f1b1f6d03ee1be8b2e814303ec9a780a122d60ff48b140fb87ea05f48b383ff22c1028620483f722f1007e00f812b044e088408e8637051a289c18c86990d3e1a9407d80a0873b3e8c8a7840122850b267d2913b081a4542146cef1055107fe2a98da70b2637a48a9414b808a25ea095c84f003e0ccc1cb82270256003c43f82290c02052c26094b5066a193c4028f09061e29ac4d2820b11fd04ae00f812b0f3a0ccc1ce8397044e029c43f822906760cd434c86a30632003c0ff827f296a0b2432784c11e12408488d90e110620a348da8e6d18410b269fe8957076e4eea104ccbb071232a2095c87f0255079613182c904bd04ae114812a8277278447a88ea82570cd4351880d04120cd418c801f067604ac09d8333072e0794a5a8d1104fe0f24300814b1a1e130432784ed22363d6447f43c9894a029c8d090dd229a407c88b828d109904960928bfe8413007c0c3833a83cb0ccc007413b9d8e007a09bcb1315962c547058a9880cb0e0c1bd8b7080ab37ec2c08ddc803f007c19980bd03c9007e70c801f00ca0ccc1cb813b10fe08a419a8055275e1a9434c93fd07de003c327846b296a130423f9156824b37141058d26803f386443f80650c22155c1148209066a1f6c02a8699003e4ff41f7848680cb184409b806514b20cda032c1370c2215b409280650fe6137218dd14d1f3e100489f40658d4a019209bce190c2214fc26c84d3026e0494114843127fa1b5419a831b07e20f22147cec102d60a3a308c33303d116ae2aa8d1f0ab50f269f483c88ac7514c01f451b8a360042296c6b70c21146e327800704ae0baa023c34f258a011c19d43338666480470c4505892e335a243c2730e390d468c283511f990cce0fd833305ea0c1474b80c688cb46846d184911c010cce70c92650666098a208c62710750eb620883ad0836103c20a8faa87f73c9c82d83fb20b91176243847d1f65105e7908f6e88271174232905888230eb4209841108123f0a209cfaf082e45aa1d6c3ad0826102c2068fc688273efc209919289df16d412e448389062c242498ae0898f16f471e86df0b99130e26e86e30ba5120e248849715c50b0e9d582c2875b45bc8b384191f590d6e1ad83ac890336a46ef85191b89028631b80a086ef2c443158a9486c30ddc1b0413b8062007c09d44679e2630220a5c63507aa3bea050c33b025604742d582a9014203040a5444d870611321edcfbf02de3de212ec25d13190f4e0b8816b12710d462009196860746148b8861322450bce31f848085870b0c29c851f15f50b0e58585271bad068ea1681a2857709ac75a41a39baa16140d1424d902e19c2103c493079e0e6a0ffcc23023a09b2028c62300a1037636a83011dcd005e77c809307b215cc31a94df2746013c00b8ec5013e037494f9228833b1acc35a8d6282071ad44f1405183fe20ea007c20700a20934662822d16b20df44b4819d01621aa40818cd5023a2f04486800f1a1a341c315864127f1040e103824d00a233141168b5906fa25a40ce82c30206003c6718d0d1a0e14c433b424d80a233141168b5906fa25a40ce80b10d5234041268207023a2f040818d0d05c6125c3158e10849b0144662822d16b234040ce8cd5040e09345e0837d0d5214dc968424d816223c4671852d049a3ba44dd8d06849b20ac38893e6845b01440ce88ab2389081e02891c481e70e8c336406d8c7e130a028c051033a02c4354806d07b6081c08e87a1271e1444079420787b601b405886a9040e1e844b580f3901e208c771805101e602c400782150a6232ec5db8a5719c108562988ce4840f01441a883db00da03cc354822f1dfe0cec19a83cb07a6042c18788310dfa08542988e2e80db014407980b10d9601b4094938f254a04b629886ee80db03cc05886cb07b61e8c95285310c710146365819d00da010407980b10d5204b410380510f4225ac411822d0a623b8a116c9530205081e0ce812d0d960104079822f023a4b7419d833502560bca096c6cb033a01b409680410a8e03cc058846700a24d0c95287f11da210ac298918c825b0934079819d01621aa41168a8109061e8415d84c70a2220ec407812d040e0c0a263c19d049a03cc4e0806c89070934540822d01e6067405886a9045e047477f833b066a0f2c9f9810b02560f4c17983510aba20ec37f945f2a060c0e2928cda85e70c0c05082f2845b08b4126c0f300da02c4365824d08c64a9435a851b07b61e8c31c8a8907790f6e03681d503390ef69c7883a849b03cc05886cb08c64a943f586b50a361c32094c7bb124a30aa079c06d033a1e740ce806d03aa22e405886cb0d52093417f882707960f6c094880f09061fac7688a790ac610ac27c89bb01e6236c1de43db8c4223121a8c623136d09360ce806d0a9a0f6c126895503aa22e405884630d6a1412126c19d00da075445c80b108c6149431c421599762d3c6548cdd032a1a22103c51b001e26a2096ccbb0a3632f2094c24d0a2104660498ef91a56047c09686d480db01b40ce86cb0252081c9ef8215033a01b4094811d06a202c415d883b02321acc0078cfe8577189c9c788db0205046631a867510760f2c3458119021608a415d4215833a01b4094811d06a2081c0588bb727aa189c442883a8253))) (q (ReplayFast.packedGroup 6 0x74c173868887270e4c2ed4255803e02c43548ee3104620a4385851104aa0c5a344d37704b119f616c82588cef18dc15482af26ee011412c463984c641b402585d48c63477451b42b985720aaa1a4d37729960d22309c1570a8e092a2fbc6a9140910c635886a91d6210c498243f38a7a237a116c53d128900e601c822d0bee18dc01c89bb05f6074c1f9424385f6074c12145f78072007c05885f70c62184c0988d850ddd18c62fb86cb27be007c0988d85119d184e3cb91a7247614dc9bc45f78072115e0ed822c8787115c1e145db85024fcc9f042558bb60dcc1bf94cf0bee2f4c12a8bc88bb7002404485db04aa1c9a2f9c2fb000d17862ba80b5026627fa2e4c5c918f1176e5cf8375188102260448ba6881310245d6862d18d5115e3158629176911565d283831679114e1c0837f163110862988214881318a43158b9e857311541d5838523b100e600780390c6e4a8428089bb05f6052a01cc00f0e6e00e210ac42107020dfc5904039857200e410a82b917de00e4058840908a61aa4298851119962ac4671445387020dfc2988b2088130ae45f78039001e007c05880090d621024298842197420e0c59c44098d5214443ca42b997de007c0588421001e2fbc1cf801f0162233c22a82b907020dfc58f86b1107d0ae635886d108120ae459b4409907e115201cc00f0e6e00e2030c5371a0500e600f84570072335c1558bef0d52127c3738d0d16b62f0c67d8061012210ac204845288af00e45f7800f003e02c42f085db003e00e4058800f17de178414884568bc3184c2f08cd50a4a1aa42888843199a17cc9cb461383c2184629e86018c020e041bf8a728c032a141c18a748bc3178424986a90c7e1c5a2f0c52509261aa424f8cef17822d64373882707960e6a2edc53719a10a4629b8291164e0dfc59f429187060a4222ac0090702115222bc4570d52127c37386eb0bb610ac4c385e127fa0f2ca1045e18a6e33fa2edc53719e9115e29b8d0080732fbc00f80b10072108615586ee807300e45f7801f016210847718b4d10462fbc2f093c68843003c1cf801f01623b8c414870b08420a1c377888b08ab4da4004442190464f1c15cc821236a20a4385838307022354469860085230e045d340398162007c01c86b105562fbc41d406188aa10ac67d403997de003c1cf801f0162176c79a93fd07963b8c35888231052208439986dd0e1646d49e381b10072178459b837f163d00e6013849308ae1be43388421052200e403082b90ec60e04300c66b0011176e00780b1003e0e7c5f78ee310521c2c37488230ff61ac441d86010bb6218c308861306fe2c8c59480591655184e004872f168118461c1838100121cbc5d44601969a17861c18381173d176e36888290e161b744118733004e124c210867108ae00e415c82910ec60e040048a131751134e29b944288cf0f242698f1308cd17666a98355153d13b615983e70fdd119e2338d8c89cb14c41e444d38c56133c7898b23022e2e8a233c3c90c5a119a243c53117f510c60d48641034510366c4809117fd0dde3e8862306ed10165ef86271ae50ff6053801b034d0fd62a18e1c87d74d1c6e243c98792361c3168bfc879318ac3148be887872f0c3168cd6877302446c9433781d2129a19ac7e9089d09de13b8bf30c52309a18dc6ff116d0c662a59246826b18ac09a4303a46e257a164d33f099907ee6d683e71b81007e0fd801e85330f9c181428d8ada13bc27242778c5a18ac6d142518a4a08e629b8a0e81f70c2407d42298f16004210bc2510cf5084e54888b71519062614c8cc081f71c7c33e406580ca2f9c03280fa826b0dec9fc41258a9e1b62023c34f04ae011a08ec5150ff20b0a023c4a30d01007e114801e8067498c9fb401f803e04742b894cd003e0474019812103aa02f4199822d026a011c43f81150c9e0e5ca5a84c1024a2262019c87f006504de4b0895a824b42440b58fa4806700cc09a864f003e0ccc116811d0982049c11488ab06760cd4352830f0d32084c1cb822d296a00cc13f81371e1204940c485330aae455a109c229067618dc0df820c831308b4a5a83971e1200cc13f8125026e14cc8ab8487240216d41db82c8826b499491a801f0666062409080c3045a195409a41898d46062411c85e10f1104d6035808501060e5c53594b513e9047600f8333023a0484078822d0aee53cc43f8a6b1476279c5288ed51405047600f811d026a01020ffd15d228a101c7d241a5a41636f208ec11d078606261db941e8257176c2ec90f2823b0ccc1cb801f045a04740c4812710fe22aca5a84c10255062611c92648257156c44e9156800b084c0028216823b007c199811d024208b4521828c81e303c49d6411d803e04ac01988f9023a010436c86d30d321af419b871f0cb20624202411d823a007c09583b714a60ccc1cb822d0c9e52d41f581fe82570ccc1cb81a50022007c13b812a834b04ac00f81a5063249bc3ef4319803e22ac00f833302560214090822d0772294ca5a81a50c620e5c2ad889d1e0647320d2c01f0666021409080310caa205416b81a50bf647320d2c57708c25174a4141358db21b4c34c81a5066e04d42d5428d92960482095c87f0255089e06086568257007c455801f008204aa110c2cd061904ae00f812b0fc222742528221102a011a110c333072e) (q (ReplayFast.packedGroup 6 0x21c05b86cb003e026405a8041031a03fc35980b1104e0d94553422395ae002206ec355288102d6365803901aa021c04c80b7003e17ac02080b1016a0d9406e819c84170d541ac87a5041605ee02c8008816b03fc359818d154d026604380d5247602dc00f809903aa10f204cc01f016e021c06a923b026602c41c68aa6810f021c05b801f057205ec043c087016e007c05886cb0d52026407384ab01fe4ebc35982a90da2208c32883cf0a22133c19680090f5a18f40134099810e035401c8223016a1a8435185c10c6e1a6c719820d055a02640de94e88447007c05b80b1071a0d143774087816e007c04382b9010e05ee06a80b7003e0754091408785e60f2c06a80b7003e02c4365808701ce12ac07f82230d661b4441188290ca21c2c26782a904aa0cb400486650f59021e36580b707da03541798041003e0aa431b83cb01621bbc771882308ce1ccc32882dd074a05ec1578aa1010e2972233c82310521944385817b0cda19c40d290750ef90fb60ea80d485e7007c05b838d0796035405883ed05e60d14091883b0d660954210d26d18e90bce17981d505710bce1a283cb03aa0bca1f6c5ef01a90bce073818d04a908a631b867329a208a20bdc5c906aa169a06ec3d707be12e429f843902f60f5c11480dc813318dc05a85c10daa026410640ff9462295206ac0b701aa03fc1b2801f01621ac41794365803e14f429b8ad3154903fe00f80b701aa00e407f8341033a04cc05882f385760fb4154419d8a4a14f41b283551545063636584ab081218a495140d581fe02dc01c801f08420354154801f016209f4099843d0575035605b8421003e00e407f83410162119c06a82a902662db44cd875b031a124c32285bb0a4a0bcc27583a10856357a06ac2a902661aa424f88310e1646d40ce83550012516c06a83a30fd9119e05b84210072007c15480ff068204cc218c0b10575108607f80b70072007c058827d08621d3c210843da3520d54269443181fe15b4317892a884304cc41d83ed876a0e36268838c87571ad43598a1487275304446438f9d5a27921c6d4d3125e2f8a13ec54304f90d062b68e7d0d310676292819c84172be454788f715b906766b38d631a8a082c3d540ff803e02dc07f82a9033a0c9609980b10bb20aea17ad1b900110aee3a7883a81ff0ed407f419d81fe007c05b803901621d3c1da82a90dde048c0ce82b98a62039a154c32506aa0aa44f78d7e855318a43118d4c84ab1aa428888231d161b42105cd670c5235120cec6370c2602d49f9884703320114106418d96de46da07fc0ff016e007c8a380b10d96039c25585310d6220ec97686250c5a4daa099c6b50d6628ac0ce40ff816e007c8a380b101fe048c2ed80ff0415048e36593d881ff03fc1c280b7003e451c058812317de1bbc09986cd17de1aa475841338a620692091c0b7003e00e409185d9275e007c42380ff0c5e4b741c280b120da012c12f843d031a16d4545863b24d5048e309880c81ff02dc00f803901621b2c091821101fe4f640994251a28e1bba108c5d902671ac45f79147107503fe36381570a8e077ca3d819f048a03fc2874123a75e02dc00f9147007202c41e5813317de048c0ab819f0c62145437741338266082e05b862f07da18e2099c01f079602dc01c80b10266048c0ab8547033e18c20ccc1570a8e0632099c80d0d361a8c34a87ff0032012c0cc82628247176435886d1104619448a384671075047635081331341037e2dd82ba816f095428a80b70d96076c01c80df0aea074ca8693ab023a386c1ef812305221b549aa40df8d96082a05bc0b705f602dc12a85150072007c06f821104a254349d582a90df2137c370847309720f5c0bd829085530c1c05b429187be0f5c06e425184aa084406f80b70a2a00e4183830505ea1be413e8251018d09f625c875302ae0fbc12583d70985084606f80b705ba095428a8039003e02c4354856d03c2184418386f917de137c1168b7d1329037e05b82dd04aa007c05884870842037c57580d5060e22fa06fc01f04aa108424380b705ba02c40f0829d01aa0c1c0ee40d58c7e059a05bc0d5016e15d412a851500721b2c0e981db2a1a4eac08e8e1b07be0f5c09180dd0dbe53448c781d7258902de33b80d504aa145401c801f04fa02dc9d584b90d8e260c26f83ab0e9a459406f834104b102de00f825504fa184406a80390d520a44a30822d0c5a1cdc4c189950a22203c249853d0a4a084405b8af48523260c34c427d81aa095401c801f03c20a4413e86890e6e260c969843084fb14dc5f540d581aa18dc1548039072620da06ac2550d9603540ed820b83a6227206ac255090e00e400f86cb0d52108439b89830c9e0ae414e889d1b4e4f5c4268d2103ba12942b0883102ca055c167831104d618fc391869104fa082ca3b912d2116186c8888835071a0e3c06a847885731cdc12a86a903c22bac45f86b10c7e4b4c758425585720bec365850300820ae401c86f90d96095428146f9a71a0bd432a450385720bec00f83210162140c2edcbef0ddd140e18382b98072260c15c43218642140c1c0893685730ae42ed86cb0572095602081db17de095215cc677003e02c4358873717de0ae441d46898972150ca4d44df8972386c26f86888d333afc3a484b90a7e1a260e5817b0271176e31b82a9055e) (ReplayFast.packedGroup 6 0x8849eb808884431a24552853d0113022401286ee81eb196c01f814306ae03d432d817304420a441bf80250d521bbc2988d211b6a127c37582d105390a46012884d01121bba110c65b02e600943448b0715260dfc354865b0dde17dc28a803b090500fe32d8173007e31fc64884d324a620a4374817a807f196c0a1803f01eb4e1c3158c16807f009401f837f01ea369c37740f58cb605cc01286b10d52144441d880f0a2a149454b803b09a100fe01286a918061ad429286d110460d645e7401380aa050c64b8c1b0d5a0dfc31580f51aee1c34171803f055e088406b80131bf5035e05a82490456035a009cc1b192e0dfc3158d7706a6004a110c1570cb60bfc2a1883d08ca092c37186e129120a442708e10807f306c315837f0d5a1444421803e83fb1ab43018416807f375c35c8de9007e370c31d938d1bf503d660d837f0d5a0e7c60d862b149e292c32d81730a2220c46fd880f10861a4430185f70c8219b46e191a30932123c17081cf1cbe03d41c882d11bfd03be2de83bb0e95033630184de80ab015407780cc80cf019c3d140ef8a6e009424b814303fa18ac911857f01dd07f629b8025092e07f49c6863b182107f60128537092e1bbc9ff8442819b015432d81fd271a092440a895d04420d1c3aa80cc83fb050c9ae849704ce07f43568c5f277a327429683891899099e32d8c2283fb125c32d81491afa30842608708821b083c2228d3080ab196c0b98497028601549de81fd0c5604345d741fd83fa14dc24b876527fe1c9a0fed3bd092e327432086b7244e15fc64741738b7a171a02ac49700aa0094086c5370281015632d81431846050c02a86ad092e196c086852b0a7205cc301837503f905ce58786891b81043624b814302e604320fec4c10e2d05ce2bf83750d5a37bc0a4c4970e35043635680430eee0dfc610405580aa009429b86b1244a1b444118821236a043431586230639043635683590a220dfc5e54055821a125c0a180550c56052428f8c0a80ab1ab424b80550a3e074c6ee824d0e350156356849702920dfc02a410d892e050c161810d0c5605241ab86b11de62a3a0a4cc210c12302a086c1430586125c086802502833b8c41587110b4904360a1865b021a050416186ad092e01563bb871b00a905061bf832d17fd04362ac865b0ec600ee01d88fb02e62b1a056c52b0b0212ec39a87e70b41004e32086b70c0602b435585f70efe3ac424f851109321c2c3a7866d137226f41ae82b700261e02056cc731aaa1ab420b409581f21e6c2e640438b3e26446e140158a3212c451a86b905c6502c73f855d093e1584308814107a20f3438182670e4a0434197873b053607f400a845b0e621c6404a8043015a0e9c3848e1102921bb41fc84f684df190413747a58e6a1f9c1b24031803600c40ac84550e510a8e188838905451e8e53f8be30c5635fa38dc6030bed072638d862b03911e8635692d08f3b1ab41b0479787aa0f741804477972a045c6e244239b82045c5c9424da1624d8202dc57f049a123424a8c6d08ee016c1e584231b3d1e3e1c085de8f13145c96783a11459105e1bc823e828b0e140a243c183960f0218fc37106e6317a083c31f020d0fee1fd84168d07072c3414785860e1df63d88e22878b0f1421c47638b2637a42528465058615648c84671803e1d4c75f87490ce204e23adc7cf04b11d4e0ed86988e9f203c42184868e9b51d40ae83468e67204c68d472f990e2bec1a98d688e3b2c3c6be835319391c364038d768df33cf4004468d95322ebc1a98be68cef2bbca258d5c8ce30c7c07b84668cd3151c0ab83ef033e28da2c4c2cf1129126e28c849a853f162414f432d86fe0cb46108c1b1816309c3208d1c86eb19a45d78375189919a61bf837317ad199608b84448c9312c451a461b90ba1da226fc4df13f11846258932b028108fe35b8641093e08fc75845f78c821c5a2f7c1170d1d178e6b0837918fd126e25886bb0935172629585a78d6e0f9c2c089f0890f19042434529992e0de46bb45219afa0de464e451d9aba0de463d450f9b060de465145039426137e324805889a306346c544bb8a5612c42c09248890f03cc8d14227844e08821f4cc9718be321c1f48c4c88f311e41ab88a31212248c1b0891c88f321f4441886b06c2215a0e1c07f010215dc0e144738f0a235a237c521131e288c1b088c288cf0924985431d983a305ca068c06855f0c741574235a40e00220a2c235028911564058398886f2fb44d9443588de0dba15ac2490a8e51ec41c82b4833f0e640cf42ad8c820ab21f6cdab1b720d962c085a0855b38ac1d185f681bb03741564203840600d21acc3730a210d161c08b5885e7450c2f190f6858f11541c0845506fe2c92157c24128610ab69608c5680d3091403442a99086203c21b938284bf15ec3bf425585f619da114cba307062cea0c7c3570a5230c2044d4cf011100ae018818e803b0074015403b897600ea111c51d0869018e2de868c805700ac031420b8d7219a20f5c6b5058d063632088a881b7036c86181eb01490386298940481ab021c4dd80b7807202dc04380b5a7f6260c124938d04be0384110409980120d54111408781aa021c04c80b70451026606a80b7003e02c43658099095603fc3598041131602d40ce86d1004e20a431e86e90e16082c11140b581aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc541ba8173068207848d2881d027a09a413b819503e32e4c5cb8b7503df180c32081f0832b09dc0f7800107fa1304327821f032a412a0f7c40d03de12cc1dc8c1283df09dc148809103de2b92148ca9903df14cc0f7426983b605cc1a081e1027a0c5440e856f0c6a13043278e730dc9087e2608c231be637bc60980df1a6106560ca8acb1a4e1574299831a83bb22dc1b3404d802601341838e170946031c12281e128a1068e2ab881d08fe04f40d141c781220ba4000404d80260784009814302e601342ab847f03b604f440e81a38982193c838404d8026068c0ed804c8347050c611404d8026050c1ba8173009a0ba40d18baf1946321c64e8b4718da4ef41f38493012217dc1f88e4a8347004c02682e902860dd40b981a3184e37845cb81c71c0e368c1f380910002072c0c884c10c9e40aa0d1c14328a61ab41cf849f0dd21bac385819309821dfc75881cf0346180c6ee85851bdd068e0d188a91b39068e04b818d1b41064e5f98c210247180c0c6404d8ada0f6434180170c6a078c02693a2814f2ebc3158ca2812f122405c80a7012e064a055c6a90dde144415440a785a202e4134839080ab308c3568511108613042b14013814e01540d180130f7a077406e868902464d5c012803101561bba0eec1a30286004c02a80a70f7a18bc9ab8025087a01c404a8bf103ba154c8be86ef07ce25bc20241dd8346015421e80251dc6208c053935701ba1aa40a98beb0a21068e0ee80f581ea01c40d141dd814e01540098c9506ae2c240b98df91832009410f86891a66077477488230ff637f44a193871d21087e0b98df90d6600946ea85251dd220a437493151bf902ae148838c814f015435880a7043e050c02080ab00aa14dc012803105220e3415d42918c5e4d3422c8285877600d210fc055004a1ac405380ab0026262c10f822104f20a1491d944e850b004c02a82210d6214dc21842218f46019c1aa8a7a8157029c05580f58e6e03d40acc22b02b102ae02a80250a6e08840b9801303a60c5c055422180260aac02a8537004a1bbc771882b0e22237460740ab8dde3b8c41091b506ee303c0558357143e191400440a7814e015429b8025028601c402086b10da220ac0d19147107614dc0e882f50c4e2f6a0e8c71106c906e60a985590075068e18388e70cb21c7c898824517120b64a2841538522170401e40a78026015401285370d62068c9104055828601540098e01014e054c02bd34b27f6015c0acc2490b860c040e8875c82a7050c60d80f5192e35dc6fd837f0d5a34d41c494aa81eb18bc39b88e701ea0eec3c240f584561b1c3ae830102b244c41a540a780aa050c0098e01014e01c636280712695029e02a81431bae004c7008dfb07ce164c0a18de9008218bc60d809501ea1c3405385531b4e45ea053c62f269a2e3c60d950f0522029c6cc8091205103d6183873711ce385c899822b00e6017489082892051035e08b8c430c8d034628f94e680e309240a640558026050c02a8baf1946323c02080d101ae14549eb853900e22ab206bc041168e23743f280d7234a202400440d791ba1f8c8da857f0c5e4d34a878705006a0c041f481590012119c9988c9c81a301045a38c8f0afe0c1c4738e17189a18ec24681950aca39843f18c870b3e4f5c29c868915590156009814300aa4d7406881b90a2a14ac28f80f5008201c46d3815701ae092c015880d1e5e1d7425f863080e318bc9a6950f0e0a00d43b9815300e106e611082850372304c3138df283734e4c2bf829d0c5e4d34020845907760c0401a815308ce06e4394838507d60a6c3138e050d6e27ca14dc57f165e308461283870d6e182c15041b98c5e164c2a9809528a60a6c0dc848d1e160e14a85834704a6203214ec62f269a0a449c9408d811a4652142c6ad0a221f941428c13259e4f9c6e78d9302ae035c22c83bb1bde1ca41c287c31be50a16356851110861f94317934d008215fc3bb8313091a0a1422c83bb060200d40a9846705220a6c394838526121bd4379868b29da28d45c9429b8b26154c04a89ca85230eec3b98a08850b354447e8b7484431ab46fa857f1846177a086c7a5290d03460a1935d0d5a004c4bf868d26c615fc06885150a72227401d8ae50c5a12442d140d18286010439e93630afe1a3406486270df10326356878e80ab004c0a180c900aa14ac28f80f50e6e18bc2c48041257603446d340f59b8e1a246f040558192074c02a40d18456086c3828773032e23cc3ae40558286004c064805506fe043435687010616034439b85df041e37a42bf8689170e34c43328db281a314443f288dd1be903260a186ad002603d41cf85150a7222741ae8b15153200ec3958041060e1cdc31794b915ca1dd4541820f0192121448c80d081eb015407a810d8c4e37cc2bf8c23060e239c70b863b091a167c3f191b525a61bd207ac05506fe1ab407a80411bea05cc2bf85111c0e210c9988e0881eb1ab4380830b259637d45828b870e6e043c0864055984e304c02088e7165e2f5c31d8195050900fe08c80d480270154009803f01ba4d5c07a8221174e315c06b862b055a3242110c03f01ba03d49ab802506aa2f7c06b862b1ae21aa437785f70a2a048c249803b1a9103d69ab8025087a03d41aa8089174d03d60128bdf011318ac377403f828600fc07a8ba70c56) (q (ReplayFast.packedGroup 6 0x4ddc42f4013802e019c0098547004e005436582b5009200ac02082af0c2618bc0bf40498026005c0ea80ef0026005c03381570a8e005406a8049055e214c9088027228e03ec0ef82b5004a1aa428d802b0c2642f408d817f03320a5431080c704ae094c13f857b0a22193c16d8843070a4942077c01300ce005c01382b5016f151c015861302b9019e0098067004e005c00a86cb0c5e01c4020934d121a02dc11580b5071a0c92033c013002e07540138017002a0094009806701aa08ac10d8211016b15b42a6860d032e0f5c26e4067804e005c00a80250026025c05a82210c46019a05ac5d904a1025e2a6803a80af1ad4292927710421f3441486e9004a0f9c939864109ea05142f440278026078400bc0150d96015c0208015002e262c00b80150d9603bc05a80ff012e12ac32081590c561ac401280130926009c91385310af604d40734097802a005c01281671dc620848da88290e161ba441187fb02b218ac04b40ef80ae00543658041002a005c36580ef095600940ce8ee310521c2c4c58025031a22a430c80fe81df015c00a86cb0082005400b819d01de005400b8159131618ac0128ee3104246d4414870b0dd2208c3fd80ff012f121c9398dc3039e025c04c4057802a005c0ac86cb004a1aa400991470e7a05cc25580d50c5a083c377848505ba06740bd898b0c5e015c33d8047030905ee0098015002e05643658173095618b48a380250e7a1bbc0ce86a90a22203c06a820f090a0b8c01288e1115218641a04173802a005c0098173121a262a0b9c01702ce00548a381590d6200949f24167802a145401d82b882b327a41aa943a813f1aa428888430c82468c3da8166802f004c00a8017060e027c06a862f1c2e011c251844a813f004c00b8069860e21ca00bc01303b601a41908015002619c400b80d5041e0094354809f0d9a22fc27285110f2a2baa034c015002e0c8403480d5041e0094365847f013f1ac4368883b10460f2420481c90ef619443474069802a005c06a8321043608ac01286a9032e1ac45f7883b28c221bc11683f30ac2042c048804f8e2606d200bc01303b6005c00a8321004a14c426286a91dc6208c32885110392282a00bc01303b60054009804f002e2bb41ab8c78809f004c2b78321002a0094354804f0ce205cc0d290bb0e2e144424688231dc61454366825f0b6d013e0098015004a1b2c358801708fe0c8435486d11046194428881c90c56084c1ab8ba0802f18d42b783d90d064e8c93c8016809b027c00d804f05f10056026801500d202d60ac80b480d301a4317934d002a004c0a1804d00820d044a681830a8e036e309802b02fd01a60098143009a00549ae80db055e151c30980fb005646940ae8277043e127c288870b0f3e05ec0a181df0326031c03487428327381c6fa8da3148e38220bfc0fb02ae151c213819900de00d442983b70b9905ee0c98c2682bb0abc07d85470c6a05344df81d5084d0536037828481b7004c0a1804d002a4d744bf868d0e3a18ac30186b701b612ac249826f0af604d48d285f6826b14fc41384b923ba3b6a06dc97f0e3a1a34273935d0b36029c8d286770c821adc301862b093e15742fb877f026a3ac438586ff0932123c62f89cd139e2b6c0e7866d022614cc17081dc814f14fc0a74015802a01c400a814d0026050c026935d121a029c06d8baf190e31b425885190c5a502a06dd35d234a029c02080db1816363c5c1862d079e045c2ae86ff0591036e31780a7272646949ae86b90a320b12053c04101b618bc04a8dad03f62dec2068335205216146d94015802a1b14124938d0b7a17ec387824912ba19541a382cb02fe057200ac015028601340a68c7b1946317c64e80a726ba4ef44b8874e802b05ec0a68013009a050c00a81d51bc2371c28c84b1032a2e5a00ac14302ca46949ae81c7184237746be8dc108a2296c3158014838f050c0e38c0b1ad218ac0fe41c7838e050c8d281d50c5607c430184c1026907c66ae89c70c922dc20e3c14317fe14640ea8bff09622cbc0cacc231469060e255868d0e7a04f440e81c682f701340a1814d0e5e25fc38e86410aae11fc1f383f10c9e45fa0a6c04d002615b418c814d00e218bca878271269a0254382860d0e5e1a3438e84ab07ce010439e80db012239344bb414d80260c640268183175e328c62f80a705c605ec3628249271a02d42de814d007a08ec31d820f18da223400484930a9a1ccc3378e0f0ebd05ee009831903062ebc651804d18be321c64e93bd032a153401d8c6d0926456c408873902f5065600983190306321c64e8ca3277a2ebc0268c5f0d760c64320829f07121cca0c1c04d00260c649ae81830d8a092405a814d0476083c11584c708be2234187810b0a9a1ccc198868d0df21de413586fd06d20e143a64183809a004c18c935d0ada06542a6803b03aa09dc356821f04ee1ab40f8818304d207f46f0418384ee127c3738c211c0e3674171849316fa0e6c1e5818284d31ab413b81f105d21ab413b849f0dd20f9c0fe8c271b460244134818307961e6c7708415204d09a6a2993151c11087e6be8d8303de35420cac013063201349ae872f12fe1a3438e86b90c0618ac32086ad082e3ac43bf849f039e1ba437580971b0103ee2b6883c809b004c026819500ae18bc39b81e101f60d3c225419583b6) (ReplayFast.packedGroup 6 0x170410e85d280271a841188196800b009c0028013005600940ed8031044a26ec0ea80d5131603fc05380bf01ce026413282be806300ac01281db000a0c540ea8993002600ac01281db000a0c5401884ab0c5226ec03386b70c060634249870b04de15ec09a91a501f2127a018c00500560c5400989bb004a076c0338641044a07d405f86f905ba099430186230cda4a6c05c40258056004c0028031006a009411289bb0c6e035402180a7131603fc07380990a621acc31182ba806b00c4002802b062a004c4dd8637008600d44c940438a8e0abc06d4035806a004c4dd8031000a00ac18a84ab062a18a4033916d0d3246940f74035802626ec1128031000a00ac18a80a70982193c05b8993234a45b4033813d103a1be4301904d0d6e188c2dd849f0a223ac42fb874f0efe3ad438581cf091e12644e6891f0cd900c6002802b0026010c07d402b8056004c002822501aa010c4dd802500920abc11286370062083404d86d527d600d2024c0dd131603fc04c85370b1e494a021c2250c6e0bec024885f01de0964157814c8057004c00282251376010c015924304fa040c0838465094a09b48d2864f0982439c07e810d0a3a14a4287852106560e94295860300b6323a086c4c104da14440c9880f108619bc1d18888820f26ec112924308ca129413e864f09823d042bc8e328207089431b85d50086055c3cb83d507ba1154709402b80260014021802b1376050c4bf806709561194301897f0df216ec31e84eb08564d8a015c013000a26ec1128143018e156c01582f88087140402182af059e0a02024c241048a0122079c8af033d03be363810680af07d406a4005800a009e009814300820ed2002c013044a26ec077800503c2009c06a81190bb204cc06a80250c6e015c17a88a50c4613f412d82ba80af009477188230ca21aa402b944f1e26249c25883cb0ba616e440d8329046a07ac64d4057804a3b8c41091b510461944354805708423c4c49384b10796174c2dc881b065208d462c80090b8a0e8c27e4057804a3b8c41486e900ae0512013c0ef002600140f08e77137608940138ca30a1e03cc7038e090b7637846e384c10c9e146435d86ad0c2209b44d783e707961e6c0ac849a81e7078473b8d831376381c31b82250a9a025c1c9826d1c120f7c1eb85bb016a0c04a84826509820a8c6a0405984ca02e2013c0ef000a39dc079801303c218dc4dd822502ca01641368027190e37740fe8d68804f009c2ea405981de001473b80f3002607844dd822502ca01646ef8c871bba040c6b44059935e009e26094530796009c24093a7021a188c28c805882b30c9c871405983fa31ea013c0591c0a3704290802680b3180c1f3815909623c4c2ce89070f8e1f042c684990dba1ba48da87cd083e01640ba91a309ea4ac41c58d8082b346946ae851d1b8a188c11f410d8a323702079c0ef0026001473b8637137608942a6839328a6043407986ad190d043600989bb044a18dc00280ef0a9a0e4c3cd8e7728a6130432780f30d5a3c941f38c9c81e7004c73b89bb0982025c13681e10c6e08941ef80b5005e11b407c85111d62087c40780f281f30c7c9548c4c800b050c00989bb01de04346d3800501f237846d58ddb190a00944528ee903a6208c5c086510b160f2c0b340f982b200940028143021a154c6d3801313760a0c32780f91dc620848da88290e1637642288a1119020d5433540f9804a03e20acc005028604342a98da7234a004c6438dd71376377411286411bbe193c31190eb065605220a2c0591ab1009e2588158800b050c0868da7002626ec0028027004a514c368882b0e22208c32881450796059c0e887bc82cf18dc11285d30d2a1a8c9f083490a01051678983ec804f371c70080ad1c0d00160a180131376514c08685531b4e03bc00280250da2208441591b5028a0e140b3802708421dac4b24027844a0bec28080270cf9059e012864f01f319048ce40578962015a002c0131376193c0a1810d234a18dc11284c1000a03e46be8e051b8237ec311878881f3369c2a981730ba603e40b341738aa6369c3cd816787ce45fa002c143021a369c2a98013044a43ac077816505060e7c17d835d22721e0c2c385830e2a001411e832f1f924804838415d8c7a1c5a086c15d00260894077811901aa050c4dd810d1ad2363c6f08c871bae37741bc86290d5a0522086c14301de004c112811901aa26ec0b38e011c0e147c0868df482cf050c0ae80131376514c07782250232035423284a504da193c2608f411e7e19cc8b685111d62087c40783a30cdd05760778013044a046411281d304a905663118e7e828b1ae442591a30fda37da08dc4b107ce190430186b928da0e2442188450f1a1cd439c836b0f7213d43c981748207188c0fe40ef802608944dd814301de035400a80670e5e264c25586030926140c37c40fb8c6e0bec280883703c60864a6540ef8286004c4dd8225002a019c4c9860301de0fc40fa82dd0c8203ec23f85570c9e45fc1f3872f09fa026207dc3d90bc103be0a18013002a03bc09e855708fe1cf44dd80671326180c32081a30c9e3b8c04c80e7020641c44118623112209ec62940ef80260894063c3d9135d019e07f871c802b18dc00a404985021402021c2250c6e140442f8027848209141404017892e010a00ac2250a02))) (q (ReplayFast.packedGroup 6 0x3fe00284f881fb188c31f8c1081f7001454d40f58da61b6434a86bf007a1552018c00505aa00c2079ccc70c82330a077c6d30d2a2d82073c00519bd039683c82d7042d03862ad857510b1037e94786d281bb0374166865481bb07d41008ece81b70eec3ae82f881731af43618556811f18dc11289af011e1b9423480b8819b180c27c40c38a323cb2016c389005902fe54e808f81761a74349869b0d3e26ec1da82250c9e023c50c85f30f1502ee04e8637044a02e67b5820c816f53bc372409f800a342a027c0910c5a013c2b0409b860e21cc07a40998d7218fc9bd408f8ba61b7c3534075800a339a021c01f0b6e010c00282bd001d010e36c804280972d7408b8ce68087012c2db857114524be40218b47191e31b463d84b3079e01d475e8225175d01d697c8c6d145231ec1e785b7191e12cc2b88b47234a20740f0916d0012189421580750aba06b496f4043945246942db857125f202641e5934b0136010c40e842303c245b40478117079e2dd2047cd89148e11da021c5b71452023c97c8a290b6e026404d83cb2696012c2b8863b079e2dd46ce838100861f2c3fa88b707ee103c6d085bb0d6e179204dcdb3079e364a04cc04b0b6e15c451492f9013602646d98b87022e010c3e584cf099a0b2429984af160a4bfc67e409ba2da08dc04040999452012c2db857125f202640478117000a2d7204cc57100861f2ca81808f800a0af495240438e2600141128042809716dc3718a2925f24ebc8368f3523ba012c0fc40878b0222cc3b44083800a118c6794081849a42c45a3407f9376140414b82fb044a090c0a540678c5628d202dc3b500af0bec112805680ab1b640c582d4809316f417880d480872d745e2932719b100a6014853519ce14bc6824037887247541e34035882605a419f4033803e00c6002903a805b1ab41b886230c7e185c1ac883110861bf437a855f06d500ae258851903e500a629a8ac2804f10641ff8f9a80330304253401187820642003c0c7010d00160028085018600640088399066600140618019010a00441cc802b000a030c00c808500220e6401486590042001a00cc01f003200c40138033000a0ad4061802d0cd100ce0199243006e0012019c00501860a9c002802d07de055c07985951c4d009e01380710062006401a80270086001473b80830c86068409d80c30cb201041928032808700d44308026806700b40c8806b010a020c5358a6105322872013c005005a35ac0188019006a009c0028e7702ca00cc035808500fe1764099843706da1b4441188290ca21b74a00836f0ade18d43d78475091a0f2c8cf892d06aa270a019ca71127a27445308a1d134a280c28c811a804f001473b809303aa0014013806b006604cc21b8525057500d60188035000a050c01bc04105a500d60188019000a00b46b58037000a050c03580bd010a01fc2568035086e0db407083cb079e10d201bc005005a35ac0028093133e00da01ac03514c100de002802700d6277401a843d026653cc15d403594d6287453880cd14a100ce4d2893d143a23443ce8a3a80630064015c1e10056092491a86c5000a01ac9c6863b0062055ca18947b237a0c3c1c2895d0d121cdc9a58041041e0f2c8b2851524d600ca018c02b04921b1472a860f000900ae0f08143000a00c40154033927a280c3d488d08063055c041850101861a2432c88e7011e46940188ea5005a0fbc03585950a161bba018cea514c2269453588ff0982037a015c0050286030c32c88e701061404752808f00d6074c01586a9075620ec23782388057023c02a893c8033007c00c8005028617aa00cc0190053001406180bd04924e349cc945080330ccc00c40279d5a0e3c3128a668033001406180830a02050c32c802711ce00ac3a981db10ee00a400c8139017a00b496283ef006212a41f083fa806346940ed88770052006409c8ea5011e01ac03f80830f5e18d424685b501ca00c423989330d92027c45f403194e23a9403585f714c100ae00280830a02030c32c88e71d4a050c047806b005a00a400c802b027e024c25c859507de3b6c28a86ef127a23fc52887a113cd00ae0a180050186196447380830a0202f40168019258a0fbc256802b0ab63b2c0e183e102c500ae00c802901263b2c2ba8032804f00140a180830a02023c0618029003219644738ea5004e04fc0218138804f00140418501018619644738ea5028600ac0ed8037000a009c35281430056166400c80bd258a030c32c88e71dd6024c2b681f7095200c419e8034804f00140a180830a02023c06180290032196401388e7027e04e475280438126076c035876305861bba013c00501061404061865911ce3a940a1802b03b6009c01bd1a508f2068a013c005004e1a5c0a1802b0b32006405e92c5018619644738eeb012615b40fb84a900620d0c01ac6e50b961d6a018c00501861964016819100d60d4404686ed073900ae00c80bd258a030c775807f010215642cb82c3006e02ec217887c804f001406180bd1dd60d2c1c280830a0219644738ea5005a06440a1808f00d6009c0ed802b034611fc377402b803202f496280c31dd6020c28080930ada12a42cc85b7075200ac214828c805701fc04180d511320a3c47f4027803202f496280c31dd6156416180371132224c939888e800b007c00240258c6e) (q (ReplayFast.packedGroup 6 0x30f402686b1244a1bc2026c57f1865012601886350aee037c024835700ea00c41ab8005009a013c2bf8cfd1a3e33a2027c0310a5e16842bb86350fca194478b83cb1c3e1732026c52f00e500460188007000a013400883bb009215dc0278057197630ac297805b197a01ce2c089310ca2345202dc033000e016a02bc005009a00c40198011000e0eec2bb804f00920d4c6178057145a30c402dc5ab12c5015e1c48c28809f03c409040118062013c00886ad0d5601340198007000a007c617843f00b6160424887710b2e3cda027c00519720d4c00f8c2c802301340198031009e015c1a9805b002101a600f8c3080b7001421f812718610046008803280af00cc0038005197a10fca08404f809a00c429185810b421f8c8da87690fca19440029401009e32ec0938057025203445d940578c761d9c4dd80f2809f148c2c086b913e60d4c1d092cf0c4a007c004404d800e07a2024c03d07b2024c08e4031806200e60198005158600e40038abb009214dc4674031800a00c40268ab30fee00f2026c00500621b6428a8007157610fc55b858106261f8c8da8abf000a4cc491a8abc809300140248033157e00143138623150e0d6c5604049800a001c55f862501ea2aca023c5170d564b3a01cc005003e00e454d4031800e0014008803315860ccc54d803100730e041bf8a7700ae2a1a018c55b15862ad455d852b0062016c31783070d0202c45438ac310ce44dc01c862d05262acc81c80410942013201cc2790cea1acc1e5934b157900c655a8abb0a562b0424b8607232612940478089150d0046a088007800a001c0088ac3062a1b6421d86d30d7a2adc28a8ab50d2a1abc55e83e7006227c42c28ab880630f2c1e78f491565006e00a803280231b2c01983330022001c002801b1566023406a8225150e29dc55c83810d5200140188ab7096e16148e58abe80630e043548005009e042c08b8ebf1569006e0088007000a023453b86cb00661aa4034808f15822a1c557862b15720d8455b80a7156a045c0d7401181f6001e0038315000a00c44ba8007062a00cc0f18047258a006c06d8007062a0044018803303c61d6475f808d05ce00e406780050092024414b8bc4808f00c40038315006600440f1808d105e011c54e80a7103a04f41764047800a2f1406780a50092024401c80471d7e05bc0bb87991ea501260028cd8808f001401c8ebf0a7e1e647b1816b1ff100e640e85f88063001c18a80330022078c04680cf000a0d5c482853d006220bc5cc8039014a30b404880b10022001c0468f65207205c429f85f880732a7405882ea80634b141a7801b01b600e2008c007062a0ccc019400781720ccc0088007011a01cc067800519e600c44dd8bc5080630f465b831119b2343c2268cfc806300140088073187a00140088073000e26ec2de808d019e33cc673895f0f961c841c0810f0062083c4068c2325f900c60028445196d0046003808d00e6033c0028357002224a409993bf186204f4617810d137601244af86ff105600c42ab927720de245c3784031973230b497889da802304cc1ab808d000a001c03980cf031e26ec2018b99185a0e0c31688ce800f023403980cf0172001400f801101d60d5c0c78c37008e30bc0038015173218141c1803127ca1bc2018c11b0061011e00f800500220d5c6188c37011a063c03980cf017213144af86ff10564a043788031060e18bc43980470c71004600f808d00e6033c0028c3d021e004409e8005125233cc04f855707ce0fc482f4011811a01cc067801f000a30f40878cf3013e02e42b6801107ce04d483186031a220c1c16a950f1c2e128c962413580e6027c0028cf307ce149c046856d003e00440af813509b213bc05c81e30eb104d684b816b24023ed2099c3330171046e3178046819f00145ae8357003e2cc2039c0b9011a001421d92350da60ccc34a813d00e62d5c5a88b4f16620f9c08983f120c6180c5ad830705aa3cbc1d98e1680e7023421d80b9066604f436c9235000a0434039811b19da033c678411b800a02e491a8333011a10ec09e810d0db21b4c039811b0d2a14540998d0919c212c451a862b16c22efa099c005017248d4199808d087604f408686d900e614541f383f120c6180c6728e830f821f34a438cfa823730dc6188c3b07ce180c1f8906280e70d6c0468333027a001418382d510e60b9c1f88073176a2ee45db8bbf079e0f9c2129056821b04440878c2e80e70c1c43980010122333466983e720a60a24827807311cd033e30186410c9e41ca05cc08d00661b6421d86d30d7a1454357801f000a033c1a98b31186e30bc61883e712be1f043e680b9147d033e0028c2b197a32ec661893107ce1f043e684f3197d02e66188585186502360ed8033011a16d436c408d800a02340ed8396811b076c08686d30db210ec05c831507e200140b0808d072a009a046c1db021a1b4c36c843b01720c541f88005011a06dc09b82b30fde0f9c1e98f2b1ed9023618a843b0db2145436980b907e204340ec8e7903b606ac357810b037e4cb43d38005011a009c06787ee804f0e74013913d080e3e72067c25d0796293400282b3041212c41f384cb0f821f3427a816b028e3dfc7ae845d1f663e043018077019e39ac3d98f97054a3e4a086c6d9084a1b4c34a81078f0e1742081c0051875) (ReplayFast.packedGroup 6 0x1e403e807b02662884522813f1082161409d8800826701f409989d514ca277a0a3ca4900f201f403d89c9133a28cc4778d36828b01e403d86fd028a26d469b8988828b48bc03c807d195904ce03c807d00ee289409987b729aa28ba09fc07913b229145248151144104ee3838a0d105a10fc0734139a512484435f8137a11e144a093c9991a6e2712088c1bb037a04443728761067606c2061c0c314be044603e807711d204444888e4e822323a4986809d0222532ca77411191d201f403d8110818701f403d80c311d24c4c088c9111db1030e00f8136814f046c07d40378186076c06180a70db20ccc2a88515027200dc07d88a10222329c49040378226049c36c85450aa2145409d91c1006e04fa09dc07900ee226c42d813b11d9044e95d88e8806f00dc42a92c9110100de03c80770226329c01b88bd0f961c4c36d413f80f201dc458887113a604ee18186da8273030c05386d90aa2152c09c41278db2152c2a881270273046c43a41278db214542a885450666049c08d81db10a904de0d893b2824f0e0c09387450f8a04dc08b84c90962046c43d413781f6257c48d412780f201dc36d81b3022203ea053c137018601e403e8a3902721c1c09385690ace280425b857b0ada0ccc50d928f014d04e6061802114de29a403e807b10022102094c82d0fa61b6a093c07900fa1c1c4168a38818704e406189a300fa01e409c80c31472049c500882d0fba1c8c41a8128824f04e4061811b112e3b1c49d8a3900f201f465687dd0e46049a061c3330db2145403c80c3027604fc08d88750a8221ec25b857d26e21f5c39a9249027904fe0d886d90a2a01e403e807b105a47e43ec83cb0dd604fc004861f1efa114209fc07d00f220b43ee87230fae1f14744883510d104ee061811b1101030e06189210db2153c4f69243140e1dac3c888351311030e36c854f248604ec3ee8723018620d409f40c382761f5c39a891b0186245209fc13b0fae1cd44c08985018715f4061813da46a114209dc07900fa20b48d589ea827301e403e8a4f144204e450684b7066615a404687dd0e4620d403941398db2145419985412486023407388870226329a09bc333036104d60028972826701f403b807b144a374c4204129866624ea093c8351345048600288a6823b016c004411b82ca0042087c833114104362b680050a7e053c4138433155638ca085cebf104e14fc00285fe820f10fc0194101919a040a07ac26d0176308a060c0c1095903ae07581cb07dd03ae075813c81e718ac0a440f184520dfc1c08b2281df001422b40eb897211aa072c4971be1038628f865281bf145c30d401b8d96006a06dc33301f503460028848812f024c04b40b986f602e2067c005273d00ee049803a805f024c0a9401d805e0072064c0050b21031e3129426817318ac49f40b7844a02ec06a4085844a021202ad23500a9029e25c8ebf0a7e1d240ed920d0a19029617d8501044a13ea050c005270102360028c3481131ab41bf862b0ab9021604780d480eb007c07f4073800a32ba02dc63f010d015e0028bc4809f0014561404b8c52081a021c14301c900de1e78f168063012c61e4021804218bc01885b5089d008631780310b6a1a042d88085004225da018c62f006216bc2d4844f0d0219e40428021077d00c631792f9008600dc31791e500621cfc010867a8087010c33c404d872e0acc01340498b7e174a01ac0050fd500c6317849d0b6602da011c2251376001417e4011800e0014018801100923414011939f0069012600283570069008e00380050022008c0778bbd06fe00d600f8c3480471b4c34a8b61000e00140088bbd002200140038031066630d435686d30d7e33ac34a923519fe1b64011851125fa203c073803d19a211ec32581231a05008e002862d01ea3342008c0110666008a014c6ab0d5a30ba011c0230da61a54014835f020d00a60028029004600c401a80490db2001ca08843f08f648d40028161036e111c1f8825c806b1b4c34a8693000e504436c862f0335008e0148011000e19fc0188029009e00440038005094a14e40248023006a013402b879920cd015e0b8835f1f7d013600294d9000e15642ad844709aa01fc1ef804d27ee079a026c005000e030418281d702b604045aa83af03da1b3a01ac00727d200d417383ad04ba13fc2ac4035806a459c8198449230d00d600380050ab213fc12e879901c247c2011c007094a00c4027802305ce0d7c9008035242202842ac855b0972138c01a86e32645008e00384a50062013c41781b70216008c223804c8047001c252803104ba484493c8022809f0014616835719b10136002906704e6480484f816b07b501262488504805300440188007000a0eec0248029009e15cc09e80f50ab64f7c067810d009a41bc93483ef20ce0ffc82f404f800e03d40038011009200a416f80db006214e41dd8635000a033c026804f141200f406384bd037203dc34a822507de144c2bd80570b421f9c4128ee3187a308c06440578162027c3018d10809f00c40678007000a04f4086855b1cde1b92026c63508063cd409e810d0ab641bc3c392691ee2106483340298c6a00c4003800501ea033c473830708b21a0425092c528a20b542f88403027a00a408685ab20be251c7b840498c6a15dc06f8041000a01242bb863501be)))) (q (q (ReplayFast.packedGroup 6 0x181c0428ccf0a22124c40793f519f1005e00b800d19f9005e03b86b106b60084058808519ea2eec67c85370821003600b86d9001a154408d803d1605005e00b86d9001a151467440178db200342a58cdd001a021401584b10db214542a8854b0a8a005c66780bf023629f40338a90802f007c0428b3d01f631c463e8223005618ac63280bf1749003600f800d248633d400b8c7d007a323491a80e11911005e67a800d2486005c044803d246a37340568dec8113003467a80170d5a490c0429235014a022406d80f3180102263b580e10112303200bd243024a369401e92351b6203846d7400d9a3e33a406c85930b021b6428a811b246a2bfc00b800d1605036608d8afc810b007c06c838106fa315416380a5010a323a06cc00516a502e66a0863f1a7d016625286ad1e7e01f4046404d9376140402c809e808714c405c403d801a008468f8596804f03642ee400d80421b64006854902110036021830702860e5c0218307061218bc36c934d05ee050c91a824f021e1b4c34a8f2f0796095c1f8810b0046008401e8125004e1234006804d04120acc6e58188809b45148a080d90351009e026802704121fbc2e48188807b00843178555076200f4253410f8c5e541c2ea410b8216010c1838143072d042e3178021269a010c183814307c61b4c34a880d04ae0bdc91a824f0046043c013800d03fe03640d4810a821f010c1838143246a13b2085cfa1080e4562021c0210c5e1a0402180e329721b4c3498695069a3cba021c62f246a0984021826282131504a0840a9839a02a206ec5530232156206dc00519d9036609582f281870f5c02440b98a6e039a005c00b0cd502ce00582e480bf002c02f40af801611c2054c00b1c81028e01d8021005e156204ecd050a3e33ca03ec4970c6501ee92180da80f3001455c4077800a33ea01fc225007d01ce010826c806f31b45a38091175d002e002803700160d5406c405d8c46144201bc005006e01e4039896d044a08ac051800b00ee01ec32581d320860174058901480f3046c002886480e7002c002803f003e028c4ac890312a2074c05988a6806f00dc0058073000a046c4328079016200fc368853112a101e600f890300161aa403b807b041e089446c862b06fe3882039c6b1001500de0518037104600143ea878d00f201f404e899d004201cc6568988813b0ccc41a8902806f001441189670ff644a2005c0370016027408d886c813b007c005809d015e049409a409d806e002c06180a911c60e0c3a387130dd602744e2400b8152002c00288d88017030c03b807b0172042406e801f026a002c085890f011a24d408786d90e5a490c28a92f31235042e00280c310661ab437b932912cd042609a811b0286219205cc0b90eda1bdc41940dd826a046c0a18a6310c9036600f89028187002c09040b380f201f403b8128815f002c01b807900ee22b448586db135502a605780a90166039c5108037137a04d403c807307124d9421f8a0c816700dc262813a815302a440086fb0016044c01080b31466030c54e89d48167008405981350152200438381090ff6203c40187230d2202bc01b807900fa20b42b486870216152c36b80dd01b2048c228410b935627ec1be8623106102a609a807900fa01ec05481091082187c22880210dae28cc2a5882d13f5042603c807d145e20b42b5856713ee285c2bd810a81531f74391803700f201ec093813500fa01ec05440b3815e002c03e807b118202cc3ec86eb1192210401088ca816704d400588bd00f201f4416856b116a10fc45d40af8016048401b807900fa02bc1be8381136a242c65687d90dd6271403e807b0c3e02cc22840af803e01e403e80af10661d049178cad000a2562057c03700f201f403b890b136a1ab465687dd0e0e1c4c2ae86db135627140058113006e01f45328625139202bc4d340dd80f201ec4ce8d37139102ce31b80b281b303640058113006e269c8e089bc81b301f403d884110061c8c005811300f234dc03991c112f9030e03e8077132d02ce1178f348153187c09e400b826a00dc06180051282002c4a48397155601e403e8077071242e480e8efd037a01e403d8d370e460dc474c40a3800a252204ec07d00f6189c30e86850ac1002e488809d00164a1c13f400b813a1d4447480d90382118400580a2813b027406e807700fa01ec80880a9158a4072054c07d01ba01dc04e80a92062165408840a9813a03743ab92890b2a01f403b925f203a042435f813709ce01f403b875725123fd403d9011051602a4059807d00ee175c2f882c12011042604e807700fa03743ab925f203a4a247fa8595205e042427890250f7e0fc431b8f7c81bb165404e813f026601dc03d8e4524be403409c87df01b904e603d80770ea24a247f79013242204e448984f1021104ce04e875100ee01ec722813326de0e5c7218ecf0d820f12099c077013a01ec80b8595026504fea018ac51222165404e807900ee400c80286ed1ff904ce80986ed20190446376902e821326c41c48984813b04cc08888e90cce027409d81450f8204244ea89b5131227b41b886ab10621894517410980f201f465687dd0e4604fc4bc89ab106a12cc4858109129104fe03c807d195a1f74391807b1a6e25f4a348980827701e403e807b137a288403980e7252234da099c147013a) (q (ReplayFast.packedGroup 6 0xfbc2ca927a806b10fc00d843f009200d4029923b05fe047c01d83d7006e086c112875d09d24bc405880bd026e04cc09684a9001a015c0488493085640b201bc04900760f5c21f811f025e0bfc01a80050eba005c0ab403581d600d407b85430496203201ac035023203da01ac43f02c603ac024816900ca00cc2a1812f00761f2409c815f006a03fc1e583d707de26ec24982e900ae4e7401b800d03be10ac06384a91e521dba01bc03501fe124c0af8139094a00dc76e80610122002a032c43f02d20194066812f006a124c07f40cd82d2041a032c169087e00cc21f8005028a03ac0b4853f02a2058c0868065025e03320a2c43f01d605a40028163029a00cc2a1815102d604e4066c09f028a03320a8c0050972122c0a881ec819b03fc06685f70d5a03820b5c12f03d105a621f80eb023600e4024854303c200ec0b3c4b90b2a477a0b1c43f2476006a07bc43f003503ae00282728093001425c86e30aea136c26b816301ee130c02486950b8216f408a8773113e03aa07bc16301ee136c371800500a6173408a86d482c7135c26d86e304961732068c32301fd0186068806082bf03fc314803481eb040407a415b80da0244089400783c2001a0a8d21115550136052804c814700f40514149800a0522066c0050199052608d8ac0820300f4020405f80ae0404313802300bd03664eb809e80e3008419180d90d5a01c40a8814928a61dfa0acc00501c100de35680371ca1011e023813c82af05e409a4153862201e206cc0f906b6053a02bc00501b1002e00580568173002c05c404d80160132039c00b00e500de005803682a3002ca594031801600c204ec00b013903d600580f4813f002c04f40f9801603e20a7c00b06e90206005808080cb002c032414d801611920a5c00b04ed05260058d3a828f002c2604145801609b20a0c00b26b904fe0058c22827b002c9c9413b80164d6a09cc00b22d904de00589e6826b002c49e413380162342098c00b143904b60058a708257002c4e8412980163782093c00b19e504960058d288247002c6bb41218016360a089c00b19b104460058bf2821f002c6a8410b8016368a084c00b1b31040e0058b7481fb002c59740f38016317a077c00b189903860058c3c81b3002c68740d580163322064c00b19cd02fe0058bfe816f002c60d40b580162f9a058c00b11fd02b60058e008157002c682408980162f5a042c00b1a8101e60058cb680ef002c4d2406d80162f12033c00b1a2101860058b7080bf002c5d7405d80162d1a028c00b16b9011e005835b04d9010e005826701fd006e00d800b800a002a01fcc6310f22e8a015c02b0db100ee2a187f8805715440034015802a046c5688a63002a00ac91a80da805700ec01586031acd00ee6b0803b003e314c1b98d12807700ac6b3801f18a61ab424b88c71ac900ae01e8015803e020a007c1550a0e080a005c01f0d96002c010800f0a2a14dc021803b002e0282007c00b00220054017800f002f18bc0108274802b002c05886cb0082007c00a8ee310561c44007864b091a00842d28d00802b0084011800f0c961cdc246820f002a114c77186ef1046189c3bd8651176e17bc58c401582820232005c0b1003e005c005802b008e005401f805102021bba028c6ef0c464e3c3588ce5137602dc368806d1a122d6c411882924d616ec08b877b0ca21ba42f385e5099e1a3c26483e507a212d402f403f8d621b446718d011a1a20ac24b87110671005600f802b0162005c005800f002a1ac401f80170d62003c00a801f005602c400583bc808f005c05f802b003e02c40058047271e1bba023c6b1007f2f049f28d0c8057005c00f85150a6e14c401d80e7017e03bc0b6400b8056002c28a803b0085002e0078131050626ec05b85011dc6099441488210e1646d401f800b02060e045ad403f868a0022005c00f073e1ff407e800b092e28f2015c0bf0261005601f8014802f005c06a821b0456003c74f802b016a001a015c01f01aa089409880b10d5200ac29b80611a02334424988c68057035411281310bb5005e06a822517de02c400f8017008604c43774017801e035411280b1003e076c0f0811b0c020f0c0968ab4801b00340158005197d00360238051002e0034027c1d32821011e08d80170db200349e48541009e014422080170db21454023405183b60032027c04f002e1984006404f800a333a023c017007a2bf45788b0315be125402d8b008057007c0158005186500ae02e8017001a4f2400b80050056337402e8379073e005c006804f177602ec6678629008e02ec52f93e91555013e00b8a630c56337400b804799ea011c0284017801a001400b811b03a62ae200dc11b009d003602e801b001a007c53180c880bb046c03c402b807a33ea00dc01b007a00aa028d24319d100ae00d800519ea33e467d8085003e30cc356805d1086046c55c9243103e33a200dc00d002f007c064400d800a003467e8017001a021401580770036019c5a98cdd03c2045c05893df00a233e2033c01f0056005c32d808500ce02fc4dd808d191202c408080aa80ef00ac01f801a80cf089406a402b802e2eec315802b0d62007c00685ed010a144441192770a623372015c01700561ac4042860719ea2eec29b93e48057005c00f800d0bda30cc5dd802b06ae025c55c402b8c56) (ReplayFast.packedGroup 6 0x3c400486ad0db2145424b8e49118e18ac6034007800200d43698695014a006400486d90a2a001c24b8653005e016c1bf8c1c800f00042588035014a1b640c392430056006400e80090d5a14541cf8007050e132451a87c50c42009404a8032806b00043698695014a00740169243000a00ac00f82ab006a340c017c00100121ab436c85150b0200bc2d086210fca091c2e64035800a33c2019c60307ce418a018c4970036007c00e821500320024356803301b600c45fa40338002125c00d801f003a085400c80090d5a1b6428a8653046618ac5fc40318c0618ac2fb40258bea3052003c007003a002400d839f01ce045c14340238c46057200ec00103b6006c027401785de0072004c001002e008c00f801b004a298c046802d001231bc64280310d56029401f81d316750026000801f004a298c0468017005a01f491a801b0db21454004803318d6318401d8c66805b00b400040338002007c0128a63011a002491a801b0db214540198c790b4e326a019c001004a298c00f808d0922000400f802514c60234004923500361b6428a85810c12167c0228c748013000491a801f004a298c046801b002e1b6428a803d00fa002401983cf18ea182463c40338002007c04680170db2145402d8c6a8063005c011801f003631bc1e78c62802f006400080230db2145400f801b002e31bc63a803d18f2194c015808c802f00c41e58001002e1b4a018c01f005600c4046402b80560002018c00b0002008c0a1803101be01a2018c01f046900b60a18054804b007c05340238002046c03d4021838a106420583ff1f4d006e00086d90a9e004200cd2350001005e34a8f488027426c20090a2801f440c20090fe801b1b64000400b807a000600580190a76005c009800b0066002c0098021002e00340908001002a015c01a810e801b004c039800b02b21ab400b80f9004200042888843001e021409280390019003e00b801901f2004c03981590d5a144442180210c6e0e241128f35001d004e00b800b0002004c049812b003e04d4098813700ee1ab402b800d0c4a0122009c019001629b400d80190046004c0058001094a0534012800d0276164c8c880050139009600980190c6e002c01680c300621364012877280630534252800d02b2002c000813b0b2643941979068805b089400c40138032002c0008ec500262b1c11280dc8033007c00b80310032043c0168121016a18ac00580f30d5a050401b8033812e00ca01cc09900ad00de00b800b000200540728122805b005c0188019005a043a00cc017006203cc35680b50016000400a81410c5a00dc0108018806f015c01880170242002c0008015006b4df40064031801a002c018813d0002028c0188017008500b6016800a8063005c0a0800b000200c409280ef0d721614356877f261205f403880b88063005c005800101060e2400b86b9135a0124356805d020200c407f851f092e1852018c0170066075405040198032048a017c51f259d00662488df0802f001c0058001000a049c00280170156147c033849700b6015a00bc019001616b400b4019805e006418380070c5e1df2017c00b005a006600d8019005e002a00cc00b000e051c327809f003200040238059000a01fc0a7803702524e44056402d8002028a00cc00b1d8e006a005c00b00320ccc0ac4019800a01e401c80050062014402086ad00320dcc01685610e42127c37586e70622045c198800500ae01b401a804b0225010600c91690dd6002c016804d00ad00e600280c88063046c01c81d3001500b6005802d11ce017c317802100a60d6c020808100c2083c8d2801900c6252c3c2809b02a60814018833080c70014016800b11ce19341838e9f06c6005a020c04100590186029815880bf002c39b802c80a70ccc005402d800a019a007c09f028e39b2005c00501aa002c03c800f01a200340168056806b083c16880d8801f007c070400b803e05640028041003e46940298379003200d42b08721001600c4222400b82fa008c0298379003e4694107800f0015014e00280d480930dc432f40198092006409e8053004601d2029c019008d011691f8f128033006401180528033003402280190111011602980f5008a008400c80bf016e213406b80fc80a7023c09f403b9e26031401d40498c46015a022c01f00bd00ee1f38603083900de0a686030e2d00d600280788033189c02b400fa7f6015c3e1809e800310fc01a8ebf10a2003c252814d01ee150c08283f50dc600341ef83d70002173c01b80570872018c8c486d5085604da000c03501ee0fd408280cb087e00d44288ebf001e12940a680f707ea00341eb8019247600041128ebb206a00ec851801f01023cec0b284e72312015c076814b085a10ac081810b0212044470882e1011602a42d1403b82aa069c3ae90c9035a04ca00cc03501ee0fd403583d70eba055401a80f707ea150c75f8166800300d407b843f2476150c75f8851001e0534252800520d6006401b8225008a00040ad8050806f00d407b81050dc6150c2e7806308d900667b79067083641aa007c035087e003c1fa801a801f10fc00785430035003e1ef80351d7e10fc00d80190d86165401a8ebf0c5e1c1470d80370dc212e4002850d0a1204540074019806a3afc3178e1b10a20ec400c83370cb2240201bd3fb101a))) (q (ReplayFast.packedGroup 4 0x33aa003c00b0056007c1bc837d000e00b459d80bb006900de00f802f805e006a014c0e9005100d600f84a500fa006a019ccff092e3422017c11b029203ec24b802e802f086c00b4007800e178a018c007044d00be00380ce805b001c9e140018a92000200ac007002900a6003830c804b153c000401b800200bc00d8025246a00b2012c001004a0014017801f003630bc1bc8029006200f467240318c06231c671402f800200f4000801f000a00440178c3b248600040178011003e00c4531808c806300140348519023900be0009235000200c40028011005e14640198551006a33fc02d8d06806b139c1f3860313f900ce00080310a3200bc01283790d5600440028a632326180c67f92cf0cba021a018c02f004a0de400280090d56008c06d89bb17721c2431f8cee8047180c0118cee805f000401e8001000a0044017924319e100be0008519004a00440028a630016340c1058389196900b60028ce0804b002c0128007000a331a012c001000e00940088019001a152400a8515000e00143048cc2804b00040038011001a15440028cc0803b1b4c00040099a3e0002003c001003600aca08801b000e00b40028ce500020294015801b000e039c9218030800f000492180050056001c6758001006a490c00c800701b6180c00e801f014a) (q (ReplayFast.packedGroup 3 0xcc1f3801d0832034c0098003049e1b3c0078031270a17f4013400381a600ac00084e70562165c8c081cd08fa02cc00180ae803b000435d83e70056002c00685151f72180c681858113e23392008c007044a002c0158010802b001c112800b0056005401b80118182004200bc00109ce0fc200ac02b000e002c00f834f01c600ba003c0070b9e1a5400e4007803200340038025002e079403791ee800f00ac0058635000d000600080090029004601486ce800f007c252802e8003006400680070002036a003c00d000e00060008010800f002c6788007005a002c01586410c06125c00d80c10cae3d34011402d8056) (ReplayFast.packedGroup 1 0x14004800d000206040b08001803200340008663000d00060068015004a0594003821b044a0004005802b002e004400d80210796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39902 : (runProg 6 (evenMask 217) (s39902,get4 s39902 0) p39902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h109 h114 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,Z6928,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4583,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1825 36),(R Z5277 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2671,Z5850,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4019 u109 109),(R Z7225 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4748,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5385,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6208,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4254 u27 27),Z7622,(R u65 Z427 65)⟩,⟨Z1223,(R (R Z4879 u109 109) u117 117),Z1223,Z1223⟩,⟨Z2226,(R (R Z5490 u27 27) u117 117),Z2226,Z2226⟩,⟨Z3322,Z6584,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z579 80),(R Z4383 u93 93),(R Z7830 u116 116),(R u80 Z579 80)⟩,⟨(R u62 Z1519 62),Z5026,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2407 63),(R Z5648 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3581,Z6772,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,Z7008,(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R Z4623 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1844 36),Z5305,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2772,Z5968,Z2772,Z2772⟩⟩,⟨⟨Z295,Z4059,Z7284,Z295⟩,⟨Z1108,Z4789,Z1108,Z1108⟩,⟨Z2072,(R Z5413 u117 117),Z2072,Z2072⟩,⟨(R u121 Z2961 121),Z6280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R Z4283 u109 109),Z7670,Z472⟩,⟨(R Z1282 u93 93),Z4927,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2248,(R Z5544 u93 93),Z2248,Z2248⟩,⟨Z3378,Z6644,Z3378,Z3378⟩⟩,⟨⟨Z624,(R Z4414 u93 93),Z624,Z624⟩,⟨(R u28 Z1607 28),Z5198,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5748 u117 117),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3619,Z6853,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7048,(R u1 Z40 1)⟩,⟨(R u84 Z945 84),Z4655,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R Z5329 u93 93),Z1924,Z1924⟩,⟨(R u63 Z2830 63),Z6048,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4095,Z7373,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z4810 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z5436 u27 27),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z6420,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,(R (R Z4315 u27 27) u93 93),Z7779,Z491⟩,⟨Z1384,Z4947,Z1384,Z1384⟩,⟨Z2271,(R Z5584 u93 93),Z2271,Z2271⟩,⟨Z3451,Z6688,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z693 80),Z4451,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1700 65),(R (R Z5218 u27 27) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5781,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3707,Z6875,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,Z7155,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4704,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1960,Z5363,Z1960,Z1960⟩,⟨Z2882,Z6120,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z366 71),Z4201,Z7538,(R u71 Z366 71)⟩,⟨Z1186,Z4852,Z1186,Z1186⟩,⟨(R Z2186 u122 122),(R Z5468 u27 27),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3198 126),Z6484,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4350 u27 27),Z7799,(R Z544 u79 79)⟩,⟨Z1455,(R Z4972 u93 93),Z1455,Z1455⟩,⟨Z2313,Z5618,Z2313,Z2313⟩,⟨Z3521,Z6726,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z803 80),(R Z4540 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1760 u100 100),Z5242,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2631,Z5814,Z2631,Z2631⟩,⟨Z3756,Z6895,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,Z6965,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4592 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1829 36),Z5282,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2688 u20 20) u50 50),(R Z5869 u117 117),(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨Z259,Z4024,Z7234,Z259⟩,⟨Z1079,Z4771,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5392 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6224,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4260 u93 93),Z7634,Z436⟩,⟨(R u84 Z1227 84),Z4886,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2236,(R Z5500 u27 27),Z2236,Z2236⟩,⟨Z3326,Z6597,Z3326,Z3326⟩⟩,⟨⟨Z587,(R (R Z4391 u93 93) u109 109),(R Z7835 u116 116),Z587⟩,⟨(R u63 Z1557 63),Z5037,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2417 63),Z5715,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3586,Z6806,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z7019,(R u65 Z28 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4632 u109 109),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1876,(R (R Z5313 u27 27) u93 93),Z1876,Z1876⟩,⟨(R u62 Z2786 62),Z5988,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4064 u27 27),Z7332,(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),(R Z4795 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5421 u27 27) u93 93),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6292,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z479,Z4294,Z7674,Z479⟩,⟨(R u28 Z1291 28),Z4932,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2252,(R Z5557 u93 93),Z2252,Z2252⟩,⟨Z3386,Z6653,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4428,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u80 Z1640 80),Z5203,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2484 80),(R Z5757 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,Z7064,(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z4663,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R (R Z5336 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u63 Z2840 63),Z6068,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z334,(R Z4107 u117 117),(R Z7390 u116 116),Z334⟩,⟨(R u71 Z1161 71),(R (R Z4822 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),(R Z5441 u27 27),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3069 u127 127),Z6436,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4319 u27 27),(R Z7785 u116 116),(R Z514 u27 27)⟩,⟨(R Z1389 u92 92),(R (R Z4952 u27 27) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2278,Z5601,Z2278,Z2278⟩,⟨Z3456,(R Z6704 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),Z4459,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5224 u93 93),Z1706,Z1706⟩,⟨(R u114 Z2596 114),(R Z5791 u109 109),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3713,Z6880,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3995 u93 93),Z7164,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R Z4715 u117 117),Z1027,Z1027⟩,⟨Z1968,(R Z5369 u117 117),Z1968,Z1968⟩,⟨Z2897,Z6144,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z370 71),Z4211,Z7561,(R u71 Z370 71)⟩,⟨(R Z1204 u20 20),Z4861,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2196,(R (R Z5473 u27 27) u109 109),Z2196,Z2196⟩,⟨(R u63 Z3229 63),Z6504,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4356 u27 27) u117 117),Z7809,(R u28 Z549 28)⟩,⟨(R Z1469 u61 61),Z4984,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5623,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3528,Z6739,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4554,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1791,Z5258,Z1791,Z1791⟩,⟨Z2638,(R Z5821 u109 109),Z2638,Z2638⟩,⟨Z3762,(R Z6899 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,Z6976,(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z4601,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1833 36),(R Z5289 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2731,Z5910,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4038,Z7264,Z267⟩,⟨Z1090,(R Z4776 u109 109),Z1090,Z1090⟩,⟨(R u36 Z2041 36),Z5398,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6245,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z453,Z4272,Z7642,Z453⟩,⟨(R u57 Z1242 57),(R Z4898 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,(R Z5506 u27 27),Z2240,Z2240⟩,⟨Z3352,Z6612,Z3352,Z3352⟩⟩,⟨⟨Z602,(R Z4403 u93 93),Z7843,Z602⟩,⟨(R Z1574 u27 27),Z5048,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5725 u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3595,Z6818,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7026,(R u65 Z32 65)⟩,⟨(R u114 Z909 114),(R (R Z4636 u109 109) u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1893,(R Z5318 u27 27),Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6012,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4079,Z7339,(R u7 Z306 7)⟩,⟨Z1129,(R Z4800 u27 27),Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z5426 u27 27) u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6368,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z483,(R Z4299 u117 117),Z7684,Z483⟩,⟨Z1313,(R Z4937 u27 27),Z1313,Z1313⟩,⟨(R u36 Z2256 36),(R (R Z5564 u93 93) u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3424,(R Z6668 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4435,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5208 u27 27) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2493 80),(R Z5765 u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3663,Z6863,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,Z7114,(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z4668,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1946 u46 46),Z5342,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6081,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4116,Z7503,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z4829,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z5457 u27 27),Z2164,Z2164⟩,⟨(R Z3092 u64 64),Z6452,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4331 u27 27),Z7790,(R Z519 u27 27)⟩,⟨Z1393,(R Z4957 u27 27),Z1393,Z1393⟩,⟨Z2287,Z5606,Z2287,Z2287⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z795 80),Z4464,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u36 Z1727 36),(R Z5230 u93 93),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z5797,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,⟨Z3722,Z6885,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4007,Z7169,(R u84 Z184 84)⟩,⟨Z1041,Z4724,Z1041,Z1041⟩,⟨Z1973,(R Z5374 u109 109),Z1973,Z1973⟩,⟨(R Z2904 u64 64),Z6160,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4235,Z7577,(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z4868 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,(R Z5478 u27 27),Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6520,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4362 u27 27),(R Z7821 u116 116),(R u28 Z560 28)⟩,⟨(R u62 Z1504 62),Z4989,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z5633,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z6744,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z4562,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5265,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2658,(R (R Z5832 u109 109) u117 117),Z2658,Z2658⟩,⟨Z3787,Z6906,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z6990 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z4614,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1837 36),Z5295,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2741 u61 61),Z5950,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z290,Z4044,Z7275,Z290⟩,⟨Z1101,Z4782,Z1101,Z1101⟩,⟨(R u36 Z2049 36),(R Z5408 u117 117),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2957 121),Z6264,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,Z4278,(R Z7658 u116 116),Z461⟩,⟨(R u121 Z1270 121),(R Z4922 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2244 36),(R Z5518 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3372,Z6628,Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z4407 u93 93) u117 117),(R Z7849 u116 116),Z618⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5193 u27 27),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z5736,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3611,Z6838,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7032 u116 116),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z4643 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5323 u27 27) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 Z2818 126),Z6028,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4086,Z7364,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z4805 u27 27) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z5432 u27 27),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6400,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z487,Z4306,Z7729,Z487⟩,⟨(R (R Z1339 u94 94) u122 122),Z4942,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2260 36),(R Z5578 u93 93),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3443,Z6680,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z680 80),Z4441,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1692 65),(R Z5213 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z5771,Z2507,Z2507⟩,⟨Z3672,(R Z6867 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z3982,Z7146,Z88⟩,⟨(R (R u84 Z1017 84) u92 92),Z4700,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1951,Z5347,Z1951,Z1951⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6096 u116 116),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4195 u27 27),(R Z7520 u116 116),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1175 71),Z4835,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R Z5462 u27 27),Z2177,Z2177⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6472,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z535,(R (R Z4339 u27 27) u109 109),(R Z7794 u116 116),Z535⟩,⟨(R u28 Z1413 28),(R (R Z4962 u27 27) u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2293 u100 100),(R Z5613 u117 117),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3505,Z6720,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z799 80),Z4527,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u114 Z1755 114),Z5236,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2619,(R Z5807 u117 117),Z2619,Z2619⟩,⟨Z3738,Z6890,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4014,Z7185,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z4738,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z5379,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6188,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4243,Z7604,(R u65 Z418 65)⟩,⟨Z1217,Z4873,Z1217,Z1217⟩,⟨Z2220,(R (R (R Z5484 u27 27) u109 109) u117 117),Z2220,Z2220⟩,⟨Z3318,Z6572,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),(R Z4371 u93 93),(R Z7825 u116 116),(R u80 Z573 80)⟩,⟨(R u62 Z1513 62),Z5018,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2396 u109 109),(R Z5643 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3563,Z6759,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z827 1),(R Z4576 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1821 36),Z5272,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2662 u116 116),Z5844,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3801,Z6913,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,Z6929,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4584,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1826 36),Z5278,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2672 36),(R Z5863 u117 117),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4020 u109 109),Z7227,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z4749,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5386 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),Z6212,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4255 u27 27),(R Z7625 u116 116),(R u65 Z428 65)⟩,⟨Z1224,(R Z4880 u109 109),Z1224,Z1224⟩,⟨Z2230,(R Z5491 u27 27),Z2230,Z2230⟩,⟨Z3323,Z6588,Z3323,Z3323⟩⟩,⟨⟨Z581,(R Z4386 u93 93),Z7831,Z581⟩,⟨(R u62 Z1520 62),Z5027,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2411 63),Z5650,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3582,Z6775,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,Z7012,(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z4624 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R Z5307 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2774 62),Z5976,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z296,Z4060,(R Z7285 u116 116),Z296⟩,⟨Z1114,Z4790,Z1114,Z1114⟩,⟨Z2076,Z5415,Z2076,Z2076⟩,⟨(R u121 Z2962 121),Z6281,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4284 u109 109),(R Z7671 u116 116),Z473⟩,⟨Z1288,Z4928,Z1288,Z1288⟩,⟨Z2249,(R Z5546 u93 93),Z2249,Z2249⟩,⟨Z3382,(R Z6648 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z4415 u93 93),Z625,Z625⟩,⟨(R u28 Z1611 28),Z5199,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5750,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3620,(R Z6854 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,Z7049,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),Z4656,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,(R (R Z5332 u93 93) u109 109),Z1925,Z1925⟩,⟨(R u63 Z2833 63),Z6052,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4096,Z7384,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z4811 u27 27),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u109 109),(R Z5438 u27 27),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3058 121),Z6424,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z492,(R (R Z4316 u27 27) u93 93),(R Z7780 u116 116),Z492⟩,⟨Z1385,(R Z4948 u117 117),Z1385,Z1385⟩,⟨Z2272,Z5598,Z2272,Z2272⟩,⟨Z3452,Z6692,Z3452,Z3452⟩⟩,⟨⟨(R Z703 u94 94),Z4452,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5219 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z5783 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R Z6876 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u27 27),(R Z7156 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z4709 u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1961,Z5364,Z1961,Z1961⟩,⟨Z2884,Z6124,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z367 71),Z4203,Z7551,(R u71 Z367 71)⟩,⟨Z1197,Z4856,Z1197,Z1197⟩,⟨(R Z2187 u122 122),(R (R Z5469 u27 27) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3207 126),(R Z6488 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4351 u27 27),(R Z7801 u116 116),(R Z545 u79 79)⟩,⟨Z1459,(R (R Z4975 u93 93) u117 117),Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),Z5620,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,Z6727,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z804 80),Z4543,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1765,(R Z5243 u117 117),Z1765,Z1765⟩,⟨Z2632,(R Z5818 u109 109),Z2632,Z2632⟩,⟨Z3758,Z6896,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,Z6971,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z4594,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1830 36),Z5283,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2722,Z5878,Z2722,Z2722⟩⟩,⟨⟨Z261,Z4030,Z7237,Z261⟩,⟨Z1080,Z4773,Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6232,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4263,Z7636,Z440⟩,⟨Z1228,Z4887,Z1228,Z1228⟩,⟨Z2237,(R Z5501 u27 27),Z2237,Z2237⟩,⟨Z3335,Z6600,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4392 u93 93) u109 109),Z7837,(R u80 Z590 80)⟩,⟨(R u63 Z1562 63),(R Z5038 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2418 63),Z5718,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3589,Z6811,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7021,(R u65 Z29 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z4633 u109 109) u117 117),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1879,(R Z5314 u27 27),Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z5996,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4068 u93 93),Z7334,(R u7 Z303 7)⟩,⟨(R Z1126 u94 94),Z4796,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2080 u103 103),(R (R Z5422 u27 27) u93 93),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6352,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z480,Z4295,Z7675,Z480⟩,⟨(R u28 Z1299 28),(R Z4933 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u36 Z2253 36),(R (R Z5561 u93 93) u109 109),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3388,Z6656,Z3388,Z3388⟩⟩,⟨⟨Z652,Z4431,Z652,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5204 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2485,Z5758,Z2485,Z2485⟩,⟨Z3653,Z6858,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7067,(R u65 Z65 65)⟩,⟨Z958,Z4665,Z958,Z958⟩,⟨Z1934,(R Z5337 u93 93),Z1934,Z1934⟩,⟨Z2848,Z6073,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),Z4111,Z7392,(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z4824 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,(R Z5454 u27 27),Z2160,Z2160⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨Z515,(R Z4320 u27 27),Z7786,Z515⟩,⟨(R Z1390 u92 92),(R Z4953 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2280,Z5603,Z2280,Z2280⟩,⟨Z3458,Z6708,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),Z4460,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5226 u93 93),Z1712,Z1712⟩,⟨(R u114 Z2605 114),(R (R Z5792 u109 109) u117 117),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3715,(R Z6881 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u93 93),(R Z7165 u116 116),Z141⟩,⟨Z1032,(R Z4716 u117 117),Z1032,Z1032⟩,⟨Z1969,Z5370,Z1969,Z1969⟩,⟨(R Z2899 u64 64),Z6148,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z387,Z4212,Z7563,Z387⟩,⟨(R Z1205 u20 20),(R Z4864 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,(R Z5474 u27 27),Z2198,Z2198⟩,⟨(R u63 Z3230 63),Z6508,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4358 u27 27),(R Z7810 u116 116),(R u28 Z554 28)⟩,⟨(R Z1470 u61 61),Z4986,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2321 u61 61),(R (R Z5628 u109 109) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,Z6740,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4555,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1805,Z5261,Z1805,Z1805⟩,⟨Z2651,(R (R Z5828 u109 109) u117 117),Z2651,Z2651⟩,⟨Z3763,Z6900,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z6979,(R u1 Z17 1)⟩,⟨(R (R Z886 u20 20) u50 50),Z4603,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u36 Z1834 36),(R Z5290 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2735,Z5918,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4040,Z7266,Z268⟩,⟨Z1092,Z4777,Z1092,Z1092⟩,⟨(R u36 Z2042 36),(R Z5399 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2954 121),Z6248,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z456,Z4274,Z7653,Z456⟩,⟨(R u57 Z1253 57),(R Z4899 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2241,(R Z5512 u93 93),Z2241,Z2241⟩,⟨Z3353,Z6616,Z3353,Z3353⟩⟩,⟨⟨Z606,(R Z4404 u93 93),(R Z7844 u116 116),Z606⟩,⟨Z1584,Z5049,Z1584,Z1584⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5730 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3596,Z6822,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7027,(R u65 Z33 65)⟩,⟨(R u114 Z910 114),(R Z4639 u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1894,(R (R Z5319 u27 27) u109 109),Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6016,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4082,Z7340,(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z4802 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5427 u27 27) u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6380,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4300 u117 117),Z7715,Z484⟩,⟨Z1322,(R Z4938 u93 93),Z1322,Z1322⟩,⟨(R u36 Z2257 36),(R Z5569 u93 93),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3425,Z6672,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u46 46),Z4436,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1677 1),(R Z5209 u27 27),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2495 80),(R Z5766 u109 109),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3666,Z6864,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,Z7121,(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z4695 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1948 u46 46),Z5343,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6084,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4189,Z7505,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z4831,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R Z5459 u27 27),Z2166,Z2166⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6460,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z522,(R Z4332 u27 27),Z7791,Z522⟩,⟨(R u28 Z1406 28),(R (R Z4958 u27 27) u109 109),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2289 u100 100),Z5608,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3500,Z6714,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z796 80),Z4519,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1743,(R (R Z5231 u93 93) u117 117),Z1743,Z1743⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5798 u117 117),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3733,Z6887,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4010,(R Z7172 u116 116),(R Z189 u100 100)⟩,⟨Z1044,Z4734,Z1044,Z1044⟩,⟨Z1974,Z5375,Z1974,Z1974⟩,⟨Z2908,Z6168,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z404 1),Z4236,Z7598,(R u1 Z404 1)⟩,⟨Z1212,Z4869,Z1212,Z1212⟩,⟨Z2210,(R Z5479 u27 27),Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6524,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z561,(R Z4363 u27 27),Z7822,Z561⟩,⟨(R u62 Z1507 62),Z5005,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2391 126),(R Z5634 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z6751,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z4571,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u103 103),Z5266,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2659,(R (R Z5833 u109 109) u117 117),Z2659,Z2659⟩,⟨Z3789,Z6909,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z6991,(R u65 Z21 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4615,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u36 Z1838 36),Z5296,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2743 u61 61),Z5956,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z292,Z4055,(R Z7276 u116 116),Z292⟩,⟨Z1102,(R Z4784 u27 27),Z1102,Z1102⟩,⟨Z2054,Z5409,Z2054,Z2054⟩,⟨(R u121 Z2958 121),Z6268,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z467,Z4279,Z7659,Z467⟩,⟨(R u121 Z1271 121),(R Z4923 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z5519 u93 93),Z2245,Z2245⟩,⟨Z3373,Z6632,Z3373,Z3373⟩⟩,⟨⟨Z620,(R (R Z4408 u93 93) u117 117),Z7850,Z620⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5194 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2454,Z5744,Z2454,Z2454⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7033,(R u1 Z37 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4644 u109 109),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5324 u27 27),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2825,Z6032,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4087,Z7366,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4806 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z5433 u27 27),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6404,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z488,Z4307,Z7775,Z488⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4943,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2261,(R Z5579 u93 93),Z2261,Z2261⟩,⟨Z3445,(R Z6681 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z683,Z4442,Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5214 u27 27) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z5772,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z6868,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,Z7147,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4701,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1954,(R Z5348 u117 117),Z1954,Z1954⟩,⟨Z2878,Z6100,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R Z4196 u27 27),Z7521,(R u71 Z363 71)⟩,⟨Z1177,Z4836,Z1177,Z1177⟩,⟨Z2180,(R Z5464 u27 27),Z2180,Z2180⟩,⟨(R u62 Z3192 62),Z6476,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4340 u27 27) u109 109),Z7795,(R Z540 u79 79)⟩,⟨(R u28 (R (R Z1415 u20 20) u27 27) 28),(R Z4963 u27 27),(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u28 (R (R Z1415 u20 20) u27 27) 28)⟩,⟨(R Z2294 u100 100),Z5614,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3506,Z6723,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z800 80),Z4535,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1756,Z5238,Z1756,Z1756⟩,⟨Z2620,Z5808,Z2620,Z2620⟩,⟨Z3739,Z6892,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4015,Z7203,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z4742,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),Z5380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6192,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4244,Z7612,(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z4874,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2221,(R (R Z5485 u27 27) u109 109),Z2221,Z2221⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩,⟨⟨Z574,(R Z4372 u93 93),Z7827,Z574⟩,⟨(R u62 Z1515 62),Z5019,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z5644,Z2401,Z2401⟩,⟨Z3564,Z6760,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z828 1),Z4579,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1822 36),(R Z5273 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2663 u116 116),Z5845,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3803,Z6920,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,Z6931,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4590 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),Z5280,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2674 36),(R Z5864 u117 117),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4022,Z7229,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4768,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5387,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z6216,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4256 u27 27),Z7627,(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z4881 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2233,(R Z5492 u27 27),Z2233,Z2233⟩,⟨Z3324,Z6592,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z583 80),(R Z4387 u93 93),(R Z7832 u116 116),(R u80 Z583 80)⟩,⟨Z1553,(R Z5029 u109 109),Z1553,Z1553⟩,⟨(R u63 Z2413 63),(R Z5713 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3583,Z6794,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,Z7016,(R u65 Z26 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4630 u109 109),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1873,(R Z5308 u117 117),Z1873,Z1873⟩,⟨(R u62 Z2780 62),Z5980,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z297,(R Z4062 u27 27),Z7287,Z297⟩,⟨Z1121,Z4792,Z1121,Z1121⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5418 u27 27) u93 93),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6284,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4286,Z7672,Z476⟩,⟨(R u28 Z1289 28),(R Z4929 u109 109),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u36 Z2250 36),(R Z5548 u93 93),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3384,Z6649,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4416 u93 93),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1617 28),(R Z5200 u109 109),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5753 u109 109),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3645,Z6855,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7050,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z4659 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1927,(R Z5333 u93 93),Z1927,Z1927⟩,⟨(R u63 Z2836 63),Z6056,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4103,Z7385,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z4813 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R (R Z5439 u27 27) u117 117),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6428,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R Z4317 u27 27),Z7781,Z493⟩,⟨Z1387,Z4949,Z1387,Z1387⟩,⟨Z2274,Z5599,Z2274,Z2274⟩,⟨Z3454,(R Z6696 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),(R Z4455 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5220 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z5784 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z6878,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u27 27),Z7158,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z4711 u117 117),Z1023,Z1023⟩,⟨Z1962,(R Z5365 u109 109),Z1962,Z1962⟩,⟨Z2885,Z6128,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4204,Z7558,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1198,Z4857,Z1198,Z1198⟩,⟨(R Z2188 u122 122),(R Z5470 u27 27),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6492,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z546,(R Z4352 u27 27),Z7804,Z546⟩,⟨Z1461,Z4980,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5621 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R Z6729 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z4544,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u36 Z1768 36),Z5244,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2634,(R (R Z5819 u109 109) u117 117),Z2634,Z2634⟩,⟨Z3759,Z6897,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,Z6973,(R u1 Z13 1)⟩,⟨Z859,Z4595,Z859,Z859⟩,⟨(R u36 Z1831 36),(R Z5287 u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2723,Z5890,Z2723,Z2723⟩⟩,⟨⟨Z263,Z4031,Z7241,Z263⟩,⟨Z1082,Z4774,Z1082,Z1082⟩,⟨Z2030,(R Z5394 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6240,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z450,Z4264,Z7637,Z450⟩,⟨Z1232,Z4895,Z1232,Z1232⟩,⟨Z2238,(R (R Z5503 u27 27) u117 117),Z2238,Z2238⟩,⟨Z3337,Z6604,Z3337,Z3337⟩⟩,⟨⟨(R Z596 u92 92),(R Z4394 u93 93),(R Z7838 u116 116),(R Z596 u92 92)⟩,⟨(R u63 Z1568 63),Z5039,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2420 63),Z5722,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3591,Z6812,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7022,(R u65 Z30 65)⟩,⟨Z907,(R (R Z4634 u109 109) u117 117),Z907,Z907⟩,⟨Z1885,(R Z5316 u27 27),Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6004,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4071,Z7336,(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z4797,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R (R Z5423 u27 27) u93 93) u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6356,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z481,Z4296,Z7681,Z481⟩,⟨(R u28 Z1300 28),Z4934,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2254,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2254,Z2254⟩,⟨Z3413,Z6660,Z3413,Z3413⟩⟩,⟨⟨Z657,Z4432,Z657,Z657⟩,⟨Z1659,Z5205,Z1659,Z1659⟩,⟨(R u80 Z2487 80),Z5759,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3656,Z6859,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3914 u27 27),Z7094,(R u65 Z66 65)⟩,⟨Z961,Z4666,Z961,Z961⟩,⟨Z1937,(R Z5338 u93 93),Z1937,Z1937⟩,⟨Z2858,Z6076,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4112,Z7394,(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z4827,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),(R Z5455 u27 27),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u28 Z3081 28),(R Z6444 u116 116),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4328 u27 27),Z7787,(R Z517 u27 27)⟩,⟨(R Z1391 u92 92),(R Z4955 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2281,(R Z5604 u117 117),Z2281,Z2281⟩,⟨Z3489,(R Z6709 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),Z4461,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1714 36),(R (R Z5227 u93 93) u109 109),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),(R Z5793 u109 109),(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩,⟨Z3716,(R Z6883 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3999,Z7167,(R Z162 u20 20)⟩,⟨Z1034,Z4722,Z1034,Z1034⟩,⟨Z1971,Z5371,Z1971,Z1971⟩,⟨(R Z2900 u64 64),Z6152,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4219,(R Z7566 u116 116),(R u1 Z389 1)⟩,⟨Z1206,Z4865,Z1206,Z1206⟩,⟨Z2200,(R Z5476 u27 27),Z2200,Z2200⟩,⟨(R u63 Z3231 63),Z6512,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z555,(R Z4359 u27 27),Z7812,Z555⟩,⟨(R Z1471 u61 61),(R Z4987 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2386 126),(R Z5629 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3533,Z6741,Z3533,Z3533⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4559 u109 109),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5263,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2655,(R Z5829 u109 109),Z2655,Z2655⟩,⟨Z3764,Z6903,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z6980 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4604,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1835 36),Z5293,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2738,Z5926,Z2738,Z2738⟩⟩,⟨⟨Z269,Z4042,Z7267,Z269⟩,⟨Z1098,(R Z4780 u117 117),Z1098,Z1098⟩,⟨Z2044,Z5400,Z2044,Z2044⟩,⟨(R u121 Z2955 121),Z6252,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z458,Z4275,Z7654,Z458⟩,⟨(R u57 Z1254 57),Z4901,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R (R Z5513 u93 93) u109 109),Z2242,Z2242⟩,⟨Z3355,Z6620,Z3355,Z3355⟩⟩,⟨⟨Z609,(R (R Z4405 u93 93) u117 117),(R Z7846 u116 116),Z609⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5052 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5734 u117 117),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3608,Z6828,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7029 u116 116),(R u65 Z34 65)⟩,⟨Z917,(R Z4640 u109 109),Z917,Z917⟩,⟨Z1895,(R Z5320 u27 27),Z1895,Z1895⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6020,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4083,Z7342,(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z4803 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R (R Z5428 u27 27) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),Z6384,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,Z4303,Z7727,Z485⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4939,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2258,(R Z5570 u93 93),Z2258,Z2258⟩,⟨Z3427,Z6676,Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4439 u109 109),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u1 Z1678 1),(R Z5211 u27 27),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2498 80),Z5769,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3668,Z6865,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,Z7124,(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R Z4696 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1949 u46 46),(R Z5344 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6088,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4191,(R Z7510 u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z4833,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R (R Z5460 u27 27) u117 117),Z2173,Z2173⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6464,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z523,(R Z4334 u27 27),(R Z7792 u116 116),Z523⟩,⟨(R u28 Z1407 28),(R Z4959 u27 27),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2290 u100 100),Z5610,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3501,Z6717,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z797 80),(R Z4523 u109 109),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u114 Z1744 114),(R Z5232 u93 93),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),Z5799,(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩,⟨Z3735,Z6888,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4011,Z7176,Z194⟩,⟨Z1046,Z4735,Z1046,Z1046⟩,⟨Z1975,Z5377,Z1975,Z1975⟩,⟨Z2914,Z6172,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z405 1),(R Z4239 u117 117),Z7602,(R u1 Z405 1)⟩,⟨(R u84 Z1213 84),Z4871,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2213,(R (R Z5481 u27 27) u109 109),Z2213,Z2213⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6528 u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4364 u27 27),Z7823,(R u28 Z562 28)⟩,⟨(R u62 Z1509 62),Z5010,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z5635,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6755,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z4572,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1819 36),Z5268,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2660 u116 116),(R Z5835 u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3792,Z6911,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,Z7003,(R u65 Z22 65)⟩,⟨(R u114 Z897 114),Z4616,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1839 36),(R Z5303 u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2744 u61 61),Z5960,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z293,Z4056,Z7278,Z293⟩,⟨Z1103,(R Z4785 u93 93),Z1103,Z1103⟩,⟨Z2070,Z5410,Z2070,Z2070⟩,⟨(R u121 Z2959 121),Z6272,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,Z4280,Z7668,Z469⟩,⟨(R u121 Z1276 121),Z4924,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,(R (R Z5534 u93 93) u109 109),Z2246,Z2246⟩,⟨Z3375,Z6636,Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z4411 u93 93),(R Z7851 u116 116),Z621⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5195,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2459,Z5745,Z2459,Z2459⟩,⟨Z3614,Z6851,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7044,(R u1 Z38 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z4653,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5325 u27 27),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2826,Z6036,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),(R Z4091 u109 109),Z7367,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4808 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z5434 u27 27),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z489,Z4308,Z7777,Z489⟩,⟨Z1378,(R Z4944 u109 109),Z1378,Z1378⟩,⟨(R u36 Z2262 36),(R (R Z5581 u93 93) u117 117),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3446,(R Z6684 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z687,Z4443,Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z5215 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5779 u117 117),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3677,Z6869,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,Z7153,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4702,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1955,Z5349,Z1955,Z1955⟩,⟨Z2879,Z6104,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z364 71),(R Z4197 u93 93),Z7534,(R u71 Z364 71)⟩,⟨Z1182,Z4850,Z1182,Z1182⟩,⟨(R Z2183 u122 122),(R (R Z5465 u27 27) u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6480,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4342 u27 27),(R Z7796 u116 116),(R Z541 u79 79)⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),(R Z4964 u27 27),(R u28 (R (R Z1419 u20 20) u27 27) 28),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩,⟨Z2306,Z5615,Z2306,Z2306⟩,⟨Z3517,Z6724,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z801 80),Z4536,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u114 Z1757 114),(R Z5239 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2623,Z5809,Z2623,Z2623⟩,⟨Z3741,Z6893,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4016,Z7204,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4743 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5382 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),Z6200,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,Z7615,(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),(R Z4876 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2222,(R (R Z5486 u27 27) u109 109),Z2222,Z2222⟩,⟨Z3320,Z6577,Z3320,Z3320⟩⟩,⟨⟨Z576,(R Z4379 u93 93),(R Z7828 u116 116),Z576⟩,⟨(R u62 Z1516 62),Z5022,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z5645,Z2402,Z2402⟩,⟨Z3566,Z6761,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z830 1),Z4580,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1823 36),Z5274,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2664 u116 116),(R Z5847 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3805,Z6923,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R Z6957 u116 116),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z4591 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1828 36),(R Z5281 u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2683 36),Z5866,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z247,Z4023,Z7231,Z247⟩,⟨Z1078,(R Z4769 u27 27),Z1078,Z1078⟩,⟨(R u7 Z1995 7),Z5388,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z6220,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4258 u93 93),(R Z7628 u116 116),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),Z4884,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2235,(R (R Z5499 u27 27) u117 117),Z2235,Z2235⟩,⟨Z3325,(R Z6596 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z4390 u93 93) u109 109),Z7833,(R u80 Z585 80)⟩,⟨Z1555,(R Z5034 u109 109),Z1555,Z1555⟩,⟨(R u63 Z2415 63),Z5714,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3585,Z6795,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z7018,(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R Z4631 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1874,Z5310,Z1874,Z1874⟩,⟨(R u62 Z2781 62),Z5984,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z298,(R Z4063 u27 27),Z7323,Z298⟩,⟨(R Z1123 u94 94),Z4794,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5420 u27 27) u93 93),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6288 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z478,Z4288,Z7673,Z478⟩,⟨(R u28 Z1290 28),Z4930,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2251 36),(R Z5549 u93 93),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3385,Z6652,Z3385,Z3385⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4427,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5201,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2482,Z5754,Z2482,Z2482⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7056,(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z4662,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,(R Z5335 u93 93),Z1928,Z1928⟩,⟨(R u63 Z2839 63),Z6060,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4104,Z7387,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1158 71),(R (R Z4818 u93 93) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),(R Z5440 u27 27),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3060 121),Z6432,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z497,(R Z4318 u27 27),Z7783,Z497⟩,⟨(R Z1388 u92 92),Z4950,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2275,(R Z5600 u109 109),Z2275,Z2275⟩,⟨Z3455,Z6700,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z719 7),(R Z4456 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5222 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2593 114),Z5786,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3712,(R Z6879 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3992 u27 27),Z7163,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z4712 u117 117),Z1025,Z1025⟩,⟨Z1963,Z5368,Z1963,Z1963⟩,⟨Z2888,Z6136,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4210,Z7560,(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1203 u20 20),Z4859,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,(R Z5471 u27 27),Z2189,Z2189⟩,⟨(R u63 Z3228 63),Z6500,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z548,(R (R Z4355 u27 27) u117 117),Z7808,Z548⟩,⟨Z1464,Z4981,Z1464,Z1464⟩,⟨(R (R Z2319 u46 46) u61 61),Z5622,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3527,Z6731,Z3527,Z3527⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4548,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u36 Z1773 36),Z5245,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2635,(R Z5820 u109 109),Z2635,Z2635⟩,⟨Z3760,Z6898,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z6975,(R u1 Z15 1)⟩,⟨Z864,Z4596,Z864,Z864⟩,⟨(R u36 Z1832 36),(R (R Z5288 u109 109) u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2729,Z5898,Z2729,Z2729⟩⟩,⟨⟨Z264,Z4032,Z7262,Z264⟩,⟨Z1088,Z4775,Z1088,Z1088⟩,⟨(R u36 Z2036 36),(R Z5395 u109 109),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2947 57),Z6244,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4271,(R Z7641 u116 116),Z452⟩,⟨Z1235,Z4896,Z1235,Z1235⟩,⟨Z2239,(R (R Z5504 u27 27) u117 117),Z2239,Z2239⟩,⟨Z3351,Z6608,Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z4396 u93 93),Z7839,Z599⟩,⟨(R u63 Z1569 63),Z5040,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2423,Z5723,Z2423,Z2423⟩,⟨Z3594,Z6817,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7024,(R u65 Z31 65)⟩,⟨(R u114 Z908 114),(R (R Z4635 u109 109) u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1888,(R Z5317 u27 27),Z1888,Z1888⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6008,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4072,Z7337,(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R (R Z4799 u27 27) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R (R Z5424 u27 27) u93 93),Z2083,Z2083⟩,⟨Z3018,Z6360,Z3018,Z3018⟩⟩,⟨⟨Z482,(R Z4298 u117 117),Z7682,Z482⟩,⟨(R u28 Z1302 28),Z4935,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2255,(R (R Z5563 u93 93) u109 109),Z2255,Z2255⟩,⟨Z3422,Z6664,Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4434,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u1 Z1666 1),Z5206,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2489 80),(R Z5763 u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3658,(R Z6861 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,Z7111,(R u65 Z67 65)⟩,⟨Z969,Z4667,Z969,Z969⟩,⟨(R Z1945 u46 46),Z5341,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6080,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,Z7396,(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z4828,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),(R (R Z5456 u27 27) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u28 Z3091 28),Z6448,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4330 u27 27),(R Z7789 u116 116),(R Z518 u27 27)⟩,⟨(R Z1392 u92 92),(R Z4956 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2284,Z5605,Z2284,Z2284⟩,⟨Z3491,(R Z6712 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),Z4463,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R Z5228 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),(R Z5794 u109 109),(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩,⟨Z3719,Z6884,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4000,(R Z7168 u116 116),(R u84 Z181 84)⟩,⟨Z1038,Z4723,Z1038,Z1038⟩,⟨Z1972,Z5373,Z1972,Z1972⟩,⟨(R Z2902 u64 64),Z6156,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4224 u109 109),Z7571,(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),Z4866,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2204,(R (R Z5477 u27 27) u117 117),Z2204,Z2204⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6516,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4360 u27 27),(R Z7813 u116 116),(R u28 Z556 28)⟩,⟨(R Z1472 u61 61),Z4988,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),(R Z5630 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z6743,Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z4560 u109 109),Z811,Z811⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5264 u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2656,(R Z5830 u109 109),Z2656,Z2656⟩,⟨Z3784,Z6905,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,Z6981,(R u65 Z19 65)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z4607 u117 117),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u36 Z1836 36),(R Z5294 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2740 u61 61),Z5942,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z270,Z4043,Z7274,Z270⟩,⟨Z1100,Z4781,Z1100,Z1100⟩,⟨(R u36 Z2047 36),Z5401,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2956 121),Z6260,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4276,Z7655,Z459⟩,⟨(R u121 Z1265 121),Z4921,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R (R Z5517 u93 93) u117 117),Z2243,Z2243⟩,⟨Z3357,(R Z6624 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z4406 u93 93) u117 117),(R Z7848 u116 116),Z615⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5054,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5735,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3609,Z6832,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7031,Z35⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4642 u109 109),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1897,(R Z5322 u27 27),Z1897,Z1897⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6024 u116 116),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4084,Z7363,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z4804 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R (R Z5429 u27 27) u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6392,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z486,Z4304,(R Z7728 u116 116),Z486⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4941,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2259 36),(R (R Z5577 u93 93) u117 117),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3428,Z6677,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z679 80),(R Z4440 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1689 65),(R Z5212 u27 27),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),(R Z5770 u117 117),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3671,Z6866,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,Z7145,(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z4699,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1950 u46 46),Z5345,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6092,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4192,Z7511,(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z4834 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R Z5461 u27 27),Z2175,Z2175⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6468,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z529,(R Z4336 u27 27),Z7793,Z529⟩,⟨(R u28 Z1410 28),(R Z4961 u27 27),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2292 u100 100),Z5612,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3503,Z6719,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z798 80),(R Z4524 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u114 Z1746 114),(R Z5233 u93 93),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2613,Z5800,Z2613,Z2613⟩,⟨Z3737,Z6889,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4012,Z7179,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z4736 u27 27),Z1047,Z1047⟩,⟨Z1976,(R Z5378 u117 117),Z1976,Z1976⟩,⟨Z2920,Z6184,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),(R Z7603 u116 116),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),(R Z4872 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2214,(R (R Z5483 u27 27) u109 109),Z2214,Z2214⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z566 28),(R Z4369 u93 93),Z7824,(R u28 Z566 28)⟩,⟨(R u62 Z1510 62),Z5014,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z5636,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,Z6757,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z825 1),(R Z4575 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1820 36),Z5270,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2661 u116 116),(R Z5843 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3800,Z6912,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7004,(R u65 Z23 65)⟩,⟨(R u114 Z899 114),(R Z4622 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1842 36),Z5304,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2745 u61 61),Z5964,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,Z4058,Z7283,Z294⟩,⟨Z1105,Z4788,Z1105,Z1105⟩,⟨Z2071,(R Z5412 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2960 121),Z6276,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,(R Z4282 u109 109),Z7669,Z470⟩,⟨(R u121 Z1277 121),Z4926,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2247 36),(R (R Z5538 u93 93) u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3376,Z6640,Z3376,Z3376⟩⟩,⟨⟨Z623,(R Z4412 u93 93),Z623,Z623⟩,⟨Z1606,Z5197,Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5747 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3615,Z6852,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7046,(R u1 Z39 1)⟩,⟨(R Z943 u27 27),Z4654,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5327 u93 93),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u63 Z2827 63),Z6040,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4092 u109 109),Z7369,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z4809 u27 27) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R (R Z5435 u27 27) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),Z6416,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z490,(R (R Z4313 u27 27) u93 93),Z7778,Z490⟩,⟨Z1381,Z4945,Z1381,Z1381⟩,⟨Z2269,(R (R Z5582 u93 93) u117 117),Z2269,Z2269⟩,⟨Z3447,Z6685,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z689 80),Z4450,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1698 65),(R Z5217 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5780,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3689,Z6874,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,Z7154,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4703,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1957,Z5350,Z1957,Z1957⟩,⟨Z2881,Z6108,Z2881,Z2881⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4200 u93 93),Z7535,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1184,(R Z4851 u109 109),Z1184,Z1184⟩,⟨(R Z2185 u122 122),(R Z5466 u27 27),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3197 126),Z6481,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z543,(R Z4344 u27 27),Z7798,Z543⟩,⟨Z1450,(R Z4966 u93 93),Z1450,Z1450⟩,⟨Z2310,(R Z5617 u109 109),Z2310,Z2310⟩,⟨Z3519,Z6725,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z802 80),(R Z4539 u117 117),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u114 Z1758 114),Z5240,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2629,(R Z5812 u117 117),Z2629,Z2629⟩,⟨Z3754,Z6894,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4018 u109 109),Z7220,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4744,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z5383,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6204,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R Z7616 u116 116),(R u65 Z424 65)⟩,⟨Z1222,(R Z4878 u109 109),Z1222,Z1222⟩,⟨Z2224,(R Z5489 u27 27),Z2224,Z2224⟩,⟨Z3321,Z6580,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z577 80),(R Z4380 u93 93),Z7829,(R u80 Z577 80)⟩,⟨(R u62 Z1518 62),(R Z5025 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2404 63),(R Z5647 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3570,(R Z6762 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z4582,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1824 36),Z5275,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2665,(R Z5848 u117 117),Z2665,Z2665⟩,⟨Z3806,Z6926,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39902 ok39902)
